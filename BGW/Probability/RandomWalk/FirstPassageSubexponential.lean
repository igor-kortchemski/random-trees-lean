/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftHittingTail

import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# First-passage estimates for a negative-drift walk

The large-jump event bounds use the finite survival prefix and the independent walk after a
candidate jump. The two ratio limits are
`tendsto_survivalTail_div_expectedHittingTime_mul_rightTail`, the integer downward-skip-free
specialization of [KortchemskiRichier2020], §3.2, Equation (BB), and
`tendsto_survivalTail_div_expectedHittingTime_mul_sumTail_div_natCast`, its sum-tail transfer.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open BGW.Analysis.RegularVariation

namespace BGW.Probability.RandomWalk

private def walkSum (n : ℕ) (ω : ℕ → ℤ) : ℝ := ∑ i ∈ Finset.range n, (ω i : ℝ)

private theorem ae_tendsto_walkAverage (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => walkSum n ω / (n : ℝ)) atTop (𝓝 (mean ν)) :=
  ae_tendsto_intWalkAverage ν hint

private theorem measurableSet_walkSumLower (n : ℕ) (u : ℝ) :
    MeasurableSet {ω : ℕ → ℤ | ∀ k ≤ n, u ≤ walkSum k ω} := by
  have he : {ω : ℕ → ℤ | ∀ k ≤ n, u ≤ walkSum k ω} =
      ⋂ k ∈ Finset.range (n + 1), {ω | u ≤ walkSum k ω} := by ext; simp
  rw [he]
  exact (Finset.range (n + 1)).measurableSet_biInter (fun k _ =>
    measurableSet_le measurable_const (by
      unfold walkSum
      exact Finset.measurable_sum _ (fun i _ => (measurable_of_countable
        (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply i))))

private theorem ae_eventually_walkSumLower (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ c : ℝ} (hγ : 0 < γ) (hc : γ < c)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, -c * (n : ℝ) ≤ walkSum k ω := by
  have hc0 : 0 < c := hγ.trans hc
  filter_upwards [ae_tendsto_walkAverage ν hint] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    ((tendsto_order.1 hω).1 (-c) (by rw [hmean]; linarith)).and (eventually_gt_atTop 0)
  have hcTop : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc0
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.range N, -walkSum k ω ≤ c * (n : ℝ) := by
    rw [Finset.eventually_all]
    exact fun k _ => hcTop.eventually_ge_atTop _
  filter_upwards [hsmall] with n hn
  intro k hk
  by_cases hNk : N ≤ k
  · obtain ⟨havg, hk0⟩ := hN k hNk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
    exact (mul_le_mul_of_nonpos_left hkn (neg_nonpos.mpr hc0.le)).trans
      ((lt_div_iff₀ hkR).mp havg).le
  · linarith [hn k (Finset.mem_range.mpr (lt_of_not_ge hNk))]

/-- Removing a fixed step does not affect the law of large numbers: an endpoint of the remaining
steps above `-c*n`, for `c < γ`, has probability tending to zero. -/
private theorem tendsto_prob_walkSum_sub_eval_upper (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ c : ℝ} (hc : c < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (j : ℕ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | -c * (n : ℝ) ≤ (∑ i ∈ Finset.range n, (ω i : ℝ)) - (ω j : ℝ)})
      atTop (𝓝 0) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let A (n : ℕ) := {ω : ℕ → ℤ | -c * (n : ℝ) ≤ walkSum n ω - (ω j : ℝ)}
  have hm : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const <|
    (Finset.measurable_sum _ (fun i _ => hm.comp (measurable_pi_apply i))).sub
      (hm.comp (measurable_pi_apply j))
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    (A := ∅) MeasurableSet.empty hA ?_
  · simpa [measureReal_def, Function.comp_def, walkSum, A] using
      (ENNReal.tendsto_toReal (measure_ne_top μ ∅)).comp ht
  · filter_upwards [ae_tendsto_walkAverage ν hint] with ω hω
    have hcst : Tendsto (fun n : ℕ => (ω j : ℝ) / n) atTop (𝓝 0) := by
      simpa only [mul_zero, div_eq_mul_inv, one_mul] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul (ω j : ℝ)
    have havg := hω.sub hcst
    rw [hmean, sub_zero] at havg
    filter_upwards [(tendsto_order.1 havg).2 (-c) (by linarith), eventually_gt_atTop (0 : ℕ)]
      with n hn hn0
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
    change walkSum n ω / (n : ℝ) - (ω j : ℝ) / n < -c at hn
    rw [← sub_div, div_lt_iff₀ hnR] at hn
    rw [mem_empty_iff_false, iff_false]
    exact not_le.mpr hn

private theorem map_infinitePi_prefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => ν) := by
  have hindep : iIndepFun (fun i (ω : ℕ → ℤ) => ω i)
      (Measure.infinitePi fun _ : ℕ => ν) :=
    iIndepFun_infinitePi (X := fun _ (z : ℤ) => z) (fun _ => measurable_id)
  rw [(hindep.precomp Fin.val_injective).map_fun_eq_pi_map
    (fun (i : Fin n) => (measurable_pi_apply (i : ℕ)).aemeasurable)]
  simp only [Measure.infinitePi_map_eval]

/-- The survival event with all steps below a sufficiently small linear cutoff is negligible on
the scale of the right tail. The survival prefix includes the endpoint at time `n`. -/
theorem exists_tendsto_truncatedSurvivalTail_div_rightTail
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0) (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    ∃ d : ℝ, 0 < d ∧ d < γ / 2 ∧ Tendsto (fun n : ℕ =>
      (Measure.infinitePi fun _ : ℕ => ν).real
        {ω | (∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, ω i) ∧
          ∀ i < n, (ω i : ℝ) ≤ d * (n : ℝ) - 1} /
        rightTail ν (γ * (n : ℝ))) atTop (𝓝 0) := by
  obtain ⟨d, hd, hdγ, htr⟩ := exists_tendsto_truncatedSumTail_div_rightTail ν hβ hγ
    hint hmean hskip hreg
  refine ⟨d, hd, hdγ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htr
    (fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_⟩
  intro n
  let A : Set (Fin n → ℤ) :=
    {x | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ d * (n : ℝ) - 1}
  change _ ≤ (Measure.pi fun _ : Fin n => ν).real A / _
  rw [measureReal_def, ← map_infinitePi_prefix ν n,
    Measure.map_apply (by fun_prop) MeasurableSet.of_discrete, ← measureReal_def]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_) ENNReal.toReal_nonneg
  intro ω hω
  change 0 ≤ ∑ i : Fin n, (ω i : ℝ) ∧ ∀ i : Fin n, (ω i : ℝ) ≤ d * (n : ℝ) - 1
  refine ⟨?_, fun i => hω.2 i i.isLt⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => (ω i : ℝ)) n]
  exact_mod_cast hω.1 n le_rfl

/-- The increment path with the coordinate at `j` replaced by zero. -/
def withoutStep (j : ℕ) (ω : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i = j then 0 else ω i

/-- Independence factors the mass of a coordinate condition and a `withoutStep`-invariant event. -/
theorem real_eval_inter_withoutStep (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (j : ℕ) (s : Set ℤ) {A : Set (ℕ → ℤ)} (hA : MeasurableSet A)
    (hinv : ∀ ω, withoutStep j ω ∈ A ↔ ω ∈ A) :
    (Measure.infinitePi fun _ : ℕ => ν).real ({ω | ω j ∈ s} ∩ A) =
      ν.real s * (Measure.infinitePi fun _ : ℕ => ν).real A := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let extend (x : {i : ℕ // i ∈ ({j} : Set ℕ)ᶜ} → ℤ) (i : ℕ) : ℤ :=
    if hi : i ∈ ({j} : Set ℕ)ᶜ then x ⟨i, hi⟩ else 0
  have hm : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ ({j} : Set ℕ)ᶜ
    · have he : Measurable (fun x : ↥(({j} : Set ℕ)ᶜ) → ℤ => x ⟨i, hi⟩) :=
        measurable_pi_apply _
      simpa only [extend, dite_eq_left hi] using he
    · have he : Measurable (fun _ : ↥(({j} : Set ℕ)ᶜ) → ℤ => (0 : ℤ)) :=
        measurable_const
      simpa only [extend, dite_eq_right hi] using he
  have hcoord : iIndepFun (fun i (ω : ℕ → ℤ) => ω i) μ :=
    iIndepFun_infinitePi (X := fun _ (z : ℤ) => z) (fun _ => measurable_id)
  have hind := hcoord.indepFun_set {j} {j}ᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  have hind' := hind.comp (measurable_pi_apply (⟨j, by simp⟩ : ↥({j} : Set ℕ))) hm
  have hind'' : IndepFun (fun ω : ℕ → ℤ => ω j) (withoutStep j) μ := by
    have he : extend ∘ (fun (ω : ℕ → ℤ) (i : ↥(({j} : Set ℕ)ᶜ)) => ω i) =
        withoutStep j := by
      funext ω i
      by_cases hi : i = j <;> simp [withoutStep, extend, hi]
    rw [he] at hind'
    exact hind'
  have hpre : withoutStep j ⁻¹' A = A := Set.ext hinv
  have heval : μ {ω | ω j ∈ s} = ν s := by
    change μ ((fun ω : ℕ → ℤ => ω j) ⁻¹' s) = ν s
    rw [← Measure.map_apply (measurable_pi_apply j) (MeasurableSet.of_discrete : MeasurableSet s)]
    dsimp only [μ]
    rw [Measure.infinitePi_map_eval]
  have h := hind''.measure_inter_preimage_eq_mul s A MeasurableSet.of_discrete hA
  rw [hpre] at h
  change μ ({ω | ω j ∈ s} ∩ A) = μ {ω | ω j ∈ s} * μ A at h
  rw [heval] at h
  change (μ ({ω | ω j ∈ s} ∩ A)).toReal = (ν s).toReal * (μ A).toReal
  rw [h, ENNReal.toReal_mul]

private def alive (j : ℕ) : Set (ℕ → ℤ) :=
  {ω | ∀ k < j + 1, 0 ≤ ∑ i ∈ Finset.range k, ω i}

private theorem survives_withoutStep (j : ℕ) (ω : ℕ → ℤ) :
    withoutStep j ω ∈ prefixEvent (j + 1) ↔ ω ∈ prefixEvent (j + 1) := by
  have he (k : ℕ) (hk : k < j + 1) : (∑ i ∈ Finset.range k, withoutStep j ω i) =
      ∑ i ∈ Finset.range k, ω i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [withoutStep, show i ≠ j by omega]
  change withoutStep j ω ∈ alive j ↔ ω ∈ alive j
  exact ⟨fun h k hk => he k hk ▸ h k hk, fun h k hk => (he k hk).symm ▸ h k hk⟩

private theorem real_eval_inter_alive (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (j : ℕ) (v : ℝ) : (Measure.infinitePi fun _ : ℕ => ν).real
        ({ω | v ≤ (ω j : ℝ)} ∩ alive j) = rightTail ν v * survivalTail ν (j + 1) :=
  real_eval_inter_withoutStep ν j {z : ℤ | v ≤ (z : ℝ)}
    (measurableSet_survivalTail (j + 1)) (survives_withoutStep j)

private theorem walkSum_withoutStep (ω : ℕ → ℤ) {j n : ℕ} (hj : j < n) :
    walkSum n (withoutStep j ω) = walkSum n ω - (ω j : ℝ) := by
  have he : (∑ i ∈ Finset.range n,
      ((withoutStep j ω i : ℝ) + if i = j then (ω j : ℝ) else 0)) =
      walkSum n ω := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = j <;> simp [withoutStep, hi]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)] at he
  exact eq_sub_of_add_eq he

private theorem walkSum_of_one_large (ω : ℕ → ℤ) {j n : ℕ} (hj : j < n) :
    walkSum n ω = walkSum j ω + (ω j : ℝ) +
      walkSum (n - (j + 1)) (fun i => ω (j + 1 + i)) := by
  conv_lhs => rw [← Nat.add_sub_of_le (Nat.succ_le_of_lt hj)]
  simp only [walkSum, Finset.sum_range_add, Finset.sum_range_succ]

private def endpointUpper (j n : ℕ) (c : ℝ) : Set (ℕ → ℤ) :=
  {ω | -c * (n : ℝ) ≤ walkSum n (withoutStep j ω)}

/-- Replacing one increment by zero is measurable. -/
theorem measurable_withoutStep (j : ℕ) : Measurable (withoutStep j) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i = j
  · simp [withoutStep, hi]
  · simpa [withoutStep, hi] using (measurable_pi_apply i : Measurable fun ω : ℕ → ℤ => ω i)

private theorem tendsto_endpointUpper (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ c : ℝ} (hc : c < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (j : ℕ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real (endpointUpper j n c))
      atTop (𝓝 0) := by
  apply (tendsto_prob_walkSum_sub_eval_upper ν hc hint hmean j).congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  congr 1
  ext ω
  change (-c * (n : ℝ) ≤ walkSum n ω - (ω j : ℝ)) ↔
    (-c * (n : ℝ) ≤ walkSum n (withoutStep j ω))
  rw [walkSum_withoutStep _ hn]

private theorem measureReal_biUnion_finset_alive_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (F : Finset ℕ) (v : ℝ) :
    (Measure.infinitePi fun _ : ℕ => ν).real
      (⋃ j ∈ F, {ω | v ≤ (ω j : ℝ)} ∩ alive j) ≤
      rightTail ν v * ∑ j ∈ F, survivalTail ν (j + 1) := by
  rw [Finset.mul_sum]
  refine (measureReal_biUnion_finset_le F _).trans_eq ?_
  simp only [real_eval_inter_alive]

private theorem real_eval_inter_endpointUpper (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (j n : ℕ) (v c : ℝ) : (Measure.infinitePi fun _ : ℕ => ν).real
        ({ω | v ≤ (ω j : ℝ)} ∩ endpointUpper j n c) =
      rightTail ν v * (Measure.infinitePi fun _ : ℕ => ν).real (endpointUpper j n c) := by
  apply real_eval_inter_withoutStep ν j {z : ℤ | v ≤ (z : ℝ)}
  · apply measurableSet_le measurable_const
    exact (Finset.measurable_sum _ (fun i _ =>
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply i))).comp
        (measurable_withoutStep j)
  · intro ω
    have he : withoutStep j (withoutStep j ω) = withoutStep j ω := by
      funext i
      by_cases hi : i = j <;> simp [withoutStep, hi]
    simp [endpointUpper, he]

private theorem survivalTail_bound (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n K : ℕ) (d c : ℝ) (hcut : 2 ≤ d * (n : ℝ)) :
    survivalTail ν (n + 1) ≤ (Measure.infinitePi fun _ : ℕ => ν).real
        {ω | (∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, ω i) ∧
          ∀ i < n, (ω i : ℝ) ≤ d * (n : ℝ) - 1} +
      rightTail ν (c * n) * (∑ j ∈ Finset.range n, survivalTail ν (j + 1)) +
      rightTail ν (d / 2 * n) *
        (∑ j ∈ (Finset.range n).filter (K ≤ ·), survivalTail ν (j + 1)) +
      rightTail ν (d / 2 * n) * ∑ j ∈ Finset.range K,
        (Measure.infinitePi fun _ : ℕ => ν).real (endpointUpper j n c) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let T : Set (ℕ → ℤ) := {ω | (∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, ω i) ∧
    ∀ i < n, (ω i : ℝ) ≤ d * (n : ℝ) - 1}
  let B := ⋃ j ∈ Finset.range n, {ω | c * (n : ℝ) ≤ (ω j : ℝ)} ∩ alive j
  let L := ⋃ j ∈ (Finset.range n).filter (K ≤ ·),
    {ω | d / 2 * (n : ℝ) ≤ (ω j : ℝ)} ∩ alive j
  let E₀ (j : ℕ) : Set (ℕ → ℤ) :=
    {ω | d / 2 * (n : ℝ) ≤ (ω j : ℝ)} ∩ endpointUpper j n c
  let E := ⋃ j ∈ Finset.range K, E₀ j
  have hcover : alive n ⊆ ((T ∪ B) ∪ L) ∪ E := by
    intro ω hw
    by_cases ht : ∀ i < n, (ω i : ℝ) ≤ d * (n : ℝ) - 1
    · exact Or.inl (Or.inl (Or.inl ⟨fun k hk => hw k (Nat.lt_succ_of_le hk), ht⟩))
    · push Not at ht
      obtain ⟨j, hj, hlarge⟩ := ht
      have hpre : ω ∈ alive j := fun k hk => hw k (by omega)
      by_cases hb : c * (n : ℝ) ≤ (ω j : ℝ)
      · exact Or.inl (Or.inl (Or.inr
          (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hb, hpre⟩)))
      have hd : d / 2 * (n : ℝ) ≤ (ω j : ℝ) := by linarith
      by_cases hl : K ≤ j
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hl⟩, hd, hpre⟩))
      · refine Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (lt_of_not_ge hl), hd, ?_⟩)
        change -c * (n : ℝ) ≤ walkSum n (withoutStep j ω)
        rw [walkSum_withoutStep _ hj]
        have hnonneg : 0 ≤ walkSum n ω := by
          unfold walkSum
          exact_mod_cast hw n (Nat.lt_succ_self n)
        linarith
  have he : μ.real E ≤ rightTail ν (d / 2 * n) * ∑ j ∈ Finset.range K,
      μ.real (endpointUpper j n c) := by
    have hU : μ.real E ≤ ∑ j ∈ Finset.range K, μ.real (E₀ j) :=
      measureReal_biUnion_finset_le (μ := μ) (Finset.range K) E₀
    refine hU.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact real_eval_inter_endpointUpper ν j n (d / 2 * n) c
  have hB : μ.real B ≤ rightTail ν (c * n) *
      (∑ j ∈ Finset.range n, survivalTail ν (j + 1)) :=
    measureReal_biUnion_finset_alive_le ν (Finset.range n) (c * n)
  have hL : μ.real L ≤ rightTail ν (d / 2 * n) *
      (∑ j ∈ (Finset.range n).filter (K ≤ ·), survivalTail ν (j + 1)) :=
    measureReal_biUnion_finset_alive_le ν ((Finset.range n).filter (K ≤ ·)) (d / 2 * n)
  calc
    survivalTail ν (n + 1) ≤ μ.real (((T ∪ B) ∪ L) ∪ E) := measureReal_mono hcover
    _ ≤ μ.real T + μ.real B + μ.real L + μ.real E :=
      (measureReal_union_le _ _).trans (by
        linarith [measureReal_union_le (μ := μ) (T ∪ B) L, measureReal_union_le (μ := μ) T B])
    _ ≤ _ := add_le_add (add_le_add (add_le_add_right hB _) hL) he

/-- The residual lower event: a surviving prefix, bounded shifted partial sums, and small jumps. -/
def residualLower (j K n : ℕ) (c : ℝ) : Set (ℕ → ℤ) :=
  prefixEvent (j + 1) ∩
    {ω | ∀ k ≤ n, -c * (n : ℝ) ≤ ∑ i ∈ Finset.range k, (ω (j + 1 + i) : ℝ)} ∩
    ⋂ i ∈ (Finset.range K).erase j, {ω | (ω i : ℝ) < c * (n : ℝ)}

/-- The residual lower event is measurable. -/
theorem measurableSet_residualLower (j K n : ℕ) (c : ℝ) :
    MeasurableSet (residualLower j K n c) := by
  apply ((measurableSet_survivalTail (j + 1)).inter
    ((measurableSet_walkSumLower n (-c * n)).preimage (by fun_prop))).inter
  exact ((Finset.range K).erase j).measurableSet_biInter fun i _ =>
    measurableSet_lt ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_pi_apply i)) measurable_const

/-- The residual lower event is unchanged when its distinguished jump is removed. -/
theorem residualLower_withoutStep (j K n : ℕ) (c : ℝ) (ω : ℕ → ℤ) :
    withoutStep j ω ∈ residualLower j K n c ↔ ω ∈ residualLower j K n c := by
  have hne (i : ℕ) : j + 1 + i ≠ j := by omega
  simp only [residualLower, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    survives_withoutStep, Finset.mem_erase]
  simp only [withoutStep, hne]
  constructor <;> rintro ⟨⟨hp, hmin⟩, hsmall⟩ <;>
    refine ⟨⟨hp, hmin⟩, fun i hi => ?_⟩ <;>
    simpa only [withoutStep, ite_eq_right hi.1] using hsmall i hi

/-- Residual lower-event masses converge to the survival mass of the prefix. -/
theorem tendsto_residualLower (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ c : ℝ} (hγ : 0 < γ) (hc : γ < c) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (j K : ℕ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real (residualLower j K n c))
      atTop (𝓝 (survivalTail ν (j + 1))) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let shift : (ℕ → ℤ) → ℕ → ℤ := fun ω i => ω (j + 1 + i)
  have hshift : MeasurePreserving shift μ μ :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (f := fun i => j + 1 + i) (fun _ _ h => Nat.add_left_cancel h)⟩
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    (A := alive j) (measurableSet_survivalTail (j + 1))
    (fun n => measurableSet_residualLower j K n c) ?_
  · exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  · filter_upwards [hshift.quasiMeasurePreserving.ae
      (ae_eventually_walkSumLower ν hγ hc hint hmean)] with ω hω
    have hcTop : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (hγ.trans hc)
    have hsmall : ∀ᶠ n : ℕ in atTop,
        ∀ i ∈ (Finset.range K).erase j, (ω i : ℝ) < c * (n : ℝ) := by
      rw [Finset.eventually_all]
      exact fun i _ => hcTop.eventually_gt_atTop _
    filter_upwards [hω, hsmall] with n hn hn'
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hn⟩, mem_iInter₂.mpr hn'⟩⟩

private theorem survivalTail_lower (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n K : ℕ) (c : ℝ) :
    rightTail ν (c * n) * (∑ j ∈ Finset.range K,
      (Measure.infinitePi fun _ : ℕ => ν).real (residualLower j K n c)) ≤
      survivalTail ν (n + 1) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let B (j : ℕ) : Set (ℕ → ℤ) :=
    {ω | c * (n : ℝ) ≤ (ω j : ℝ)} ∩ residualLower j K n c
  have hdisj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hne
    refine Set.disjoint_left.mpr fun ω hω hω' => ?_
    have hlt := mem_iInter.mp (mem_iInter.mp hω.2.2 j)
      (Finset.mem_erase.mpr ⟨hne.symm, hj⟩)
    exact (not_lt_of_ge (show c * (n : ℝ) ≤ (ω j : ℝ) from hω'.1)) hlt
  have hmeas (j : ℕ) : MeasurableSet (B j) :=
    (measurableSet_le measurable_const
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply j))).inter
      (measurableSet_residualLower j K n c)
  have hcover : (⋃ j ∈ Finset.range K, B j) ⊆ alive n := by
    intro ω hω k hk
    obtain ⟨j, hj, hjump, hres⟩ := mem_iUnion₂.mp hω
    by_cases hkj : k < j + 1
    · exact hres.1.1 k hkj
    · have hW : 0 ≤ walkSum j ω := by
        unfold walkSum
        exact_mod_cast hres.1.1 j (Nat.lt_succ_self j)
      have hh := hres.1.2 (k - (j + 1)) (by omega : k - (j + 1) ≤ n)
      have hnonneg : 0 ≤ walkSum k ω := by
        rw [walkSum_of_one_large _ (by omega : j < k)]
        change c * (n : ℝ) ≤ (ω j : ℝ) at hjump
        change -c * (n : ℝ) ≤ walkSum (k - (j + 1)) (fun i => ω (j + 1 + i)) at hh
        linarith
      unfold walkSum at hnonneg
      exact_mod_cast hnonneg
  calc
    _ = ∑ j ∈ Finset.range K, μ.real (B j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (real_eval_inter_withoutStep ν j
        {z : ℤ | c * (n : ℝ) ≤ (z : ℝ)} (measurableSet_residualLower j K n c)
        (residualLower_withoutStep j K n c)).symm
    _ = μ.real (⋃ j ∈ Finset.range K, B j) :=
      (measureReal_biUnion_finset hdisj (fun j _ => hmeas j)).symm
    _ ≤ survivalTail ν (n + 1) := measureReal_mono hcover

private theorem eventually_lt_survivalTail_ratio (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hγ : 0 < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (hs : Summable (fun n => survivalTail ν (n + 1)))
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) {a : ℝ} (ha : a < expectedHittingTime ν) :
    ∀ᶠ n : ℕ in atTop, a < survivalTail ν (n + 1) / rightTail ν (γ * n) := by
  have hnear := (tendsto_linear_ratio_rpow (ρ := -β) hγ).mul_const (expectedHittingTime ν)
  rw [one_mul] at hnear
  obtain ⟨l, u, hlu, hsub⟩ := ((tendsto_order.1 hnear).1 a ha).exists_Ioo_subset
  obtain ⟨c, hc, hcu⟩ := exists_between hlu.2
  have hc0 := hγ.trans hc
  have ha' : a < (c / γ) ^ (-β) * expectedHittingTime ν := hsub ⟨hlu.1.trans hc, hcu⟩
  have hKlim := hs.hasSum.tendsto_sum_nat.const_mul ((c / γ) ^ (-β))
  obtain ⟨K, hK⟩ := (hKlim.eventually_const_lt ha').exists
  have hres := tendsto_finsetSum (Finset.range K) fun j _ =>
    tendsto_residualLower ν hγ hc hint hmean j K
  filter_upwards [((tendsto_regVary_linear_ratio hreg hγ hc0).mul hres).eventually_const_lt hK]
    with n hn
  apply hn.trans_le
  rw [← mul_div_right_comm]
  exact div_le_div_of_nonneg_right (survivalTail_lower ν n K c) ENNReal.toReal_nonneg

private theorem survivalTail_sum_late_le (ν : Measure ℤ)
    (hs : Summable (fun n => survivalTail ν (n + 1))) {n K : ℕ} (hKn : K ≤ n) :
    (∑ j ∈ (Finset.range n).filter (K ≤ ·), survivalTail ν (j + 1)) ≤
      expectedHittingTime ν - ∑ j ∈ Finset.range K, survivalTail ν (j + 1) := by
  have he : (Finset.range n).filter (fun j => ¬ K ≤ j) = Finset.range K := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, not_le]
    exact ⟨And.right, fun hj => ⟨hj.trans_le hKn, hj⟩⟩
  apply le_sub_iff_add_le.mpr
  rw [← he, Finset.sum_filter_add_sum_filter_not]
  exact hs.sum_le_tsum _ fun _ _ => ENNReal.toReal_nonneg

private theorem eventually_survivalTail_ratio_lt (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (hskip : ν {z : ℤ | z < -1} = 0)
    (hs : Summable (fun n => survivalTail ν (n + 1)))
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) {b : ℝ} (hb : expectedHittingTime ν < b) :
    ∀ᶠ n : ℕ in atTop, survivalTail ν (n + 1) / rightTail ν (γ * n) < b := by
  obtain ⟨d, hd, _, htr⟩ := exists_tendsto_truncatedSurvivalTail_div_rightTail ν hβ hγ
    hint hmean hskip hreg
  let H := expectedHittingTime ν
  let P (K : ℕ) := ∑ j ∈ Finset.range K, survivalTail ν (j + 1)
  have hnear := (tendsto_linear_ratio_rpow (ρ := -β) hγ).mul_const H
  rw [one_mul] at hnear
  obtain ⟨l, u, hlu, hsub⟩ := ((tendsto_order.1 hnear).2 b hb).exists_Ioo_subset
  obtain ⟨c, hc0, hc⟩ := exists_between (max_lt hlu.1 hγ)
  have hcl : l < c := (le_max_left _ _).trans_lt hc0
  have hcpos : 0 < c := (le_max_right _ _).trans_lt hc0
  have hb' : (c / γ) ^ (-β) * H < b := hsub ⟨hcl, hc.trans hlu.2⟩
  have hd2 : 0 < d / 2 := by positivity
  have hP : Tendsto P atTop (𝓝 H) := hs.hasSum.tendsto_sum_nat
  have hsmall := ((tendsto_const_nhds (x := H)).sub hP).const_mul ((d / 2 / γ) ^ (-β))
  rw [sub_self, mul_zero] at hsmall
  have hKlim := hsmall.const_add ((c / γ) ^ (-β) * H)
  rw [add_zero] at hKlim
  obtain ⟨K, hK⟩ := (hKlim.eventually_lt_const hb').exists
  have hE := tendsto_finsetSum (Finset.range K) fun j _ =>
    tendsto_endpointUpper ν hc hint hmean j
  simp only [Finset.sum_const_zero] at hE
  have hdlim := tendsto_regVary_linear_ratio hreg hγ hd2
  have hlim := ((htr.add ((tendsto_regVary_linear_ratio hreg hγ hcpos).mul_const H)).add
    (hdlim.mul_const (H - P K))).add (hdlim.mul hE)
  rw [zero_add, mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hK, eventually_ge_atTop K,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually_ge_atTop 2] with n hn hKn hncut
  refine lt_of_le_of_lt ?_ hn
  have hT := survivalTail_bound ν n K d c hncut
  have hB : (∑ j ∈ Finset.range n, survivalTail ν (j + 1)) ≤ H :=
    hs.sum_le_tsum _ fun _ _ => ENNReal.toReal_nonneg
  have hL := survivalTail_sum_late_le ν hs hKn
  have hN : 0 ≤ rightTail ν (γ * n) := ENNReal.toReal_nonneg
  apply (div_le_div_of_nonneg_right hT hN).trans
  simp only [add_div, mul_div_right_comm]
  exact add_le_add (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left hB (div_nonneg ENNReal.toReal_nonneg hN)) _)
    (mul_le_mul_of_nonneg_left hL (div_nonneg ENNReal.toReal_nonneg hN))) le_rfl

private theorem tendsto_rightTail_succ_div (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hγ : 0 < γ) (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => rightTail ν (γ * (n + 1 : ℕ)) / rightTail ν (γ * n))
      atTop (𝓝 1) := by
  have hanti : Antitone (rightTail ν) := fun _ _ h =>
    measureReal_mono fun _ hz => h.trans hz
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨l, u, hlu, hsub⟩ :=
      ((tendsto_linear_ratio_rpow (ρ := -β) hγ).eventually_const_lt ha).exists_Ioo_subset
    obtain ⟨c, hc, hcu⟩ := exists_between hlu.2
    have ha' : a < (c / γ) ^ (-β) := hsub ⟨hlu.1.trans hc, hcu⟩
    have hratio := tendsto_regVary_linear_ratio hreg hγ (hγ.trans hc)
    filter_upwards [hratio.eventually_const_lt ha',
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hc)).eventually_ge_atTop γ]
      with n hn hshift
    exact hn.trans_le (div_le_div_of_nonneg_right (hanti (by push_cast; linarith))
      ENNReal.toReal_nonneg)
  · intro b hb
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hγ).eventually
      (eventually_rightTail_pos ν hreg)] with n hn
    apply lt_of_le_of_lt _ hb
    apply (div_le_iff₀ hn).mpr
    simpa only [one_mul] using
      hanti (mul_le_mul_of_nonneg_left (by exact_mod_cast n.le_succ) hγ.le)

/-- The negative-drift hitting tail is asymptotic to `E[ζ] P(X₁ ≥ γ n)`; this is the
hitting-tail asymptotic of [KortchemskiRichier2020], §3.2, Equation (BB). -/
theorem tendsto_survivalTail_div_expectedHittingTime_mul_rightTail
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => survivalTail ν n /
      (expectedHittingTime ν * rightTail ν (γ * (n : ℝ)))) atTop (𝓝 1) := by
  have hs := summable_survivalTail_add_one ν hγ hint hmean hskip
  have hpos : 0 < expectedHittingTime ν := zero_lt_one.trans_le (one_le_expectedHittingTime ν hs)
  have h : Tendsto (fun n : ℕ => survivalTail ν (n + 1) / rightTail ν (γ * n))
      atTop (𝓝 (expectedHittingTime ν)) := tendsto_order.2
    ⟨fun _ => eventually_lt_survivalTail_ratio ν hγ hint hmean hs hreg,
      fun _ => eventually_survivalTail_ratio_lt ν hβ hγ hint hmean hskip hs hreg⟩
  have hlim := ((h.div (tendsto_rightTail_succ_div ν hγ hreg) one_ne_zero).div_const
    (expectedHittingTime ν)).comp (tendsto_sub_atTop_nat 1)
  rw [div_one, div_self hpos.ne'] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hγ).eventually
      (eventually_rightTail_pos ν hreg)) |>.filter_mono (tendsto_sub_atTop_nat 1)] with n hn ht
  have he : n - 1 + 1 = n := Nat.sub_add_cancel hn
  change 0 < rightTail ν (γ * ((n - 1 : ℕ) : ℝ)) at ht
  change (survivalTail ν (n - 1 + 1) / rightTail ν (γ * ((n - 1 : ℕ) : ℝ))) /
    (rightTail ν (γ * ((n - 1 + 1 : ℕ) : ℝ)) / rightTail ν (γ * ((n - 1 : ℕ) : ℝ))) /
    expectedHittingTime ν = _
  rw [he]
  rw [div_div_div_cancel_right₀ ht.ne', div_div, mul_comm (rightTail ν (γ * (n : ℝ)))]

private theorem tendsto_survivalTail_transfer_of_sum_limit (ν : Measure ℤ)
    {γ : ℝ}
    (hH : Tendsto (fun n : ℕ => survivalTail ν n /
        (expectedHittingTime ν * rightTail ν (γ * (n : ℝ)))) atTop (𝓝 1))
    (hS : Tendsto (fun n : ℕ => sumTail ν n / ((n : ℝ) * rightTail ν (γ * (n : ℝ))))
        atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => survivalTail ν n /
      (expectedHittingTime ν * (sumTail ν n / (n : ℝ)))) atTop (𝓝 1) := by
  have h := hH.div hS one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hS.eventually_ne one_ne_zero, hH.eventually_ne one_ne_zero] with n hsn hhn
  have hden := (div_ne_zero_iff.mp hsn)
  have hfac := (mul_ne_zero_iff.mp hden.2)
  have hE := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hhn).2).1
  change (survivalTail ν n / (expectedHittingTime ν * rightTail ν (γ * (n : ℝ)))) /
    (sumTail ν n / ((n : ℝ) * rightTail ν (γ * (n : ℝ)))) = _
  field_simp [hfac.1, hfac.2, hden.1, hE]

/-- The discrete first-passage transfer from the sum tail to the hitting tail. -/
theorem tendsto_survivalTail_div_expectedHittingTime_mul_sumTail_div_natCast
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => survivalTail ν n /
      (expectedHittingTime ν * (sumTail ν n / (n : ℝ)))) atTop (𝓝 1) := by
  exact tendsto_survivalTail_transfer_of_sum_limit ν
    (tendsto_survivalTail_div_expectedHittingTime_mul_rightTail ν hβ hγ hint hmean hskip hreg)
    (tendsto_sumTail_div_natCast_mul_rightTail ν hβ hγ hint hmean hskip hreg)

end BGW.Probability.RandomWalk
