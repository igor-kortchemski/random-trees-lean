/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Defs
public import BGW.Probability.RandomWalk.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.StrongLaw

/-!
# Finite-product bounds for a walk with one large increment

The upper bound separates the truncated endpoint from jumps above two thresholds. The lower
bound uses disjoint events with one distinguished large increment and controls the deleted tuple.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open BGW.Analysis.RegularVariation

namespace BGW.Probability.RandomWalk

/-- The strong law for real averages of the integer coordinate increments. -/
theorem ae_tendsto_intWalkAverage (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (ω i : ℝ)) / (n : ℝ))
        atTop (𝓝 (mean ν)) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℤ) → ℝ := fun i ω => (ω i : ℝ)
  have hm : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have he (i : ℕ) : μ.map (fun ω => ω i) = ν := Measure.infinitePi_map_eval _ i
  have hmap (i : ℕ) : μ.map (X i) = ν.map (fun z : ℤ => (z : ℝ)) := by
    rw [show X i = (fun z : ℤ => (z : ℝ)) ∘ (fun ω : ℕ → ℤ => ω i) from rfl,
      ← Measure.map_map hm (measurable_pi_apply i), he]
  have hi : Integrable (X 0) μ := by
    rw [← he 0] at hint
    exact hint.comp_aemeasurable (measurable_pi_apply 0).aemeasurable
  have hindep : iIndepFun X μ :=
    iIndepFun_infinitePi (X := fun _ (z : ℤ) => (z : ℝ)) (fun _ => hm)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(hm.comp (measurable_pi_apply i)).aemeasurable,
      (hm.comp (measurable_pi_apply 0)).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hmean : (∫ ω, X 0 ω ∂μ) = mean ν := by
    change (∫ ω, ((ω 0 : ℤ) : ℝ) ∂μ) = ∫ z : ℤ, (z : ℝ) ∂ν
    rw [← he 0, integral_map (measurable_pi_apply 0).aemeasurable hm.aestronglyMeasurable]
  simpa only [hmean, X] using
    strong_law_ae_real X hi (fun _ _ hne => hindep.indepFun hne) hid

private theorem ae_tendsto_intWalkAverage_succ (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (ω i : ℝ)) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (mean ν)) := by
  filter_upwards [ae_tendsto_intWalkAverage ν hint] with ω hω
  have hinv := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at h
    apply h.congr
    intro n
    change 1 - 1 / ((n + 1 : ℕ) : ℝ) = (n : ℝ) / ((n + 1 : ℕ) : ℝ)
    push_cast
    field_simp
    ring
  have h := hω.mul hr
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem measureReal_pi_eq_prefix (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {n : ℕ} (A : Set (Fin n → ℤ)) :
    (Measure.pi fun _ : Fin n => ν).real A =
      (Measure.infinitePi fun _ : ℕ => ν).real
        ((fun (ω : ℕ → ℤ) (i : Fin n) => ω i) ⁻¹' A) := by
  have hm :
      (Measure.infinitePi fun _ : ℕ => ν).map (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => ν) :=
    (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  rw [← hm, measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
  rfl

private theorem tendsto_real_pi_residual_bad (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (A : (n : ℕ) → Set (Fin n → ℤ))
    (hA : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (ω i : ℝ)) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (mean ν)) →
      ∀ᶠ n in atTop, (fun i : Fin n => ω i) ∉ A n) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real (A n)) atTop (𝓝 0) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let B (n : ℕ) := (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) ⁻¹' A n
  have hm (n : ℕ) : MeasurableSet (B n) := MeasurableSet.of_discrete.preimage (by fun_prop)
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    (A := ∅) MeasurableSet.empty hm ?_
  · simpa only [measureReal_pi_eq_prefix, ← measureReal_def, Function.comp_def, measure_empty,
      ENNReal.toReal_zero, B] using (ENNReal.tendsto_toReal (measure_ne_top μ ∅)).comp ht
  · filter_upwards [hA, ae_tendsto_intWalkAverage_succ ν hint] with ω hω hlim
    filter_upwards [hω hlim] with n hn
    exact iff_of_false hn (by simp)

/-- An endpoint of the deleted tuple above the drift scale has vanishing probability. -/
private theorem tendsto_real_pi_residual_upper (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) {c : ℝ} (hc : mean ν < -c) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real
      {x | -c * ((n + 1 : ℕ) : ℝ) ≤ ∑ i, (x i : ℝ)}) atTop (𝓝 0) := by
  apply tendsto_real_pi_residual_bad ν hint
  filter_upwards [] with ω
  intro hω
  filter_upwards [hω.eventually_lt_const hc] with n hn
  rw [Fin.sum_univ_eq_sum_range (fun i => (ω i : ℝ)) n]
  exact not_le_of_gt ((div_lt_iff₀ (by positivity)).mp hn)

private theorem measureReal_pi_eval_tail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {n : ℕ} (j : Fin n) (u : ℝ) :
    (Measure.pi fun _ : Fin n => ν).real {x | u ≤ (x j : ℝ)} =
      ν.real {z | u ≤ (z : ℝ)} := by
  rw [measureReal_pi_eq_prefix, measureReal_def]
  let S := {z : ℤ | u ≤ (z : ℝ)}
  change ((Measure.infinitePi fun _ : ℕ => ν) ((fun ω => ω (j : ℕ)) ⁻¹' S)).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply (j : ℕ)) (MeasurableSet.of_discrete (s := S)),
    Measure.infinitePi_map_eval]
  rfl

/-- Below the drift scale, the deleted endpoint exceeds the threshold with high probability.
Requiring every other increment to be small has no effect when their union bound vanishes. -/
private theorem tendsto_real_pi_residual_lower (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) {c : ℝ} (hc : -c < mean ν)
    (htail : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z | c * ((n + 1 : ℕ) : ℝ) ≤ (z : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real
      {x | -c * ((n + 1 : ℕ) : ℝ) ≤ ∑ i, (x i : ℝ) ∧
        ∀ i, (x i : ℝ) < c * ((n + 1 : ℕ) : ℝ)}) atTop (𝓝 1) := by
  let U (n : ℕ) := c * ((n + 1 : ℕ) : ℝ)
  let A (n : ℕ) : Set (Fin n → ℤ) := {x | ∑ i, (x i : ℝ) < -U n}
  let B (n : ℕ) : Set (Fin n → ℤ) := ⋃ i : Fin n, {x | U n ≤ (x i : ℝ)}
  have hA : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real (A n))
      atTop (𝓝 0) := by
    apply tendsto_real_pi_residual_bad ν hint
    filter_upwards [] with ω
    intro hω
    filter_upwards [hω.eventually_const_lt hc] with n hn
    change ¬ (∑ i : Fin n, (ω i : ℝ)) < -(c * ((n + 1 : ℕ) : ℝ))
    rw [Fin.sum_univ_eq_sum_range (fun i => (ω i : ℝ)) n, ← neg_mul]
    exact not_lt_of_ge ((lt_div_iff₀ (by positivity)).mp hn).le
  have hB : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real (B n))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
      (fun _ => measureReal_nonneg) fun n => ?_
    refine (measureReal_iUnion_fintype_le
      (fun i : Fin n => {x : Fin n → ℤ | U n ≤ (x i : ℝ)})).trans_eq ?_
    simp only [measureReal_pi_eval_tail, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, U]
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hA.add hB)
  rw [add_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_
    (fun _ => measureReal_le_one)
  intro n
  dsimp only
  have he : (A n ∪ B n)ᶜ =
      {x | -c * ((n + 1 : ℕ) : ℝ) ≤ ∑ i, (x i : ℝ) ∧
        ∀ i, (x i : ℝ) < c * ((n + 1 : ℕ) : ℝ)} := by
    ext x
    simp [A, B, U, neg_mul]
  rw [← he, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  exact sub_le_sub_left (measureReal_union_le _ _) _

/-- A singled-out increment and an arbitrary event on the deleted tuple have product mass. -/
private theorem pi_real_eval_mem_and_succAbove_mem (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {n : ℕ} (j : Fin (n + 1)) (s : Set ℤ) (t : Set (Fin n → ℤ)) :
    (Measure.pi fun _ : Fin (n + 1) => ν).real
      {x | x j ∈ s ∧ (fun i => x (j.succAbove i)) ∈ t} =
      ν.real s * (Measure.pi fun _ : Fin n => ν).real t := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℤ) j
  have hmap : (Measure.pi fun _ : Fin (n + 1) => ν).map E =
      ν.prod (Measure.pi fun _ : Fin n => ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) j).map_eq
  change (Measure.pi fun _ : Fin (n + 1) => ν).real (E ⁻¹' (s ×ˢ t)) = _
  rw [measureReal_def, ← Measure.map_apply E.measurable
    (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete), hmap,
    Measure.prod_prod, ENNReal.toReal_mul]
  rfl

/-- The endpoint is either truncated, has a jump at least `u`, or has a jump at least `v`
whose deleted tuple sums to at least `-u`. -/
private theorem intWalk_nonneg_le_truncated_add (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (y u v : ℝ) (hy : v ≤ y) :
    (intWalk ν (n + 1)).real (Ici 0) ≤ (Measure.pi fun _ : Fin (n + 1) => ν).real
        {x | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ y} +
      (n + 1 : ℕ) * (ν.real {z | u ≤ (z : ℝ)} + ν.real {z | v ≤ (z : ℝ)} *
        (Measure.pi fun _ : Fin n => ν).real {x | -u ≤ ∑ i, (x i : ℝ)}) := by
  let μ := Measure.pi fun _ : Fin (n + 1) => ν
  let T : Set (Fin (n + 1) → ℤ) := {x | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ y}
  let B (j : Fin (n + 1)) : Set (Fin (n + 1) → ℤ) :=
    {x | u ≤ (x j : ℝ)} ∪ {x | v ≤ (x j : ℝ) ∧ -u ≤ ∑ i, (x (j.succAbove i) : ℝ)}
  have hB (j : Fin (n + 1)) : μ.real (B j) ≤ ν.real {z | u ≤ (z : ℝ)} +
      ν.real {z | v ≤ (z : ℝ)} *
      (Measure.pi fun _ : Fin n => ν).real {x | -u ≤ ∑ i, (x i : ℝ)} := by
    apply (measureReal_union_le _ _).trans_eq
    exact congrArg₂ (· + ·) (measureReal_pi_eval_tail ν j u)
      (pi_real_eval_mem_and_succAbove_mem ν j {z | v ≤ (z : ℝ)}
        {x | -u ≤ ∑ i, (x i : ℝ)})
  rw [← map_sum_pi_eq_intWalk, map_measureReal_apply (by fun_prop)
    MeasurableSet.of_discrete]
  refine (measureReal_mono (s₂ := T ∪ ⋃ j, B j) ?_).trans ?_
  · intro x hx
    have hsum : 0 ≤ ∑ i, (x i : ℝ) := by
      change 0 ≤ ∑ i, x i at hx
      exact_mod_cast hx
    by_cases ht : ∀ i, (x i : ℝ) ≤ y
    · exact Or.inl ⟨hsum, ht⟩
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    apply Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
    by_cases hu : u ≤ (x j : ℝ)
    · exact Or.inl hu
    rw [Fin.sum_univ_succAbove _ j] at hsum
    exact Or.inr ⟨hy.trans hj.le, by linarith⟩
  apply (measureReal_union_le _ _).trans
  refine add_le_add_right ((measureReal_iUnion_fintype_le B).trans ?_) _
  exact (Finset.sum_le_sum fun j _ => hB j).trans_eq (by simp [nsmul_eq_mul, mul_add])

/-- The disjoint events of a unique large jump with a sufficiently high deleted endpoint
give a lower bound for the nonnegative endpoint mass. -/
private theorem mul_residual_le_intWalk_nonneg (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (u : ℝ) :
    (n + 1 : ℕ) * (ν.real {z | u ≤ (z : ℝ)} *
      (Measure.pi fun _ : Fin n => ν).real
        {x | -u ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) < u}) ≤
      (intWalk ν (n + 1)).real (Ici 0) := by
  let μ := Measure.pi fun _ : Fin (n + 1) => ν
  let A : Set (Fin n → ℤ) := {x | -u ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) < u}
  let B (j : Fin (n + 1)) : Set (Fin (n + 1) → ℤ) :=
    {x | u ≤ (x j : ℝ) ∧ (fun i => x (j.succAbove i)) ∈ A}
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    have hl := hi.2.2 k
    change (x (i.succAbove k) : ℝ) < u at hl
    rw [hk] at hl
    exact (not_lt_of_ge (show u ≤ (x j : ℝ) from hj.1)) hl
  rw [← map_sum_pi_eq_intWalk, map_measureReal_apply (by fun_prop)
    MeasurableSet.of_discrete]
  calc
    _ = ∑ _ : Fin (n + 1), ν.real {z | u ≤ (z : ℝ)} *
        (Measure.pi fun _ : Fin n => ν).real A := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
    _ = ∑ j, μ.real (B j) := Finset.sum_congr rfl fun j _ =>
      (pi_real_eval_mem_and_succAbove_mem ν j {z | u ≤ (z : ℝ)} A).symm
    _ = μ.real (⋃ j, B j) :=
      (measureReal_iUnion_fintype hd (fun _ => MeasurableSet.of_discrete)).symm
    _ ≤ _ := by
      refine measureReal_mono (μ := μ) ?_ (measure_ne_top μ _)
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      change 0 ≤ ∑ i, x i
      have hjump : u ≤ (x j : ℝ) := hj.1
      have hres : -u ≤ ∑ i, (x (j.succAbove i) : ℝ) := hj.2.1
      have hsum : 0 ≤ ∑ i, (x i : ℝ) := by rw [Fin.sum_univ_succAbove _ j]; linarith
      exact_mod_cast hsum

/-- Compare a regularly varying function at two positive linear scales. -/
theorem tendsto_regVary_linear_ratio {f : ℝ → ℝ} {ρ γ c : ℝ}
    (hreg : IsRegVaryAtTop f ρ) (hγ : 0 < γ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => f (c * n) / f (γ * n)) atTop (𝓝 ((c / γ) ^ ρ)) := by
  have he : c / γ * γ = c := div_mul_cancel₀ c hγ.ne'
  simpa only [Function.comp_def, ← mul_assoc, he] using
    (hreg (c / γ) (div_pos hc hγ)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)

/-- The limiting ratio of the two linear scales tends to one as the scales coincide. -/
theorem tendsto_linear_ratio_rpow {ρ γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun c : ℝ => (c / γ) ^ ρ) (𝓝 γ) (𝓝 1) := by
  have hc := (continuousAt_id.div_const γ : ContinuousAt (fun c : ℝ => c / γ) γ)
  have hp := Real.continuousAt_rpow_const (γ / γ) ρ (Or.inl (div_pos hγ hγ).ne')
  simpa only [Function.comp_def, id_eq, div_self hγ.ne', Real.one_rpow] using
    hp.tendsto.comp hc.tendsto

local notation "massTail" =>
  fun (ν : Measure ℤ) (u : ℝ) => Measure.real ν (Set.ofPred fun z : ℤ => u ≤ (z : ℝ))

private theorem div_endpoint_bound {m t p q r s : ℝ} (hm : m ≠ 0) :
    (p + m * (q + r * s)) / (m * t) = p / t * (1 / m) + (q / t + r / t * s) := by
  rw [add_div, mul_div_mul_left _ _ hm, add_div, mul_div_right_comm r s t]
  rw [div_mul_eq_div_div_swap]
  simp only [div_eq_mul_inv, one_mul]

/-- A negligible truncated endpoint and a regularly varying step tail give a one-jump
asymptotic, provided the chance of a competing jump among the deleted steps vanishes. -/
theorem tendsto_intWalk_nonneg_div_natCast_mul_tail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {ρ γ : ℝ} (hγ : 0 < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (hreg : IsRegVaryAtTop (massTail ν) ρ)
    (htr : ∃ d : ℝ, 0 < d ∧ Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ν).real
      {x | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ d * (n : ℝ) - 1} /
      massTail ν (γ * (n : ℝ))) atTop (𝓝 0))
    (hsmall : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ => (n : ℝ) * massTail ν (c * (n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (intWalk ν n).real (Ici 0) / ((n : ℝ) * massTail ν (γ * (n : ℝ))))
      atTop (𝓝 1) := by
  have hsucc := tendsto_add_atTop_nat 1
  suffices Tendsto (fun n : ℕ => (intWalk ν (n + 1)).real (Ici 0) /
      (((n + 1 : ℕ) : ℝ) * massTail ν (γ * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 1) by
    refine (this.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Function.comp_def, Nat.sub_add_cancel hn]
  have hR (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ =>
      massTail ν (c * ((n + 1 : ℕ) : ℝ)) / massTail ν (γ * ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 ((c / γ) ^ ρ)) := (tendsto_regVary_linear_ratio hreg hγ hc).comp hsucc
  have hden (n : ℕ) : 0 ≤ ((n + 1 : ℕ) : ℝ) * massTail ν (γ * ((n + 1 : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hnear := tendsto_linear_ratio_rpow (ρ := ρ) hγ
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨l, u, hlu, hsub⟩ := (hnear.eventually_const_lt ha).exists_Ioo_subset
    obtain ⟨c, hc, hcu⟩ := exists_between hlu.2
    have hc0 := hγ.trans hc
    have ha' : a < (c / γ) ^ ρ := hsub ⟨hlu.1.trans hc, hcu⟩
    have hsmall' : Tendsto (fun n : ℕ => (n : ℝ) * massTail ν (c * ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hsmall c hc0).comp hsucc) (fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg) ?_
      intro n
      have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast n.le_succ
      exact mul_le_mul_of_nonneg_right hn ENNReal.toReal_nonneg
    have hres := tendsto_real_pi_residual_lower ν hint (by linarith : -c < mean ν) hsmall'
    have hlim := (hR c hc0).mul hres
    rw [mul_one] at hlim
    filter_upwards [hlim.eventually_const_lt ha'] with n hn
    apply hn.trans_le
    have h := div_le_div_of_nonneg_right (mul_residual_le_intWalk_nonneg ν n
      (c * ((n + 1 : ℕ) : ℝ))) (hden n)
    rw [mul_div_mul_left _ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), mul_div_right_comm] at h
    simpa only [neg_mul] using h
  · intro b hb
    obtain ⟨d, hd, htr⟩ := htr
    obtain ⟨l, u, hlu, hsub⟩ := (hnear.eventually_lt_const hb).exists_Ioo_subset
    obtain ⟨c, hcl, hc⟩ := exists_between (max_lt hlu.1 hγ)
    have hc0 := (le_max_right l 0).trans_lt hcl
    have hb' : (c / γ) ^ ρ < b := hsub ⟨(le_max_left l 0).trans_lt hcl, hc.trans hlu.2⟩
    have hd2 : 0 < d / 2 := by positivity
    have hres := tendsto_real_pi_residual_upper ν hint (by linarith : mean ν < -c)
    have hinv := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsucc
    have hlim := ((htr.comp hsucc).mul hinv).add
      ((hR c hc0).add ((hR (d / 2) hd2).mul hres))
    rw [mul_zero, mul_zero, add_zero, zero_add] at hlim
    have htop := (tendsto_natCast_atTop_atTop.const_mul_atTop hd2).comp hsucc
    filter_upwards [hlim.eventually_lt_const hb', htop.eventually_ge_atTop 1] with n hn hdcut
    refine lt_of_le_of_lt ?_ hn
    have hy : d / 2 * ((n + 1 : ℕ) : ℝ) ≤ d * ((n + 1 : ℕ) : ℝ) - 1 := by
      change 1 ≤ d / 2 * ((n + 1 : ℕ) : ℝ) at hdcut
      linarith
    have h := div_le_div_of_nonneg_right (intWalk_nonneg_le_truncated_add ν n
      (d * ((n + 1 : ℕ) : ℝ) - 1) (c * ((n + 1 : ℕ) : ℝ))
      (d / 2 * ((n + 1 : ℕ) : ℝ)) hy) (hden n)
    rw [div_endpoint_bound (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)] at h
    simpa only [Function.comp_def, neg_mul] using h

end BGW.Probability.RandomWalk
