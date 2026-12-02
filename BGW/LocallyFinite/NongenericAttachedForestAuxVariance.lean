/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! The second-moment identity for the skip-free first-passage clock. -/

public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open MeasureTheory Filter ProbabilityTheory BGW.Probability.RandomWalk
open scoped Topology BigOperators ENNReal RealInnerProductSpace

noncomputable section

/-- Summability of the passage tail excludes an infinite hitting time almost surely. -/
lemma ae_walkHitting_ne_top (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (ht : Summable (fun n : ℕ => survivalTail ν (n + 1))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), walkHitting ω ≠ ⊤ := by
  have h := ae_lt_top (Measurable.of_discrete.comp measurable_walkHitting)
    (expectedHittingTime_eq_lintegral_toReal ν ht).1
  filter_upwards [h] with ω hw
  intro he
  change ENat.toENNReal (walkHitting ω) < ⊤ at hw
  simp [he] at hw

/-- The centered stopped walk has second moment equal to the step variance times the
mean stopping time. Truncation is in the number of steps and convergence is in `L²`. -/
lemma hitting_variance (ν : Measure ℤ) [IsProbabilityMeasure ν] {g : ℝ}
    (hg : 0 < g) (hm : mean ν = -g) (hs : ν {z : ℤ | z < -1} = 0)
    (h₂ : MemLp (fun z : ℤ => (z : ℝ)) 2 ν) :
    (∫ ω, ((walkHitting ω).toNat - 1 / g : ℝ) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => ν)) =
        BGW.Probability.RandomWalk.variance ν / g ^ 3 := by
  classical
  let P := Measure.infinitePi fun _ : ℕ => ν
  let c (z : ℤ) : ℝ := (z : ℝ) + g
  let A (i : ℕ) := prefixEvent (i + 1)
  let d (i : ℕ) : (ℕ → ℤ) → ℝ := (A i).indicator (fun ω => c (ω i))
  have hc : MemLp c 2 ν := h₂.add (memLp_const g)
  have hmean : ∫ z, c z ∂ν = 0 := by
    change (∫ z : ℤ, (z : ℝ) + g ∂ν) = 0
    rw [integral_add (h₂.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    change mean ν + g = 0
    rw [hm, neg_add_cancel]
  have heval (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℤ => ω i) P ν :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval _ _⟩
  have hd (i : ℕ) : MemLp (d i) 2 P :=
    (hc.comp_measurePreserving (heval i)).indicator
      (measurableSet_prefixEvent (i + 1)).nullMeasurableSet
  let D (i : ℕ) : Lp ℝ 2 P := (hd i).toLp (d i)
  have hfactor (j : ℕ) (f : (↥(Finset.range j) → ℤ) → ℝ) (b : ℤ → ℝ) :
      (∫ ω, f ((Finset.range j).restrict ω) * b (ω j) ∂P) =
        (∫ ω, f ((Finset.range j).restrict ω) ∂P) * ∫ z, b z ∂ν := by
    have hind : iIndepFun (fun i (ω : ℕ → ℤ) => ω i) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)
    have h := hind.indepFun_finset (Finset.range j) {j} (by simp) (by fun_prop)
    have h' := h.comp (measurable_of_countable f)
      ((measurable_of_countable b).comp
        (measurable_pi_apply (⟨j, by simp⟩ : ↥({j} : Finset ℕ))))
    have he : (∫ ω : ℕ → ℤ, b (ω j) ∂P) = ∫ z, b z ∂ν := by
      rw [← (heval j).map_eq, integral_map (measurable_pi_apply j).aemeasurable
        (measurable_of_countable b).aestronglyMeasurable]
    rw [← he]
    exact h'.integral_fun_mul_eq_mul_integral
      ((measurable_of_countable f).comp (by fun_prop)).aestronglyMeasurable
      ((measurable_of_countable b).comp (measurable_pi_apply j)).aestronglyMeasurable
  let pad (j : ℕ) (x : ↥(Finset.range j) → ℤ) (i : ℕ) : ℤ :=
    if hi : i ∈ Finset.range j then x ⟨i, hi⟩ else 0
  have hpad (j : ℕ) (ω : ℕ → ℤ) {k : ℕ} (hk : k ≤ j) :
      pad j ((Finset.range j).restrict ω) ∈ A k ↔ ω ∈ A k := by
    change (∀ l < k + 1, 0 ≤ walkPath (pad j ((Finset.range j).restrict ω)) l) ↔
      (∀ l < k + 1, 0 ≤ walkPath ω l)
    have he (l : ℕ) (hl : l < k + 1) :
        walkPath (pad j ((Finset.range j).restrict ω)) l = walkPath ω l := by
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ∈ Finset.range j := by
        rw [Finset.mem_range] at hi ⊢
        omega
      simp [pad, Finset.mem_range.mp hij]
    exact forall_congr' fun l => forall_congr' fun hl => by rw [he l hl]
  have hinner (i j : ℕ) :
      ⟪D i, D j⟫ = ∫ ω, d i ω * d j ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hd i).coeFn_toLp, (hd j).coeFn_toLp] with ω hi hj
    simp [D, hi, hj, mul_comm]
  have horth₀ (i j : ℕ) (hij : i < j) : ⟪D i, D j⟫ = 0 := by
    rw [hinner]
    let f (x : ↥(Finset.range j) → ℤ) : ℝ := (A j).indicator (d i) (pad j x)
    have he (ω : ℕ → ℤ) : d i ω * d j ω = f ((Finset.range j).restrict ω) * c (ω j) := by
      simp only [f, d, Set.indicator_apply, hpad j ω le_rfl, hpad j ω hij.le]
      simp [pad]
      split_ifs <;> simp
    simp_rw [he, hfactor, hmean, mul_zero]
  have horth (i j : ℕ) (hij : i ≠ j) : ⟪D i, D j⟫ = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact horth₀ i j h
    · rw [real_inner_comm]
      exact horth₀ j i h
  let σ := BGW.Probability.RandomWalk.variance ν
  have hdiag (i : ℕ) : ‖D i‖ ^ 2 = survivalTail ν (i + 1) * σ := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    let f (x : ↥(Finset.range i) → ℤ) : ℝ := (A i).indicator 1 (pad i x)
    have hf (ω : ℕ → ℤ) : f ((Finset.range i).restrict ω) = (A i).indicator 1 ω := by
      simp [f, Set.indicator_apply, hpad i ω le_rfl]
    have he (ω : ℕ → ℤ) : d i ω * d i ω =
        f ((Finset.range i).restrict ω) * (c (ω i)) ^ 2 := by
      rw [hf]
      by_cases hω : ω ∈ A i <;> simp [d, hω, pow_two]
    simp_rw [he]
    rw [hfactor i f (fun z => c z ^ 2)]
    simp_rw [hf]
    rw [integral_indicator_one (measurableSet_prefixEvent (i + 1))]
    change survivalTail ν (i + 1) * (∫ z, c z ^ 2 ∂ν) = survivalTail ν (i + 1) * σ
    simp [σ, BGW.Probability.RandomWalk.variance, hm, c]
  let S (N : ℕ) := ∑ i ∈ Finset.range N, D i
  let V (N : ℕ) := ∑ i ∈ Finset.range N, survivalTail ν (i + 1) * σ
  have hnorm (s : Finset ℕ) : ‖∑ i ∈ s, D i‖ ^ 2 =
      ∑ i ∈ s, survivalTail ν (i + 1) * σ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi (fun j _ hj => horth i j hj.symm),
      real_inner_self_eq_norm_sq, hdiag]
  have hdiff (m n : ℕ) (hmn : m ≤ n) : ‖S n - S m‖ ^ 2 = V n - V m := by
    have hsub : Finset.range m ⊆ Finset.range n := Finset.range_mono hmn
    dsimp only [S, V]
    rw [← Finset.sum_sdiff_eq_sub hsub, hnorm, Finset.sum_sdiff_eq_sub hsub]
  have hint := h₂.integrable (by norm_num)
  have ht := summable_survivalTail_add_one ν hg hint hm hs
  have hV : Tendsto V atTop (𝓝 (g⁻¹ * σ)) := by
    rw [← expectedHittingTime_eq_inv ν hg hint hm hs]
    simpa only [V, ← Finset.sum_mul, expectedHittingTime] using
      ht.hasSum.tendsto_sum_nat.mul_const σ
  have hC : CauchySeq S := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hV.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have he := hN n hn
    rw [Real.dist_eq] at he
    rw [dist_eq_norm]
    have hlt := (le_abs_self (V n - V N)).trans_lt he
    rw [← hdiff N n hn] at hlt
    exact lt_of_not_ge (fun hle => hlt.not_ge (pow_le_pow_left₀ hε.le hle _))
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hC
  have hF₂ : ‖F‖ ^ 2 = g⁻¹ * σ :=
    tendsto_nhds_unique ((continuous_norm.continuousAt.tendsto.comp hF).pow 2)
      (hV.congr fun N => (hnorm (Finset.range N)).symm)
  have haeS (N : ℕ) : ∀ᵐ ω ∂P, S N ω = ∑ i ∈ Finset.range N, d i ω := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) D,
      ae_all_iff.mpr (fun i => (hd i).coeFn_toLp)] with ω hω hD
    simpa [S, D, hD] using hω
  have hfin := ae_walkHitting_ne_top ν ht
  have hstep : ∀ᵐ ω ∂P, ∀ i, -1 ≤ ω i := by
    refine ae_all_iff.mpr fun i => ?_
    apply (ae_map_iff (heval i).measurable.aemeasurable MeasurableSet.of_discrete).mp
    rw [(heval i).map_eq]
    exact (measure_eq_zero_iff_ae_notMem.mp hs).mono fun _ hz => le_of_not_gt hz
  let G (ω : ℕ → ℤ) : ℝ := g * (walkHitting ω).toNat - 1
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => S N ω) atTop (𝓝 (G ω)) := by
    filter_upwards [hfin, hstep, ae_all_iff.mpr haeS] with ω hω hskip hS
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω
    have hhit : walkPath ω k < 0 := by
      have h' := hittingAfter_mem_set_of_ne_top
        (u := fun j ω => walkPath ω j) (s := Set.Iio 0) (n := 1) hω
      change walkPath ω (walkHitting ω).untopA < 0 at h'
      rw [← hk] at h'
      exact h'
    have hk0 : 0 < k := by
      by_contra! h'
      simp [Nat.eq_zero_of_le_zero h', walkPath_zero] at hhit
    have hpre : 0 ≤ walkPath ω (k - 1) := by
      have hm : ω ∈ prefixEvent k := by rw [prefixEvent_eq_le_walkHitting]; simp [← hk]
      exact hm (k - 1) (by omega)
    have hlast : walkPath ω k = -1 := by
      have h' := walkPath_succ ω (k - 1)
      rw [Nat.sub_add_cancel hk0] at h'
      have hs' := hskip (k - 1)
      omega
    have hmem (i : ℕ) : ω ∈ A i ↔ i < k := by
      change ω ∈ prefixEvent (i + 1) ↔ i < k
      rw [prefixEvent_eq_le_walkHitting]
      change ((i + 1 : ℕ) : WithTop ℕ) ≤ walkHitting ω ↔ i < k
      rw [← hk]
      exact (WithTop.coe_le_coe (α := ℕ)).trans Nat.succ_le_iff
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [hS, show (∑ i ∈ Finset.range N, d i ω) = ∑ i ∈ Finset.range k, d i ω from
      (Finset.sum_subset (Finset.range_mono hN) fun i _ hi =>
        Set.indicator_of_notMem (fun h => hi (Finset.mem_range.mpr ((hmem i).mp h))) _).symm,
      Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem
        ((hmem i).mpr (Finset.mem_range.mp hi)) _)]
    simp only [G, ← hk, c, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hsum : (∑ i ∈ Finset.range k, (ω i : ℝ)) = -1 := by exact_mod_cast hlast
    rw [hsum]
    change g * (k : ℝ) - 1 = -1 + k * g
    ring
  have hFG : (F : (ℕ → ℤ) → ℝ) =ᵐ[P] G :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hF)
      (tendstoInMeasure_of_tendsto_ae (fun N => Lp.aestronglyMeasurable (S N)) hlim)
  have hsq : (∫ ω, G ω ^ 2 ∂P) = g⁻¹ * σ := by
    rw [← hF₂, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hFG] with ω hω
    simp [hω, pow_two]
  have heq (ω : ℕ → ℤ) : ((walkHitting ω).toNat - 1 / g : ℝ) ^ 2 =
      g⁻¹ ^ 2 * G ω ^ 2 := by
    dsimp [G]
    field_simp
  simp_rw [heq]
  rw [integral_const_mul, hsq]
  dsimp only [σ]
  field_simp

end

end BGW.LocallyFinite.NongenericAttachedForest
