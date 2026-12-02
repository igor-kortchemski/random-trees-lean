/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalk
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.StrongLaw

/-!
# Uniform residual control at the natural scale

The strong law gives eventual control of every prefix of length at most `n`.  This is the
functional law-of-large-numbers input used by the non-generic random-jump bridge.
-/

@[expose] public section

namespace BGW.LocallyFinite.RandomJumpBridge

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators
open BGW.Probability.RealWalk

noncomputable section

private theorem sum_fin_prefixVec (ω : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), prefixVec m ω i) =
      partialSum ω k := by
  classical
  change (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), ω (i : ℕ)) = _
  rw [Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => if i < k then ω i else 0) m]
  rw [partialSum]
  symm
  calc
    (∑ i ∈ Finset.range k, ω i) =
        ∑ i ∈ Finset.range k, if i < k then ω i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    _ = ∑ i ∈ Finset.range m, if i < k then ω i else 0 := by
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i _ hik
      simp only [Finset.mem_range, not_lt] at hik
      simp [hik]

private theorem ae_eventually_bounded_prefixes (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ᵐ ω : ℕ → ℝ ∂(BGW.Probability.RealWalk.iidLaw ⟨ρ, inferInstance⟩ :
      Measure (ℕ → ℝ)),
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |partialSum ω k| < η * n := by
  let ν : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  have hcoord (i : ℕ) :
      IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (BGW.Probability.RealWalk.map_coord ν i).trans
        (BGW.Probability.RealWalk.map_coord ν 0).symm⟩
  have hmap : P.map (fun ω : ℕ → ℝ => ω 0) = ρ :=
    BGW.Probability.RealWalk.map_coord ν 0
  have hint0 : Integrable (fun ω : ℕ → ℝ => ω 0) P := by
    have h : Integrable (fun x : ℝ => x)
        (P.map (fun ω : ℕ → ℝ => ω 0)) := by
      rw [hmap]
      exact hint
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).1 h
  have hmean0 : ∫ ω : ℕ → ℝ, ω 0 ∂P = 0 := by
    calc
      (∫ ω : ℕ → ℝ, ω 0 ∂P) =
        ∫ x : ℝ, x ∂(P.map (fun ω : ℕ → ℝ => ω 0)) :=
        (integral_map_of_stronglyMeasurable (μ := P) (φ := fun ω : ℕ → ℝ => ω 0)
          (f := fun x : ℝ => x) (measurable_pi_apply 0)
          measurable_id.stronglyMeasurable).symm
      _ = ∫ x : ℝ, x ∂ρ := by rw [hmap]
      _ = 0 := hmean

  have hlim := strong_law_ae_real (fun i (ω : ℕ → ℝ) => ω i) hint0
    (fun _ _ hne => (BGW.Probability.RealWalk.iIndepFun_coord ν).indepFun hne) hcoord
  filter_upwards [hlim] with ω hω
  have havg : Tendsto (fun n : ℕ => partialSum ω n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [partialSum, hmean0] using hω
  have habs : Tendsto (fun n : ℕ => |partialSum ω n / (n : ℝ)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using havg.abs
  obtain ⟨K, hK⟩ := (eventually_atTop.1 ((tendsto_order.1 habs).2 (η / 2) (half_pos hη)))
  let K' := max K 1
  have htail : ∀ᶠ n : ℕ in atTop, ∀ k, K' ≤ k → |partialSum ω k| < η / 2 * k := by
    filter_upwards [] with n k hk
    have hkK : K ≤ k := (le_max_left K 1).trans hk
    have hK'0 : 0 < K' := Nat.zero_lt_of_lt (Nat.zero_lt_one.trans_le (le_max_right K 1))
    have hk0 : 0 < k := hK'0.trans_le hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have h := hK k hkK
    rw [abs_div, abs_of_pos hkR, div_lt_iff₀ hkR] at h
    exact h
  have hhead : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range K', |partialSum ω k| < η * n := by
    rw [Finset.eventually_all]
    intro k _
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_gt_atTop
      |partialSum ω k|
  filter_upwards [htail, hhead, eventually_gt_atTop 0] with n hnt hnh hn
  intro k hkn
  by_cases hk : K' ≤ k
  · have hklt := hnt k hk
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hnposR : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      |partialSum ω k| < η / 2 * k := hklt
      _ ≤ η / 2 * n := mul_le_mul_of_nonneg_left hknR (half_pos hη).le
      _ < η * n := by nlinarith
  · exact hnh k (Finset.mem_range.mpr (lt_of_not_ge hk))

private def infiniteBad (η : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∃ k : ℕ, k ≤ n - 1 ∧ η * n < |partialSum ω k|}

private theorem measurableSet_infiniteBad (η : ℝ) (n : ℕ) :
    MeasurableSet (infiniteBad η n) := by
  rw [show infiniteBad η n = ⋃ k : ℕ, {ω | k ≤ n - 1 ∧ η * n < |partialSum ω k|} by
    ext ω; simp [infiniteBad]]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ n - 1
  · simpa only [hk, true_and] using measurableSet_lt measurable_const
      (by simpa only [Real.norm_eq_abs] using (measurable_partialSum k).norm)
  · simp [hk]

private theorem tendsto_infiniteBad (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      (BGW.Probability.RealWalk.iidLaw ⟨ρ, inferInstance⟩ : Measure (ℕ → ℝ)).real
        (infiniteBad η n)) atTop (𝓝 0) := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ⟨ρ, inferInstance⟩
  have hae : ∀ᵐ ω : ℕ → ℝ ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ infiniteBad η n := by
    filter_upwards [ae_eventually_bounded_prefixes ρ hint hmean η hη] with ω hω
    filter_upwards [hω] with n hn
    rintro ⟨k, hk, hb⟩
    exact (not_lt_of_ge (hn k (hk.trans (Nat.sub_le n 1))).le) hb
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := ∅) MeasurableSet.empty (measurableSet_infiniteBad η) (by simpa using hae)
  simpa only [measureReal_def, measure_empty, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top P ∅)).comp ht

/-- Functional LLN at scale `n`, in the finite-product formulation used by the bridge theorem. -/
private theorem tendsto_pi_maxPrefix (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * n <
        |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0) := by
  let ν : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  apply (tendsto_infiniteBad ρ hint hmean η hη).congr'
  filter_upwards [] with n
  let F : Set (Fin (n - 1) → ℝ) := {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * n <
    |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|}
  have hpre : prefixVec (n - 1) ⁻¹' F = infiniteBad η n := by
    ext ω
    constructor <;> rintro ⟨k, hk, hb⟩ <;> refine ⟨k, hk, ?_⟩
    · rwa [sum_fin_prefixVec ω hk] at hb
    · rwa [sum_fin_prefixVec ω hk]
  have hF : MeasurableSet F := by
    rw [show F = ⋃ k : ℕ, {y : Fin (n - 1) → ℝ | k ≤ n - 1 ∧ η * n <
      |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|} by
      ext y; simp [F]]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n - 1
    · simpa only [hk, true_and] using measurableSet_lt measurable_const (by fun_prop)
    · simp [hk]
  change P.real (infiniteBad η n) =
    (Measure.pi fun _ : Fin (n - 1) => (ν : Measure ℝ)).real F
  rw [← BGW.Probability.RealWalk.iidLaw_map_prefix ν (n - 1),
    map_measureReal_apply (measurable_prefixVec (n - 1)) hF, hpre]

end

end BGW.LocallyFinite.RandomJumpBridge
