/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.RealAttraction
import BGW.StableTrees.SurvivalScale
public import BGW.StableTrees.RealAttractionInteger

/-!
# Square growth for real attracted normings

This module supplies estimates for leaf-conditioned looptrees with aperiodic offspring laws
in [CurienKortchemski2014].
Transfers square growth from a canonical stable-domain norming to any attracted norming.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open BGW.StableTrees

namespace BGW.StableTrees
open BGW.Probability.RandomWalk BGW.Probability.RealWalk

private theorem isStableAttracted_of_isRealStableAttracted
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    Attraction.IsStableAttracted (stepLaw μ) θ 0 B := by
  refine ⟨hB.index_mem, ?_, (stableLaw θ : Measure ℝ), inferInstance, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
    exact ⟨N, hN⟩
  · intro lam hlam
    exact integral_exp_neg_mul_stableLaw hB.index_mem hlam.le
  · intro f
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges) f
    refine h.congr' ?_
    filter_upwards [] with n
    have hmap : (scaledSumLaw (realOffspringStepLaw μ) B n : Measure ℝ) =
        (BGW.Probability.RandomWalk.intWalk (stepLaw μ) n).map (fun z : ℤ => (z : ℝ) / B n) := by
      change Measure.map (fun x : ℝ => x / B n)
        (sumLaw (castLaw (stepLaw μ)) n : Measure ℝ) = _
      rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap]
    simp

-- Re-derive the monotonicity comparison here without importing the leaf layer or
-- the nonmonotone norming results. Only the heavy-tail branch is needed.
private theorem tailQuantile_monotone {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {θ : ℝ} (hθ : 0 < θ)
    (hT : BGW.Analysis.RegularVariation.IsRegVaryAtTop
      (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) :
    Monotone (Attraction.tailQuantile ν) := by
  have hd := Attraction.QuantileInversion.tailData_of_regVary ν hθ hT
  have hzero : Attraction.tailQuantile ν 0 = 0 := by
    have he : {x : ℝ | 0 ≤ x ∧ ν.real {z : ℤ | x < (z : ℝ)} ≤ 1 / (0 : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_le_of_gt (hd.pos x)) (by simpa only [div_zero] using hx.2)
    simp only [Attraction.tailQuantile, Nat.cast_zero, he, Real.sInf_empty]
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    rw [hzero]
    by_cases hn : n = 0
    · rw [hn, hzero]
    · exact hd.level_nonneg (by positivity : 0 < 1 / (n : ℝ))
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hnR : 0 < (n : ℝ) := lt_of_lt_of_le hmR (by exact_mod_cast hmn)
    have hinv : 1 / (n : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hmR (by exact_mod_cast hmn)
    apply csInf_le_csInf
      (show BddBelow {x : ℝ | 0 ≤ x ∧ ν.real {z : ℤ | x < (z : ℝ)} ≤ 1 / (m : ℝ)}
        from ⟨0, fun x hx => hx.1⟩)
      (hd.set_nonempty (one_div_pos.mpr hnR))
    intro x hx
    exact ⟨hx.1, hx.2.trans hinv⟩

private theorem exists_stableDomain_norming_ratio {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : θ < 2) :
    ∃ B' : ℕ → ℝ, StableDomain μ θ B' ∧
      Tendsto (fun n => B n / B' n) atTop (𝓝 1) := by
  have hatt := isStableAttracted_of_isRealStableAttracted hB
  have hint := Attraction.integrable_stepLaw hc
  have hstep := Attraction.stepLaw_lt_neg_one μ
  have hmean := Attraction.mean_stepLaw hc
  have hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) := by
    intro hfin
    have := Attraction.DomainCriterion.index_eq_two_of_integrable_sq hatt hint hfin
    linarith
  have hattm : Attraction.IsStableAttracted (stepLaw μ) θ (mean (stepLaw μ)) B := by
    rwa [hmean]
  have hT := Attraction.DomainCriterion.rightTail_regularlyVarying hattm hstep hint hsq hθ
  have hcan := Attraction.CanonicalAttraction.isStableAttracted_of_regVary_tail
    hstep hint hB.index_mem.1 hθ hT
  have hmono : Monotone (Attraction.norming (stepLaw μ) θ) := by
    rw [Attraction.LaplaceExpansion.norming_eq_tailNorming hstep hB.index_mem.1 hθ hT]
    exact (tailQuantile_monotone (by linarith [hB.index_mem.1]) hT).const_mul
      (Real.rpow_nonneg (by linarith [Attraction.gamma_one_sub_neg hB.index_mem.1 hθ]) _)
  rw [hmean] at hcan
  obtain ⟨B', hEq, hdom⟩ := hcan.exists_stableDomain hc hne hmono
  refine ⟨B', hdom, ?_⟩
  have hratio := Attraction.TransformConvergence.norming_ratio_tendsto_one
    (stepLaw μ) hatt hcan
  apply hratio.congr'
  filter_upwards [hEq] with n hn
  rw [hn]

/-- `n / B_n^2 → 0` for a non-monotone real norming of index `θ < 2`: the twin of
the public `Survival.tendsto_natCast_div_norming_sq_of_index_lt` (`SurvivalScale.lean:32`,
stated for `StableDomain`), transferred along `B ~ B'`. Used for `ζ / B_ζ^2 → 0` uniformly
on `ζ ≥ q k` ([CurienKortchemski2014], l. 1162–1163). -/
theorem tendsto_natCast_div_norming_sq_of_isRealStableAttracted {μ : PMF ℕ} {θ : ℝ}
    {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : θ < 2) :
    Tendsto (fun n : ℕ => (n : ℝ) / (B n) ^ 2) atTop (𝓝 0) := by
  obtain ⟨B', hdom, hratio⟩ := exists_stableDomain_norming_ratio hc hne hB hθ
  have hinv := hratio.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hinv
  have ht := (Survival.tendsto_natCast_div_norming_sq_of_index_lt hdom hθ).mul
    (hinv.pow 2)
  simp only [one_pow, zero_mul] at ht
  apply ht.congr'
  filter_upwards [hB.pos, eventually_ge_atTop 1] with n hn hn1
  have hBn := (hdom.pos n hn1).ne'
  field_simp

end BGW.StableTrees
