/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleLeaf

/-!
# Narrow consumer for the critical `d`-ary high-start leaf limit
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private noncomputable def leafTestFunction : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (-|x|)) (by fun_prop) 1
    (fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x)))

example (d : ℕ) (hd : 2 ≤ d) (ω : ReproductionField) :
    criticalDaryHighStartLeaf d hd 0 ω = 0 := by
  simp [criticalDaryHighStartLeaf]

example (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : t < 0) (ω : ReproductionField) :
    criticalDaryHighStartLeaf d hd t ω = sharedShiftCriticalTilt d * t *
      Real.exp (-sharedShiftCriticalTilt d * t) := by
  simp [criticalDaryHighStartLeaf, firstNegativeProgeny_eq_one_of_neg ht]

example (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    criticalDaryHighStartLeaf d hd t (0 : ReproductionField) = 0 := by
  classical
  have hfirst : firstNegativeProgeny t (0 : ReproductionField) = 0 := by
    unfold firstNegativeProgeny
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    have hgen : (generation (tree (0 : ReproductionField)) n).filter (fun u =>
        (∀ k < u.length, 0 ≤ position t (0 : ReproductionField) (u.take k)) ∧
          position t (0 : ReproductionField) u < 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hneg := (Finset.mem_filter.mp hu).2.2
      have hpos : 0 ≤ position t (0 : ReproductionField) u := by
        have hzero : ∀ (x : ℝ) (v : Address),
            position x (0 : ReproductionField) v = x := by
          intro x v
          induction v generalizing x with
          | nil => rfl
          | cons j v ih =>
            simp [position_cons]
            exact ih x
        rw [hzero]
        exact ht
      exact (not_lt_of_ge hpos) hneg
    simp [hgen]
  simp [criticalDaryHighStartLeaf, hfirst]

example (d : ℕ) (hd : 2 ≤ d) :
    Measurable (fun p : ℝ × ReproductionField => criticalDaryHighStartLeaf d hd p.1 p.2) :=
  measurable_criticalDaryHighStartLeaf d hd

example (d : ℕ) (hd : 2 ≤ d) : TendstoInDistribution
    (criticalDaryHighStartLeaf d hd) atTop
    (fun ω => criticalDaryHighStartConstant d hd *
      criticalDaryDerivativeMartingaleLimit d hd ω)
    (fun _ => fieldLaw (sharedShiftCriticalDaryLaw d hd))
    (fieldLaw (sharedShiftCriticalDaryLaw d hd)) := by
  have h := tendstoInDistribution_criticalDaryHighStartLeaf d hd
  have hX := h.forall_aemeasurable
  have hZ := h.aemeasurable_limit
  exact ⟨hX, hZ, h.tendsto⟩

example (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun t => ∫ ω, leafTestFunction (criticalDaryHighStartLeaf d hd t ω)
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) atTop
    (𝓝 (∫ ω, leafTestFunction (criticalDaryHighStartConstant d hd *
      criticalDaryDerivativeMartingaleLimit d hd ω)
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd))) := by
  have h := tendstoInDistribution_criticalDaryHighStartLeaf d hd
  exact ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h) leafTestFunction

private theorem tilt_two : sharedShiftCriticalTilt (2 : ℕ) = Real.sqrt 2 - 1 := by
  norm_num [sharedShiftCriticalTilt, sharedShiftCriticalRate]
  ring

private theorem stepLaw_two (hd : 2 ≤ 2) :
    criticalDaryStepLaw 2 hd =
      tiltedStepLaw sharedShiftCriticalBinaryLaw (Real.sqrt 2 - 1) := by
  unfold criticalDaryStepLaw
  simp only [sharedShiftCriticalDaryLaw_two, tilt_two]

example {t : ℝ} (ht : t < 0) (ω : ReproductionField) :
    criticalDaryHighStartLeaf 2 (by omega) t ω = (Real.sqrt 2 - 1) * t *
      Real.exp (-(Real.sqrt 2 - 1) * t) := by
  simp only [criticalDaryHighStartLeaf, tilt_two, firstNegativeProgeny_eq_one_of_neg ht,
    ENNReal.toReal_one, mul_one, neg_mul]

example : Measurable (fun p : ℝ × ReproductionField =>
    (Real.sqrt 2 - 1) * p.1 * Real.exp (-(Real.sqrt 2 - 1) * p.1) *
      (firstNegativeProgeny p.1 p.2).toReal) := by
  simpa only [criticalDaryHighStartLeaf, tilt_two, neg_mul] using
    measurable_criticalDaryHighStartLeaf 2 (by omega)

example : criticalDaryHighStartConstant 2 (by omega) =
    ((∫ ξ : ℕ → ℝ, Real.exp ((Real.sqrt 2 - 1) *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw sharedShiftCriticalBinaryLaw (Real.sqrt 2 - 1))) - 1) /
    ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw sharedShiftCriticalBinaryLaw (Real.sqrt 2 - 1)) := by
  rw [criticalDaryHighStartConstant, tilt_two, stepLaw_two]

private theorem constant_two_sqrt :
    criticalDaryHighStartConstant 2 (by omega) = Real.sqrt 2 := by
  convert criticalDaryHighStartConstant_eq_sqrt 2 (by omega) using 1
  all_goals norm_num

example : TendstoInDistribution
    (fun t ω => (Real.sqrt 2 - 1) * t * Real.exp (-(Real.sqrt 2 - 1) * t) *
      (firstNegativeProgeny t ω).toReal) atTop
    (fun ω => Real.sqrt 2 * limUnder atTop (fun n : ℕ =>
      -(∑ u ∈ generation (tree ω) n, position 0 ω u *
        Real.exp ((Real.sqrt 2 - 1) * position 0 ω u))))
    (fun _ => fieldLaw sharedShiftCriticalBinaryLaw)
    (fieldLaw sharedShiftCriticalBinaryLaw) := by
  have h := tendstoInDistribution_criticalDaryHighStartLeaf 2 (by omega)
  simp only [sharedShiftCriticalDaryLaw_two] at h
  refine h.congr (fun t => ?_) ?_
  · filter_upwards with ω
    simp only [criticalDaryHighStartLeaf, tilt_two, neg_mul]
  · filter_upwards with ω
    rw [constant_two_sqrt]
    congr 1
    unfold criticalDaryDerivativeMartingaleLimit criticalDaryDerivativeMartingale
    simp only [tilt_two]

example : sharedShiftCriticalTilt 3 = 1 + Real.sqrt 6 - 3 := by
  norm_num [sharedShiftCriticalTilt, sharedShiftCriticalRate]

example : sharedShiftCriticalRate 3 = 5 - 2 * Real.sqrt 6 := by
  norm_num [sharedShiftCriticalRate]

example (d : ℕ) (hd : 2 ≤ d) : sharedShiftCriticalRate d =
    (1 - sharedShiftCriticalTilt d) ^ 2 / (d : ℝ) := by
  have h := criticalDary_rate_mul_eq_laplaceRate_sq d
  apply (eq_div_iff (by positivity : (d : ℝ) ≠ 0)).2
  nlinarith

private theorem constant_three_sqrt :
    criticalDaryHighStartConstant 3 (by omega) = Real.sqrt 6 := by
  convert criticalDaryHighStartConstant_eq_sqrt 3 (by omega) using 1
  all_goals norm_num

example (t : ℝ) (ω : ReproductionField) :
    criticalDaryHighStartLeaf 3 (by omega) t ω = sharedShiftCriticalTilt 3 * t *
      Real.exp (-sharedShiftCriticalTilt 3 * t) * (firstNegativeProgeny t ω).toReal := rfl

example : Measurable (fun p : ℝ × ReproductionField =>
    criticalDaryHighStartLeaf 3 (by omega) p.1 p.2) :=
  measurable_criticalDaryHighStartLeaf 3 (by omega)

example : criticalDaryHighStartConstant 3 (by omega) =
    ((∫ ξ : ℕ → ℝ, Real.exp (sharedShiftCriticalTilt 3 *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 3 (by omega))) - 1) /
    ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw 3 (by omega)) := rfl

example : Tendsto (fun t => ∫ ω, leafTestFunction (criticalDaryHighStartLeaf 3 (by omega) t ω)
    ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) atTop
    (𝓝 (∫ ω, leafTestFunction (Real.sqrt 6 *
      criticalDaryDerivativeMartingaleLimit 3 (by omega) ω)
      ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)))) := by
  have h := tendstoInDistribution_criticalDaryHighStartLeaf 3 (by omega)
  have hconst : criticalDaryHighStartConstant 3 (by omega) = Real.sqrt 6 :=
    constant_three_sqrt
  rw [hconst] at h
  exact ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h) leafTestFunction

example :
    0 < ∫ ω, Real.exp (-|Real.sqrt 6 * criticalDaryDerivativeMartingaleLimit 3 (by omega) ω|)
      ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)) ∧
    (∫ ω, Real.exp (-|Real.sqrt 6 * criticalDaryDerivativeMartingaleLimit 3 (by omega) ω|)
      ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) < 1 := by
  let P := fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
  let Z := fun ω => Real.exp (-|Real.sqrt 6 *
    criticalDaryDerivativeMartingaleLimit 3 (by omega) ω|)
  have hZmeas : Measurable Z := by
    unfold Z
    exact Real.measurable_exp.comp ((continuous_abs.measurable.comp
      (measurable_const.mul (measurable_criticalDaryDerivativeMartingaleLimit 3
        (by omega)))).neg)
  have hZint : Integrable Z P := by
    apply Integrable.of_bound (C := 1) hZmeas.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hpos : 0 < ∫ ω, Z ω ∂P := integral_exp_pos hZint
  have hle : Z ≤ᵐ[P] (fun _ => 1 : ReproductionField → ℝ) := by
    filter_upwards with ω
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hleint : (∫ ω, Z ω ∂P) ≤ 1 := by
    have h := integral_mono_of_nonneg (μ := P) (f := Z) (g := fun _ => (1 : ℝ))
      (ae_of_all P fun ω => (Real.exp_pos _).le) (integrable_const (1 : ℝ)) hle
    simpa using h
  have hlt : (∫ ω, Z ω ∂P) < 1 := by
    by_contra! hge
    have heqint : (∫ ω, Z ω ∂P) = 1 := le_antisymm hleint hge
    have hae : Z =ᵐ[P] (fun _ => 1 : ReproductionField → ℝ) := by
      apply (integral_eq_iff_of_ae_le hZint (integrable_const (1 : ℝ)) hle).mp
      simpa using heqint
    have hposD : ∀ᵐ ω ∂P, 0 < criticalDaryDerivativeMartingaleLimit 3 (by omega) ω := by
      simpa only [P] using ae_criticalDaryDerivativeMartingaleLimit_pos 3 (by omega)
    obtain ⟨ω, he, hω⟩ := (hae.and hposD).exists
    have hc : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
    have habs : 0 < |Real.sqrt 6 * criticalDaryDerivativeMartingaleLimit 3 (by omega) ω| :=
      abs_pos.mpr (mul_ne_zero hc.ne' hω.ne')
    have hltω : Z ω < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr habs)
    rw [he] at hltω
    exact lt_irrefl 1 hltω
  exact ⟨hpos, hlt⟩

end BGW.BranchingRandomWalk
