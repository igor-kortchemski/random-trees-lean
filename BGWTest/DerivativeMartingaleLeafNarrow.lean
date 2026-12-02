/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.DerivativeMartingaleLeaf

/-!
# Narrow consumer for the high-start derivative-martingale leaf limit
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

example : TendstoInDistribution
    (fun t ω => (Real.sqrt 2 - 1) * t * Real.exp (-(Real.sqrt 2 - 1) * t) *
      (firstNegativeProgeny t ω).toReal) atTop
    (fun ω => Real.sqrt 2 * criticalDerivativeMartingaleLimit ω)
    (fun _ => fieldLaw sharedShiftCriticalBinaryLaw)
    (fieldLaw sharedShiftCriticalBinaryLaw) := by
  refine tendstoInDistribution_criticalHighStartLeaf.congr (fun t => ?_) ?_
  · filter_upwards with ω
    simp only [criticalHighStartLeaf, criticalBinaryTilt_eq]
  · filter_upwards with ω
    rw [criticalHighStartConstant_eq_sqrt_two]

example : TendstoInDistribution criticalHighStartLeaf atTop
    (fun ω => criticalHighStartConstant * criticalDerivativeMartingaleLimit ω)
    (fun _ => fieldLaw sharedShiftCriticalBinaryLaw)
    (fieldLaw sharedShiftCriticalBinaryLaw) := by
  have h := tendstoInDistribution_criticalHighStartLeaf
  have hX := h.forall_aemeasurable
  have hZ := h.aemeasurable_limit
  exact ⟨hX, hZ, h.tendsto⟩

example : Tendsto (fun t => ∫ ω, leafTestFunction (criticalHighStartLeaf t ω)
    ∂fieldLaw sharedShiftCriticalBinaryLaw) atTop
    (𝓝 (∫ ω, leafTestFunction
      (criticalHighStartConstant * criticalDerivativeMartingaleLimit ω)
      ∂fieldLaw sharedShiftCriticalBinaryLaw)) := by
  have h := tendstoInDistribution_criticalHighStartLeaf
  exact ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h) leafTestFunction

example :
    0 < ∫ ω, Real.exp (-|criticalHighStartConstant * criticalDerivativeMartingaleLimit ω|)
      ∂fieldLaw sharedShiftCriticalBinaryLaw ∧
    (∫ ω, Real.exp (-|criticalHighStartConstant * criticalDerivativeMartingaleLimit ω|)
      ∂fieldLaw sharedShiftCriticalBinaryLaw) < 1 := by
  let P := fieldLaw sharedShiftCriticalBinaryLaw
  let Z := fun ω => Real.exp (-|criticalHighStartConstant * criticalDerivativeMartingaleLimit ω|)
  have hZmeas : Measurable Z := by
    unfold Z
    exact Real.measurable_exp.comp ((continuous_abs.measurable.comp
      (measurable_const.mul measurable_criticalDerivativeMartingaleLimit)).neg)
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
    obtain ⟨ω, he, hω⟩ := (hae.and ae_criticalDerivativeMartingaleLimit_pos).exists
    have hc : 0 < criticalHighStartConstant := by
      rw [criticalHighStartConstant_eq_sqrt_two]
      positivity
    have habs : 0 < |criticalHighStartConstant * criticalDerivativeMartingaleLimit ω| :=
      abs_pos.mpr (mul_ne_zero hc.ne' hω.ne')
    have hltω : Z ω < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr habs)
    rw [he] at hltω
    exact lt_irrefl 1 hltω
  exact ⟨hpos, hlt⟩

example (ω : ReproductionField) : criticalDerivativeMartingale 0 ω = 0 := by
  simp [criticalDerivativeMartingale, generation]

example (n : ℕ) : criticalDerivativeMartingale n (0 : ReproductionField) = 0 := by
  classical
  have hzero : ∀ (x : ℝ) (v : Address),
      position x (0 : ReproductionField) v = x := by
    intro x v
    induction v generalizing x with
    | nil => rfl
    | cons j v ih =>
      simp [position_cons]
      exact ih x
  simp [criticalDerivativeMartingale, hzero]

example {t : ℝ} (ht : t < 0) (ω : ReproductionField) :
    criticalHighStartLeaf t ω = criticalBinaryTilt * t * Real.exp (-criticalBinaryTilt * t) := by
  simp [criticalHighStartLeaf, firstNegativeProgeny_eq_one_of_neg ht]

example (ω : ReproductionField) : criticalHighStartLeaf 0 ω = 0 := by
  simp [criticalHighStartLeaf]

example {t : ℝ} (ht : 0 ≤ t) : criticalHighStartLeaf t (0 : ReproductionField) = 0 := by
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
  simp [criticalHighStartLeaf, hfirst]

example (δ : ℝ≥0) : MemLp (fun r : Reproduction => (r.1 : ℝ)) (1 + δ)
    sharedShiftCriticalBinaryLaw := criticalBinary_offspring_memLp (1 + δ)

example : MemLp (fun r : Reproduction => (r.1 : ℝ)) 3 sharedShiftCriticalBinaryLaw :=
  criticalBinary_offspring_memLp 3

example : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0,
    exponentialIntensity sharedShiftCriticalBinaryLaw 0 ≤ (M : ℝ≥0∞) ∧
      exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt ≤
        (M : ℝ≥0∞) := by
  obtain ⟨δ, hδ, M, hM⟩ := criticalBinary_exponentialMoment_bounded
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  refine ⟨δ, hδ, M, hM 0 ⟨by linarith, by linarith⟩,
    hM criticalBinaryTilt ⟨by linarith, by linarith⟩⟩

example : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0,
    ∀ t ∈ Set.Icc (-δ) (criticalBinaryTilt + δ),
      exponentialIntensity sharedShiftCriticalBinaryLaw t ≤ (M : ℝ≥0∞) :=
  criticalBinary_exponentialMoment_bounded

example : (0 : ℝ) ∈ criticalBinaryStepLaw.support ∧
    (1 : ℝ) ∈ criticalBinaryStepLaw.support := by
  rw [criticalBinaryStepLaw_support]
  exact ⟨Set.mem_univ _, Set.mem_univ _⟩

example : HasDerivAt (sharedShiftPsi 2 criticalBinaryRate)
    (1 / (1 - criticalBinaryTilt) - 1 / (criticalBinaryRate + criticalBinaryTilt))
    criticalBinaryTilt := by
  apply hasDerivAt_sharedShiftPsi_criticalBinary
  exact ⟨neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt (by norm_num),
    sharedShiftCriticalTilt_lt_one (by norm_num)⟩

example : HasDerivAt (sharedShiftPsi 2 criticalBinaryRate) 0 criticalBinaryTilt :=
  hasDerivAt_sharedShiftPsi_criticalBinaryTilt

example : 1 / (1 - criticalBinaryTilt) - 1 / (criticalBinaryRate + criticalBinaryTilt) = 0 := by
  have heq : 1 - criticalBinaryTilt = criticalBinaryRate + criticalBinaryTilt := by
    rw [show criticalBinaryTilt = (1 - criticalBinaryRate) / 2 from sharedShiftCriticalTilt_eq _]
    ring
  rw [heq, sub_self]

end BGW.BranchingRandomWalk
