/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleLeaf
import BGW.BranchingRandomWalk.DerivativeMartingaleLeaf
import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale

/-!
# Binary comparator for the critical `d`-ary high-start leaf limit

This audits the five new declarations and the inherited eighteen-entry substitution map.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleComparison

open BGW.BranchingRandomWalk
open BGW.LocallyFinite

private theorem law_two :
    sharedShiftCriticalDaryLaw 2 (by omega) = sharedShiftCriticalBinaryLaw :=
  sharedShiftCriticalDaryLaw_two

private theorem step_two :
    criticalDaryStepLaw 2 (by omega) = criticalBinaryStepLaw := by
  simp only [criticalDaryStepLaw, criticalBinaryStepLaw, law_two]
  norm_num only [Nat.cast_ofNat]

private theorem martingale_two :
    criticalDaryDerivativeMartingale 2 (by omega) = criticalDerivativeMartingale := by
  funext n ω
  rfl

private theorem limit_two :
    criticalDaryDerivativeMartingaleLimit 2 (by omega) = criticalDerivativeMartingaleLimit := by
  funext ω
  simp only [criticalDaryDerivativeMartingaleLimit, criticalDerivativeMartingaleLimit,
    martingale_two]

private theorem leaf_two :
    criticalDaryHighStartLeaf 2 (by omega) = criticalHighStartLeaf := by
  funext t ω
  rfl

private theorem constant_two :
    criticalDaryHighStartConstant 2 (by omega) = criticalHighStartConstant := by
  simp only [criticalDaryHighStartConstant, criticalHighStartConstant, step_two,
    criticalBinaryTilt]
  norm_num only [Nat.cast_ofNat]

/-! ## The five new interfaces -/

example : criticalDaryHighStartLeaf 2 (by omega) = criticalHighStartLeaf := leaf_two

example : Measurable (fun p : ℝ × ReproductionField => criticalHighStartLeaf p.1 p.2) := by
  have h := measurable_criticalDaryHighStartLeaf 2 (by omega)
  rwa [leaf_two] at h

example : criticalDaryHighStartConstant 2 (by omega) = criticalHighStartConstant := constant_two

example : criticalDaryHighStartConstant 2 (by omega) = Real.sqrt 2 := by
  rw [constant_two]
  exact criticalHighStartConstant_eq_sqrt_two

/-- The two named square-root theorems give the same normalized proposition at `d = 2`: the
`d`-ary value `√(2 · (2 - 1))` and the binary value `√2`. -/
example : (criticalDaryHighStartConstant 2 (by omega) = Real.sqrt 2) ∧
    (criticalHighStartConstant = Real.sqrt 2) := by
  refine ⟨?_, criticalHighStartConstant_eq_sqrt_two⟩
  rw [criticalDaryHighStartConstant_eq_sqrt 2 (by omega)]
  norm_num

example : TendstoInDistribution criticalHighStartLeaf atTop
    (fun ω => criticalHighStartConstant * criticalDerivativeMartingaleLimit ω)
    (fun _ => fieldLaw sharedShiftCriticalBinaryLaw)
    (fieldLaw sharedShiftCriticalBinaryLaw) := by
  have h := tendstoInDistribution_criticalDaryHighStartLeaf 2 (by omega)
  simpa only [leaf_two, constant_two, limit_two, law_two] using h

/-! ## The inherited eighteen-entry map -/

example : sharedShiftCriticalRate 2 = criticalBinaryRate := rfl

example : sharedShiftCriticalTilt 2 = criticalBinaryTilt := rfl

example : sharedShiftCriticalRate (2 : ℕ) = 3 - 2 * Real.sqrt 2 := by
  norm_num [sharedShiftCriticalRate]

example : sharedShiftCriticalTilt (2 : ℕ) = Real.sqrt 2 - 1 := by
  norm_num [sharedShiftCriticalTilt, sharedShiftCriticalRate]
  ring

example : criticalDaryStepLaw 2 (by omega) = criticalBinaryStepLaw := step_two

example : IsProbabilityMeasure criticalBinaryStepLaw := by
  rw [← step_two]
  exact criticalDaryStepLaw_probability 2 (by omega)

example : criticalDaryDerivativeMartingale 2 (by omega) = criticalDerivativeMartingale :=
  martingale_two

example : criticalDaryDerivativeMartingaleLimit 2 (by omega) =
    criticalDerivativeMartingaleLimit := limit_two

example (n : ℕ) : Measurable (criticalDerivativeMartingale n) := by
  have h := measurable_criticalDaryDerivativeMartingale 2 (by omega) n
  rwa [martingale_two] at h

example : Measurable criticalDerivativeMartingaleLimit := by
  have h := measurable_criticalDaryDerivativeMartingaleLimit 2 (by omega)
  rwa [limit_two] at h

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n : ℕ => criticalDerivativeMartingale n ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  have h := ae_tendsto_criticalDaryDerivativeMartingale 2 (by omega)
  simp only [law_two, martingale_two, limit_two] at h
  exact h

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    0 < criticalDerivativeMartingaleLimit ω := by
  have h := ae_criticalDaryDerivativeMartingaleLimit_pos 2 (by omega)
  simp only [law_two, limit_two] at h
  exact h

example : ¬Integrable criticalDerivativeMartingaleLimit
    (fieldLaw sharedShiftCriticalBinaryLaw) := by
  have h := criticalDaryDerivativeMartingaleLimit_not_integrable 2 (by omega)
  simp only [law_two, limit_two] at h
  exact h

example (p : ℝ≥0) : MemLp (fun r : Reproduction => (r.1 : ℝ)) p
    sharedShiftCriticalBinaryLaw := by
  have h := criticalDary_offspring_memLp 2 (by omega) p
  simpa only [law_two] using h

example : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0,
    ∀ t ∈ Set.Icc (-δ) (criticalBinaryTilt + δ),
      exponentialIntensity sharedShiftCriticalBinaryLaw t ≤ (M : ℝ≥0∞) := by
  have h := criticalDary_exponentialMoment_bounded 2 (by omega)
  norm_num only [Nat.cast_ofNat, criticalBinaryTilt] at h ⊢
  simpa only [law_two] using h

example : criticalBinaryStepLaw.support = Set.univ := by
  rw [← step_two]
  exact criticalDaryStepLaw_support 2 (by omega)

example {t : ℝ} (ht : -criticalBinaryRate < t ∧ t < 1) :
    HasDerivAt (sharedShiftPsi 2 criticalBinaryRate)
      (1 / (1 - t) - 1 / (criticalBinaryRate + t)) t := by
  exact hasDerivAt_sharedShiftPsi_criticalDary 2 (by omega) ht

example : HasDerivAt (sharedShiftPsi 2 criticalBinaryRate) 0 criticalBinaryTilt := by
  exact hasDerivAt_sharedShiftPsi_criticalDaryTilt 2 (by omega)

end BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleComparison
