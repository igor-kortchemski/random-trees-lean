/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimit

/-!
# Narrow critical-binary high-barrier checks

Ordinary-import checks for the implemented finite-exit, Laplace, renewal, marked-data, and
window-numerator interfaces.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

example (L x : ℝ) (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω Set.univ = absorbedAtLevel L x ω :=
  highBarrierOvershootMeasure_univ L x ω

example (L : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ReproductionField =>
      highBarrierOvershootMeasure L p.1 p.2 A) :=
  measurable_highBarrierOvershootMeasure L hA

example {L x : ℝ} (hLx : L < x) (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω = Measure.dirac (x - L) :=
  highBarrierOvershootMeasure_of_root_absorbed hLx ω

example (L x : ℝ) :
    criticalHighBarrierJointLaplace L x (0 : ℝ → ℝ) =
      criticalHighBarrierHittingProbability L x :=
  criticalHighBarrierJointLaplace_zero L x

example {L x : ℝ} (hLx : L < x) (f : ℝ → ℝ) (hf : 0 ≤ f (x - L)) :
    criticalHighBarrierJointLaplace L x f = Real.exp (-f (x - L)) :=
  criticalHighBarrierJointLaplace_of_root_absorbed hLx f hf

example : criticalHighBarrierStartWeight 0 = 1 := criticalHighBarrierStartWeight_zero

example {x : ℝ} (hx : 0 ≤ x) :
    criticalHighBarrierStartWeight x =
      (1 + (1 + sharedShiftCriticalRate 2) * x / 2) *
        Real.exp (sharedShiftCriticalTilt 2 * x) :=
  criticalHighBarrierStartWeight_eq hx

example (n : ℕ) :
    criticalGenerationMeasurableSpace n ≤
      (inferInstance : MeasurableSpace ReproductionField) :=
  criticalGenerationMeasurableSpace_le n

example (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (criticalOffSpineProductLaw d) := inferInstance

example (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (criticalOffSpineAttachLaw d) := inferInstance

example (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowNumerator κ L K f z w ∈ Set.Icc 0 1 :=
  criticalReverseWindowNumerator_mem_Icc κ L K f z w

example : IsCriticalPositiveWalkTransform criticalZeroStartPositiveWalkLaw 0 :=
  isCriticalPositiveWalkTransform_zeroStart

example {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    ∀ᶠ L : ℝ in Filter.atTop, 0 < (criticalPositiveMarkedFieldLaw x
      (markedStrictAboveHistoryEvent L x K)).toReal :=
  eventually_markedStrictAboveHistoryMass_pos hx K

example : IsProbabilityMeasure criticalRenewalBiasedPathLaw :=
  criticalRenewalBiasedPathLaw_probability

example (κ : Option ℝ) (L : ℝ) (hL : 0 < L) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ))
    (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j)
    (hdata : ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure L K z,
      criticalReverseWindowDataOK κ L K f z w) :
    |criticalFiniteWindowFunctional κ L K f z -
      criticalInfiniteWindowFunctional κ L K f z| ≤ 1 / (criticalBinaryTilt * L) :=
  criticalReverseWindowFunctionalError_le κ L hL K f hf z hz hdata

example {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : 1 ≤ K)
    (f : ℝ → ℝ) (hf : Measurable f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => criticalReverseWindowError L x K f) atTop (𝓝 0) :=
  tendsto_criticalReverseWindowError hx hK f hf hfnonneg

example (L : ℝ) : highBarrierOvershootMeasure L L
    (fun _ => (0, fun _ => 0)) = 0 := by
  classical
  let ω : ReproductionField := fun _ => (0, fun _ => 0)
  have hfilter (n : ℕ) : (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position L ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position L ω u) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro u hu h
    have hpresent := ((mem_generation (tree ω) n u).mp hu).1
    cases u with
    | nil =>
      rw [position_nil] at h
      exact lt_irrefl L h.2
    | cons j u =>
      simp [Present, tree, degree, child, prune, pruneRaw, ω] at hpresent
      omega
  change Measure.sum (fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position L ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position L ω u), Measure.dirac (position L ω u - L)) = 0
  simp only [hfilter, Finset.sum_empty, Measure.sum_zero]

example {L x : ℝ} (hx : 0 ≤ x) :
    criticalHighBarrierConditionalLaplace L x (0 : ℝ → ℝ) = 1 := by
  rw [criticalHighBarrierConditionalLaplace, criticalHighBarrierJointLaplace_zero]
  exact div_self (ne_of_gt (criticalHighBarrierHittingProbability_pos hx))

example (κ : ℝ) {L x : ℝ} (hx : 0 ≤ x) :
    criticalHighBarrierGoodConditionalLaplace κ L x (0 : ℝ → ℝ) = 1 := by
  have hgood : criticalHighBarrierGoodJointLaplace κ L x (0 : ℝ → ℝ) =
      criticalHighBarrierHittingProbability L x :=
    criticalHighBarrierGoodJointLaplace_zero κ L x
  rw [criticalHighBarrierGoodConditionalLaplace, hgood]
  exact div_self (ne_of_gt (criticalHighBarrierHittingProbability_pos hx))

end BGW.BranchingRandomWalk
