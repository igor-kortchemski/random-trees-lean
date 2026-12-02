/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealization

/-!
# Narrow critical d-ary inverse-spine checks
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite

private def daryInverseSpineTent : ℝ → ℝ := fun y => max (1 - |y - 1|) 0

private theorem continuous_daryInverseSpineTent : Continuous daryInverseSpineTent := by
  unfold daryInverseSpineTent
  fun_prop

private theorem hasCompactSupport_daryInverseSpineTent : HasCompactSupport daryInverseSpineTent := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2))
  intro y hy
  have h : 1 ≤ |y - 1| := by
    rcases lt_or_ge y 0 with hy0 | hy0
    · rw [abs_of_nonpos (by linarith : y - 1 ≤ 0)]
      linarith
    · have hy2 : 2 < y := lt_of_not_ge fun hy2 => hy ⟨hy0, hy2⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ y - 1)]
      linarith
  exact max_eq_right (sub_nonpos.mpr h)

private theorem daryInverseSpineTent_nonneg (y : ℝ) : 0 ≤ daryInverseSpineTent y := le_max_right _ _

private def daryInverseSpineKappa (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))

private theorem one_le_daryInverseSpineKappa3 : 1 ≤ daryInverseSpineKappa 3 := by
  have h := Real.exp_pos (sharedShiftCriticalTilt 3)
  dsimp [daryInverseSpineKappa]
  norm_num
  nlinarith

/-! ## Finite computations at d = 3 -/

example : criticalDaryHighBarrierStartWeight 3 (by omega) 0 = 1 :=
  criticalDaryHighBarrierStartWeight_zero 3 (by omega)

example {x : ℝ} (hx : 0 ≤ x) :
    criticalDaryHighBarrierStartWeight 3 (by omega) x =
      (1 + criticalDaryHighBarrierCR 3 * x) * Real.exp (sharedShiftCriticalTilt 3 * x) :=
  criticalDaryHighBarrierStartWeight_eq 3 (by omega) hx

example {L x : ℝ} (hx : 0 ≤ x) : 0 < criticalDaryHighBarrierHittingProbability 3 (by omega) L x :=
  criticalDaryHighBarrierHittingProbability_pos 3 (by omega) hx

example (L x : ℝ) : criticalDaryHighBarrierJointLaplace 3 (by omega) L x (0 : ℝ → ℝ) =
    criticalDaryHighBarrierHittingProbability 3 (by omega) L x :=
  criticalDaryHighBarrierJointLaplace_zero 3 (by omega) L x

example (κ L x : ℝ) : criticalDaryHighBarrierGoodJointLaplace 3 (by omega) κ L x
    (0 : ℝ → ℝ) = criticalDaryHighBarrierHittingProbability 3 (by omega) L x :=
  criticalDaryHighBarrierGoodJointLaplace_zero 3 (by omega) κ L x

example {L x : ℝ} (hLx : L < x) (f : ℝ → ℝ) (hf : 0 ≤ f (x - L)) :
    criticalDaryHighBarrierJointLaplace 3 (by omega) L x f = Real.exp (-f (x - L)) :=
  criticalDaryHighBarrierJointLaplace_of_root_absorbed 3 (by omega) hLx f hf

/-! ## Common realization and per-cutoff goodness at d = 3 -/

private abbrev daryInverseSpineQ : Measure CriticalHighBarrierInverseSpineSample :=
  Classical.choose (exists_criticalDaryHighBarrierInverseSpineLaw 3 (by omega))

example : IsProbabilityMeasure daryInverseSpineQ := (Classical.choose_spec
  (exists_criticalDaryHighBarrierInverseSpineLaw 3 (by omega))).1

example : IsProbabilityMeasure
    (criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) daryInverseSpineQ) :=
  (Classical.choose_spec (exists_criticalDaryHighBarrierInverseSpineLaw 3 (by omega))).2.1

example (κ : ℝ) (hκ : 1 ≤ κ) : ∀ᵐ p ∂daryInverseSpineQ, ∀ A : Set ℝ, MeasurableSet A →
    (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤ :=
  (Classical.choose_spec (exists_criticalDaryHighBarrierInverseSpineLaw 3 (by omega))).2.2.1.2 κ hκ

example : 0 < criticalDaryHighBarrierLaplace 3 (by omega) (0 : ℝ → ℝ) :=
  criticalDaryHighBarrierLaplace_zero_pos 3 (by omega)

example {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hfcont : Continuous f)
    (hfcompact : HasCompactSupport f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => (L * Real.exp (sharedShiftCriticalTilt 3 * L)) *
      criticalDaryHighBarrierJointLaplace 3 (by omega) L x f) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight 3 (by omega) x *
        criticalDaryHighBarrierLaplace 3 (by omega) f)) :=
  tendsto_criticalDaryHighBarrierJointLaplace 3 (by omega) hx hfcont hfcompact hfnonneg

example {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun L : ℝ =>
    (L * Real.exp (sharedShiftCriticalTilt 3 * L)) *
      criticalDaryHighBarrierHittingProbability 3 (by omega) L x) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight 3 (by omega) x *
        criticalDaryHighBarrierLaplace 3 (by omega) (0 : ℝ → ℝ))) :=
  tendsto_criticalDaryHighBarrierHittingProbability 3 (by omega) hx

private theorem full_conditional_limit {f : ℝ → ℝ} (hfcont : Continuous f)
    (hfcompact : HasCompactSupport f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => criticalDaryHighBarrierConditionalLaplace 3 (by omega) L 0 f)
      atTop (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
        ∂criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) daryInverseSpineQ)) :=
  (Classical.choose_spec (exists_criticalDaryHighBarrierInverseSpineLaw 3 (by
    omega))).2.2.2.2.2.2.2.2.1 le_rfl f hfcont hfcompact hfnonneg

private theorem good_conditional_limit (κ : ℝ) (hκ : 1 ≤ κ) {f : ℝ → ℝ}
    (hfcont : Continuous f) (hfcompact : HasCompactSupport f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => criticalDaryHighBarrierGoodConditionalLaplace 3 (by omega) κ L 0 f)
      atTop (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
        ∂criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) daryInverseSpineQ)) :=
  (Classical.choose_spec (exists_criticalDaryHighBarrierInverseSpineLaw 3 (by
    omega))).2.2.2.2.2.2.2.2.2.1 κ hκ le_rfl f hfcont hfcompact hfnonneg

example := full_conditional_limit (f := (0 : ℝ → ℝ)) continuous_const
  HasCompactSupport.zero (fun _ => le_rfl)
example := full_conditional_limit continuous_daryInverseSpineTent hasCompactSupport_daryInverseSpineTent
  daryInverseSpineTent_nonneg
example := good_conditional_limit 1 le_rfl (f := (0 : ℝ → ℝ)) continuous_const
  HasCompactSupport.zero (fun _ => le_rfl)
example := good_conditional_limit 1 le_rfl continuous_daryInverseSpineTent
  hasCompactSupport_daryInverseSpineTent daryInverseSpineTent_nonneg
example := good_conditional_limit (daryInverseSpineKappa 3) one_le_daryInverseSpineKappa3
  (f := (0 : ℝ → ℝ)) continuous_const HasCompactSupport.zero (fun _ => le_rfl)
example := good_conditional_limit (daryInverseSpineKappa 3) one_le_daryInverseSpineKappa3
  continuous_daryInverseSpineTent hasCompactSupport_daryInverseSpineTent daryInverseSpineTent_nonneg

/-! ## Barrier-one reverse-exit checks -/

example : ReverseExitTest 0 (criticalDaryInfiniteWindowFunctional 3 (by omega) none 1 0
    (0 : ℝ → ℝ)) :=
  reverseExitTest_criticalDaryInfiniteWindowFunctional_one 3 (by omega) none (Or.inl rfl) 0 _
    continuous_const HasCompactSupport.zero (fun _ => le_rfl)

example : ReverseExitTest 1 (criticalDaryInfiniteWindowFunctional 3 (by omega) (some 1) 1 1
    daryInverseSpineTent) :=
  reverseExitTest_criticalDaryInfiniteWindowFunctional_one 3 (by omega) (some 1)
    (Or.inr ⟨1, rfl, le_rfl⟩) 1 _ continuous_daryInverseSpineTent hasCompactSupport_daryInverseSpineTent
    daryInverseSpineTent_nonneg

example : ReverseExitTest 1 (criticalDaryInfiniteWindowFunctional 3 (by omega)
    (some (daryInverseSpineKappa 3)) 1 1 daryInverseSpineTent) :=
  reverseExitTest_criticalDaryInfiniteWindowFunctional_one 3 (by omega)
    (some (daryInverseSpineKappa 3)) (Or.inr ⟨daryInverseSpineKappa 3, rfl, one_le_daryInverseSpineKappa3⟩) 1 _
    continuous_daryInverseSpineTent hasCompactSupport_daryInverseSpineTent daryInverseSpineTent_nonneg

example : ¬((some (0 : ℝ) : Option ℝ) = none ∨ ∃ c : ℝ, some 0 = some c ∧ 1 ≤ c) := by
  rintro (h | ⟨c, h, hc⟩)
  · contradiction
  · cases h
    norm_num at hc

example : ¬((some (1 / 2 : ℝ) : Option ℝ) = none ∨
    ∃ c : ℝ, some (1 / 2) = some c ∧ 1 ≤ c) := by
  rintro (h | ⟨c, h, hc⟩)
  · contradiction
  · cases h
    norm_num at hc

/-! ## Public binary recovery at d = 2 -/

example (hd : 2 ≤ 2) (x : ℝ) :
    (criticalDaryPositiveMarkedFieldLaw 2 hd x).map criticalMarkedObservation =
      (criticalPositiveMarkedFieldLaw x).map criticalMarkedObservation :=
  criticalDaryPositiveMarkedFieldLaw_two_map_observation hd x

example : criticalDaryHighBarrierCR 2 = criticalHighBarrierCR := rfl

example (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x) :
    criticalDaryHighBarrierStartWeight 2 hd x = criticalHighBarrierStartWeight x := by
  rw [criticalDaryHighBarrierStartWeight_eq 2 hd hx, criticalHighBarrierStartWeight_eq hx]
  unfold criticalDaryHighBarrierCR
  ring

end BGW.BranchingRandomWalk
