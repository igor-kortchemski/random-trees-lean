/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimit

/-!
# Narrow inverse-spine realization checks

Ordinary-import checks for the common realization, its `𝓡⁻¹`-biased law, the finite
all-hit quotients, and the barrier-one zero-window evaluation.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private abbrev realizationQ : Measure CriticalHighBarrierInverseSpineSample :=
  Classical.choose exists_criticalHighBarrierInverseSpineLaw

private def realizationTent : ℝ → ℝ := fun y => max (1 - |y - 1|) 0

private theorem continuous_realizationTent : Continuous realizationTent := by
  unfold realizationTent
  fun_prop

private theorem hasCompactSupport_realizationTent : HasCompactSupport realizationTent := by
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

private theorem realizationTent_nonneg (y : ℝ) : 0 ≤ realizationTent y :=
  le_max_right _ _

/-! ## The common realization and its biased law -/

example : IsProbabilityMeasure realizationQ :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).1

example : IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw realizationQ) :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.1

example : ∀ᵐ p ∂realizationQ,
    p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
    (∀ A : Set ℝ, MeasurableSet A →
      (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
    (∀ κ : ℝ, 1 ≤ κ → p.1.2.1 κ (Set.Iic 0) = 0 ∧ p.1.2.1 κ ≤ p.1.1) ∧
    (∀ A : Set ℝ, MeasurableSet A →
      Tendsto (fun κ : ℝ => p.1.2.1 κ A) atTop (𝓝 (p.1.1 A))) ∧
    0 < p.2 ∧ Integrable (fun z : ℝ => Real.exp (sharedShiftCriticalTilt 2 * z)) p.1.1 ∧
      p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt 2 * z) ∂p.1.1 :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.1.1

example (κ : ℝ) (hκ : 1 ≤ κ) : ∀ᵐ p ∂realizationQ, ∀ A : Set ℝ, MeasurableSet A →
    (∃ n : ℕ, p.1.2.1 κ A = (n : ℝ≥0∞)) ∨ p.1.2.1 κ A = ⊤ :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.1.2 κ hκ

example (f : ℝ → ℝ) (hfcont : Continuous f) (hfcompact : HasCompactSupport f)
    (hfnonneg : ∀ y, 0 ≤ f y) :
    criticalHighBarrierLaplace f =
      (∫ p, Real.exp (-∫ y, f y ∂p.1.1) * p.2⁻¹ ∂realizationQ) /
        criticalHighBarrierCR :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.1
    f hfcont hfcompact hfnonneg

example : criticalHighBarrierLaplace (0 : ℝ → ℝ) =
    (∫ p, p.2⁻¹ ∂realizationQ) / criticalHighBarrierCR :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.1

example : 0 < criticalHighBarrierLaplace (0 : ℝ → ℝ) :=
  criticalHighBarrierLaplace_zero_pos

example {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ) (hfcont : Continuous f)
    (hfcompact : HasCompactSupport f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
      criticalHighBarrierJointLaplace L x f) atTop
      (𝓝 (criticalHighBarrierStartWeight x * criticalHighBarrierLaplace f)) :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.1
    hx f hfcont hfcompact hfnonneg

example (κ : ℝ) (hκ : 1 ≤ κ) {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ)
    (hfcont : Continuous f) (hfcompact : HasCompactSupport f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
      criticalHighBarrierGoodJointLaplace κ L x f) atTop
      (𝓝 (criticalHighBarrierStartWeight x *
        ((∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ) * p.2⁻¹ ∂realizationQ) /
          criticalHighBarrierCR))) :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.2.1
    κ hκ hx f hfcont hfcompact hfnonneg

example {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ) (hfcont : Continuous f)
    (hfcompact : HasCompactSupport f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => criticalHighBarrierConditionalLaplace L x f) atTop
      (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
        ∂criticalHighBarrierInverseSpineBiasedLaw realizationQ)) :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.2.2.1
    hx f hfcont hfcompact hfnonneg

example (κ : ℝ) (hκ : 1 ≤ κ) {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ)
    (hfcont : Continuous f) (hfcompact : HasCompactSupport f) (hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => criticalHighBarrierGoodConditionalLaplace κ L x f) atTop
      (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.2.1 κ)
        ∂criticalHighBarrierInverseSpineBiasedLaw realizationQ)) :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.2.2.2.1
    κ hκ hx f hfcont hfcompact hfnonneg

example {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => criticalHighBarrierConditionalLaplace L x (0 : ℝ → ℝ))
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw realizationQ) :=
    (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.1
  have hreal : (criticalHighBarrierInverseSpineBiasedLaw realizationQ).real Set.univ = 1 :=
    probReal_univ
  have hcond :=
    (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.2.2.1
      hx (0 : ℝ → ℝ) continuous_const HasCompactSupport.zero (fun _ => le_rfl)
  have hone : (∫ p, Real.exp (-∫ y, (0 : ℝ → ℝ) y ∂p.1.1)
      ∂criticalHighBarrierInverseSpineBiasedLaw realizationQ) = 1 := by
    simp only [Pi.zero_apply, integral_zero, neg_zero, Real.exp_zero, integral_const, hreal,
      smul_eq_mul, mul_one]
  rw [hone] at hcond
  exact hcond

example (κ : ℝ) (hκ : 1 ≤ κ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => criticalHighBarrierGoodConditionalLaplace κ L x (0 : ℝ → ℝ))
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw realizationQ) :=
    (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.1
  have hreal : (criticalHighBarrierInverseSpineBiasedLaw realizationQ).real Set.univ = 1 :=
    probReal_univ
  have hcond :=
    (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.2.2.2.1
      κ hκ hx (0 : ℝ → ℝ) continuous_const HasCompactSupport.zero (fun _ => le_rfl)
  have hone : (∫ p, Real.exp (-∫ y, (0 : ℝ → ℝ) y ∂p.1.2.1 κ)
      ∂criticalHighBarrierInverseSpineBiasedLaw realizationQ) = 1 := by
    simp only [Pi.zero_apply, integral_zero, neg_zero, Real.exp_zero, integral_const, hreal,
      smul_eq_mul, mul_one]
  rw [hone] at hcond
  exact hcond

example : criticalHighBarrierInverseMassNormalizer *
    (∫ p, p.2 ∂criticalHighBarrierInverseSpineBiasedLaw realizationQ) = 1 :=
  (Classical.choose_spec exists_criticalHighBarrierInverseSpineLaw).2.2.2.2.2.2.2.2.2.2

/-! ## Ordinary-import finite and window rewrites -/

example (Q : Measure CriticalHighBarrierInverseSpineSample) :
    criticalHighBarrierInverseSpineBiasedLaw Q = Q.withDensity fun p => ENNReal.ofReal
      (criticalHighBarrierInverseMassNormalizer⁻¹ * p.2⁻¹) := rfl

example (L x : ℝ) (f : ℝ → ℝ) : criticalHighBarrierConditionalLaplace L x f =
    criticalHighBarrierJointLaplace L x f / criticalHighBarrierHittingProbability L x := rfl

example (κ L x : ℝ) (f : ℝ → ℝ) : criticalHighBarrierGoodConditionalLaplace κ L x f =
    criticalHighBarrierGoodJointLaplace κ L x f / criticalHighBarrierHittingProbability L x := rfl

example {L x : ℝ} (hLx : L < x) (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω = Measure.dirac (x - L) :=
  highBarrierOvershootMeasure_of_root_absorbed hLx ω

example (L x : ℝ) : criticalHighBarrierJointLaplace L x (0 : ℝ → ℝ) =
    criticalHighBarrierHittingProbability L x :=
  criticalHighBarrierJointLaplace_zero L x

example (κ L x : ℝ) : criticalHighBarrierGoodJointLaplace κ L x (0 : ℝ → ℝ) =
    criticalHighBarrierHittingProbability L x :=
  criticalHighBarrierGoodJointLaplace_zero κ L x

open scoped Classical in
example (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ))
    (w : CriticalReverseWindowData) :
    criticalReverseWindowNumeratorMass κ L K f z w =
      (match κ with
        | none => ENNReal.ofReal (f z.1)
        | some κ => if criticalReverseWindowRootGood κ K z w.1 then
            ENNReal.ofReal (f z.1) else 0) +
        ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
          match κ with
          | none => ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
              L (w.2.2 kj) (w.2.1 kj)
          | some κ => if criticalReverseWindowSiblingGood κ K z w.1 kj then
              ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierGoodOvershootMeasure
                κ L (w.2.2 kj) (w.2.1 kj)
            else 0
        else 0 :=
  criticalReverseWindowNumeratorMass_def κ L K f z w

open scoped Classical in
example (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (litters : Fin K → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) :
    criticalReverseWindowAssemble L K z litters fields =
      let reverse (k : ℕ) (hk : k < K) : Fin K := ⟨K - (k + 1), by omega⟩
      let d : CriticalReverseWindowStoppedData :=
        (K, fun k => if hk : k < K then (litters (reverse k hk)).2 else 0,
          fun k => if hk : k < K then ((litters (reverse k hk)).1, true)
            else ((0, fun _ => 0), false))
      (d,
        (fun kj => if criticalReverseWindowDataSibling K d kj then fields kj
          else criticalEmptyField,
          fun kj => if h : criticalReverseWindowDataSibling K d kj then
            let hk : kj.1 < d.1 := ((criticalReverseWindowOffSpineSibling_iff d kj).mp
              ((criticalReverseWindowDataSibling_iff K d kj).mp h).1).1
            L - (z.2 (reverse kj.1 hk) - z.1) + (litters (reverse kj.1 hk)).1.2 (kj.2 - 1)
          else 0)) :=
  criticalReverseWindowAssemble_def L K z litters fields

example (κ : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (d : CriticalReverseWindowStoppedData) (kj : ℕ × ℕ) :
    criticalReverseWindowSiblingGood κ K z d kj ↔
      (∀ j : Fin K, j.val = d.1 - (kj.1 + 1) →
        criticalReverseWindowGoodEdge κ K z d kj.2 j) ∧
      criticalReverseWindowGoodFrom κ K z d (d.1 - (kj.1 + 1) + 1) :=
  criticalReverseWindowSiblingGood_iff κ K z d kj

/-! ## The domain and the zero-window value -/

example : ReverseExitTest 0 (criticalInfiniteWindowFunctional none 1 0 (0 : ℝ → ℝ)) :=
  reverseExitTest_criticalInfiniteWindowFunctional_one none (Or.inl rfl) 0 _
    continuous_const HasCompactSupport.zero (fun _ => le_rfl)

example : ReverseExitTest 0 (criticalInfiniteWindowFunctional (some 1) 1 0 (0 : ℝ → ℝ)) :=
  reverseExitTest_criticalInfiniteWindowFunctional_one (some 1)
    (Or.inr ⟨1, rfl, le_rfl⟩) 0 _ continuous_const HasCompactSupport.zero (fun _ => le_rfl)

example : ReverseExitTest 0 (criticalInfiniteWindowFunctional none 1 0 realizationTent) :=
  reverseExitTest_criticalInfiniteWindowFunctional_one none (Or.inl rfl) 0 _
    continuous_realizationTent hasCompactSupport_realizationTent realizationTent_nonneg

example : ReverseExitTest 0 (criticalInfiniteWindowFunctional (some 1) 1 0 realizationTent) :=
  reverseExitTest_criticalInfiniteWindowFunctional_one (some 1)
    (Or.inr ⟨1, rfl, le_rfl⟩) 0 _ continuous_realizationTent
    hasCompactSupport_realizationTent realizationTent_nonneg

example (κ : Option ℝ)
    (hκ : κ = none ∨ ∃ c : ℝ, κ = some c ∧ 1 ≤ c) :
    ReverseExitTest 1 (criticalInfiniteWindowFunctional κ 1 1 (0 : ℝ → ℝ)) :=
  reverseExitTest_criticalInfiniteWindowFunctional_one κ hκ 1 _
    continuous_const HasCompactSupport.zero (fun _ => le_rfl)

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

example (κ : Option ℝ) (f : ℝ → ℝ) (hfcont : Continuous f) (hfnonneg : ∀ y, 0 ≤ f y)
    (t : ℝ) (ht : 0 < t) :
    criticalInfiniteWindowFunctional κ 1 0 f (CriticalBinaryInverseSpineRealization.zeroWindowObservation t) =
      Real.exp (-f t - criticalBinaryTilt * t) := by
  rw [CriticalBinaryInverseSpineRealization.infiniteWindowFunctional_zeroWindow κ f hfcont hfnonneg t ht]
  rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
  congr 1

end BGW.BranchingRandomWalk
