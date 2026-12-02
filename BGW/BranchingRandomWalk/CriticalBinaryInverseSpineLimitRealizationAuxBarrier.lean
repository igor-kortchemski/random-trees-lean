/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowFunctionals
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowMeasurability

/-!
# Barrier translation for assembled reverse windows

Nonkilled and good overshoot measures are unchanged when the barrier and starting point are
translated together. This gives positive-barrier invariance of measurable assembled functionals.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

open BGW.LocallyFinite

private theorem position_sub_barrier_eq_of_sub_eq {L x M y : ℝ}
    (h : L - x = M - y) (ω : ReproductionField) (u : Address) :
    position x ω u - L = position y ω u - M := by
  rw [position_eq_add_sum_increments, position_eq_add_sum_increments]
  linarith

private theorem nonkilledExitAddressMeasure_eq_of_sub_eq {L x M y : ℝ}
    (h : L - x = M - y) (ω : ReproductionField) :
    nonkilledHighBarrierExitAddressMeasure L x ω =
      nonkilledHighBarrierExitAddressMeasure M y ω := by
  classical
  have hpos (u : Address) := position_sub_barrier_eq_of_sub_eq h ω u
  have hle (u : Address) : position x ω u ≤ L ↔ position y ω u ≤ M := by
    have hu := hpos u
    constructor <;> intro hu' <;> linarith
  have hlt (u : Address) : L < position x ω u ↔ M < position y ω u := by
    have hu := hpos u
    constructor <;> intro hu' <;> linarith
  unfold nonkilledHighBarrierExitAddressMeasure
  simp_rw [hle, hlt]

private theorem nonkilledOvershootMeasure_eq_of_sub_eq {L x M y : ℝ}
    (h : L - x = M - y) (ω : ReproductionField) :
    nonkilledHighBarrierOvershootMeasure L x ω =
      nonkilledHighBarrierOvershootMeasure M y ω := by
  classical
  have hfun : (fun u : Address => position x ω u - L) =
      (fun u => position y ω u - M) := by
    funext u
    exact position_sub_barrier_eq_of_sub_eq h ω u
  unfold nonkilledHighBarrierOvershootMeasure
  rw [nonkilledExitAddressMeasure_eq_of_sub_eq h, hfun]

private theorem goodSiblingPath_eq_of_sub_eq {L x M y : ℝ}
    (h : L - x = M - y) (ρ a : ℝ) (ω : ReproductionField) (u : Address) :
    GoodSiblingPath ρ (L + a) x ω u ↔ GoodSiblingPath ρ (M + a) y ω u := by
  have hpos (v : Address) := position_sub_barrier_eq_of_sub_eq h ω v
  have hbar (v : Address) :
      L + a - position x ω v = M + a - position y ω v := by
    have hv := hpos v
    linarith
  unfold GoodSiblingPath
  simp_rw [hbar]

private theorem nonkilledGoodExitAddressMeasure_eq_of_sub_eq {L x M y : ℝ}
    (h : L - x = M - y) (κ : ℝ) (ω : ReproductionField) :
    nonkilledHighBarrierGoodExitAddressMeasure κ L x ω =
      nonkilledHighBarrierGoodExitAddressMeasure κ M y ω := by
  classical
  have hpos (u : Address) := position_sub_barrier_eq_of_sub_eq h ω u
  have hle (u : Address) : position x ω u ≤ L ↔ position y ω u ≤ M := by
    have hu := hpos u
    constructor <;> intro hu' <;> linarith
  have hlt (u : Address) : L < position x ω u ↔ M < position y ω u := by
    have hu := hpos u
    constructor <;> intro hu' <;> linarith
  have hgood (u : Address) :=
    goodSiblingPath_eq_of_sub_eq h criticalBinaryTilt (2 * Real.log κ / criticalBinaryTilt) ω u
  unfold nonkilledHighBarrierGoodExitAddressMeasure
  simp_rw [hle, hlt, hgood]

private theorem nonkilledGoodOvershootMeasure_eq_of_sub_eq {L x M y : ℝ}
    (h : L - x = M - y) (κ : ℝ) (ω : ReproductionField) :
    nonkilledHighBarrierGoodOvershootMeasure κ L x ω =
      nonkilledHighBarrierGoodOvershootMeasure κ M y ω := by
  classical
  have hfun : (fun u : Address => position x ω u - L) =
      (fun u => position y ω u - M) := by
    funext u
    exact position_sub_barrier_eq_of_sub_eq h ω u
  unfold nonkilledHighBarrierGoodOvershootMeasure
  rw [nonkilledGoodExitAddressMeasure_eq_of_sub_eq h, hfun]

private theorem denominatorMass_eq_of_sub_eq (L M : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w w' : CriticalReverseWindowData)
    (hstopped : w.1 = w'.1) (hfields : w.2.1 = w'.2.1)
    (hstart : ∀ kj, criticalReverseWindowDataSibling K w.1 kj →
      L - w.2.2 kj = M - w'.2.2 kj) :
    criticalReverseWindowDenominatorMass L K z w =
      criticalReverseWindowDenominatorMass M K z w' := by
  classical
  have hsib (kj : ℕ × ℕ) : criticalReverseWindowDataSibling K w.1 kj ↔
      criticalReverseWindowDataSibling K w'.1 kj := by rw [hstopped]
  simp only [criticalReverseWindowDenominatorMass_def]
  congr 1
  apply tsum_congr
  intro kj
  by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
  · have hkj' := (hsib kj).mp hkj
    simp only [hkj, hkj', ite_true]
    rw [hfields]
    rw [nonkilledOvershootMeasure_eq_of_sub_eq (hstart kj hkj)]
  · have hkj' : ¬criticalReverseWindowDataSibling K w'.1 kj :=
      fun h => hkj ((hsib kj).mpr h)
    simp [hkj, hkj']

private theorem numeratorMass_eq_of_sub_eq (κ : Option ℝ) (L M : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w w' : CriticalReverseWindowData)
    (hstopped : w.1 = w'.1) (hfields : w.2.1 = w'.2.1)
    (hstart : ∀ kj, criticalReverseWindowDataSibling K w.1 kj →
      L - w.2.2 kj = M - w'.2.2 kj) :
    criticalReverseWindowNumeratorMass κ L K f z w =
      criticalReverseWindowNumeratorMass κ M K f z w' := by
  classical
  have hsib (kj : ℕ × ℕ) : criticalReverseWindowDataSibling K w.1 kj ↔
      criticalReverseWindowDataSibling K w'.1 kj := by rw [hstopped]
  cases κ with
  | none =>
      simp only [criticalReverseWindowNumeratorMass_def]
      congr 1
      apply tsum_congr
      intro kj
      by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
      · have hkj' := (hsib kj).mp hkj
        simp only [hkj, hkj', ite_true]
        rw [hfields]
        rw [nonkilledOvershootMeasure_eq_of_sub_eq (hstart kj hkj)]
      · have hkj' : ¬criticalReverseWindowDataSibling K w'.1 kj :=
          fun h => hkj ((hsib kj).mpr h)
        simp [hkj, hkj']
  | some c =>
      simp only [criticalReverseWindowNumeratorMass_def]
      have hroot : (if criticalReverseWindowRootGood c K z w.1 then
          ENNReal.ofReal (f z.1) else 0) =
          if criticalReverseWindowRootGood c K z w'.1 then
            ENNReal.ofReal (f z.1) else 0 := by rw [hstopped]
      rw [hroot]
      congr 1
      apply tsum_congr
      intro kj
      by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
      · have hkj' := (hsib kj).mp hkj
        simp only [hkj, hkj', ite_true]
        rw [hfields]
        by_cases hg : criticalReverseWindowSiblingGood c K z w.1 kj
        · have hg' : criticalReverseWindowSiblingGood c K z w'.1 kj := by rwa [← hstopped]
          simp only [hg, hg', ite_true]
          rw [nonkilledGoodOvershootMeasure_eq_of_sub_eq (hstart kj hkj)]
        · have hg' : ¬criticalReverseWindowSiblingGood c K z w'.1 kj := by
            rwa [← hstopped]
          simp [hg, hg']
      · have hkj' : ¬criticalReverseWindowDataSibling K w'.1 kj :=
          fun h => hkj ((hsib kj).mpr h)
        simp [hkj, hkj']

private theorem infiniteRatio_eq_of_sub_eq (κ : Option ℝ) {L M : ℝ}
    (hL : 0 < L) (hM : 0 < M) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w w' : CriticalReverseWindowData)
    (hstopped : w.1 = w'.1) (hfields : w.2.1 = w'.2.1)
    (hstart : ∀ kj, criticalReverseWindowDataSibling K w.1 kj →
      L - w.2.2 kj = M - w'.2.2 kj) :
    criticalInfiniteWindowRatio κ L K f z w =
      criticalInfiniteWindowRatio κ M K f z w' := by
  classical
  have hnum := numeratorMass_eq_of_sub_eq κ L M K f z w w' hstopped hfields hstart
  have hden := denominatorMass_eq_of_sub_eq L M K z w w' hstopped hfields hstart
  have hOK : criticalReverseWindowDataOK κ L K f z w ↔
      criticalReverseWindowDataOK κ M K f z w' := by
    simp only [criticalReverseWindowDataOK_iff, hL, hM, true_and, hnum, hden]
  have hN : criticalReverseWindowNumerator κ L K f z w =
      criticalReverseWindowNumerator κ M K f z w' := by
    simp only [criticalReverseWindowNumerator_def]
    rw [hnum]
  have hB : criticalReverseWindowDenominator L K z w =
      criticalReverseWindowDenominator M K z w' := by
    simp only [criticalReverseWindowDenominator_def]
    rw [hden]
  by_cases hw : criticalReverseWindowDataOK κ L K f z w
  · have hw' := hOK.mp hw
    simp [criticalInfiniteWindowRatio_def, hw, hw', hN, hB]
  · have hw' : ¬criticalReverseWindowDataOK κ M K f z w' :=
      fun h => hw (hOK.mpr h)
    simp [criticalInfiniteWindowRatio_def, hw, hw']

private theorem assemble_barrier_sub_start (L M : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (litters : Fin K → Reproduction × ℕ)
    (fields : (ℕ × ℕ) → ReproductionField) (kj : ℕ × ℕ)
    (hkj : criticalReverseWindowDataSibling K
      (criticalReverseWindowAssemble L K z litters fields).1 kj) :
    L - (criticalReverseWindowAssemble L K z litters fields).2.2 kj =
      M - (criticalReverseWindowAssemble M K z litters fields).2.2 kj := by
  classical
  simp only [criticalReverseWindowAssemble_def] at hkj ⊢
  have hk : kj.1 < K := ((criticalReverseWindowOffSpineSibling_iff _ _).mp
    ((criticalReverseWindowDataSibling_iff _ _ _).mp hkj).1).1
  simp only [hkj]
  let i : Fin K := ⟨K - (kj.1 + 1), by omega⟩
  change L - (L - (z.2 i - z.1) + (litters i).1.2 (kj.2 - 1)) =
    M - (M - (z.2 i - z.1) + (litters i).1.2 (kj.2 - 1))
  abel

/-- An assembled measurable infinite-window functional is independent of its positive barrier. -/
theorem infiniteWindowFunctional_eq_of_pos (κ : Option ℝ) {L : ℝ}
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) :
    criticalInfiniteWindowFunctional κ L K f z =
      criticalInfiniteWindowFunctional κ 1 K f z := by
  simp only [criticalInfiniteWindowFunctional_def, criticalReverseWindowSiblingMarkMeasure_def]
  rw [integral_map (measurable_criticalReverseWindowAssemble L K z).aemeasurable
      (measurable_criticalInfiniteWindowRatio κ L K f hf z).aestronglyMeasurable,
    integral_map (measurable_criticalReverseWindowAssemble 1 K z).aemeasurable
      (measurable_criticalInfiniteWindowRatio κ 1 K f hf z).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  exact infiniteRatio_eq_of_sub_eq κ hL zero_lt_one K f z _ _
    (by simp only [criticalReverseWindowAssemble_def])
    (by simp only [criticalReverseWindowAssemble_def])
    (assemble_barrier_sub_start L 1 K z p.1 p.2)

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
