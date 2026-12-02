/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitFiniteExits
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions

import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowProduct
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowBridge
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowMarked
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCarriers
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowRecovery



/-!
# Critical d-ary retained-window functionals
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryMarkedField
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open scoped CriticalDaryReverseExitWindow

/-- Discrete addresses use the locally needed top measurable structure. -/
local instance daryReverseExitWindowFunctionalsMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤



/-- Selected marks and independent original fields assembled into stopped-window data. -/
def criticalDaryReverseWindowSiblingMarkMeasure (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) : Measure CriticalReverseWindowData :=
  ((Measure.infinitePi fun i : Fin K =>
      selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
        (criticalReverseWindowIncrement K z i)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw d hd))).map
      (fun p => criticalReverseWindowAssemble L K z p.1 p.2)

/-- Public equation for the assembled selected-increment and original-field product law. -/
theorem criticalDaryReverseWindowSiblingMarkMeasure_def (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) :
    criticalDaryReverseWindowSiblingMarkMeasure d hd L K z =
      ((Measure.infinitePi fun i : Fin K =>
          selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd)
            (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
            (criticalReverseWindowIncrement K z i)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw d
          hd))).map
          (fun p => criticalReverseWindowAssemble L K z p.1 p.2) := by
  rfl

/-- The fixed critical `d`-ary product law is measurable in the reverse observation. -/
theorem measurable_criticalDaryReverseWindowSiblingMarkMeasure
    (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ) :
    Measurable (criticalDaryReverseWindowSiblingMarkMeasure d hd L K) := by
  let _ : IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw d hd 0) :=
    criticalDaryMarkedTiltedFieldLaw_probability d hd 0
  let _ : IsMarkovKernel (selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq) := by
    dsimp [selectedIncrementSiblingKernel]
    infer_instance
  apply CriticalDaryReverseExitWindow.measurable_windowProduct (sharedShiftCriticalDaryLaw d hd)
  intro i
  exact (selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq).measurable.comp
      (by
        classical
        simp only [criticalReverseWindowIncrement_def]
        fun_prop)
/-- A fixed `condDistrib` representative for stopped data given the reverse observation under
  the
critical `d`-ary positive marked field. Its defining joint pushforward characterizes the chosen
representative; conditional-distribution identities and comparison with the product
  representative
are almost-everywhere statements after `criticalReverseWindowRetain`, not raw joint-data
  equalities.
The binary recovery uses the common restricted observation law. -/
def criticalDaryReverseWindowConditionalKernel (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
  letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  letI : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  ProbabilityTheory.condDistrib (criticalReverseWindowData L x)
    (markedStrictAboveReverseExit L x K) (criticalDaryPositiveMarkedFieldLaw d hd x)

/-- Public equation for the conditional distribution of stopped data given the observation.
  -/
theorem criticalDaryReverseWindowConditionalKernel_def (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    criticalDaryReverseWindowConditionalKernel d hd L x hx K =
      letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
        StandardBorelSpace.pi_countable
      letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
      letI : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) :=
        criticalDaryPositiveMarkedFieldLaw_probability d hd hx
      ProbabilityTheory.condDistrib (criticalReverseWindowData L x)
        (markedStrictAboveReverseExit L x K) (criticalDaryPositiveMarkedFieldLaw d hd x) := by
  rfl

/-- On the retained-history observation law, conditional stopped data reduce to the fixed
sibling-mark and original-field product law. Proof map: for `x < L`, use the attachment and
conditional-prefix identities; for `x = L`, retain the binary higher-barrier partition argument
from `CriticalBinaryReverseExitAuxWindowPartition`; for `L < x`, the history event and
  restricted
observation law are empty, so the almost-everywhere conclusion is vacuous. For `K > 0`, first
  prove
that the history event is almost surely an observation preimage, then disintegrate the
  restricted
joint law; `K = 0` uses the separate constant-retention argument. At `d = 2`, recovery is
  compared
after retention, not on raw joint `condDistrib` data. -/
theorem ae_criticalDaryReverseWindowConditionalKernel_eq_product
    (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw d hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (criticalDaryReverseWindowConditionalKernel d hd L x hx K z).map
          (criticalReverseWindowRetain L K z) =
        criticalDaryReverseWindowSiblingMarkMeasure d hd L K z := by
  have hμ : criticalDaryPositiveMarkedFieldLaw d hd x =
      CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw d hd x := by
    rw [criticalDaryPositiveMarkedFieldLaw_eq, CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw,
      ite_eq_left hx]
  let _ : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  let _ : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  let _ := CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  have hk : criticalDaryReverseWindowConditionalKernel d hd L x hx K =
      condDistrib (criticalReverseWindowData L x) (markedStrictAboveReverseExit L x K)
        (CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw d hd x) := by
    rw [criticalDaryReverseWindowConditionalKernel_def]
    exact CriticalDaryReverseExitRecovery.window_condDistrib_law_congr _ _ hμ
  rw [hk, hμ]
  cases K with
  | zero => exact CriticalDaryReverseExitRecovery.ae_windowKernel_zero d hd L x hx
  | succ K =>
    exact CriticalDaryReverseExitRecovery.ae_windowKernel_positive d hd L x hx (K + 1) (Nat.succ_ne_zero K)
/-- The source goodness test at a retained edge. Here `z.2` contains reverse partial sums; the
selected child and retained `Fin K` index must be valid, while inactive litter coordinates are
ignored. Out-of-window natural indices use the displayed truncated subtraction. Only `κ ≥ 1`
  is
used. `_hd` fixes the common family in this law-free carrier. -/
@[nolint unusedArguments]
def criticalDaryReverseWindowGoodEdge (d : ℕ) (_hd : 2 ≤ d) (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData)
    (selected : ℕ) (i : Fin K) : Prop :=
  let k := w.1 - (i.val + 1)
  let r := (w.2.2 k).1
  (∑ j ∈ Finset.univ.filter
      (fun j : Fin r.1 => (j : ℕ) + 1 ≠ selected),
      (1 + Real.exp (sharedShiftCriticalTilt d * active r j))) ≤
    Real.exp (Real.log κ + sharedShiftCriticalTilt d * (z.2 i - z.1) / 2)

/-- The marked path is good on the retained suffix beginning at reverse index `i`. The
  quantifier
over `Fin K`, including an empty or out-of-window index range, is vacuous when there is no such
index. -/
def criticalDaryReverseWindowGoodFrom (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData) (i : ℕ) : Prop :=
  ∀ j : Fin K, i ≤ j.val → criticalDaryReverseWindowGoodEdge d hd κ K z w
    (w.2.1 (w.1 - (j.val + 1))) j

/-- The marked atom is included when every retained edge of its path is good. -/
def criticalDaryReverseWindowRootGood (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData) : Prop :=
  criticalDaryReverseWindowGoodFrom d hd κ K z w 0

/-- At an active retained sibling's birth edge, exclude that sibling and include the marked
  child;
then test the remaining marked suffix with the same critical `d`-ary tilt. The birth-edge
quantifier is vacuous when truncated subtraction gives no retained index. Consumers apply this
sibling test only when `criticalReverseWindowDataSibling` certifies an active retained sibling. -/
def criticalDaryReverseWindowSiblingGood (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  (∀ j : Fin K, j.val = w.1 - (kj.1 + 1) →
    criticalDaryReverseWindowGoodEdge d hd κ K z w kj.2 j) ∧
    criticalDaryReverseWindowGoodFrom d hd κ K z w (w.1 - (kj.1 + 1) + 1)

open scoped Classical in
/-- The source numerator mass, using full or window-good exit atoms at absolute coordinates.
Every `ENNReal.ofReal` clips a negative test value to zero. -/
def criticalDaryReverseWindowNumeratorMass (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  (match κ with
    | none => ENNReal.ofReal (f z.1)
    | some κ => if criticalDaryReverseWindowRootGood d hd κ K z w.1 then
        ENNReal.ofReal (f z.1) else 0) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      match κ with
      | none => ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
          L (w.2.2 kj) (w.2.1 kj)
      | some κ => if criticalDaryReverseWindowSiblingGood d hd κ K z w.1 kj then
          ∫⁻ y, ENNReal.ofReal (f y)
            ∂nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt d)
              κ L (w.2.2 kj) (w.2.1 kj)
        else 0
    else 0

open scoped Classical in
/-- Public equation for the marked and sibling-exit numerator mass. -/
theorem criticalDaryReverseWindowNumeratorMass_def (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowNumeratorMass d hd κ L K f z w =
      (match κ with
        | none => ENNReal.ofReal (f z.1)
        | some κ => if criticalDaryReverseWindowRootGood d hd κ K z w.1 then
            ENNReal.ofReal (f z.1) else 0) +
        ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
          match κ with
          | none => ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
              L (w.2.2 kj) (w.2.1 kj)
          | some κ => if criticalDaryReverseWindowSiblingGood d hd κ K z w.1 kj then
              ∫⁻ y, ENNReal.ofReal (f y)
                ∂nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt d)
                  κ L (w.2.2 kj) (w.2.1 kj)
            else 0
        else 0 := by
  rfl

/-- The source numerator `A`, zero when the extended Laplace mass is infinite. -/
def criticalDaryReverseWindowNumerator (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalDaryReverseWindowNumeratorMass d hd κ L K f z w = ⊤ then 0
  else Real.exp (-(criticalDaryReverseWindowNumeratorMass d hd κ L K f z w).toReal)

/-- Public equation for the numerator, including its infinite-mass fallback. -/
theorem criticalDaryReverseWindowNumerator_def (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowNumerator d hd κ L K f z w =
      if criticalDaryReverseWindowNumeratorMass d hd κ L K f z w = ⊤ then 0
      else Real.exp (-(criticalDaryReverseWindowNumeratorMass d hd κ L K f z w).toReal) := by
  rfl

open scoped Classical in
/-- The denominator mass `B`: marked atom and full nonkilled sibling exits. `_hd` fixes the
  common
family; this law-free carrier uses only the tilt. -/
@[nolint unusedArguments]
def criticalDaryReverseWindowDenominatorMass (d : ℕ) (_hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
      ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

open scoped Classical in
/-- Public equation for the marked-atom and sibling-exit denominator mass. -/
theorem criticalDaryReverseWindowDenominatorMass_def (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowDenominatorMass d hd L K z w =
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * z.1)) +
        ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
          ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * y))
            ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
        else 0 := by
  rfl

open scoped Classical in
/-- The correction mass `D`, including `T exp(ρT)` and full sibling exits. `_hd` fixes the
  common
family; this law-free carrier uses only the tilt. -/
@[nolint unusedArguments]
def criticalDaryReverseWindowCorrectionMass (d : ℕ) (_hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
      ℝ≥0∞ :=
  ENNReal.ofReal (z.1 * Real.exp (sharedShiftCriticalTilt d * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (y * Real.exp (sharedShiftCriticalTilt d * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

open scoped Classical in
/-- Public equation for the marked and sibling-exit correction mass. -/
theorem criticalDaryReverseWindowCorrectionMass_def (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowCorrectionMass d hd L K z w =
      ENNReal.ofReal (z.1 * Real.exp (sharedShiftCriticalTilt d * z.1)) +
        ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
          ∫⁻ y, ENNReal.ofReal (y * Real.exp (sharedShiftCriticalTilt d * y))
            ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
        else 0 := by
  rfl

/-- The source domain: positive barrier and terminal position, nonnegative reverse partial sums,
and finite numerator and denominator masses. -/
def criticalDaryReverseWindowDataOK (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : Prop :=
  0 < L ∧ 0 < z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧
    criticalDaryReverseWindowNumeratorMass d hd κ L K f z w ≠ ⊤ ∧
    criticalDaryReverseWindowDenominatorMass d hd L K z w ≠ ⊤

/-- Public characterization of the guarded source domain of the window ratios. -/
theorem criticalDaryReverseWindowDataOK_iff (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowDataOK d hd κ L K f z w ↔
      0 < L ∧ 0 < z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧
        criticalDaryReverseWindowNumeratorMass d hd κ L K f z w ≠ ⊤ ∧
        criticalDaryReverseWindowDenominatorMass d hd L K z w ≠ ⊤ := by
  exact Iff.rfl

/-- The denominator `B` as `toReal`; outside the guard, `toReal ⊤ = 0`. -/
def criticalDaryReverseWindowDenominator (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (criticalDaryReverseWindowDenominatorMass d hd L K z w).toReal

/-- Public equation for the real denominator. -/
theorem criticalDaryReverseWindowDenominator_def (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowDenominator d hd L K z w =
      (criticalDaryReverseWindowDenominatorMass d hd L K z w).toReal := by
  rfl

/-- The correction `D` as `toReal`; outside the guard, `toReal ⊤ = 0`. -/
def criticalDaryReverseWindowCorrection (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (criticalDaryReverseWindowCorrectionMass d hd L K z w).toReal

/-- Public equation for the real correction. -/
theorem criticalDaryReverseWindowCorrection_def (d : ℕ) (hd : 2 ≤ d)
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowCorrection d hd L K z w =
      (criticalDaryReverseWindowCorrectionMass d hd L K z w).toReal := by
  rfl

open scoped Classical in
/-- The finite-level ratio `A / (B + D/L)`, and zero outside `DataOK`. -/
def criticalDaryFiniteWindowRatio (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalDaryReverseWindowDataOK d hd κ L K f z w then
    criticalDaryReverseWindowNumerator d hd κ L K f z w /
      (criticalDaryReverseWindowDenominator d hd L K z w +
        criticalDaryReverseWindowCorrection d hd L K z w / L)
  else 0

open scoped Classical in
/-- Public equation for the finite ratio and its zero fallback outside the source domain. -/
theorem criticalDaryFiniteWindowRatio_def (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryFiniteWindowRatio d hd κ L K f z w =
      if criticalDaryReverseWindowDataOK d hd κ L K f z w then
        criticalDaryReverseWindowNumerator d hd κ L K f z w /
          (criticalDaryReverseWindowDenominator d hd L K z w +
            criticalDaryReverseWindowCorrection d hd L K z w / L)
      else 0 := by
  rfl

open scoped Classical in
/-- The infinite-level ratio `A/B`, at its current absolute barrier. It is zero outside
  `DataOK`. -/
def criticalDaryInfiniteWindowRatio (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalDaryReverseWindowDataOK d hd κ L K f z w then
    criticalDaryReverseWindowNumerator d hd κ L K f z w /
      criticalDaryReverseWindowDenominator d hd L K z w
  else 0

open scoped Classical in
/-- Public equation for the infinite ratio and its zero fallback outside the source domain.
  -/
theorem criticalDaryInfiniteWindowRatio_def (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryInfiniteWindowRatio d hd κ L K f z w =
      if criticalDaryReverseWindowDataOK d hd κ L K f z w then
        criticalDaryReverseWindowNumerator d hd κ L K f z w /
          criticalDaryReverseWindowDenominator d hd L K z w
      else 0 := by
  rfl

/-- The numerator belongs to `[0,1]` because `ENNReal.ofReal` clips negative tests. -/
theorem criticalDaryReverseWindowNumerator_mem_Icc
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalDaryReverseWindowNumerator d hd κ L K f z w ∈ Set.Icc 0 1 := by
  unfold criticalDaryReverseWindowNumerator
  split_ifs
  · simp
  · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩
/-- Full and good masses are finite almost surely on a retained positive-marked history. -/
theorem ae_criticalDaryReverseWindowDataOK
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) {L : ℝ} (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      m ∈ markedStrictAboveHistoryEvent L x K →
        criticalDaryReverseWindowDataOK d hd (some 1) L K f
          (markedStrictAboveReverseExit L x K m) (criticalReverseWindowData L x m) ∧
        criticalDaryReverseWindowCorrectionMass d hd L K
          (markedStrictAboveReverseExit L x K m)
          (criticalReverseWindowData L x m) ≠ ⊤ := by
  have hμ : criticalDaryPositiveMarkedFieldLaw d hd x =
      CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw d hd x := by
    rw [criticalDaryPositiveMarkedFieldLaw_eq, CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw,
      ite_eq_left hx]
  rw [hμ]
  filter_upwards [CriticalDaryReverseExitWindow.ae_windowDataOK_marked d hd hx hL K f hf hfb] with m hm
  intro _
  let z := markedStrictAboveReverseExit L x K m
  let w := criticalReverseWindowData L x m
  have hn (o : Option ℝ) : criticalDaryReverseWindowNumeratorMass d hd o L K f z w =
      CriticalDaryReverseExitWindow.windowNumeratorMass (sharedShiftCriticalTilt d) o L K f z w := by
    dary_window_mass_eq o
  change criticalDaryReverseWindowDataOK d hd (some 1) L K f z w ∧
    criticalDaryReverseWindowCorrectionMass d hd L K z w ≠ ⊤
  unfold criticalDaryReverseWindowDataOK
  rw [hn]
  exact hm
/-- Full and good masses are finite almost surely under the fixed product law. -/
theorem ae_criticalDaryReverseWindowDataOK_product
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) :
    ∀ᵐ w ∂criticalDaryReverseWindowSiblingMarkMeasure d hd L K z,
      criticalDaryReverseWindowDataOK d hd κ L K f z w ∧
        criticalDaryReverseWindowCorrectionMass d hd L K z w ≠ ⊤ := by
  filter_upwards [CriticalDaryReverseExitWindow.ae_windowDataOK_product d hd κ L hL K f hf hfb z hz] with w hw
  have hn : criticalDaryReverseWindowNumeratorMass d hd κ L K f z w =
      CriticalDaryReverseExitWindow.windowNumeratorMass (sharedShiftCriticalTilt d) κ L K f z w := by
    dary_window_mass_eq κ
  unfold criticalDaryReverseWindowDataOK
  rw [hn]
  exact hw
/-- Finite-level ratio measurability in the retained data. -/
theorem measurable_criticalDaryFiniteWindowRatio
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalDaryFiniteWindowRatio d hd κ L K f z) := by
  have hFinite : criticalDaryFiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowFiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  rw [hFinite]
  exact (CriticalDaryReverseExitWindow.measurable_finiteRatio (sharedShiftCriticalTilt d) κ L K f hf).comp
    (show Measurable (fun w : CriticalReverseWindowData => (z, w)) from
      measurable_const.prodMk measurable_id)
/-- Infinite-level ratio measurability in the retained data. -/
theorem measurable_criticalDaryInfiniteWindowRatio
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalDaryInfiniteWindowRatio d hd κ L K f z) := by
  have hInfinite : criticalDaryInfiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowInfiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  rw [hInfinite]
  exact (CriticalDaryReverseExitWindow.measurable_infiniteRatio (sharedShiftCriticalTilt d) κ L K f hf).comp
    (show Measurable (fun w : CriticalReverseWindowData => (z, w)) from
      measurable_const.prodMk measurable_id)
/-- On the finite positive source domain, `D ≤ B²/ρ`. -/
theorem criticalDaryReverseWindowCorrection_le
    (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData)
    (hw : criticalDaryReverseWindowDataOK d hd none L K 0 z w) :
    criticalDaryReverseWindowCorrection d hd L K z w ≤
      (criticalDaryReverseWindowDenominator d hd L K z w) ^ 2 /
        sharedShiftCriticalTilt d := by
  with_unfolding_all
    exact CriticalDaryReverseExitWindow.windowCorrection_le (sharedShiftCriticalTilt d) L K z w
      ((criticalDaryLaw_isCriticalLaw d hd).params.rho_pos) hw
/-- The two actual ratios differ by at most `1/(ρL)` on the source domain. The proof first
  derives
correction-mass finiteness from the finite denominator, then applies the scalar bound. -/
theorem criticalDaryReverseWindowRatioError_le
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData)
    (hw : criticalDaryReverseWindowDataOK d hd κ L K f z w) :
    |criticalDaryFiniteWindowRatio d hd κ L K f z w -
      criticalDaryInfiniteWindowRatio d hd κ L K f z w| ≤
        1 / (sharedShiftCriticalTilt d * L) := by
  have hFinite : criticalDaryFiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowFiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  have hInfinite : criticalDaryInfiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowInfiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  have hm : criticalDaryReverseWindowNumeratorMass d hd κ L K f z w =
      CriticalDaryReverseExitWindow.windowNumeratorMass (sharedShiftCriticalTilt d) κ L K f z w := by
    dary_window_mass_eq κ
  rw [hFinite, hInfinite]
  apply CriticalDaryReverseExitWindow.windowRatioError_le (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos κ L hL K f z w
  unfold criticalDaryReverseWindowDataOK at hw
  rw [hm] at hw
  exact hw
/-- The concrete finite-level AHZ functional averaged over the d-ary sibling product law. -/
def criticalDaryFiniteWindowFunctional (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) : ℝ
      :=
  ∫ w, criticalDaryFiniteWindowRatio d hd κ L K f z w
    ∂criticalDaryReverseWindowSiblingMarkMeasure d hd L K z

/-- The concrete infinite-level functional uses the same product law and absolute barrier.
  -/
def criticalDaryInfiniteWindowFunctional (d : ℕ) (hd : 2 ≤ d)
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) : ℝ
      :=
  ∫ w, criticalDaryInfiniteWindowRatio d hd κ L K f z w
    ∂criticalDaryReverseWindowSiblingMarkMeasure d hd L K z

/-- The full fixed-window functional, with its absolute barrier dependence. -/
def criticalDaryFullReverseWindowFunctional (d : ℕ) (hd : 2 ≤ d)
    (f : ℝ → ℝ) (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) : ℝ :=
  criticalDaryInfiniteWindowFunctional d hd none L K f z

/-- The good fixed-window functional with the same full denominator and product law. -/
def criticalDaryGoodReverseWindowFunctional (d : ℕ) (hd : 2 ≤ d)
    (κ : ℝ) (f : ℝ → ℝ) (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) : ℝ :=
  criticalDaryInfiniteWindowFunctional d hd (some κ) L K f z

/-- The full fixed-window functional is measurable in the reverse observation. -/
theorem measurable_criticalDaryFullReverseWindowFunctional
    (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalDaryFullReverseWindowFunctional d hd f L K) := by
  have hInfinite : criticalDaryInfiniteWindowRatio d hd none L K f =
      CriticalDaryReverseExitWindow.windowInfiniteRatio (sharedShiftCriticalTilt d) none L K f := by
    dary_window_ratio_eq d hd L K f
  unfold criticalDaryFullReverseWindowFunctional criticalDaryInfiniteWindowFunctional
  simp only [hInfinite]
  exact CriticalDaryReverseExitWindow.measurable_windowIntegral _
    (measurable_criticalDaryReverseWindowSiblingMarkMeasure d hd L K)
    (CriticalDaryReverseExitWindow.daryWindowProduct_probability d hd L K) _
    (CriticalDaryReverseExitWindow.measurable_infiniteRatio (sharedShiftCriticalTilt d) none L K f hf)
/-- The good fixed-window functional is measurable in the reverse observation. -/
theorem measurable_criticalDaryGoodReverseWindowFunctional
    (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalDaryGoodReverseWindowFunctional d hd κ f L K) := by
  have hInfinite : criticalDaryInfiniteWindowRatio d hd (some κ) L K f =
      CriticalDaryReverseExitWindow.windowInfiniteRatio (sharedShiftCriticalTilt d) (some κ) L K f := by
    dary_window_ratio_eq d hd L K f
  unfold criticalDaryGoodReverseWindowFunctional criticalDaryInfiniteWindowFunctional
  simp only [hInfinite]
  exact CriticalDaryReverseExitWindow.measurable_windowIntegral _
    (measurable_criticalDaryReverseWindowSiblingMarkMeasure d hd L K)
    (CriticalDaryReverseExitWindow.daryWindowProduct_probability d hd L K) _
    (CriticalDaryReverseExitWindow.measurable_infiniteRatio (sharedShiftCriticalTilt d) (some κ) L K f hf)
/-- The finite functional is the conditional average on the retained-history observation law. -/
theorem ae_criticalDaryFiniteWindowFunctional_eq_conditional
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L x : ℝ)
    (hx : 0 ≤ x) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw d hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (∫ w, criticalDaryFiniteWindowRatio d hd κ L K f z
        (criticalReverseWindowRetain L K z w)
        ∂criticalDaryReverseWindowConditionalKernel d hd L x hx K z) =
      criticalDaryFiniteWindowFunctional d hd κ L K f z := by
  filter_upwards [ae_criticalDaryReverseWindowConditionalKernel_eq_product d hd L x hx K]
    with z hz
  have hret : Measurable (criticalReverseWindowRetain L K z) :=
    (CriticalDaryReverseExitWindow.measurable_retain_uncurry L K).comp
      (show Measurable (fun w : CriticalReverseWindowData => (z, w)) from
        measurable_const.prodMk measurable_id)
  unfold criticalDaryFiniteWindowFunctional
  rw [← hz, integral_map hret.aemeasurable
    (measurable_criticalDaryFiniteWindowRatio d hd κ L K f hf z).aestronglyMeasurable]
/-- The infinite functional is the conditional average on the retained-history law. -/
theorem ae_criticalDaryInfiniteWindowFunctional_eq_conditional
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L x : ℝ)
    (hx : 0 ≤ x) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw d hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (∫ w, criticalDaryInfiniteWindowRatio d hd κ L K f z
        (criticalReverseWindowRetain L K z w)
        ∂criticalDaryReverseWindowConditionalKernel d hd L x hx K z) =
      criticalDaryInfiniteWindowFunctional d hd κ L K f z := by
  filter_upwards [ae_criticalDaryReverseWindowConditionalKernel_eq_product d hd L x hx K]
    with z hz
  have hret : Measurable (criticalReverseWindowRetain L K z) :=
    (CriticalDaryReverseExitWindow.measurable_retain_uncurry L K).comp
      (show Measurable (fun w : CriticalReverseWindowData => (z, w)) from
        measurable_const.prodMk measurable_id)
  unfold criticalDaryInfiniteWindowFunctional
  rw [← hz, integral_map hret.aemeasurable
    (measurable_criticalDaryInfiniteWindowRatio d hd κ L K f hf z).aestronglyMeasurable]
/-- The finite functional is measurable in the reverse observation. -/
theorem measurable_criticalDaryFiniteWindowFunctional
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalDaryFiniteWindowFunctional d hd κ L K f) := by
  have hFinite : criticalDaryFiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowFiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  unfold criticalDaryFiniteWindowFunctional
  simp only [hFinite]
  exact CriticalDaryReverseExitWindow.measurable_windowIntegral _
    (measurable_criticalDaryReverseWindowSiblingMarkMeasure d hd L K)
    (CriticalDaryReverseExitWindow.daryWindowProduct_probability d hd L K) _
    (CriticalDaryReverseExitWindow.measurable_finiteRatio (sharedShiftCriticalTilt d) κ L K f hf)
/-- The infinite functional is measurable in the reverse observation. -/
theorem measurable_criticalDaryInfiniteWindowFunctional
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalDaryInfiniteWindowFunctional d hd κ L K f) := by
  have hInfinite : criticalDaryInfiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowInfiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  unfold criticalDaryInfiniteWindowFunctional
  simp only [hInfinite]
  exact CriticalDaryReverseExitWindow.measurable_windowIntegral _
    (measurable_criticalDaryReverseWindowSiblingMarkMeasure d hd L K)
    (CriticalDaryReverseExitWindow.daryWindowProduct_probability d hd L K) _
    (CriticalDaryReverseExitWindow.measurable_infiniteRatio (sharedShiftCriticalTilt d) κ L K f hf)
/-- Averaging preserves the pathwise `1/(ρL)` error under the fixed product law. `_hz` and
`_hdata` retain the almost-sure source-domain hypotheses; successive selected
increments may be negative. The proof map applies the guarded pointwise ratio bound inside
`DataOK` and observes that both ratios, their difference, and hence the error vanish outside it. -/
@[nolint unusedArguments]
theorem criticalDaryReverseWindowFunctionalError_le
    (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) (_hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j)
    (_hdata : ∀ᵐ w ∂criticalDaryReverseWindowSiblingMarkMeasure d hd L K z,
      criticalDaryReverseWindowDataOK d hd κ L K f z w) :
    |criticalDaryFiniteWindowFunctional d hd κ L K f z -
      criticalDaryInfiniteWindowFunctional d hd κ L K f z| ≤
        1 / (sharedShiftCriticalTilt d * L) := by
  have hFinite : criticalDaryFiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowFiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  have hInfinite : criticalDaryInfiniteWindowRatio d hd κ L K f =
      CriticalDaryReverseExitWindow.windowInfiniteRatio (sharedShiftCriticalTilt d) κ L K f := by
    dary_window_ratio_eq d hd L K f
  let μ := criticalDaryReverseWindowSiblingMarkMeasure d hd L K z
  let _ : IsProbabilityMeasure μ := CriticalDaryReverseExitWindow.daryWindowProduct_probability d hd L K z
  unfold criticalDaryFiniteWindowFunctional criticalDaryInfiniteWindowFunctional
  simp only [hFinite, hInfinite]
  exact CriticalDaryReverseExitWindow.windowFunctionalError_le (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos μ κ L hL K f hf z
/-- The unnormalized AHZ error between the concrete `κ = 1` functionals on `K < τ`. -/
def criticalDaryReverseWindowError (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (K : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ m in markedStrictAboveHistoryEvent L x K,
    |criticalDaryFiniteWindowFunctional d hd (some 1) L K f
        (markedStrictAboveReverseExit L x K m) -
      criticalDaryInfiniteWindowFunctional d hd (some 1) L K f
        (markedStrictAboveReverseExit L x K m)|
    ∂criticalDaryPositiveMarkedFieldLaw d hd x

/-- AHZ `lemvarphi-infinity`: the unnormalized fixed-to-infinite-window error tends to zero.
The retained `1 ≤ K` and nonnegative-test premises are retained from the source domain. -/
@[nolint unusedArguments]
theorem tendsto_criticalDaryReverseWindowError
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (_hK : 1 ≤ K)
    (f : ℝ → ℝ) (hf : Measurable f) (_hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => criticalDaryReverseWindowError d hd L x K f) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  have hρ : 0 < sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hnonneg (L : ℝ) : 0 ≤ criticalDaryReverseWindowError d hd L x K f :=
    integral_nonneg fun _ => abs_nonneg _
  have hbound : ∀ᶠ L : ℝ in atTop,
      criticalDaryReverseWindowError d hd L x K f ≤ 1 / (sharedShiftCriticalTilt d * L) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    let μ := (criticalDaryPositiveMarkedFieldLaw d hd x).restrict
      (markedStrictAboveHistoryEvent L x K)
    have hle : ∀ᵐ m ∂μ, ‖|criticalDaryFiniteWindowFunctional d hd (some 1) L K f
          (markedStrictAboveReverseExit L x K m) -
        criticalDaryInfiniteWindowFunctional d hd (some 1) L K f
          (markedStrictAboveReverseExit L x K m)|‖ ≤ 1 / (sharedShiftCriticalTilt d * L) := by
      filter_upwards with m
      rw [Real.norm_eq_abs, abs_abs]
      let z := markedStrictAboveReverseExit L x K m
      have hFinite : criticalDaryFiniteWindowRatio d hd (some 1) L K f =
          CriticalDaryReverseExitWindow.windowFiniteRatio (sharedShiftCriticalTilt d) (some 1) L K f := by
        dary_window_ratio_eq d hd L K f
      have hInfinite : criticalDaryInfiniteWindowRatio d hd (some 1) L K f =
          CriticalDaryReverseExitWindow.windowInfiniteRatio (sharedShiftCriticalTilt d) (some 1) L K f := by
        dary_window_ratio_eq d hd L K f
      let μ := criticalDaryReverseWindowSiblingMarkMeasure d hd L K z
      let _ : IsProbabilityMeasure μ := CriticalDaryReverseExitWindow.daryWindowProduct_probability d hd L K z
      unfold criticalDaryFiniteWindowFunctional criticalDaryInfiniteWindowFunctional
      simp only [hFinite, hInfinite]
      exact CriticalDaryReverseExitWindow.windowFunctionalError_le (sharedShiftCriticalTilt d) hρ
        μ (some 1) L hL K f hf z
    have hmass : μ.real Set.univ ≤ 1 := by
      dsimp only [μ]
      rw [measureReal_restrict_apply_univ]
      exact measureReal_le_one
    have hint := norm_integral_le_of_norm_le_const hle
    change ‖criticalDaryReverseWindowError d hd L x K f‖ ≤ _ at hint
    rw [Real.norm_of_nonneg (hnonneg L)] at hint
    exact hint.trans (mul_le_of_le_one_right (by positivity) hmass)
  apply squeeze_zero' (Eventually.of_forall hnonneg) hbound
  have hden : Tendsto (fun L : ℝ => sharedShiftCriticalTilt d * L) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hρ tendsto_id
  exact tendsto_const_nhds.div_atTop hden
end BGW.BranchingRandomWalk
