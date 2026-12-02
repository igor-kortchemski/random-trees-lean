/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure

/-!
# Critical binary reverse-window definitions

The carriers, selected-mark kernel, and ratios for the fixed reverse window.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The marked reverse observation is the pair of the path overshoot and reversed increments of
`criticalMarkedPath x m`, through `pathStrictAboveReverseExit`. -/
theorem markedStrictAboveReverseExit_def (L x : ℝ) (K : ℕ) (m : CriticalMarkedField) :
    markedStrictAboveReverseExit L x K m = (pathStrictAboveOvershoot L (criticalMarkedPath x m),
      pathReversedStrictAboveIncrements L K (criticalMarkedPath x m)) := by rfl

/-- The first strict upper-exit overshoot of a path, zero if no exit exists. -/
theorem pathStrictAboveOvershoot_def (L : ℝ) (S : ℕ → ℝ) : pathStrictAboveOvershoot L S =
    if firstStrictAbove L S = ⊤ then 0 else S (firstStrictAbove L S).toNat - L := by rfl

/-- The reversed increments of a path, padded by zero outside the available history. -/
theorem pathReversedStrictAboveIncrements_def (L : ℝ) (K : ℕ) (S : ℕ → ℝ) (j : Fin K) :
    pathReversedStrictAboveIncrements L K S j = if firstStrictAbove L S = ⊤ then 0
      else if j.val + 1 ≤ (firstStrictAbove L S).toNat then S (firstStrictAbove L S).toNat -
        S ((firstStrictAbove L S).toNat - (j.val + 1)) else 0 := by rfl

/-- An active sibling in the product-coded stopped data. -/
def criticalReverseWindowOffSpineSibling (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  kj.1 < d.1 ∧ 1 ≤ kj.2 ∧ kj.2 ≠ d.2.1 kj.1 ∧
    (d.2.2 kj.1).2 ∧ kj.2 ≤ (d.2.2 kj.1).1.1

/-- An active sibling whose birth edge is retained in the last `K` generations. -/
def criticalReverseWindowDataSibling (K : ℕ) (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  criticalReverseWindowOffSpineSibling d kj ∧ d.1 - K < kj.1 + 1 ∧
    kj.1 + 1 ≤ d.1

/-- The selected increment at reverse coordinate `i`, a difference of reverse partial sums. -/
def criticalReverseWindowIncrement (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (i : Fin K) : ℝ :=
  if hi : i.val = 0 then z.2 i
  else z.2 i - z.2 ⟨i.val - 1,
    (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one).trans i.isLt⟩

open scoped Classical in
/-- Assemble the selected litters and original descendant fields in absolute coordinates. -/
def criticalReverseWindowAssemble (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (litters : Fin K → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) :
    CriticalReverseWindowData :=
  let reverse (k : ℕ) (hk : k < K) : Fin K := ⟨K - (k + 1), by omega⟩
  let d : CriticalReverseWindowStoppedData :=
    (K, fun k => if hk : k < K then (litters (reverse k hk)).2 else 0,
      fun k => if hk : k < K then ((litters (reverse k hk)).1, true)
        else ((0, fun _ => 0), false))
  (d,
    (fun kj => if criticalReverseWindowDataSibling K d kj then fields kj
      else criticalEmptyField,
      fun kj => if h : criticalReverseWindowDataSibling K d kj then
        L - (z.2 (reverse kj.1 h.1.1) - z.1) +
          (litters (reverse kj.1 h.1.1)).1.2 (kj.2 - 1)
      else 0))

/-- Retain the last `K` stopped marks and normalize them at the observed reverse path. -/
def criticalReverseWindowRetain (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    CriticalReverseWindowData :=
  criticalReverseWindowAssemble L K z
    (fun i => ((w.1.2.2 (w.1.1 - (i.val + 1))).1,
      w.1.2.1 (w.1.1 - (i.val + 1))))
    (fun kj => w.2.1 (kj.1 + (w.1.1 - K), kj.2))

/-- The product law of selected litter marks and original sibling fields at every retained
reverse increment. Inactive fields and starts are totalized by the empty carrier. -/
def criticalReverseWindowSiblingMarkMeasure (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : Measure CriticalReverseWindowData :=
  ((Measure.infinitePi fun i : Fin K =>
      criticalSelectedIncrementSiblingKernel (criticalReverseWindowIncrement K z i)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw)).map
      (fun p => criticalReverseWindowAssemble L K z p.1 p.2)

/-- The regular conditional law of stopped data given the reverse observation. -/
def criticalReverseWindowConditionalKernel (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
  letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  letI : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  ProbabilityTheory.condDistrib (criticalReverseWindowData L x)
    (markedStrictAboveReverseExit L x K) (criticalPositiveMarkedFieldLaw x)

open scoped Classical in
/-- The source goodness test for a path entering through child `selected` at retained edge `i`.
The child itself is excluded and all inactive reproduction coordinates are ignored. -/
def criticalReverseWindowGoodEdge (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData)
    (selected : ℕ) (i : Fin K) : Prop :=
  let k := d.1 - (i.val + 1)
  let r := (d.2.2 k).1
  (∑ j ∈ Finset.univ.filter
      (fun j : Fin r.1 => (j : ℕ) + 1 ≠ selected),
      (1 + Real.exp (criticalBinaryTilt * active r j))) ≤
    Real.exp (Real.log κ + criticalBinaryTilt * (z.2 i - z.1) / 2)

/-- The marked path is good on the retained suffix beginning at reverse index `i`. -/
def criticalReverseWindowGoodFrom (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) (i : ℕ) : Prop :=
  ∀ j : Fin K, i ≤ j.val → criticalReverseWindowGoodEdge κ K z d
    (d.2.1 (d.1 - (j.val + 1))) j

/-- The marked atom is included when every retained edge of its path is good. -/
def criticalReverseWindowRootGood (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) : Prop :=
  criticalReverseWindowGoodFrom κ K z d 0

/-- At a sibling's birth edge, exclude that sibling and include the marked child; then test the
remaining marked suffix. -/
def criticalReverseWindowSiblingGood (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  (∀ j : Fin K, j.val = d.1 - (kj.1 + 1) →
    criticalReverseWindowGoodEdge κ K z d kj.2 j) ∧
    criticalReverseWindowGoodFrom κ K z d (d.1 - (kj.1 + 1) + 1)

open scoped Classical in
/-- The source numerator mass, using full or window-good exit atoms at absolute coordinates. -/
def criticalReverseWindowNumeratorMass (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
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
    else 0

/-- The source numerator `A`, zero when the extended Laplace mass is infinite. -/
def criticalReverseWindowNumerator (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalReverseWindowNumeratorMass κ L K f z w = ⊤ then 0
  else Real.exp (-(criticalReverseWindowNumeratorMass κ L K f z w).toReal)

open scoped Classical in
/-- The denominator mass `B`: the marked atom and full nonkilled sibling exit atoms. -/
def criticalReverseWindowDenominatorMass (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (criticalBinaryTilt * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

open scoped Classical in
/-- The correction mass `D`, including `T exp(ρT)` and full sibling exits. -/
def criticalReverseWindowCorrectionMass (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  ENNReal.ofReal (z.1 * Real.exp (criticalBinaryTilt * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (y * Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

/-- The source domain where the observation, numerator and denominator are finite. -/
def criticalReverseWindowDataOK (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : Prop :=
  0 < L ∧ 0 < z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧
    criticalReverseWindowNumeratorMass κ L K f z w ≠ ⊤ ∧
    criticalReverseWindowDenominatorMass L K z w ≠ ⊤

/-- The finite denominator `B`, used only behind the finiteness guard. -/
def criticalReverseWindowDenominator (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (criticalReverseWindowDenominatorMass L K z w).toReal

/-- The finite correction `D`, used only behind the finiteness guard. -/
def criticalReverseWindowCorrection (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (criticalReverseWindowCorrectionMass L K z w).toReal

open scoped Classical in
/-- The finite-level ratio `A / (B + D/L)`, with zero fallback when the source-domain guard
`criticalReverseWindowDataOK` fails. -/
def criticalFiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalReverseWindowDataOK κ L K f z w then
    criticalReverseWindowNumerator κ L K f z w /
      (criticalReverseWindowDenominator L K z w +
        criticalReverseWindowCorrection L K z w / L)
  else 0

open scoped Classical in
/-- The infinite-level ratio `A/B`, at its current absolute barrier, with zero fallback when the
source-domain guard `criticalReverseWindowDataOK` fails. -/
def criticalInfiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalReverseWindowDataOK κ L K f z w then
    criticalReverseWindowNumerator κ L K f z w /
      criticalReverseWindowDenominator L K z w
  else 0

/-- The concrete finite-level AHZ functional averaged over the selected-increment product law. -/
def criticalFiniteWindowFunctional (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  ∫ w, criticalFiniteWindowRatio κ L K f z w
    ∂criticalReverseWindowSiblingMarkMeasure L K z

/-- The concrete infinite-level functional uses the same product law and absolute barrier. -/
def criticalInfiniteWindowFunctional (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  ∫ w, criticalInfiniteWindowRatio κ L K f z w
    ∂criticalReverseWindowSiblingMarkMeasure L K z

/-- The full fixed-window functional, with its absolute barrier dependence. -/
def criticalFullReverseWindowFunctional (f : ℝ → ℝ) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  criticalInfiniteWindowFunctional none L K f z

/-- The good fixed-window functional with the same full denominator and product law. -/
def criticalGoodReverseWindowFunctional (κ : ℝ) (f : ℝ → ℝ) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  criticalInfiniteWindowFunctional (some κ) L K f z

/-! ## Defining equations

The definitions above are not exposed; these equations state their values for importing modules.
-/

/-- Membership of an active sibling in product-coded stopped data. -/
theorem criticalReverseWindowOffSpineSibling_iff (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) :
    criticalReverseWindowOffSpineSibling d kj ↔
      kj.1 < d.1 ∧ 1 ≤ kj.2 ∧ kj.2 ≠ d.2.1 kj.1 ∧
        (d.2.2 kj.1).2 ∧ kj.2 ≤ (d.2.2 kj.1).1.1 :=
  Iff.rfl

/-- Membership of an active sibling in the retained window. -/
theorem criticalReverseWindowDataSibling_iff (K : ℕ) (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) :
    criticalReverseWindowDataSibling K d kj ↔
      criticalReverseWindowOffSpineSibling d kj ∧ d.1 - K < kj.1 + 1 ∧
        kj.1 + 1 ≤ d.1 :=
  Iff.rfl

/-- The selected increment is a difference of consecutive reverse partial sums. -/
theorem criticalReverseWindowIncrement_def (K : ℕ) (z : ℝ × (Fin K → ℝ)) (i : Fin K) :
    criticalReverseWindowIncrement K z i =
      if hi : i.val = 0 then z.2 i
      else z.2 i - z.2 ⟨i.val - 1,
        (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one).trans i.isLt⟩ := by
  rfl

open scoped Classical in
/-- The assembled window data in absolute coordinates. -/
theorem criticalReverseWindowAssemble_def (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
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
          else 0)) := by
  rfl

/-- Retaining the last `K` marks reassembles them at the observed reverse path. -/
theorem criticalReverseWindowRetain_def (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowRetain L K z w =
      criticalReverseWindowAssemble L K z
        (fun i => ((w.1.2.2 (w.1.1 - (i.val + 1))).1,
          w.1.2.1 (w.1.1 - (i.val + 1))))
        (fun kj => w.2.1 (kj.1 + (w.1.1 - K), kj.2)) := by
  rfl

/-- The sibling-mark law is the assembled product of selected marks and original fields. -/
theorem criticalReverseWindowSiblingMarkMeasure_def (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) :
    criticalReverseWindowSiblingMarkMeasure L K z =
      ((Measure.infinitePi fun i : Fin K =>
          criticalSelectedIncrementSiblingKernel (criticalReverseWindowIncrement K z i)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw)).map
          (fun p => criticalReverseWindowAssemble L K z p.1 p.2) := by
  rfl

/-- The conditional kernel is the conditional distribution of the retained data given the
reverse observation. -/
theorem criticalReverseWindowConditionalKernel_def (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    criticalReverseWindowConditionalKernel L x hx K =
      letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
        StandardBorelSpace.pi_countable
      letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
      letI : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
        criticalPositiveMarkedFieldLaw_probability hx
      ProbabilityTheory.condDistrib (criticalReverseWindowData L x)
        (markedStrictAboveReverseExit L x K) (criticalPositiveMarkedFieldLaw x) := by
  rfl

open scoped Classical in
/-- The goodness test at one retained edge. -/
theorem criticalReverseWindowGoodEdge_iff (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData)
    (selected : ℕ) (i : Fin K) :
    criticalReverseWindowGoodEdge κ K z d selected i ↔
      let k := d.1 - (i.val + 1)
      let r := (d.2.2 k).1
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin r.1 => (j : ℕ) + 1 ≠ selected),
          (1 + Real.exp (criticalBinaryTilt * active r j))) ≤
        Real.exp (Real.log κ + criticalBinaryTilt * (z.2 i - z.1) / 2) :=
  Iff.rfl

/-- Goodness of the retained marked suffix from reverse index `i`. -/
theorem criticalReverseWindowGoodFrom_iff (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) (i : ℕ) :
    criticalReverseWindowGoodFrom κ K z d i ↔
      ∀ j : Fin K, i ≤ j.val → criticalReverseWindowGoodEdge κ K z d
        (d.2.1 (d.1 - (j.val + 1))) j :=
  Iff.rfl

/-- Root goodness is goodness of the whole retained suffix. -/
theorem criticalReverseWindowRootGood_iff (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) :
    criticalReverseWindowRootGood κ K z d ↔ criticalReverseWindowGoodFrom κ K z d 0 :=
  Iff.rfl

/-- Sibling goodness: the birth edge without the sibling, then the remaining marked suffix. -/
theorem criticalReverseWindowSiblingGood_iff (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) (kj : ℕ × ℕ) :
    criticalReverseWindowSiblingGood κ K z d kj ↔
      (∀ j : Fin K, j.val = d.1 - (kj.1 + 1) →
        criticalReverseWindowGoodEdge κ K z d kj.2 j) ∧
        criticalReverseWindowGoodFrom κ K z d (d.1 - (kj.1 + 1) + 1) :=
  Iff.rfl

open scoped Classical in
/-- The numerator mass: the marked atom and the full or good sibling exit atoms. -/
theorem criticalReverseWindowNumeratorMass_def (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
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
        else 0 := by
  rfl

/-- The numerator `A`, zero when the numerator mass is infinite. -/
theorem criticalReverseWindowNumerator_def (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowNumerator κ L K f z w =
      if criticalReverseWindowNumeratorMass κ L K f z w = ⊤ then 0
      else Real.exp (-(criticalReverseWindowNumeratorMass κ L K f z w).toReal) := by
  rfl

open scoped Classical in
/-- The denominator mass `B`: the marked atom and the full sibling exit atoms. -/
theorem criticalReverseWindowDenominatorMass_def (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowDenominatorMass L K z w =
      ENNReal.ofReal (Real.exp (criticalBinaryTilt * z.1)) +
        ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
          ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
            ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
        else 0 := by
  rfl

open scoped Classical in
/-- The correction mass `D`. -/
theorem criticalReverseWindowCorrectionMass_def (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowCorrectionMass L K z w =
      ENNReal.ofReal (z.1 * Real.exp (criticalBinaryTilt * z.1)) +
        ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
          ∫⁻ y, ENNReal.ofReal (y * Real.exp (criticalBinaryTilt * y))
            ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
        else 0 := by
  rfl

/-- The source domain of the window ratios. -/
theorem criticalReverseWindowDataOK_iff (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowDataOK κ L K f z w ↔
      0 < L ∧ 0 < z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧
        criticalReverseWindowNumeratorMass κ L K f z w ≠ ⊤ ∧
        criticalReverseWindowDenominatorMass L K z w ≠ ⊤ :=
  Iff.rfl

/-- The real denominator is the real part of the denominator mass. -/
theorem criticalReverseWindowDenominator_def (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowDenominator L K z w =
      (criticalReverseWindowDenominatorMass L K z w).toReal := by
  rfl

/-- The real correction is the real part of the correction mass. -/
theorem criticalReverseWindowCorrection_def (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowCorrection L K z w =
      (criticalReverseWindowCorrectionMass L K z w).toReal := by
  rfl

open scoped Classical in
/-- The finite-level ratio, with zero fallback off the source domain. -/
theorem criticalFiniteWindowRatio_def (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalFiniteWindowRatio κ L K f z w =
      if criticalReverseWindowDataOK κ L K f z w then
        criticalReverseWindowNumerator κ L K f z w /
          (criticalReverseWindowDenominator L K z w +
            criticalReverseWindowCorrection L K z w / L)
      else 0 := by
  rfl

open scoped Classical in
/-- The infinite-level ratio, with zero fallback off the source domain. -/
theorem criticalInfiniteWindowRatio_def (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalInfiniteWindowRatio κ L K f z w =
      if criticalReverseWindowDataOK κ L K f z w then
        criticalReverseWindowNumerator κ L K f z w /
          criticalReverseWindowDenominator L K z w
      else 0 := by
  rfl

/-- The finite functional averages the finite ratio over the sibling-mark law. -/
theorem criticalFiniteWindowFunctional_def (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) :
    criticalFiniteWindowFunctional κ L K f z =
      ∫ w, criticalFiniteWindowRatio κ L K f z w
        ∂criticalReverseWindowSiblingMarkMeasure L K z := by
  rfl

/-- The infinite functional averages the infinite ratio over the sibling-mark law. -/
theorem criticalInfiniteWindowFunctional_def (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) :
    criticalInfiniteWindowFunctional κ L K f z =
      ∫ w, criticalInfiniteWindowRatio κ L K f z w
        ∂criticalReverseWindowSiblingMarkMeasure L K z := by
  rfl

/-- The full functional is the infinite functional without goodness filtering. -/
theorem criticalFullReverseWindowFunctional_def (f : ℝ → ℝ) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) :
    criticalFullReverseWindowFunctional f L K z =
      criticalInfiniteWindowFunctional none L K f z := by
  rfl

/-- The good functional is the infinite functional at goodness parameter `κ`. -/
theorem criticalGoodReverseWindowFunctional_def (κ : ℝ) (f : ℝ → ℝ) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) :
    criticalGoodReverseWindowFunctional κ f L K z =
      criticalInfiniteWindowFunctional (some κ) L K f z := by
  rfl

end BGW.BranchingRandomWalk
