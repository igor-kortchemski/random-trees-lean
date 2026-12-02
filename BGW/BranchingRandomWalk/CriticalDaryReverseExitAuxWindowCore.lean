/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.TiltedSpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowData
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxSeries
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowComparisons

/-! Tilt-parameterized law-free reverse-window analysis. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- Discrete addresses use the locally needed top measurable structure. -/
local instance daryReverseExitAuxWindowCoreMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

open scoped Classical in
/-- The source goodness test for a path entering through child `selected` at retained edge `i`.
The child itself is excluded and all inactive reproduction coordinates are ignored. -/
abbrev windowGoodEdge (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData)
    (selected : ℕ) (i : Fin K) : Prop :=
  let k := d.1 - (i.val + 1)
  let r := (d.2.2 k).1
  (∑ j ∈ Finset.univ.filter
      (fun j : Fin r.1 => (j : ℕ) + 1 ≠ selected),
      (1 + Real.exp (ρ * active r j))) ≤
    Real.exp (Real.log κ + ρ * (z.2 i - z.1) / 2)

/-- The marked path is good on the retained suffix beginning at reverse index `i`. -/
abbrev windowGoodFrom (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) (i : ℕ) : Prop :=
  ∀ j : Fin K, i ≤ j.val → windowGoodEdge ρ κ K z d
    (d.2.1 (d.1 - (j.val + 1))) j

/-- The marked atom is included when every retained edge of its path is good. -/
abbrev windowRootGood (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) : Prop :=
  windowGoodFrom ρ κ K z d 0

/-- At a sibling's birth edge, exclude that sibling and include the marked child; then test the
remaining marked suffix. -/
abbrev windowSiblingGood (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  (∀ j : Fin K, j.val = d.1 - (kj.1 + 1) →
    windowGoodEdge ρ κ K z d kj.2 j) ∧
    windowGoodFrom ρ κ K z d (d.1 - (kj.1 + 1) + 1)

open scoped Classical in
/-- The source numerator mass, using full or window-good exit atoms at absolute coordinates. -/
abbrev windowNumeratorMass (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  (match κ with
    | none => ENNReal.ofReal (f z.1)
    | some κ => if windowRootGood ρ κ K z w.1 then
        ENNReal.ofReal (f z.1) else 0) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      match κ with
      | none => ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
          L (w.2.2 kj) (w.2.1 kj)
      | some κ => if windowSiblingGood ρ κ K z w.1 kj then
          ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledTiltedHighBarrierGoodOvershootMeasure
            ρ κ L (w.2.2 kj) (w.2.1 kj)
        else 0
    else 0

/-- The source numerator `A`, zero when the extended Laplace mass is infinite. -/
abbrev windowNumerator (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if windowNumeratorMass ρ κ L K f z w = ⊤ then 0
  else Real.exp (-(windowNumeratorMass ρ κ L K f z w).toReal)

open scoped Classical in
/-- The denominator mass `B`: the marked atom and full nonkilled sibling exit atoms. -/
abbrev windowDenominatorMass (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

open scoped Classical in
/-- The correction mass `D`, including `T exp(ρT)` and full sibling exits. -/
abbrev windowCorrectionMass (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  ENNReal.ofReal (z.1 * Real.exp (ρ * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (y * Real.exp (ρ * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

/-- The source domain where the observation, numerator and denominator are finite. -/
abbrev windowDataOK (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : Prop :=
  0 < L ∧ 0 < z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧
    windowNumeratorMass ρ κ L K f z w ≠ ⊤ ∧
    windowDenominatorMass ρ L K z w ≠ ⊤

/-- The finite denominator `B`, used only behind the finiteness guard. -/
abbrev windowDenominator (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (windowDenominatorMass ρ L K z w).toReal

/-- The finite correction `D`, used only behind the finiteness guard. -/
abbrev windowCorrection (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (windowCorrectionMass ρ L K z w).toReal

open scoped Classical in
/-- The finite-level ratio `A / (B + D/L)`. -/
abbrev windowFiniteRatio (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if windowDataOK ρ κ L K f z w then
    windowNumerator ρ κ L K f z w /
      (windowDenominator ρ L K z w +
        windowCorrection ρ L K z w / L)
  else 0

open scoped Classical in
/-- The infinite-level ratio `A/B`, at its current absolute barrier. -/
abbrev windowInfiniteRatio (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if windowDataOK ρ κ L K f z w then
    windowNumerator ρ κ L K f z w /
      windowDenominator ρ L K z w
  else 0

private theorem windowGoodEdge_def (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData)
    (selected : ℕ) (i : Fin K) :
    windowGoodEdge ρ κ K z w selected i =
      (let k := w.1 - (i.val + 1)
       let r := (w.2.2 k).1
       (∑ j ∈ Finset.univ.filter (fun j : Fin r.1 => (j : ℕ) + 1 ≠ selected),
         (1 + Real.exp (ρ * active r j))) ≤
         Real.exp (Real.log κ + ρ * (z.2 i - z.1) / 2)) := rfl
private theorem windowGoodFrom_def (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData) (i : ℕ) :
    windowGoodFrom ρ κ K z w i = ∀ j : Fin K, i ≤ j.val →
      windowGoodEdge ρ κ K z w (w.2.1 (w.1 - (j.val + 1))) j := rfl
private theorem windowRootGood_def (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData) :
    windowRootGood ρ κ K z w = windowGoodFrom ρ κ K z w 0 := rfl
private theorem windowSiblingGood_def (ρ κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowStoppedData) (kj : ℕ × ℕ) :
    windowSiblingGood ρ κ K z w kj =
      ((∀ j : Fin K, j.val = w.1 - (kj.1 + 1) →
        windowGoodEdge ρ κ K z w kj.2 j) ∧
        windowGoodFrom ρ κ K z w (w.1 - (kj.1 + 1) + 1)) := rfl
private theorem windowNumeratorMass_def (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowNumeratorMass ρ κ L K f z w =
      ((match κ with
        | none => ENNReal.ofReal (f z.1)
        | some κ => if windowRootGood ρ κ K z w.1 then ENNReal.ofReal (f z.1) else 0) +
        ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
          match κ with
          | none => ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
              L (w.2.2 kj) (w.2.1 kj)
          | some κ => if windowSiblingGood ρ κ K z w.1 kj then
              ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledTiltedHighBarrierGoodOvershootMeasure
                ρ κ L (w.2.2 kj) (w.2.1 kj)
            else 0
        else 0) := rfl
private theorem windowNumerator_def (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowNumerator ρ κ L K f z w =
      if windowNumeratorMass ρ κ L K f z w = ⊤ then 0
      else Real.exp (-(windowNumeratorMass ρ κ L K f z w).toReal) := rfl
private theorem windowDenominatorMass_def (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowDenominatorMass ρ L K z w = ENNReal.ofReal (Real.exp (ρ * z.1)) +
      ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
        ∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y))
          ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
      else 0 := rfl
private theorem windowCorrectionMass_def (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowCorrectionMass ρ L K z w = ENNReal.ofReal (z.1 * Real.exp (ρ * z.1)) +
      ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
        ∫⁻ y, ENNReal.ofReal (y * Real.exp (ρ * y))
          ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
      else 0 := rfl
private theorem windowDataOK_def (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowDataOK ρ κ L K f z w ↔ 0 < L ∧ 0 < z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧
      windowNumeratorMass ρ κ L K f z w ≠ ⊤ ∧
      windowDenominatorMass ρ L K z w ≠ ⊤ := Iff.rfl
private theorem windowDenominator_def (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowDenominator ρ L K z w = (windowDenominatorMass ρ L K z w).toReal := rfl
private theorem windowCorrection_def (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowCorrection ρ L K z w = (windowCorrectionMass ρ L K z w).toReal := rfl
private theorem windowFiniteRatio_def (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowFiniteRatio ρ κ L K f z w = if windowDataOK ρ κ L K f z w then
      windowNumerator ρ κ L K f z w /
        (windowDenominator ρ L K z w + windowCorrection ρ L K z w / L) else 0 := rfl
private theorem windowInfiniteRatio_def (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowInfiniteRatio ρ κ L K f z w = if windowDataOK ρ κ L K f z w then
      windowNumerator ρ κ L K f z w / windowDenominator ρ L K z w else 0 := rfl
private theorem nonkilledHighBarrierOvershootMeasure_eq_sum (L x : ℝ)
    (ω : ReproductionField) :
    nonkilledHighBarrierOvershootMeasure L x ω =
      Measure.sum fun n : ℕ =>
        ∑ u ∈ (generation (tree ω) n).filter (fun u =>
          (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
          Measure.dirac (position x ω u - L) := by
  classical
  unfold nonkilledHighBarrierOvershootMeasure nonkilledHighBarrierExitAddressMeasure
  rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
  apply Finset.sum_congr rfl
  intro u hu
  exact Measure.map_dirac' (measurable_of_countable _) u

theorem lintegral_windowNonkilled (L x : ℝ) (ω : ReproductionField)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂nonkilledHighBarrierOvershootMeasure L x ω) =
      ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
        g (position x ω u - L) := by
  classical
  rw [nonkilledHighBarrierOvershootMeasure_eq_sum, lintegral_sum_measure]
  congr 1
  funext n
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro u hu
  exact lintegral_dirac' _ hg

private theorem measurableSet_upperIic_nonkilled (L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u} := by
  have hset : {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u} =
      (⋂ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) ≤ L}) ∩
        {p | L < position p.1 p.2 u} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k => hanc k k.isLt, hend⟩
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k hk => hanc ⟨k, hk⟩, hend⟩
  rw [hset]
  exact (MeasurableSet.iInter fun k : Fin u.length =>
    measurableSet_le (CriticalProgenyMoments.measurable_position_joint (u.take k.val))
      measurable_const).inter
      (measurableSet_lt measurable_const (CriticalProgenyMoments.measurable_position_joint u))

private theorem measurable_nonkilledOvershoot (L : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledHighBarrierOvershootMeasure L p.1 p.2 A) := by
  classical
  have hdirac (u : Address) : Measurable (fun p : ℝ × ReproductionField =>
      Measure.dirac (position p.1 p.2 u - L) A) := by
    simp only [Measure.dirac_apply' _ hA]
    exact (Measurable.indicator measurable_const hA).comp
      ((CriticalProgenyMoments.measurable_position_joint u).sub_const L)
  have hmem (n : ℕ) (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ (generation (tree p.2) n).filter (fun u =>
        (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u)} := by
    have hgen : MeasurableSet {p : ℝ × ReproductionField |
        u ∈ generation (tree p.2) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
    rw [show {p : ℝ × ReproductionField |
        u ∈ (generation (tree p.2) n).filter (fun u =>
          (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u)} =
        {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} ∩ {p |
          (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧
            L < position p.1 p.2 u} by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Set.mem_inter_iff]]
    exact hgen.inter (measurableSet_upperIic_nonkilled L u)
  simp_rw [nonkilledHighBarrierOvershootMeasure_eq_sum]
  simp only [Measure.sum_apply _ hA, Measure.finsetSum_apply]
  convert Measurable.tsum (L := SummationFilter.unconditional _) fun n =>
    Measurable.tsum (L := SummationFilter.unconditional _) fun u =>
    (hdirac u).indicator (hmem n u) using 1
  funext p
  apply tsum_congr
  intro n
  exact sum_eq_tsum_indicator _ _

private theorem measurable_nonkilledOvershoot_measure (L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledHighBarrierOvershootMeasure L p.1 p.2) := by
  exact Measure.measurable_of_measurable_coe _ fun _ hA => measurable_nonkilledOvershoot L hA

private theorem measurable_nonkilled_integral (L : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : ℝ × ReproductionField =>
      ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure L p.1 p.2) :=
  Measure.measurable_lintegral (by fun_prop) |>.comp
    (measurable_nonkilledOvershoot_measure L)

private theorem measurable_nonkilled_integral_window (L : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (kj : ℕ × ℕ) :
    Measurable (fun w : CriticalReverseWindowData =>
      ∫⁻ y, ENNReal.ofReal (f y)
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)) := by
  have hp : Measurable (fun w : CriticalReverseWindowData => (w.2.2 kj, w.2.1 kj)) :=
    ((measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_pi_apply kj).comp (measurable_fst.comp measurable_snd))
  exact (measurable_nonkilled_integral L f hf).comp hp

private theorem measurable_activeSum_excluding (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun p : Reproduction × ℕ => ∑ i : Fin p.1.1,
      if i.val + 1 ≠ p.2 then g (p.1.2 i) else 0) := by
  have hd (i : ℕ) : Measurable (fun p : Reproduction × ℕ => p.1.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hA (i : ℕ) : MeasurableSet {p : Reproduction × ℕ |
      i < p.1.1 ∧ i + 1 ≠ p.2} := by
    have hi : MeasurableSet {p : Reproduction × ℕ | i < p.1.1} :=
      (MeasurableSet.of_discrete (s := {k : ℕ | i < k})).preimage
        (measurable_fst.comp measurable_fst)
    have hn : MeasurableSet {p : Reproduction × ℕ | i + 1 ≠ p.2} := by
      convert ((measurableSet_singleton (i + 1)).preimage measurable_snd).compl using 1
      ext p
      simp [eq_comm]
    exact hi.inter hn
  have hm : Measurable (fun p : Reproduction × ℕ => ∑' i : ℕ,
      {p : Reproduction × ℕ | i < p.1.1 ∧ i + 1 ≠ p.2}.indicator
        (fun p => g (p.1.2 i)) p) :=
    Measurable.tsum fun i => ((hg.comp (hd i)).indicator (hA i))
  have heq : (fun p : Reproduction × ℕ => ∑ i : Fin p.1.1,
      if i.val + 1 ≠ p.2 then g (p.1.2 i) else 0) = fun p => ∑' i : ℕ,
      {p : Reproduction × ℕ | i < p.1.1 ∧ i + 1 ≠ p.2}.indicator
        (fun p => g (p.1.2 i)) p := by
    funext p
    rw [tsum_eq_sum (s := Finset.range p.1.1)]
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator, i.isLt]
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      simp [Set.indicator, Nat.not_lt.mpr hb]
  rw [heq]
  exact hm

private theorem binaryReverseExit_measurable_eval {α β ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {g : α → ι} (hg : Measurable g)
    {f : α → ι → β} (hf : ∀ i, Measurable (fun a => f a i)) :
    Measurable (fun a => f a (g a)) := by
  have hjoint : Measurable (fun p : ι × α => f p.2 p.1) :=
    measurable_from_prod_countable_right hf
  exact hjoint.comp (hg.prodMk measurable_id)

private theorem measurableSet_windowSibling (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {d : CriticalReverseWindowStoppedData |
      criticalReverseWindowDataSibling K d kj} := by
  simpa only [CriticalBinaryReverseExitWindow.sibling_eq] using
    (binaryReverseExit_measurableSet_reverseWindowSibling K kj)

/-- An observation together with all attached stopped-window data. -/
private abbrev CriticalReverseWindowInput (K : ℕ) :=
  (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData

private theorem binaryReverseExit_measurableSet_goodEdge (ρ : ℝ) (κ : ℝ) (K : ℕ)
    (selected : CriticalReverseWindowInput K → ℕ) (hselected : Measurable selected)
    (i : Fin K) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      windowGoodEdge ρ κ K p.1 p.2.1 (selected p) i} := by
  have hr : Measurable (fun p : CriticalReverseWindowInput K =>
      (p.2.1.2.2 (p.2.1.1 - (i.val + 1))).1) := by
    apply measurable_fst.comp
    apply binaryReverseExit_measurable_eval
      (g := fun p : CriticalReverseWindowInput K => p.2.1.1 - (i.val + 1))
      (f := fun p k => p.2.1.2.2 k) (by fun_prop)
    intro k
    fun_prop
  unfold windowGoodEdge
  dsimp only
  apply measurableSet_le
  · simp only [Finset.sum_filter]
    exact (measurable_activeSum_excluding (fun y => 1 + Real.exp (ρ * y))
      (by fun_prop)).comp (hr.prodMk hselected)
  · fun_prop

private theorem binaryReverseExit_measurableSet_goodFrom (ρ : ℝ) (κ : ℝ) (K : ℕ)
    (start : CriticalReverseWindowInput K → ℕ) (hstart : Measurable start) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      windowGoodFrom ρ κ K p.1 p.2.1 (start p)} := by
  rw [show {p : CriticalReverseWindowInput K |
      windowGoodFrom ρ κ K p.1 p.2.1 (start p)} =
      ⋂ j : Fin K, {p | start p ≤ j.val}ᶜ ∪
        {p | windowGoodEdge ρ κ K p.1 p.2.1
          (p.2.1.2.1 (p.2.1.1 - (j.val + 1))) j} by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      windowGoodFrom, imp_iff_not_or]]
  apply MeasurableSet.iInter
  intro j
  apply (measurableSet_le hstart measurable_const).compl.union
  apply binaryReverseExit_measurableSet_goodEdge
  apply binaryReverseExit_measurable_eval
    (g := fun p : CriticalReverseWindowInput K => p.2.1.1 - (j.val + 1))
    (f := fun p k => p.2.1.2.1 k) (by fun_prop)
  intro k
  fun_prop

private theorem binaryReverseExit_measurableSet_siblingGood (ρ : ℝ) (κ : ℝ) (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      windowSiblingGood ρ κ K p.1 p.2.1 kj} := by
  rw [show {p : CriticalReverseWindowInput K |
      windowSiblingGood ρ κ K p.1 p.2.1 kj} =
      (⋂ j : Fin K, {p | j.val = p.2.1.1 - (kj.1 + 1)}ᶜ ∪
        {p | windowGoodEdge ρ κ K p.1 p.2.1 kj.2 j}) ∩
        {p | windowGoodFrom ρ κ K p.1 p.2.1 (p.2.1.1 - (kj.1 + 1) + 1)} by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_inter_iff, windowSiblingGood, imp_iff_not_or]]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro j
    exact (measurableSet_eq_fun measurable_const (by fun_prop)).compl.union
      (binaryReverseExit_measurableSet_goodEdge ρ κ K _ measurable_const j)
  · exact binaryReverseExit_measurableSet_goodFrom ρ κ K _ (by fun_prop)

private theorem nonkilledGoodOvershoot_eq_sum (ρ : ℝ) (κ L x : ℝ) (ω : ReproductionField) :
    nonkilledTiltedHighBarrierGoodOvershootMeasure ρ κ L x ω =
      Measure.sum fun n : ℕ =>
        ∑ u ∈ (generation (tree ω) n).filter (fun u =>
          ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
            GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) x ω u),
          Measure.dirac (position x ω u - L) := by
  classical
  unfold nonkilledTiltedHighBarrierGoodOvershootMeasure
    nonkilledTiltedHighBarrierGoodExitAddressMeasure
  rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
  simp_rw [Measure.map_dirac' (measurable_of_countable _)]
  symm
  apply Finset.sum_subset
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, ⟨⟨(mem_generation (tree ω) n u).mp hu.1 |>.1, hu.2.1⟩, hu.2.2⟩⟩
  · intro u hut hus
    rw [Finset.mem_filter] at hut hus
    exfalso
    apply hus
    exact ⟨hut.1, hut.2.1.2, hut.2.2⟩

private theorem measurable_nonkilledGoodOvershoot (ρ : ℝ) (κ L : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledTiltedHighBarrierGoodOvershootMeasure ρ κ L p.1 p.2 A) := by
  classical
  have hdirac (u : Address) : Measurable (fun p : ℝ × ReproductionField =>
      Measure.dirac (position p.1 p.2 u - L) A) := by
    simp only [Measure.dirac_apply' _ hA]
    exact (Measurable.indicator measurable_const hA).comp
      ((CriticalProgenyMoments.measurable_position_joint u).sub_const L)
  have hmem (n : ℕ) (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ (generation (tree p.2) n).filter (fun u =>
        ((∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u) ∧
        GoodSiblingPath ρ (L + 2 * Real.log κ / ρ)
          p.1 p.2 u)} := by
    have hgen : MeasurableSet {p : ℝ × ReproductionField |
        u ∈ generation (tree p.2) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
    rw [show {p : ℝ × ReproductionField |
        u ∈ (generation (tree p.2) n).filter (fun u =>
          ((∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u) ∧
          GoodSiblingPath ρ (L + 2 * Real.log κ / ρ)
            p.1 p.2 u)} =
        {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} ∩ {p |
          (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧
            L < position p.1 p.2 u} ∩
        {p | GoodSiblingPath ρ (L + 2 * Real.log κ / ρ)
          p.1 p.2 u} by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Set.mem_inter_iff, and_assoc]]
    exact (hgen.inter (measurableSet_upperIic_nonkilled L u)).inter
      (measurableSet_goodSiblingPath ρ
        (L + 2 * Real.log κ / ρ) u)
  simp_rw [nonkilledGoodOvershoot_eq_sum]
  simp only [Measure.sum_apply _ hA, Measure.finsetSum_apply]
  convert Measurable.tsum (L := SummationFilter.unconditional _) fun n =>
    Measurable.tsum (L := SummationFilter.unconditional _) fun u =>
    (hdirac u).indicator (hmem n u) using 1
  funext p
  apply tsum_congr
  intro n
  exact sum_eq_tsum_indicator _ _

private theorem measurable_nonkilledGoodOvershoot_measure (ρ : ℝ) (κ L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledTiltedHighBarrierGoodOvershootMeasure ρ κ L p.1 p.2) := by
  exact Measure.measurable_of_measurable_coe _ fun _ hA =>
    measurable_nonkilledGoodOvershoot ρ κ L hA

private theorem measurable_nonkilledGoodIntegral_window (ρ : ℝ) (κ L : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (kj : ℕ × ℕ) :
    Measurable (fun w : CriticalReverseWindowData =>
      ∫⁻ y, ENNReal.ofReal (f y)
        ∂nonkilledTiltedHighBarrierGoodOvershootMeasure ρ κ L (w.2.2 kj) (w.2.1 kj)) := by
  have hp : Measurable (fun w : CriticalReverseWindowData => (w.2.2 kj, w.2.1 kj)) :=
    ((measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_pi_apply kj).comp (measurable_fst.comp measurable_snd))
  exact Measure.measurable_lintegral (by fun_prop) |>.comp
    (measurable_nonkilledGoodOvershoot_measure ρ κ L) |>.comp hp

private theorem binaryReverseExit_measurable_weightedSiblingSum (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K p.2.1 kj then
        ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
          L (p.2.2.2 kj) (p.2.2.1 kj)
      else 0) := by
  exact Measurable.tsum fun kj =>
    Measurable.ite ((measurableSet_windowSibling K kj).preimage
      (measurable_fst.comp measurable_snd))
      ((measurable_nonkilled_integral_window L f hf kj).comp measurable_snd) measurable_const

private theorem binaryReverseExit_measurable_denominatorMass (ρ L : ℝ) (K : ℕ) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      windowDenominatorMass ρ L K p.1 p.2) :=
  Measurable.add (by fun_prop) (binaryReverseExit_measurable_weightedSiblingSum L K _ (by fun_prop))

private theorem binaryReverseExit_measurable_correctionMass (ρ L : ℝ) (K : ℕ) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      windowCorrectionMass ρ L K p.1 p.2) :=
  Measurable.add (by fun_prop) (binaryReverseExit_measurable_weightedSiblingSum L K _ (by fun_prop))

private theorem binaryReverseExit_measurable_numeratorMass (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      windowNumeratorMass ρ κ L K f p.1 p.2) := by
  cases κ with
  | none =>
      exact Measurable.add (by fun_prop) (binaryReverseExit_measurable_weightedSiblingSum L K f hf)
  | some κ =>
      unfold windowNumeratorMass
      apply Measurable.add
      · exact Measurable.ite (binaryReverseExit_measurableSet_goodFrom ρ κ K (fun _ => 0) measurable_const)
          (by fun_prop) measurable_const
      · apply Measurable.tsum
        intro kj
        exact Measurable.ite
          ((binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage
            (measurable_fst.comp measurable_snd))
          (Measurable.ite (binaryReverseExit_measurableSet_siblingGood ρ κ K kj)
            ((measurable_nonkilledGoodIntegral_window ρ κ L f hf kj).comp measurable_snd)
            measurable_const)
          measurable_const

private theorem binaryReverseExit_measurableSet_dataOK (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      windowDataOK ρ κ L K f p.1 p.2} := by
  rw [show {p : CriticalReverseWindowInput K | windowDataOK ρ κ L K f p.1 p.2} =
      {p | 0 < L} ∩ {p | 0 < p.1.1} ∩ (⋂ j : Fin K, {p | 0 ≤ p.1.2 j}) ∩
      ({p | windowNumeratorMass ρ κ L K f p.1 p.2 = ⊤}ᶜ ∩
        {p | windowDenominatorMass ρ L K p.1 p.2 = ⊤}ᶜ) by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      windowDataOK, and_assoc]]
  exact (((MeasurableSet.const _).inter (measurableSet_lt measurable_const (by fun_prop))).inter
    (MeasurableSet.iInter fun j => measurableSet_le measurable_const (by fun_prop))).inter
    ((measurableSet_eq_fun (binaryReverseExit_measurable_numeratorMass ρ κ L K f hf)
      measurable_const).compl.inter
      (measurableSet_eq_fun (binaryReverseExit_measurable_denominatorMass ρ L K) measurable_const).compl)

private theorem binaryReverseExit_measurable_numerator (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      windowNumerator ρ κ L K f p.1 p.2) := by
  unfold windowNumerator
  have hm := binaryReverseExit_measurable_numeratorMass ρ κ L K f hf
  exact Measurable.ite ((measurableSet_singleton ⊤).preimage hm)
    measurable_const (Real.measurable_exp.comp (ENNReal.measurable_toReal.comp hm).neg)

private theorem binaryReverseExit_measurable_finiteRatio (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (windowFiniteRatio ρ κ L K f)) := by
  apply Measurable.ite (binaryReverseExit_measurableSet_dataOK ρ κ L K f hf) _ measurable_const
  exact (binaryReverseExit_measurable_numerator ρ κ L K f hf).div
    ((ENNReal.measurable_toReal.comp (binaryReverseExit_measurable_denominatorMass ρ L K)).add
      ((ENNReal.measurable_toReal.comp (binaryReverseExit_measurable_correctionMass ρ L K)).div_const L))

private theorem binaryReverseExit_measurable_infiniteRatio (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (windowInfiniteRatio ρ κ L K f)) := by
  apply Measurable.ite (binaryReverseExit_measurableSet_dataOK ρ κ L K f hf) _ measurable_const
  exact (binaryReverseExit_measurable_numerator ρ κ L K f hf).div
    (ENNReal.measurable_toReal.comp (binaryReverseExit_measurable_denominatorMass ρ L K))

private theorem measurableSet_dataOK (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      windowDataOK ρ κ L K f p.1 p.2} :=
  binaryReverseExit_measurableSet_dataOK ρ κ L K f hf

private theorem measurable_correctionMass (ρ L : ℝ) (K : ℕ) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      windowCorrectionMass ρ L K p.1 p.2) :=
  binaryReverseExit_measurable_correctionMass ρ L K

/-- Measurability of the tilt-parameterized finite ratio. -/
theorem measurable_finiteRatio (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (windowFiniteRatio ρ κ L K f)) :=
  binaryReverseExit_measurable_finiteRatio ρ κ L K f hf

/-- Measurability of the tilt-parameterized infinite ratio. -/
theorem measurable_infiniteRatio (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (windowInfiniteRatio ρ κ L K f)) :=
  binaryReverseExit_measurable_infiniteRatio ρ κ L K f hf

/-- Measurability of the law-free retained-window assembly. -/
theorem measurable_assemble_uncurry (L : ℝ) (K : ℕ) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)) =>
        criticalReverseWindowAssemble L K q.1 q.2.1 q.2.2) := by
  simpa only [CriticalBinaryReverseExitWindow.assemble_eq] using
    (measurable_criticalReverseWindowAssemble_uncurry L K)

private theorem finite_windowSibling (K : ℕ) (d : CriticalReverseWindowStoppedData) :
    {kj : ℕ × ℕ | criticalReverseWindowDataSibling K d kj}.Finite := by
  let N := ∑ k ∈ Finset.range d.1, (d.2.2 k).1.1
  have hfin : (Set.Iio d.1 ×ˢ Set.Iic N).Finite :=
    (Set.finite_Iio d.1).prod (Set.finite_Iic N)
  apply hfin.subset
  rintro ⟨k, j⟩ hkj
  have hk : k < d.1 := hkj.1.1
  have hj : j ≤ (d.2.2 k).1.1 := hkj.1.2.2.2.2
  have hkN : (d.2.2 k).1.1 ≤ N := by
    dsimp only [N]
    exact Finset.single_le_sum (f := fun k => (d.2.2 k).1.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  exact ⟨hk, hj.trans hkN⟩

private theorem window_tsum_sibling_ne_top (K : ℕ)
    (d : CriticalReverseWindowStoppedData) (a : ℕ × ℕ → ℝ≥0∞)
    (ha : ∀ kj, criticalReverseWindowDataSibling K d kj → a kj ≠ ⊤) :
    (∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K d kj then a kj else 0) ≠
      ⊤ := by
  let s := (finite_windowSibling K d).toFinset
  rw [tsum_eq_sum (s := s)]
  · apply ENNReal.sum_ne_top.mpr
    intro kj hkj
    have hd : criticalReverseWindowDataSibling K d kj := by
      simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hkj
    rw [ite_eq_left hd]
    exact ha kj hd
  · intro kj hkj
    have hnot : ¬criticalReverseWindowDataSibling K d kj := by
      simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hkj
    exact ite_eq_right hnot

/-- The nonkilled atomic correction bound, exported from the law-free series module. -/
theorem nonkilled_correction_le (ρ L y : ℝ) (field : ReproductionField) (hρ : 0 < ρ)
    (hfin : (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field) ≠ ⊤) :
    (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
        ∂nonkilledHighBarrierOvershootMeasure L y field) ≠ ⊤ ∧
      (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
          ∂nonkilledHighBarrierOvershootMeasure L y field).toReal ≤
        (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
          ∂nonkilledHighBarrierOvershootMeasure L y field).toReal ^ 2 / ρ :=
  binaryReverseExit_nonkilled_correction_le ρ L y field hρ hfin

private theorem windowNumerator_mem_Icc (ρ : ℝ) (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    windowNumerator ρ κ L K f z w ∈ Set.Icc 0 1 := by
  unfold windowNumerator
  split_ifs
  · simp
  · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- On the finite positive source domain, `D ≤ B²/ρ`. -/
theorem windowCorrection_le (ρ L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData)
    (hρ : 0 < ρ) (hw : windowDataOK ρ none L K 0 z w) :
    windowCorrection ρ L K z w ≤
      (windowDenominator ρ L K z w) ^ 2 / ρ := by
  classical
  let Bmass (kj : ℕ × ℕ) := ∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y))
    ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
  let Dmass (kj : ℕ × ℕ) := ∫⁻ y, ENNReal.ofReal (y * Real.exp (ρ * y))
    ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
  let b : Unit ⊕ (ℕ × ℕ) → ℝ
    | .inl () => Real.exp (ρ * z.1)
    | .inr kj => if criticalReverseWindowDataSibling K w.1 kj then (Bmass kj).toReal else 0
  let d : Unit ⊕ (ℕ × ℕ) → ℝ
    | .inl () => z.1 * Real.exp (ρ * z.1)
    | .inr kj => if criticalReverseWindowDataSibling K w.1 kj then (Dmass kj).toReal else 0
  have hsumfin : (∑' kj : ℕ × ℕ,
      if criticalReverseWindowDataSibling K w.1 kj then Bmass kj else 0) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hw.2.2.2.2
    exact le_add_left le_rfl
  have htermB (kj : ℕ × ℕ) :
      (if criticalReverseWindowDataSibling K w.1 kj then Bmass kj else 0) ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top hsumfin kj
  have hfinB (kj : ℕ × ℕ) (hkj : criticalReverseWindowDataSibling K w.1 kj) :
      Bmass kj ≠ ⊤ := by
    have h := htermB kj
    rw [ite_eq_left hkj] at h
    exact h
  have hinner (kj : ℕ × ℕ) (hkj : criticalReverseWindowDataSibling K w.1 kj) :
      Dmass kj ≠ ⊤ ∧ (Dmass kj).toReal ≤ (Bmass kj).toReal ^ 2 / ρ := by
    exact nonkilled_correction_le ρ L (w.2.2 kj) (w.2.1 kj) hρ (hfinB kj hkj)
  have htermD (kj : ℕ × ℕ) :
      (if criticalReverseWindowDataSibling K w.1 kj then Dmass kj else 0) ≠ ⊤ := by
    by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
    · rw [ite_eq_left hkj]
      exact (hinner kj hkj).1
    · simp [hkj]
  have hb (i : Unit ⊕ (ℕ × ℕ)) : 0 ≤ b i := by
    cases i with
    | inl u => exact (Real.exp_pos _).le
    | inr kj =>
        simp only [b]
        split_ifs <;> positivity
  have hd (i : Unit ⊕ (ℕ × ℕ)) : 0 ≤ d i := by
    cases i with
    | inl u => exact mul_nonneg hw.2.1.le (Real.exp_pos _).le
    | inr kj =>
        simp only [d]
        split_ifs <;> positivity
  have hbd (i : Unit ⊕ (ℕ × ℕ)) : d i ≤ b i ^ 2 / ρ := by
    cases i with
    | inl u =>
        rcases u with ⟨⟩
        have hexp : ρ * z.1 ≤ Real.exp (ρ * z.1) := by
          have h := Real.add_one_le_exp (ρ * z.1)
          linarith
        apply (le_div_iff₀ hρ).2
        calc
          d (.inl ()) * ρ = (ρ * z.1) * Real.exp (ρ * z.1) := by
            dsimp only [d]
            ring
          _ ≤ Real.exp (ρ * z.1) * Real.exp (ρ * z.1) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ = b (.inl ()) ^ 2 := by
            dsimp only [b]
            ring
    | inr kj =>
        by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
        · rw [show b (.inr kj) = (Bmass kj).toReal by simp [b, hkj],
            show d (.inr kj) = (Dmass kj).toReal by simp [d, hkj]]
          exact (hinner kj hkj).2
        · simp [b, d, hkj]
  have hBm : windowDenominatorMass ρ L K z w =
      ∑' i : Unit ⊕ (ℕ × ℕ), ENNReal.ofReal (b i) := by
    change ENNReal.ofReal (Real.exp (ρ * z.1)) +
      (∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then Bmass kj else 0) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, b]
    congr 1
    apply tsum_congr
    intro kj
    by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
    · rw [ite_eq_left hkj, ite_eq_left hkj]
      exact (ENNReal.ofReal_toReal (hfinB kj hkj)).symm
    · simp [hkj]
  have hDm : windowCorrectionMass ρ L K z w =
      ∑' i : Unit ⊕ (ℕ × ℕ), ENNReal.ofReal (d i) := by
    change ENNReal.ofReal (z.1 * Real.exp (ρ * z.1)) +
      (∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then Dmass kj else 0) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, d]
    congr 1
    apply tsum_congr
    intro kj
    by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
    · rw [ite_eq_left hkj, ite_eq_left hkj]
      exact (ENNReal.ofReal_toReal (hinner kj hkj).1).symm
    · simp [hkj]
  have hbs : Summable b := by
    have hsum : (∑' i : Unit ⊕ (ℕ × ℕ), ENNReal.ofReal (b i)) ≠ ⊤ := by
      rw [← hBm]
      exact hw.2.2.2.2
    have h := ENNReal.summable_toReal hsum
    convert h using 1
    ext i
    exact (ENNReal.toReal_ofReal (hb i)).symm
  have hseries := binaryReverseExit_summable_and_tsum_le_sq_div b d ρ hρ hb hd hbd hbs
  have hBreal : windowDenominator ρ L K z w = ∑' i : Unit ⊕ (ℕ × ℕ), b i := by
    change (windowDenominatorMass ρ L K z w).toReal = _
    rw [hBm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hb i)
  have hDreal : windowCorrection ρ L K z w = ∑' i : Unit ⊕ (ℕ × ℕ), d i := by
    change (windowCorrectionMass ρ L K z w).toReal = _
    rw [hDm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hd i)
  rw [hBreal, hDreal]
  exact hseries.2

private theorem binaryReverseExit_ratio_error_algebra (A B D L ρ : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hB : 0 < B) (hD0 : 0 ≤ D) (hDle : D ≤ B ^ 2 / ρ) (hL : 0 < L) (hρ : 0 < ρ) :
    |A / (B + D / L) - A / B| ≤ 1 / (ρ * L) := by
  have hden : 0 < B + D / L := by positivity
  have hf_le : A / (B + D / L) ≤ A / B := by
    apply div_le_div_of_nonneg_left hA0 hB
    exact le_add_of_nonneg_right (div_nonneg hD0 hL.le)
  rw [abs_of_nonpos (sub_nonpos.mpr hf_le)]
  have hexpand : A / B - A / (B + D / L) =
      A * (D / L) / (B * (B + D / L)) := by
    field_simp [hB.ne', hden.ne']
    ring
  rw [neg_sub, hexpand]
  apply (div_le_div_iff₀ (mul_pos hB hden) (mul_pos hρ hL)).2
  field_simp [hL.ne', hρ.ne']
  have hDle' : ρ * D ≤ B ^ 2 := by
    have h := (le_div_iff₀ hρ).mp hDle
    simpa [mul_comm] using h
  nlinarith [mul_le_mul_of_nonneg_left hDle' (mul_nonneg hA0 hL.le),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hL.le) (sq_nonneg B),
    mul_nonneg hB.le hD0]
/-- The two actual ratios differ by at most `1/(ρL)` on the source domain. -/
theorem windowRatioError_le (ρ : ℝ) (hρ : 0 < ρ) (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData)
    (hw : windowDataOK ρ κ L K f z w) :
    |windowFiniteRatio ρ κ L K f z w -
      windowInfiniteRatio ρ κ L K f z w| ≤ 1 / (ρ * L) := by

  let Bm := windowDenominatorMass ρ L K z w
  let A := windowNumerator ρ κ L K f z w
  let B := windowDenominator ρ L K z w
  let D := windowCorrection ρ L K z w
  have hBm0 : Bm ≠ 0 := by
    apply ne_of_gt
    calc
      0 < ENNReal.ofReal (Real.exp (ρ * z.1)) :=
        ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      _ ≤ Bm := by
        unfold Bm windowDenominatorMass
        exact le_add_right le_rfl
  have hB : 0 < B := ENNReal.toReal_pos hBm0 hw.2.2.2.2
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hw0 : windowDataOK ρ none L K 0 z w := by
    refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_, hw.2.2.2.2⟩
    simp [windowNumeratorMass]
  have hDle : D ≤ B ^ 2 / ρ := windowCorrection_le ρ L K z w hρ hw0
  have hA := windowNumerator_mem_Icc ρ κ L K f z w
  rw [windowFiniteRatio, windowInfiniteRatio, ite_eq_left hw, ite_eq_left hw]
  exact binaryReverseExit_ratio_error_algebra A B D L ρ hA.1 hA.2 hB hD0 hDle hL hρ

private theorem windowFunctionalError_le_of_domain (ρ : ℝ) (hρ : 0 < ρ)
    (μ : Measure CriticalReverseWindowData) [IsProbabilityMeasure μ] (κ : Option ℝ) (L : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) :
    |∫ w, windowFiniteRatio ρ κ L K f z w ∂μ -
      ∫ w, windowInfiniteRatio ρ κ L K f z w ∂μ| ≤ 1 / (ρ * L) := by
  have hbound (w : CriticalReverseWindowData) :
      |windowFiniteRatio ρ κ L K f z w| ≤ 1 ∧
        |windowInfiniteRatio ρ κ L K f z w| ≤ 1 := by
    by_cases hw : windowDataOK ρ κ L K f z w
    swap
    · simp [windowFiniteRatio, windowInfiniteRatio, hw]
    have hBmass : ENNReal.ofReal (Real.exp (ρ * z.1)) ≤
        windowDenominatorMass ρ L K z w := by
      unfold windowDenominatorMass
      exact le_add_right le_rfl
    have hBexp : Real.exp (ρ * z.1) ≤
        windowDenominator ρ L K z w := by
      have h := ENNReal.toReal_mono hw.2.2.2.2 hBmass
      simpa only [windowDenominator,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
    have hexp : 1 ≤ Real.exp (ρ * z.1) :=
      Real.one_le_exp (mul_nonneg hρ.le hz.1.le)
    have hB : 1 ≤ windowDenominator ρ L K z w := hexp.trans hBexp
    have hD : 0 ≤ windowCorrection ρ L K z w / L :=
      div_nonneg ENNReal.toReal_nonneg hL.le
    have hA := windowNumerator_mem_Icc ρ κ L K f z w
    rw [windowFiniteRatio, windowInfiniteRatio, ite_eq_left hw, ite_eq_left hw]
    constructor
    · rw [abs_of_nonneg (div_nonneg hA.1 (by linarith))]
      exact (div_le_one (by linarith)).2 (by linarith [hA.2])
    · rw [abs_of_nonneg (div_nonneg hA.1 (by linarith))]
      exact (div_le_one (by linarith)).2 (by linarith [hA.2])
  have hFi : Integrable (windowFiniteRatio ρ κ L K f z) μ := by
    apply Integrable.of_bound
      ((measurable_finiteRatio ρ κ L K f hf).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      simpa only [Real.norm_eq_abs, Function.comp_apply,
        Function.uncurry_apply_pair, id_eq] using (hbound w).1
  have hIi : Integrable (windowInfiniteRatio ρ κ L K f z) μ := by
    apply Integrable.of_bound
      ((measurable_infiniteRatio ρ κ L K f hf).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      simpa only [Real.norm_eq_abs, Function.comp_apply,
        Function.uncurry_apply_pair, id_eq] using (hbound w).2
  change |∫ w, windowFiniteRatio ρ κ L K f z w ∂μ -
    ∫ w, windowInfiniteRatio ρ κ L K f z w ∂μ| ≤ _
  rw [← integral_sub hFi hIi]
  calc
    |∫ w, (windowFiniteRatio ρ κ L K f z w -
        windowInfiniteRatio ρ κ L K f z w) ∂μ| =
        ‖∫ w, (windowFiniteRatio ρ κ L K f z w -
          windowInfiniteRatio ρ κ L K f z w) ∂μ‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ (1 / (ρ * L)) * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      exact ae_of_all _ fun w => by
        by_cases hw : windowDataOK ρ κ L K f z w
        · simpa only [Real.norm_eq_abs] using
            windowRatioError_le ρ hρ κ L hL K f z w hw
        · simp only [windowFiniteRatio, windowInfiniteRatio, hw,
            ↓reduceIte, sub_self, abs_zero, Real.norm_eq_abs]
          positivity
    _ = 1 / (ρ * L) := by rw [probReal_univ, mul_one]

/-- The same bound holds at every observation by the zero fallback outside the guard. -/
theorem windowFunctionalError_le (ρ : ℝ) (hρ : 0 < ρ)
    (μ : Measure CriticalReverseWindowData) [IsProbabilityMeasure μ] (κ : Option ℝ) (L : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) :
    |∫ w, windowFiniteRatio ρ κ L K f z w ∂μ -
      ∫ w, windowInfiniteRatio ρ κ L K f z w ∂μ| ≤ 1 / (ρ * L) := by
  by_cases hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j
  · exact windowFunctionalError_le_of_domain ρ hρ μ κ L hL K f hf z hz
  · have hw (w : CriticalReverseWindowData) : ¬windowDataOK ρ κ L K f z w :=
      fun h => hz ⟨h.2.1, h.2.2.1⟩
    simp only [windowFiniteRatio, windowInfiniteRatio, hw, ↓reduceIte,
      integral_zero, sub_self, abs_zero]
    positivity

end BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow
