/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowData
import all BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Measurability of critical binary reverse-window ratios

Measurable weighted exit masses and goodness predicates, with measurable ratios.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

local instance : MeasurableSpace (List ℕ) := ⊤

open scoped Classical in
/-- The source goodness test for a path entering through child `selected` at retained edge `i`.
The child itself is excluded and all inactive reproduction coordinates are ignored. -/
private abbrev criticalReverseWindowGoodEdge (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData)
    (selected : ℕ) (i : Fin K) : Prop :=
  let k := d.1 - (i.val + 1)
  let r := (d.2.2 k).1
  (∑ j ∈ Finset.univ.filter
      (fun j : Fin r.1 => (j : ℕ) + 1 ≠ selected),
      (1 + Real.exp (criticalBinaryTilt * active r j))) ≤
    Real.exp (Real.log κ + criticalBinaryTilt * (z.2 i - z.1) / 2)

/-- The marked path is good on the retained suffix beginning at reverse index `i`. -/
private abbrev criticalReverseWindowGoodFrom (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) (i : ℕ) : Prop :=
  ∀ j : Fin K, i ≤ j.val → criticalReverseWindowGoodEdge κ K z d
    (d.2.1 (d.1 - (j.val + 1))) j

/-- The marked atom is included when every retained edge of its path is good. -/
private abbrev criticalReverseWindowRootGood (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData) : Prop :=
  criticalReverseWindowGoodFrom κ K z d 0

/-- At a sibling's birth edge, exclude that sibling and include the marked child; then test the
remaining marked suffix. -/
private abbrev criticalReverseWindowSiblingGood (κ : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  (∀ j : Fin K, j.val = d.1 - (kj.1 + 1) →
    criticalReverseWindowGoodEdge κ K z d kj.2 j) ∧
    criticalReverseWindowGoodFrom κ K z d (d.1 - (kj.1 + 1) + 1)

open scoped Classical in
/-- The source numerator mass, using full or window-good exit atoms at absolute coordinates. -/
private abbrev criticalReverseWindowNumeratorMass (κ : Option ℝ) (L : ℝ) (K : ℕ)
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
private abbrev criticalReverseWindowNumerator (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalReverseWindowNumeratorMass κ L K f z w = ⊤ then 0
  else Real.exp (-(criticalReverseWindowNumeratorMass κ L K f z w).toReal)

open scoped Classical in
/-- The denominator mass `B`: the marked atom and full nonkilled sibling exit atoms. -/
private abbrev criticalReverseWindowDenominatorMass (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (criticalBinaryTilt * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

open scoped Classical in
/-- The correction mass `D`, including `T exp(ρT)` and full sibling exits. -/
private abbrev criticalReverseWindowCorrectionMass (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ≥0∞ :=
  ENNReal.ofReal (z.1 * Real.exp (criticalBinaryTilt * z.1)) +
    ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then
      ∫⁻ y, ENNReal.ofReal (y * Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
    else 0

/-- The source domain where the observation, numerator and denominator are finite. -/
private abbrev criticalReverseWindowDataOK (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : Prop :=
  0 < L ∧ 0 < z.1 ∧ (∀ j, 0 ≤ z.2 j) ∧
    criticalReverseWindowNumeratorMass κ L K f z w ≠ ⊤ ∧
    criticalReverseWindowDenominatorMass L K z w ≠ ⊤

/-- The finite denominator `B`, used only behind the finiteness guard. -/
private abbrev criticalReverseWindowDenominator (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (criticalReverseWindowDenominatorMass L K z w).toReal

/-- The finite correction `D`, used only behind the finiteness guard. -/
private abbrev criticalReverseWindowCorrection (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  (criticalReverseWindowCorrectionMass L K z w).toReal

open scoped Classical in
/-- The finite-level ratio `A / (B + D/L)`. -/
private abbrev criticalFiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalReverseWindowDataOK κ L K f z w then
    criticalReverseWindowNumerator κ L K f z w /
      (criticalReverseWindowDenominator L K z w +
        criticalReverseWindowCorrection L K z w / L)
  else 0

open scoped Classical in
/-- The infinite-level ratio `A/B`, at its current absolute barrier. -/
private abbrev criticalInfiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) : ℝ :=
  if criticalReverseWindowDataOK κ L K f z w then
    criticalReverseWindowNumerator κ L K f z w /
      criticalReverseWindowDenominator L K z w
  else 0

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

private abbrev CriticalReverseWindowInput (K : ℕ) :=
  (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData

private theorem binaryReverseExit_measurableSet_goodEdge (κ : ℝ) (K : ℕ)
    (selected : CriticalReverseWindowInput K → ℕ) (hselected : Measurable selected)
    (i : Fin K) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      criticalReverseWindowGoodEdge κ K p.1 p.2.1 (selected p) i} := by
  have hr : Measurable (fun p : CriticalReverseWindowInput K =>
      (p.2.1.2.2 (p.2.1.1 - (i.val + 1))).1) := by
    apply measurable_fst.comp
    apply binaryReverseExit_measurable_eval
      (g := fun p : CriticalReverseWindowInput K => p.2.1.1 - (i.val + 1))
      (f := fun p k => p.2.1.2.2 k) (by fun_prop)
    intro k
    fun_prop
  unfold criticalReverseWindowGoodEdge
  dsimp only
  apply measurableSet_le
  · simp only [Finset.sum_filter]
    exact (measurable_activeSum_excluding (fun y => 1 + Real.exp (criticalBinaryTilt * y))
      (by fun_prop)).comp (hr.prodMk hselected)
  · fun_prop

private theorem binaryReverseExit_measurableSet_goodFrom (κ : ℝ) (K : ℕ)
    (start : CriticalReverseWindowInput K → ℕ) (hstart : Measurable start) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      criticalReverseWindowGoodFrom κ K p.1 p.2.1 (start p)} := by
  rw [show {p : CriticalReverseWindowInput K |
      criticalReverseWindowGoodFrom κ K p.1 p.2.1 (start p)} =
      ⋂ j : Fin K, {p | start p ≤ j.val}ᶜ ∪
        {p | criticalReverseWindowGoodEdge κ K p.1 p.2.1
          (p.2.1.2.1 (p.2.1.1 - (j.val + 1))) j} by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      criticalReverseWindowGoodFrom, imp_iff_not_or]]
  apply MeasurableSet.iInter
  intro j
  apply (measurableSet_le hstart measurable_const).compl.union
  apply binaryReverseExit_measurableSet_goodEdge
  apply binaryReverseExit_measurable_eval
    (g := fun p : CriticalReverseWindowInput K => p.2.1.1 - (j.val + 1))
    (f := fun p k => p.2.1.2.1 k) (by fun_prop)
  intro k
  fun_prop

private theorem binaryReverseExit_measurableSet_siblingGood (κ : ℝ) (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      criticalReverseWindowSiblingGood κ K p.1 p.2.1 kj} := by
  rw [show {p : CriticalReverseWindowInput K |
      criticalReverseWindowSiblingGood κ K p.1 p.2.1 kj} =
      (⋂ j : Fin K, {p | j.val = p.2.1.1 - (kj.1 + 1)}ᶜ ∪
        {p | criticalReverseWindowGoodEdge κ K p.1 p.2.1 kj.2 j}) ∩
        {p | criticalReverseWindowGoodFrom κ K p.1 p.2.1 (p.2.1.1 - (kj.1 + 1) + 1)} by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_inter_iff, criticalReverseWindowSiblingGood, imp_iff_not_or]]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro j
    exact (measurableSet_eq_fun measurable_const (by fun_prop)).compl.union
      (binaryReverseExit_measurableSet_goodEdge κ K _ measurable_const j)
  · exact binaryReverseExit_measurableSet_goodFrom κ K _ (by fun_prop)

private theorem nonkilledGoodOvershoot_eq_sum (κ L x : ℝ) (ω : ReproductionField) :
    nonkilledHighBarrierGoodOvershootMeasure κ L x ω =
      Measure.sum fun n : ℕ =>
        ∑ u ∈ (generation (tree ω) n).filter (fun u =>
          ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt) x ω u),
          Measure.dirac (position x ω u - L) := by
  classical
  unfold nonkilledHighBarrierGoodOvershootMeasure nonkilledHighBarrierGoodExitAddressMeasure
  rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
  apply Finset.sum_congr rfl
  intro u hu
  exact Measure.map_dirac' (measurable_of_countable _) u

private theorem measurable_nonkilledGoodOvershoot (κ L : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledHighBarrierGoodOvershootMeasure κ L p.1 p.2 A) := by
  classical
  have hdirac (u : Address) : Measurable (fun p : ℝ × ReproductionField =>
      Measure.dirac (position p.1 p.2 u - L) A) := by
    simp only [Measure.dirac_apply' _ hA]
    exact (Measurable.indicator measurable_const hA).comp
      ((CriticalProgenyMoments.measurable_position_joint u).sub_const L)
  have hmem (n : ℕ) (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ (generation (tree p.2) n).filter (fun u =>
        ((∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u) ∧
        GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          p.1 p.2 u)} := by
    have hgen : MeasurableSet {p : ℝ × ReproductionField |
        u ∈ generation (tree p.2) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
    rw [show {p : ℝ × ReproductionField |
        u ∈ (generation (tree p.2) n).filter (fun u =>
          ((∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
            p.1 p.2 u)} =
        {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} ∩ {p |
          (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧
            L < position p.1 p.2 u} ∩
        {p | GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          p.1 p.2 u} by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Set.mem_inter_iff, and_assoc]]
    exact (hgen.inter (measurableSet_upperIic_nonkilled L u)).inter
      (measurableSet_goodSiblingPath criticalBinaryTilt
        (L + 2 * Real.log κ / criticalBinaryTilt) u)
  simp_rw [nonkilledGoodOvershoot_eq_sum]
  simp only [Measure.sum_apply _ hA, Measure.finsetSum_apply]
  convert Measurable.tsum (L := SummationFilter.unconditional _) fun n =>
    Measurable.tsum (L := SummationFilter.unconditional _) fun u =>
    (hdirac u).indicator (hmem n u) using 1
  funext p
  apply tsum_congr
  intro n
  exact sum_eq_tsum_indicator _ _

private theorem measurable_nonkilledGoodOvershoot_measure (κ L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledHighBarrierGoodOvershootMeasure κ L p.1 p.2) := by
  exact Measure.measurable_of_measurable_coe _ fun _ hA =>
    measurable_nonkilledGoodOvershoot κ L hA

private theorem measurable_nonkilledGoodIntegral_window (κ L : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (kj : ℕ × ℕ) :
    Measurable (fun w : CriticalReverseWindowData =>
      ∫⁻ y, ENNReal.ofReal (f y)
        ∂nonkilledHighBarrierGoodOvershootMeasure κ L (w.2.2 kj) (w.2.1 kj)) := by
  have hp : Measurable (fun w : CriticalReverseWindowData => (w.2.2 kj, w.2.1 kj)) :=
    ((measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_pi_apply kj).comp (measurable_fst.comp measurable_snd))
  exact Measure.measurable_lintegral (by fun_prop) |>.comp
    (measurable_nonkilledGoodOvershoot_measure κ L) |>.comp hp

private theorem binaryReverseExit_measurable_weightedSiblingSum (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      ∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K p.2.1 kj then
        ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure
          L (p.2.2.2 kj) (p.2.2.1 kj)
      else 0) := by
  exact Measurable.tsum fun kj =>
    Measurable.ite ((binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage
      (measurable_fst.comp measurable_snd))
      ((measurable_nonkilled_integral_window L f hf kj).comp measurable_snd) measurable_const

private theorem binaryReverseExit_measurable_denominatorMass (L : ℝ) (K : ℕ) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      criticalReverseWindowDenominatorMass L K p.1 p.2) :=
  Measurable.add (by fun_prop) (binaryReverseExit_measurable_weightedSiblingSum L K _ (by fun_prop))

private theorem binaryReverseExit_measurable_correctionMass (L : ℝ) (K : ℕ) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      criticalReverseWindowCorrectionMass L K p.1 p.2) :=
  Measurable.add (by fun_prop) (binaryReverseExit_measurable_weightedSiblingSum L K _ (by fun_prop))

private theorem binaryReverseExit_measurable_numeratorMass (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      criticalReverseWindowNumeratorMass κ L K f p.1 p.2) := by
  cases κ with
  | none =>
      exact Measurable.add (by fun_prop) (binaryReverseExit_measurable_weightedSiblingSum L K f hf)
  | some κ =>
      unfold criticalReverseWindowNumeratorMass
      apply Measurable.add
      · exact Measurable.ite (binaryReverseExit_measurableSet_goodFrom κ K (fun _ => 0) measurable_const)
          (by fun_prop) measurable_const
      · apply Measurable.tsum
        intro kj
        exact Measurable.ite
          ((binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage
            (measurable_fst.comp measurable_snd))
          (Measurable.ite (binaryReverseExit_measurableSet_siblingGood κ K kj)
            ((measurable_nonkilledGoodIntegral_window κ L f hf kj).comp measurable_snd)
            measurable_const)
          measurable_const

private theorem binaryReverseExit_measurableSet_dataOK (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurableSet {p : CriticalReverseWindowInput K |
      criticalReverseWindowDataOK κ L K f p.1 p.2} := by
  rw [show {p : CriticalReverseWindowInput K | criticalReverseWindowDataOK κ L K f p.1 p.2} =
      {p | 0 < L} ∩ {p | 0 < p.1.1} ∩ (⋂ j : Fin K, {p | 0 ≤ p.1.2 j}) ∩
      ({p | criticalReverseWindowNumeratorMass κ L K f p.1 p.2 = ⊤}ᶜ ∩
        {p | criticalReverseWindowDenominatorMass L K p.1 p.2 = ⊤}ᶜ) by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      criticalReverseWindowDataOK, and_assoc]]
  exact (((MeasurableSet.const _).inter (measurableSet_lt measurable_const (by fun_prop))).inter
    (MeasurableSet.iInter fun j => measurableSet_le measurable_const (by fun_prop))).inter
    ((measurableSet_eq_fun (binaryReverseExit_measurable_numeratorMass κ L K f hf)
      measurable_const).compl.inter
      (measurableSet_eq_fun (binaryReverseExit_measurable_denominatorMass L K) measurable_const).compl)

private theorem binaryReverseExit_measurable_numerator (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : CriticalReverseWindowInput K =>
      criticalReverseWindowNumerator κ L K f p.1 p.2) := by
  unfold criticalReverseWindowNumerator
  have hm := binaryReverseExit_measurable_numeratorMass κ L K f hf
  exact Measurable.ite ((measurableSet_singleton ⊤).preimage hm)
    measurable_const (Real.measurable_exp.comp (ENNReal.measurable_toReal.comp hm).neg)

private theorem binaryReverseExit_measurable_finiteRatio (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (criticalFiniteWindowRatio κ L K f)) := by
  apply Measurable.ite (binaryReverseExit_measurableSet_dataOK κ L K f hf) _ measurable_const
  exact (binaryReverseExit_measurable_numerator κ L K f hf).div
    ((ENNReal.measurable_toReal.comp (binaryReverseExit_measurable_denominatorMass L K)).add
      ((ENNReal.measurable_toReal.comp (binaryReverseExit_measurable_correctionMass L K)).div_const L))

private theorem binaryReverseExit_measurable_infiniteRatio (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (criticalInfiniteWindowRatio κ L K f)) := by
  apply Measurable.ite (binaryReverseExit_measurableSet_dataOK κ L K f hf) _ measurable_const
  exact (binaryReverseExit_measurable_numerator κ L K f hf).div
    (ENNReal.measurable_toReal.comp (binaryReverseExit_measurable_denominatorMass L K))

/-- Finite-level ratio measurability in the retained data. -/
private theorem measurable_criticalFiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalFiniteWindowRatio κ L K f z) :=
  (binaryReverseExit_measurable_finiteRatio κ L K f hf).comp (measurable_const.prodMk measurable_id)

/-- Infinite-level ratio measurability in the retained data. -/
private theorem measurable_criticalInfiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalInfiniteWindowRatio κ L K f z) :=
  (binaryReverseExit_measurable_infiniteRatio κ L K f hf).comp (measurable_const.prodMk measurable_id)

end BGW.BranchingRandomWalk
