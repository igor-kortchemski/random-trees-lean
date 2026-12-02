/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxDensity
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMass
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Upper-line measurability of the finite-barrier transforms

The full and good overshoot transforms depend only on the first-upper-line observation, so the
stopped density inverts them; under the positive marked law the renewal masses are finite and
the spine exit keeps the exponential mass at least one. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

/-- The numerator overshoot measure: full for `none`, good at level `c` for `some c`. -/
private def numMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) (ω : ReproductionField) :
  Measure ℝ :=
  match κ with
  | none => highBarrierOvershootMeasure L x ω
  | some c => criticalDaryHighBarrierGoodOvershootMeasure _d₀ _hd₀ c L x ω

/-- The numerator Laplace value. -/
private def numValue (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) (f : ℝ → ℝ) (ω :
  ReproductionField) : ℝ :=
  laplaceValueOfMeasure (numMeasure _d₀ _hd₀ κ L x ω) f

/-- The goodness filter of the numerator measure. -/
private def numGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) (ω : ReproductionField) (u :
  Address) : Prop :=
  match κ with
  | none => True
  | some c => GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log c /
    (sharedShiftCriticalTilt _d₀)) x ω u

private theorem lintegral_numMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) (ω :
  ReproductionField)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂numMeasure _d₀ _hd₀ κ L x ω =
      ∑' u, if criticalUpperExit L x ω u then
        (if numGood _d₀ _hd₀ κ L x ω u then g (position x ω u - L) else 0) else 0 := by
  cases κ with
  | none =>
    rw [numMeasure, lintegral_overshoot_eq_tsum _d₀ _hd₀]
    refine tsum_congr fun u => ?_
    simp [numGood]
  | some c =>
    exact lintegral_goodOvershoot_eq_tsum _d₀ _hd₀ c L x ω g

/-! ## Reconstruction from the first upper line -/

/-- Reconstruct a field from upper-line observations, with empty litters where hidden. -/
private def recField (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (o : Address → CriticalObservedReproduction) :
  ReproductionField :=
  fun v => match o v with
    | Sum.inl r => r
    | Sum.inr _ => (0, fun _ => 0)

private theorem measurable_recField (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : Measurable (recField _d₀ _hd₀) :=
  by
  refine Measurable.of_eval fun v => ?_
  have h : Measurable (fun r : CriticalObservedReproduction => match r with
      | Sum.inl r => r
      | Sum.inr _ => ((0 : ℕ), fun _ : ℕ => (0 : ℝ))) := by
    apply measurable_fun_sum
    · exact measurable_id
    · exact measurable_const
  exact h.comp (measurable_pi_apply v)

private theorem present_iff_of_restrict (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {ω ξ : ReproductionField} {u :
  Address}
    (h : ∀ k < u.length, ξ (u.take k) = restrictActive (ω (u.take k))) :
    Present (tree ξ) u ↔ Present (tree ω) u := by
  induction u generalizing ω ξ with
  | nil => simp
  | cons j u ih =>
    have h0 : ξ [] = restrictActive (ω []) := h 0 (by simp)
    have hc : (ξ []).1 = (ω []).1 := by rw [h0]; rfl
    simp only [present_cons, degree_tree, hc]
    by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
    · rw [child_tree_eq ξ ⟨hj.1, by rw [hc]; exact hj.2⟩, child_tree_eq ω hj]
      have h' : ∀ k < u.length,
          (subfield ξ j) (u.take k) = restrictActive ((subfield ω j) (u.take k)) :=
        fun k hk => h (k + 1) (by simp; omega)
      rw [ih h']
    · constructor
      · rintro ⟨h1, h2, -⟩
        exact absurd ⟨h1, h2⟩ hj
      · rintro ⟨h1, h2, -⟩
        exact absurd ⟨h1, h2⟩ hj

private theorem position_take_eq_of_restrict (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {ω ξ : ReproductionField}
  {u :
  Address}
    (x : ℝ) (h : ∀ k < u.length, ξ (u.take k) = restrictActive (ω (u.take k)))
    (hu : Present (tree ω) u) :
    ∀ k ≤ u.length, position x ξ (u.take k) = position x ω (u.take k) := by
  induction u generalizing ω ξ x with
  | nil =>
    intro k _
    simp
  | cons j u ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have h0 : ξ [] = restrictActive (ω []) := h 0 (by simp)
      have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨hu.1, by simpa only [degree_tree] using hu.2.1⟩
      have hdisp : (ξ []).2 (j - 1) = (ω []).2 (j - 1) := by
        rw [h0, restrictActive_displacement, ite_eq_left (by omega)]
      have h' : ∀ k < u.length,
          (subfield ξ j) (u.take k) = restrictActive ((subfield ω j) (u.take k)) :=
        fun k hk => h (k + 1) (by simp; omega)
      have hu' : Present (tree (subfield ω j)) u := by
        have := hu.2.2
        rwa [child_tree_eq ω hj] at this
      simp only [List.take_succ_cons, position_cons, hdisp]
      exact ih (x + (ω []).2 (j - 1)) h' hu' k (by simpa using hk)

private theorem goodSiblingPath_iff_of_restrict (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {ω ξ : ReproductionField}
  {u : Address}
    (L' x : ℝ) (h : ∀ k < u.length, ξ (u.take k) = restrictActive (ω (u.take k)))
    (hu : Present (tree ω) u) :
    GoodSiblingPath (sharedShiftCriticalTilt _d₀) L' x ξ u ↔ GoodSiblingPath
      (sharedShiftCriticalTilt _d₀) L' x ω u := by
  rw [goodSiblingPath_iff _d₀ _hd₀, goodSiblingPath_iff _d₀ _hd₀]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [h k hk, windowSiblingWeight_restrictActive _d₀ _hd₀, position_take_eq_of_restrict _d₀ _hd₀ x
    h hu
    k hk.le]

private theorem present_take (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {T : Tree} {u : Address} (hu : Present T u)
  (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k => exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem rec_eq_of_upperExit (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {ω : ReproductionField} {u
  :
  Address}
    (hu : criticalUpperExit L x ω u) :
    ∀ k < u.length, recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω) (u.take k) =
      restrictActive (ω (u.take k)) := by
  intro k hk
  have hobs : Present (tree ω) (u.take k) ∧
      ∀ k' ≤ (u.take k).length, position x ω ((u.take k).take k') ≤ L := by
    refine ⟨present_take _d₀ _hd₀ hu.1 k, fun k' hk' => ?_⟩
    rw [List.length_take] at hk'
    rw [List.take_take, min_eq_left (by omega)]
    exact (hu.2.1 k' (by omega)).2
  have hc : (Present (tree ω) (u.take k) ∧
      ∀ k' ≤ (u.take k).length, position x ω ((u.take k).take k') ≤ L) = True := eq_true hobs
  simp only [recField, criticalUpperLineRestriction, hc, ↓reduceIte]

private theorem rec_eq_of_rec_upperExit (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {ω : ReproductionField}
  {u : Address}
    (hu : criticalUpperExit L x (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)) u) :
    ∀ k < u.length, recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω) (u.take k) =
      restrictActive (ω (u.take k)) := by
  intro k hk
  have hpres : Present (tree (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)))
      (u.take k ++ [u[k]]) := by
    have := present_take _d₀ _hd₀ hu.1 (k + 1)
    rwa [List.take_add_one, List.getElem?_eq_getElem hk] at this
  have hchild := (present_append_singleton _d₀ _hd₀ (present_take _d₀ _hd₀ hu.1 k)).mp hpres
  by_cases hobs : Present (tree ω) (u.take k) ∧
      ∀ k' ≤ (u.take k).length, position x ω ((u.take k).take k') ≤ L
  · have hc : (Present (tree ω) (u.take k) ∧
        ∀ k' ≤ (u.take k).length, position x ω ((u.take k).take k') ≤ L) = True := eq_true hobs
    simp only [recField, criticalUpperLineRestriction, hc, ↓reduceIte]
  · exfalso
    have hc : (Present (tree ω) (u.take k) ∧
        ∀ k' ≤ (u.take k).length, position x ω ((u.take k).take k') ≤ L) = False :=
      eq_false hobs
    have hz : (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω) (u.take k)).1 = 0 := by
      simp only [recField, criticalUpperLineRestriction, hc, ↓reduceIte]
    omega

private theorem upperExit_rec_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (ω : ReproductionField) (u :
  Address) :
    criticalUpperExit L x (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)) u ↔
      criticalUpperExit L x ω u := by
  constructor
  · intro hu
    have h := rec_eq_of_rec_upperExit _d₀ _hd₀ hu
    have hp := (present_iff_of_restrict _d₀ _hd₀ h).mp hu.1
    have hpos := position_take_eq_of_restrict _d₀ _hd₀ x h hp
    refine ⟨hp, fun k hk => ?_, ?_⟩
    · rw [← hpos k hk.le]
      exact hu.2.1 k hk
    · rw [← List.take_length (l := u), ← hpos u.length le_rfl, List.take_length]
      exact hu.2.2
  · intro hu
    have h := rec_eq_of_upperExit _d₀ _hd₀ hu
    have hpos := position_take_eq_of_restrict _d₀ _hd₀ x h hu.1
    refine ⟨(present_iff_of_restrict _d₀ _hd₀ h).mpr hu.1, fun k hk => ?_, ?_⟩
    · rw [hpos k hk.le]
      exact hu.2.1 k hk
    · rw [← List.take_length (l := u), hpos u.length le_rfl, List.take_length]
      exact hu.2.2

/-- Each numerator exit term is a function of the upper-line observation. -/
private theorem exitTerm_rec (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) (g : ℝ → ℝ≥0∞) (ω :
  ReproductionField)
    (u : Address) :
    (if criticalUpperExit L x (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)) u then
      (if numGood _d₀ _hd₀ κ L x (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)) u then
        g (position x (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)) u - L) else 0) else
          0)
          =
    (if criticalUpperExit L x ω u then
      (if numGood _d₀ _hd₀ κ L x ω u then g (position x ω u - L) else 0) else 0) := by
  by_cases hu : criticalUpperExit L x ω u
  · have h := rec_eq_of_upperExit _d₀ _hd₀ hu
    have hpos : position x (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)) u =
        position x ω u := by
      rw [← List.take_length (l := u), position_take_eq_of_restrict _d₀ _hd₀ x h hu.1 u.length
        le_rfl]
    have hgood : numGood _d₀ _hd₀ κ L x (recField _d₀ _hd₀ (criticalUpperLineRestriction L x ω)) u ↔
        numGood _d₀ _hd₀ κ L x ω u := by
      cases κ with
      | none => exact Iff.rfl
      | some c => exact goodSiblingPath_iff_of_restrict _d₀ _hd₀ _ x h hu.1
    rw [ite_eq_left ((upperExit_rec_iff _d₀ _hd₀ L x ω u).mpr hu), ite_eq_left hu, hpos]
    exact if_congr hgood rfl rfl
  · rw [ite_eq_right (fun h => hu ((upperExit_rec_iff _d₀ _hd₀ L x ω u).mp h)), ite_eq_right hu]

/-! ## Measurability -/

private theorem measurableSet_upperExit (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (u : Address) :
    MeasurableSet {ω : ReproductionField | criticalUpperExit L x ω u} := by
  have h1 : MeasurableSet {ω : ReproductionField | Present (tree ω) u} := by
    have h := (MeasurableSet.of_discrete (s := {s : Finset Address | u ∈ s})).preimage
      ((measurable_generation u.length).comp measurable_tree)
    convert h using 1
    ext ω
    simp [mem_generation]
  have h2 (k : Fin u.length) : MeasurableSet
      {ω : ReproductionField | position x ω (u.take k.val) ∈ Set.Icc 0 L} :=
    measurable_position x (u.take k.val) measurableSet_Icc
  have h3 : MeasurableSet {ω : ReproductionField | L < position x ω u} :=
    measurable_position x u measurableSet_Ioi
  have h : {ω : ReproductionField | criticalUpperExit L x ω u} =
      {ω | Present (tree ω) u} ∩ (⋂ k : Fin u.length,
        {ω | position x ω (u.take k.val) ∈ Set.Icc 0 L}) ∩ {ω | L < position x ω u} := by
    ext ω
    simp only [criticalUpperExit, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Fin.forall_iff, and_assoc]
  rw [h]
  exact (h1.inter (MeasurableSet.iInter h2)).inter h3

private theorem measurableSet_numGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) (u :
  Address) :
    MeasurableSet {ω : ReproductionField | numGood _d₀ _hd₀ κ L x ω u} := by
  cases κ with
  | none => exact MeasurableSet.univ
  | some c =>
    have h : {ω : ReproductionField | numGood _d₀ _hd₀ (some c) L x ω u} =
        ⋂ k : Fin u.length, {ω | windowSiblingWeight _d₀ _hd₀ (ω (u.take k.val)) (u.get k) ≤
          Real.exp (sharedShiftCriticalTilt _d₀ * (L + 2 * Real.log c / (sharedShiftCriticalTilt
            _d₀)
            -
            position x ω (u.take k.val)) / 2)} := by
      ext ω
      simp only [numGood, Set.mem_ofPred_eq, Set.mem_iInter]
      rfl
    rw [h]
    exact MeasurableSet.iInter fun k => measurableSet_le
      ((measurable_windowSiblingWeight _d₀ _hd₀ _).comp (measurable_pi_apply _))
      (Real.measurable_exp.comp (((measurable_const.sub
        (measurable_position x _)).const_mul _).div_const _))

private theorem measurable_exitTerm (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) {g : ℝ →
  ℝ≥0∞}
    (hg : Measurable g) (u : Address) :
    Measurable (fun ω : ReproductionField => if criticalUpperExit L x ω u then
      (if numGood _d₀ _hd₀ κ L x ω u then g (position x ω u - L) else 0) else 0) :=
  Measurable.ite (measurableSet_upperExit _d₀ _hd₀ L x u) (Measurable.ite (measurableSet_numGood _d₀
    _hd₀ κ L x u)
    (hg.comp ((measurable_position x u).sub_const L)) measurable_const) measurable_const

/-- Numerator masses are measurable for the product σ-field. -/
private theorem measurable_numMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) {g : ℝ →
  ℝ≥0∞}
    (hg : Measurable g) :
    Measurable (fun ω : ReproductionField => ∫⁻ y, g y ∂numMeasure _d₀ _hd₀ κ L x ω) := by
  simp_rw [lintegral_numMeasure _d₀ _hd₀]
  exact Measurable.tsum fun u => measurable_exitTerm _d₀ _hd₀ κ L x hg u

/-- Numerator masses are measurable for the first-upper-line σ-field. -/
private theorem measurable_upperLine_numMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) {g
  :
  ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable[criticalUpperLineMeasurableSpace L x]
      (fun ω : ReproductionField => ∫⁻ y, g y ∂numMeasure _d₀ _hd₀ κ L x ω) := by
  have heq : (fun ω : ReproductionField => ∫⁻ y, g y ∂numMeasure _d₀ _hd₀ κ L x ω) =
      (fun ω => ∫⁻ y, g y ∂numMeasure _d₀ _hd₀ κ L x ω) ∘ recField _d₀ _hd₀ ∘
        criticalUpperLineRestriction L x := by
    funext ω
    simp only [Function.comp_apply, lintegral_numMeasure _d₀ _hd₀]
    exact (tsum_congr fun u => exitTerm_rec _d₀ _hd₀ κ L x g ω u).symm
  rw [heq]
  exact ((measurable_numMass _d₀ _hd₀ κ L x hg).comp (measurable_recField _d₀ _hd₀)).comp
    (comap_measurable (criticalUpperLineRestriction L x))

private theorem measurable_laplaceValue_of_mass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {Ω : Type*} {m :
  MeasurableSpace Ω}
    {μ : Ω → Measure ℝ} {f : ℝ → ℝ}
    (h : Measurable[m] (fun ω => ∫⁻ y, ENNReal.ofReal (f y) ∂μ ω)) :
    Measurable[m] (fun ω => laplaceValueOfMeasure (μ ω) f) := by
  unfold laplaceValueOfMeasure laplaceMassOfMeasure
  exact Measurable.ite ((measurableSet_singleton ⊤).preimage h) measurable_const
    (Real.measurable_exp.comp (h.ennreal_toReal.neg))

private theorem measurable_upperLine_numValue (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ)
  {f :
  ℝ → ℝ}
    (hf : Measurable f) :
    Measurable[criticalUpperLineMeasurableSpace L x] (numValue _d₀ _hd₀ κ L x f) :=
  measurable_laplaceValue_of_mass _d₀ _hd₀ (measurable_upperLine_numMass _d₀ _hd₀ κ L x
    hf.ennreal_ofReal)

private theorem measurable_numValue (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) {f : ℝ → ℝ}
  (hf : Measurable f) :
    Measurable (numValue _d₀ _hd₀ κ L x f) :=
  measurable_laplaceValue_of_mass _d₀ _hd₀ (measurable_numMass _d₀ _hd₀ κ L x hf.ennreal_ofReal)

/-- Inversion of the stopped density for the numerator transforms. -/
private theorem lintegral_hit_numValue (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} (hx : 0 ≤ x) (hxL : x <
  L)
  (κ : Option ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ ω in highBarrierHitEvent L x, ENNReal.ofReal (numValue _d₀ _hd₀ κ L x f ω)
      ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) =
      ∫⁻ m, ENNReal.ofReal (numValue _d₀ _hd₀ κ L x f m.1) / positiveStoppedDensity _d₀ _hd₀ L x m.1
        ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x :=
  lintegral_inverse_stoppedDensity _d₀ _hd₀ hx hxL _ (measurable_upperLine_numValue _d₀ _hd₀ κ L x
    hf).ennreal_ofReal

/-! ## Finite renewal masses -/

/-- The stopped density is finite almost surely under the positive marked law. -/
private theorem ae_stoppedDensity_ne_top (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} (hx : 0 ≤ x) (hxL : x
  <
  L) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x, positiveStoppedDensity _d₀ _hd₀ L x m.1 ≠
      ⊤ :=
      by
  let D := positiveStoppedDensity _d₀ _hd₀ L x
  let P := fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)
  let Q := criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x
  let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ hx
  let hle := criticalUpperLineMeasurableSpace_le L x
  have hD := measurable_positiveStoppedDensity _d₀ _hd₀ L x
  have hD' : Measurable D := hD.mono hle le_rfl
  have heq := stopped_trimmed_density _d₀ _hd₀ hx hxL
  have hI : (∫⁻ ω, D ω ∂P) = 1 := by
    rw [← lintegral_trim hle hD]
    have huniv := withDensity_apply (μ := P.trim hle) D MeasurableSet.univ
    rw [Measure.restrict_univ] at huniv
    rw [← huniv, ← heq]
    rw [trim_measurableSet_eq hle .univ, Measure.map_apply measurable_fst .univ]
    exact measure_univ
  have hP : P {ω | D ω = ⊤} = 0 := by
    have h := ae_lt_top hD' (hI.trans_ne ENNReal.one_ne_top)
    rw [ae_iff] at h
    simpa only [not_lt, top_le_iff] using h
  have hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] {ω | D ω = ⊤} :=
    hD (measurableSet_singleton ⊤)
  have hQ : Q {m | D m.1 = ⊤} = 0 := by
    change Q (Prod.fst ⁻¹' {ω | D ω = ⊤}) = 0
    rw [← Measure.map_apply measurable_fst (hle _ hA), ← trim_measurableSet_eq hle hA, heq,
      withDensity_apply _ hA, setLIntegral_trim hle hD hA]
    exact setLIntegral_measure_zero _ _ hP
  rw [ae_iff]
  simpa only [ne_eq, not_not] using hQ

/-- The exponential renewal mass of the overshoots. -/
private def expMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * z)) ∂highBarrierOvershootMeasure L x
    ω

/-- The linear exponential renewal mass of the overshoots. -/
private def corMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (z * Real.exp (sharedShiftCriticalTilt _d₀ * z)) ∂highBarrierOvershootMeasure
    L x ω

/-- Under the positive marked law both renewal masses are finite and the exponential mass is at
least one. -/
private theorem ae_renewalMasses (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
  (hL :
  0 < L) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x, expMass _d₀ _hd₀ L x m.1 ≠ ⊤ ∧ corMass _d₀
      _hd₀
      L x m.1 ≠ ⊤ ∧
      1 ≤ expMass _d₀ _hd₀ L x m.1 := by
  have hexitLaw : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x,
      criticalUpperExit L x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
    rw [criticalDaryPositiveMarkedFieldLaw_eq]
    exact ae_positiveMarkedFieldLaw_upperExit (sharedShiftCriticalDaryLaw _d₀ _hd₀)
      (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt _d₀) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic _d₀ _hd₀)
      (criticalDary_tiltedWalkCrossing _d₀ _hd₀) hx hxL
  filter_upwards [ae_stoppedDensity_ne_top _d₀ _hd₀ hx hxL, hexitLaw] with m hD hexit
  have hren := stoppedDensity_renewal _d₀ _hd₀ (x := x) hL m.1
  simp only at hren
  change positiveStoppedDensity _d₀ _hd₀ L x m.1 = _ * _ *
    (ENNReal.ofReal (1 + criticalDaryHighBarrierCR _d₀ * L) * expMass _d₀ _hd₀ L x m.1 +
      ENNReal.ofReal (criticalDaryHighBarrierCR _d₀) * corMass _d₀ _hd₀ L x m.1) at hren
  rw [hren] at hD
  have hC := criticalDaryHighBarrierCR_pos _d₀ _hd₀
  have hR : (ENNReal.ofReal (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hE : ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * L)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hsum : ENNReal.ofReal (1 + criticalDaryHighBarrierCR _d₀ * L) * expMass _d₀ _hd₀ L x m.1 +
      ENNReal.ofReal (criticalDaryHighBarrierCR _d₀) * corMass _d₀ _hd₀ L x m.1 ≠ ⊤ := by
    intro htop
    exact hD (by rw [htop, ENNReal.mul_top (mul_ne_zero hR hE)])
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp hsum
  have hB : expMass _d₀ _hd₀ L x m.1 ≠ ⊤ := by
    intro htop
    exact h1 (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))])
  have hDm : corMass _d₀ _hd₀ L x m.1 ≠ ⊤ := by
    intro htop
    exact h2 (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC)])
  refine ⟨hB, hDm, ?_⟩
  rw [expMass, lintegral_overshoot_eq_tsum _d₀ _hd₀]
  refine le_trans ?_ (ENNReal.le_tsum (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)))
  rw [ite_eq_left hexit, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.one_le_exp
  have hρ : 0 < sharedShiftCriticalTilt _d₀ := (criticalDaryLaw_isCriticalLaw _d₀
    _hd₀).params.rho_pos
  have := hexit.2.2
  nlinarith

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
