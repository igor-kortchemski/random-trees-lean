/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable

/-!
# Private first-upper-hit reconstruction for critical binary spinal changes

These implementation lemmas reconstruct first-upper-exit predicates and positions from active
upper-line observations. Only strict ancestors are needed to read an exit position.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalStoppedAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalStoppedAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

open scoped Classical in
private def binarySpinalUpperLineRestriction (L x : ℝ) (ω : ReproductionField) :
    Address → Reproduction ⊕ Unit :=
  fun u => if Present (tree ω) u ∧
    ∀ k ≤ u.length, position x ω (u.take k) ≤ L then
      Sum.inl (restrictActive (ω u)) else Sum.inr ()

private theorem binarySpinalUpperLineRestriction_cons (L x : ℝ) (ω : ReproductionField)
    (j : ℕ) (hxL : x ≤ L) (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    (fun v => binarySpinalUpperLineRestriction L x ω (j :: v)) =
      binarySpinalUpperLineRestriction L (x + (ω []).2 (j - 1)) (subfield ω j) := by
  classical
  funext v
  have hp : Present (tree ω) (j :: v) ↔ Present (tree (subfield ω j)) v := by
    rw [present_cons, child_tree_eq ω hj]
    simp [hj, degree_tree]
  have hbal : (∀ k ≤ (j :: v).length, position x ω ((j :: v).take k) ≤ L) ↔
      (∀ k ≤ v.length, position (x + (ω []).2 (j - 1)) (subfield ω j)
        (v.take k) ≤ L) := by
    constructor
    · intro h k hk
      have h' := h (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.take_succ_cons, position_cons] using h'
    · intro h k hk
      cases k with
      | zero => simpa using hxL
      | succ k =>
          have h' := h k (by simp only [List.length_cons] at hk; omega)
          simpa only [List.take_succ_cons, position_cons] using h'
  unfold binarySpinalUpperLineRestriction
  exact if_congr (and_congr hp hbal) rfl rfl

private theorem binarySpinalObservedPresent_take {obs : Address → Reproduction ⊕ Unit}
    {u : Address} (hu : binarySpinalObservedPresent obs u) (k : ℕ) :
    binarySpinalObservedPresent obs (u.take k) := by
  induction u generalizing obs k with
  | nil => simp [binarySpinalObservedPresent]
  | cons j u ih =>
    cases k with
    | zero => simp [binarySpinalObservedPresent]
    | succ k => exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem binarySpinal_observedPresent_upper (L x : ℝ) (ω : ReproductionField) (u : Address)
    (hL : ∀ k < u.length, position x ω (u.take k) ≤ L) :
    binarySpinalObservedPresent (binarySpinalUpperLineRestriction L x ω) u ↔ Present (tree ω) u := by
  induction u generalizing L x ω with
  | nil => simp [binarySpinalObservedPresent]
  | cons j u ih =>
      have hxL : x ≤ L := by simpa using hL 0 (by simp)
      have hroot : binarySpinalObservationValue (binarySpinalUpperLineRestriction L x ω []) =
          restrictActive (ω []) := by
        simp [binarySpinalUpperLineRestriction, binarySpinalObservationValue, hxL]
      rw [binarySpinalObservedPresent, hroot, restrictActive_count]
      by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
      · have hshift : ∀ k < u.length, position (x + (ω []).2 (j - 1))
            (subfield ω j) (u.take k) ≤ L := by
          intro k hk
          have h := hL (k + 1) (by simp only [List.length_cons]; omega)
          simpa only [List.take_succ_cons, position_cons] using h
        rw [binarySpinalUpperLineRestriction_cons L x ω j hxL hj, ih _ _ _ hshift,
          present_cons, child_tree_eq ω hj]
        simp [hj, degree_tree]
      · constructor
        · intro hobs
          exact (hj ⟨hobs.1, hobs.2.1⟩).elim
        · intro hp
          rw [present_cons] at hp
          exact (hj ⟨hp.1, by simpa only [degree_tree] using hp.2.1⟩).elim

private theorem binarySpinal_observedPosition_upper (L x : ℝ) (ω : ReproductionField) (u : Address)
    (hL : ∀ k < u.length, position x ω (u.take k) ≤ L)
    (hobs : binarySpinalObservedPresent (binarySpinalUpperLineRestriction L x ω) u) :
    binarySpinalObservedPosition x (binarySpinalUpperLineRestriction L x ω) u = position x ω u := by
  induction u generalizing L x ω with
  | nil => rfl
  | cons j u ih =>
      have hxL : x ≤ L := by simpa using hL 0 (by simp)
      have hroot : binarySpinalObservationValue (binarySpinalUpperLineRestriction L x ω []) =
          restrictActive (ω []) := by
        simp [binarySpinalUpperLineRestriction, binarySpinalObservationValue, hxL]
      rw [binarySpinalObservedPresent, hroot, restrictActive_count] at hobs
      have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨hobs.1, hobs.2.1⟩
      have hdisp : (restrictActive (ω [])).2 (j - 1) = (ω []).2 (j - 1) := by
        rw [restrictActive_displacement, ite_eq_left (by omega)]
      have hshift : ∀ k < u.length, position (x + (ω []).2 (j - 1))
          (subfield ω j) (u.take k) ≤ L := by
        intro k hk
        have h := hL (k + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.take_succ_cons, position_cons] using h
      have htail : binarySpinalObservedPresent
          (fun v => binarySpinalUpperLineRestriction L x ω (j :: v)) u := hobs.2.2
      rw [binarySpinalUpperLineRestriction_cons L x ω j hxL hj] at htail
      rw [binarySpinalObservedPosition, hroot, hdisp, binarySpinalUpperLineRestriction_cons L x ω j hxL hj,
        position_cons]
      exact ih _ _ _ hshift htail

private def binarySpinalObservedFirstUpper (L x : ℝ) (obs : Address → Reproduction ⊕ Unit)
    (u : Address) : Prop :=
  binarySpinalObservedPresent obs u ∧
    (∀ k < u.length, binarySpinalObservedPosition x obs (u.take k) ≤ L) ∧
    L < binarySpinalObservedPosition x obs u

private def binarySpinalObservedUpperExit (L x : ℝ) (obs : Address → Reproduction ⊕ Unit)
    (u : Address) : Prop :=
  binarySpinalObservedFirstUpper L x obs u ∧
    ∀ k < u.length, 0 ≤ binarySpinalObservedPosition x obs (u.take k)

private theorem binarySpinal_position_upper_prefix {L x : ℝ} {ω : ReproductionField} {u : Address}
    (hobs : binarySpinalObservedPresent (binarySpinalUpperLineRestriction L x ω) u) {k : ℕ}
    (hmin : ∀ j < k, position x ω (u.take j) ≤ L) (hk : k ≤ u.length) :
    binarySpinalObservedPosition x (binarySpinalUpperLineRestriction L x ω) (u.take k) =
      position x ω (u.take k) := by
  apply binarySpinal_observedPosition_upper
  · intro j hj
    have hlen : (u.take k).length = min k u.length := List.length_take
    have hjk : j < k := by omega
    rw [List.take_take, Nat.min_eq_left hjk.le]
    exact hmin j hjk
  · exact binarySpinalObservedPresent_take hobs k

private theorem binarySpinal_firstUpper_iff (L x : ℝ) (ω : ReproductionField) (u : Address) :
    binarySpinalObservedFirstUpper L x (binarySpinalUpperLineRestriction L x ω) u ↔
      (Present (tree ω) u ∧ (∀ k < u.length, position x ω (u.take k) ≤ L) ∧
        L < position x ω u) := by
  by_cases hmin : ∀ k < u.length, position x ω (u.take k) ≤ L
  · unfold binarySpinalObservedFirstUpper
    constructor
    · rintro ⟨hobs, hb, he⟩
      have hp := (binarySpinal_observedPresent_upper L x ω u hmin).mp hobs
      have hend := binarySpinal_observedPosition_upper L x ω u hmin hobs
      exact ⟨hp, hmin, by rwa [hend] at he⟩
    · rintro ⟨hp, -, he⟩
      have hobs := (binarySpinal_observedPresent_upper L x ω u hmin).mpr hp
      refine ⟨hobs, ?_, ?_⟩
      · intro k hk
        rw [binarySpinal_position_upper_prefix hobs (fun j hj => hmin j (hj.trans hk)) hk.le]
        exact hmin k hk
      · rw [binarySpinal_observedPosition_upper L x ω u hmin hobs]
        exact he
  · push Not at hmin
    let k := Nat.find hmin
    have hklt : k < u.length := (Nat.find_spec hmin).1
    have hkpos : ¬position x ω (u.take k) ≤ L := by
      change ¬position x ω (u.take (Nat.find hmin)) ≤ L
      exact not_le_of_gt (Nat.find_spec hmin).2
    have hbelow : ∀ j < k, position x ω (u.take j) ≤ L := fun j hj => by
      by_contra hjL
      exact Nat.find_min hmin hj ⟨hj.trans hklt, not_le.mp hjL⟩
    unfold binarySpinalObservedFirstUpper
    constructor
    · rintro ⟨hobs, hb, -⟩
      have heq := binarySpinal_position_upper_prefix hobs hbelow hklt.le
      exact (hkpos (heq ▸ hb k hklt)).elim
    · rintro ⟨-, hb, -⟩
      exact (hkpos (hb k hklt)).elim

private theorem binarySpinal_upperExit_iff (L x : ℝ) (ω : ReproductionField) (u : Address) :
    binarySpinalObservedUpperExit L x (binarySpinalUpperLineRestriction L x ω) u ↔
      (Present (tree ω) u ∧
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω u) := by
  unfold binarySpinalObservedUpperExit
  constructor
  · rintro ⟨⟨hobs, hb, he⟩, hn⟩
    have hf := (binarySpinal_firstUpper_iff L x ω u).mp ⟨hobs, hb, he⟩
    refine ⟨hf.1, fun k hk => ⟨?_, hf.2.1 k hk⟩, hf.2.2⟩
    have heq := binarySpinal_position_upper_prefix hobs (fun j hj => hf.2.1 j (hj.trans hk)) hk.le
    have hknonneg := hn k hk
    rwa [heq] at hknonneg
  · rintro ⟨hp, hb, he⟩
    have hobs := (binarySpinal_observedPresent_upper L x ω u (fun k hk => (hb k hk).2)).mpr hp
    have hpref (k : ℕ) (hk : k < u.length) :
        binarySpinalObservedPosition x (binarySpinalUpperLineRestriction L x ω) (u.take k) =
          position x ω (u.take k) :=
      binarySpinal_position_upper_prefix hobs (fun j hj => (hb j (hj.trans hk)).2) hk.le
    have hend := binarySpinal_observedPosition_upper L x ω u (fun k hk => (hb k hk).2) hobs
    refine ⟨⟨hobs, ?_, ?_⟩, ?_⟩
    · intro k hk; rw [hpref k hk]; exact (hb k hk).2
    · rw [hend]; exact he
    · intro k hk; rw [hpref k hk]; exact (hb k hk).1

private theorem measurableSet_binarySpinalObservedFirstUpper (L x : ℝ) (u : Address) :
    MeasurableSet {obs | binarySpinalObservedFirstUpper L x obs u} := by
  have hpos (v : Address) : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
      binarySpinalObservedPosition x obs v) :=
    (measurable_binarySpinalObservedPosition v).comp (measurable_const.prodMk measurable_id)
  have hb : MeasurableSet {obs | ∀ k < u.length,
      binarySpinalObservedPosition x obs (u.take k) ≤ L} := by
    rw [show {obs | ∀ k < u.length, binarySpinalObservedPosition x obs (u.take k) ≤ L} =
      ⋂ k : ℕ, ⋂ (_ : k < u.length),
        {obs | binarySpinalObservedPosition x obs (u.take k) ≤ L} by ext obs; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (hpos _) measurable_const
  exact (measurableSet_binarySpinalObservedPresent u).inter (hb.inter
    (measurableSet_lt measurable_const (hpos u)))

private theorem measurableSet_binarySpinalObservedUpperExit (L x : ℝ) (u : Address) :
    MeasurableSet {obs | binarySpinalObservedUpperExit L x obs u} := by
  have hpos (v : Address) : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
      binarySpinalObservedPosition x obs v) :=
    (measurable_binarySpinalObservedPosition v).comp (measurable_const.prodMk measurable_id)
  have hn : MeasurableSet {obs | ∀ k < u.length,
      0 ≤ binarySpinalObservedPosition x obs (u.take k)} := by
    rw [show {obs | ∀ k < u.length, 0 ≤ binarySpinalObservedPosition x obs (u.take k)} =
      ⋂ k : ℕ, ⋂ (_ : k < u.length),
        {obs | 0 ≤ binarySpinalObservedPosition x obs (u.take k)} by ext obs; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hpos _)
  exact (measurableSet_binarySpinalObservedFirstUpper L x u).inter hn

private theorem binarySpinal_measurableUpperLineRestriction (L x : ℝ) :
    Measurable (binarySpinalUpperLineRestriction L x) := by
  apply Measurable.of_eval
  intro u
  have hp : MeasurableSet {ω : ReproductionField | Present (tree ω) u} :=
    (measurableSet_present u).preimage measurable_tree
  have hle : MeasurableSet {ω : ReproductionField |
      ∀ k ≤ u.length, position x ω (u.take k) ≤ L} := by
    have heq : {ω : ReproductionField | ∀ k ≤ u.length,
        position x ω (u.take k) ≤ L} = ⋂ k : ℕ, ⋂ (_ : k ≤ u.length),
        {ω | position x ω (u.take k) ≤ L} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_position x (u.take k)) measurable_const
  exact Measurable.ite (hp.inter hle)
    (measurable_inl.comp (measurable_restrictActive.comp (measurable_pi_apply u)))
    measurable_const

end BGW.BranchingRandomWalk
