/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux5

/-!
# Incidence and child order for the interval tree

The forward darts in a face cycle give its children in order. Its backward dart leads to its
parent, except at the top interval where it is the removed root side.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

variable {n : ℕ} {D : PolygonDissection n}

/-- A span contains at least one unit step. -/
theorem span_width_pos (P : Span D) : 0 < width P :=
  Nat.sub_pos_of_lt P.2.1

/-- The left vertex of a span indexes a retained side. -/
theorem cut_lo_ne_zero (P : Span D) : cutVertex (lo P) ≠ 0 := by
  intro h
  have he := cutVertex_injective n (h.trans (show cutVertex (Fin.last n) = 0 by
    simp [cutVertex]).symm)
  exact (not_lt_of_ge (Fin.le_last (hi P))) (he ▸ P.2.1)

/-- The equivalence between unit spans and nonroot side indices. -/
noncomputable def spanSideEquiv (D : PolygonDissection n) :
    {P : Span D // ¬1 < width P} ≃ {i : Fin (n+1) // i ≠ 0} := by
  refine Equiv.ofBijective (fun P => ⟨cutVertex (lo P.1), cut_lo_ne_zero P.1⟩) ⟨?_, ?_⟩
  · intro P Q h
    have h₁ := cutVertex_injective n (congrArg Subtype.val h)
    have hp := span_width_pos P.1
    have hq := span_width_pos Q.1
    have hp' : width P.1 = 1 := by have := P.2; omega
    have hq' : width Q.1 = 1 := by have := Q.2; omega
    apply Subtype.ext
    apply fwd_injective D
    rw [fwd_of_width_eq_one hp', fwd_of_width_eq_one hq', h₁]
  · rintro ⟨i, hi⟩
    obtain ⟨P, hP, he⟩ := exists_unitSpan_of_ne_zero D i hi
    exact ⟨⟨P, by omega⟩, Subtype.ext he⟩

/-- The labelling of a span as an interior face or a retained exterior side. -/
noncomputable def spanNodeEquiv (hn : 2 ≤ n) (D : PolygonDissection n) :
    Span D ≃ ((faces D) ⊕ {i : Fin (n+1) // i ≠ 0}) := by
  classical
  exact (Equiv.sumCompl (fun P : Span D => 1 < width P)).symm.trans
    (Equiv.sumCongr (spanFaceEquiv hn D) (spanSideEquiv D))

/-- The span label of a nonunit interval is its face. -/
theorem spanNodeEquiv_face (hn : 2 ≤ n) (P : Span D) (hP : 1 < width P) :
    spanNodeEquiv hn D P = Sum.inl (spanFace hn P hP) := by
  classical
  rw [spanNodeEquiv, Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_pos (p := fun P : Span D => 1 < width P) hP]
  rfl

/-- The span label of a unit interval is its forward boundary side. -/
theorem spanNodeEquiv_side (hn : 2 ≤ n) (P : Span D) (hP : ¬1 < width P) :
    spanNodeEquiv hn D P = Sum.inr ⟨cutVertex (lo P), cut_lo_ne_zero P⟩ := by
  classical
  rw [spanNodeEquiv, Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_neg (p := fun P : Span D => 1 < width P) hP]
  rfl

/-- Any parent of a span is nonunit. -/
theorem width_one_lt_of_mem_kids {P Q : Span D} (h : Q ∈ kids P) : 1 < width P := by
  have hpos := span_width_pos Q
  have hlt := kid_width_lt h
  omega

/-- The top interval has no parent. -/
theorem ne_top_of_kid (hn : 2 ≤ n) {P Q : Span D} (h : Q ∈ kids P) : Q ≠ top hn D := by
  intro he
  have hlt := kid_width_lt h
  have hp : width P ≤ n := by
    unfold width
    have hh := (hi P).isLt
    omega
  rw [he, width_top] at hlt
  omega

/-- Connection from a dart to the label of the span on the other side of its edge. -/
def spanConnects (hn : 2 ≤ n) (d : Dart n) (Q : Span D) : Prop :=
  match spanNodeEquiv hn D Q with
  | Sum.inl G => s(d.1,d.2) ∈ D.diagonals ∧ d.swap ∈ G.1
  | Sum.inr i => d = (i.1,i.1+1)

/-- A face's forward darts are incident precisely to the corresponding children. -/
theorem spanConnects_fwd (hn : 2 ≤ n) {P R : Span D} (hR : R ∈ kids P) (Q : Span D) :
    spanConnects hn (fwd R) Q ↔ R = Q := by
  unfold spanConnects
  by_cases hQ : 1 < width Q
  · rw [spanNodeEquiv_face hn Q hQ]
    change (spanEdge R ∈ D.diagonals ∧ back R ∈ faceOf D (back Q)) ↔ R = Q
    rw [faceOf_back hn D Q hQ, List.mem_toFinset, back_mem_cycle_iff]
    exact ⟨And.right, fun h => ⟨(span_diagonal_iff hn D R).mpr
      ⟨h.symm ▸ hQ, ne_top_of_kid hn hR⟩, h⟩⟩
  · rw [spanNodeEquiv_side hn Q hQ]
    have hw := span_width_pos Q
    have hwu : width Q = 1 := by omega
    change fwd R = (cutVertex (lo Q),cutVertex (lo Q)+1) ↔ R = Q
    rw [← fwd_of_width_eq_one hwu, (fwd_injective D).eq_iff]

/-- A face's backward dart is incident to its parent when the parent exists. -/
theorem spanConnects_back (hn : 2 ≤ n) {P : Span D} (hP : 1 < width P) (Q : Span D) :
    spanConnects hn (back P) Q ↔ P ∈ kids Q := by
  unfold spanConnects
  by_cases hQ : 1 < width Q
  · rw [spanNodeEquiv_face hn Q hQ]
    change (s((fwd P).2,(fwd P).1) ∈ D.diagonals ∧
      fwd P ∈ faceOf D (back Q)) ↔ P ∈ kids Q
    rw [faceOf_back hn D Q hQ, List.mem_toFinset, fwd_mem_cycle_iff]
    exact ⟨And.right, fun h => ⟨by
      rw [Sym2.eq_swap]
      exact (span_diagonal_iff hn D P).mpr ⟨hP, ne_top_of_kid hn h⟩, h⟩⟩
  · rw [spanNodeEquiv_side hn Q hQ, kids_eq_nil_of_width_eq_one (P := Q)
      (show width Q = 1 by have := span_width_pos Q; omega)]
    change back P = (cutVertex (lo Q), cutVertex (lo Q)+1) ↔ P ∈ []
    rw [← fwd_of_width_eq_one (P := Q) (show width Q = 1 by
      have := span_width_pos Q; omega)]
    simp [Ne.symm (fwd_ne_back Q P)]

/-- The complete incidence relation of the face of an interval. -/
theorem span_incidence (hn : 2 ≤ n) (P Q : Span D) (hP : 1 < width P) (d : Dart n) :
    d ∈ (spanFace hn P hP).1 ∧ spanConnects hn d Q ↔
      (Q ∈ kids P ∧ d = fwd Q) ∨ (P ∈ kids Q ∧ d = back P) := by
  change d ∈ faceOf D (back P) ∧ _ ↔ _
  rw [faceOf_back hn D P hP, List.mem_toFinset, mem_cycle_iff]
  constructor
  · rintro ⟨rfl | ⟨R, hR, rfl⟩, h⟩
    · exact Or.inr ⟨(spanConnects_back hn hP Q).mp h, rfl⟩
    · obtain rfl : R = Q := (spanConnects_fwd hn hR Q).mp h
      exact Or.inl ⟨hR, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨Or.inr ⟨Q, h, rfl⟩, (spanConnects_fwd hn h Q).mpr rfl⟩
    · exact ⟨Or.inl rfl, (spanConnects_back hn hP Q).mpr h⟩

/-- A dart incident to a child is its forward dart. -/
theorem eq_fwd_of_span_incidence (hn : 2 ≤ n) {P Q : Span D} (hP : 1 < width P)
    (hQ : Q ∈ kids P) {d : Dart n}
    (hd : d ∈ (spanFace hn P hP).1 ∧ spanConnects hn d Q) : d = fwd Q := by
  rcases (span_incidence hn P Q hP d).mp hd with h | h
  · exact h.2
  · exact (lt_asymm (kid_width_lt hQ) (kid_width_lt h.1)).elim

/-- A dart incident to a parent is its child's backward dart. -/
theorem eq_back_of_span_incidence (hn : 2 ≤ n) {P Q : Span D} (hP : 1 < width P)
    (hQ : P ∈ kids Q) {d : Dart n}
    (hd : d ∈ (spanFace hn P hP).1 ∧ spanConnects hn d Q) : d = back P := by
  rcases (span_incidence hn P Q hP d).mp hd with h | h
  · exact (lt_asymm (kid_width_lt hQ) (kid_width_lt h.1)).elim
  · exact h.2

/-- Children are ordered by the positions of their forward darts in one face period. -/
theorem span_order (hn : 2 ≤ n) (P : Span D) (hP : 1 < width P) (i j : Fin (kids P).length) :
    i < j ↔ ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < (spanFace hn P hP).1.card ∧
      (nextDart D)^[r] (back P) = fwd ((kids P).get i) ∧
      (nextDart D)^[s] (back P) = fwd ((kids P).get j) := by
  have hi := iterate_back_at_child hn D P hP i.1 i.2
  have hj := iterate_back_at_child hn D P hP j.1 j.2
  have hc : (spanFace hn P hP).1.card = (kids P).length + 1 :=
    faceDegree_back hn D P hP
  rw [hc]
  constructor
  · intro h
    exact ⟨i.1+1, j.1+1, Nat.succ_pos _, Nat.succ_lt_succ h, Nat.succ_lt_succ j.2, hi, hj⟩
  · rintro ⟨r, s, _, hrs, hs, hr', hs'⟩
    have hd := (back_mem_darts hn D P).mpr hP
    have hcard : faceDegree (faceOf D (back P)) = (kids P).length + 1 := hc
    have hri := iterate_nextDart_injective_below_faceDegree hd
      (j := r) (k := i.1 + 1) (by rw [hcard]; omega)
      (by rw [hcard]; exact Nat.succ_lt_succ i.2) (hr'.trans hi.symm)
    have hsj := iterate_nextDart_injective_below_faceDegree hd
      (j := s) (k := j.1 + 1) (by rwa [hcard])
      (by rw [hcard]; exact Nat.succ_lt_succ j.2) (hs'.trans hj.symm)
    change i.1 < j.1
    omega

end BGW.Combinatorics.Dissection.Internal
