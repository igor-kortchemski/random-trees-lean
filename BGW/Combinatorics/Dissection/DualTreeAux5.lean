/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux4

/-!
# The face partition and the tree of nested spans

A valid dart belongs to the cycle of exactly one nonunit span. The maximal proper spans
in turn give the ordered children of the plane tree built by recursion on width.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

variable {n : ℕ} {D : PolygonDissection n}

/-- The edge of a forward span is its unoriented base. -/
def spanEdge (P : Span D) : Sym2 (Fin (n+1)) := s((fwd P).1, (fwd P).2)

private theorem span_of_diagonal (d : Dart n) (hd : s(d.1,d.2) ∈ D.diagonals) :
    ∃ P : Span D, d = fwd P ∨ d = back P := by
  let a := d.1 - 1
  let b := d.2 - 1
  have ha : cutVertex a = d.1 := sub_add_cancel _ _
  have hb : cutVertex b = d.2 := sub_add_cancel _ _
  have hn : a ≠ b := by
    intro h
    apply (D.isDiagonal _ hd).1
    rw [Sym2.mk_isDiag_iff, ← ha, ← hb, h]
  rcases lt_or_gt_of_ne hn with hab | hba
  · let P : Span D := ⟨(a,b), hab, Or.inr (by rwa [ha, hb])⟩
    exact ⟨P, Or.inl (Prod.ext ha.symm hb.symm)⟩
  · let P : Span D := ⟨(b,a), hba, Or.inr (by rwa [hb, ha, Sym2.eq_swap])⟩
    exact ⟨P, Or.inr (Prod.ext ha.symm hb.symm)⟩

/-- Every valid dart has one of the two span orientations. -/
theorem span_of_dart (hn : 2 ≤ n) (d : Dart n) (hd : d ∈ darts D) :
    ∃ P : Span D, d = fwd P ∨ d = back P := by
  rcases mem_darts.mp hd with hd | ⟨i, rfl⟩
  · exact span_of_diagonal d hd
  by_cases hi : i = 0
  · subst i
    exact ⟨top hn D, Or.inr (by simp [back_top_eq_rootDart, rootDart])⟩
  · obtain ⟨P, hP, he⟩ := exists_unitSpan_of_ne_zero D i hi
    exact ⟨P, Or.inl (by rw [fwd_of_width_eq_one hP, he])⟩

/-- The backward dart of a face determines its base span. -/
theorem back_mem_cycle_iff {P Q : Span D} : back Q ∈ cycle P ↔ Q = P := by
  rw [mem_cycle_iff]
  constructor
  · rintro (h | ⟨R, _, h⟩)
    · exact back_injective D h
    · exact (fwd_ne_back R Q h.symm).elim
  · rintro rfl
    exact Or.inl rfl

/-- The forward dart belongs to the cycle of the span's parent. -/
theorem fwd_mem_cycle_iff {P Q : Span D} : fwd Q ∈ cycle P ↔ Q ∈ kids P := by
  rw [mem_cycle_iff]
  constructor
  · rintro (h | ⟨R, hR, h⟩)
    · exact (fwd_ne_back Q P h).elim
    · exact fwd_injective D h ▸ hR
  · exact fun h => Or.inr ⟨Q, h, rfl⟩

/-- Every valid dart lies on the cycle of a unique nonunit span. -/
theorem existsUnique_span_of_dart (hn : 2 ≤ n) (d : Dart n) (hd : d ∈ darts D) :
    ∃! P : Span D, 1 < width P ∧ d ∈ cycle P := by
  obtain ⟨Q, rfl | rfl⟩ := span_of_dart hn d hd
  · obtain ⟨P, hp, hu⟩ := existsUnique_parent hn D Q ((fwd_mem_darts hn D Q).mp hd)
    have hpos : 0 < width Q := Nat.sub_pos_of_lt Q.property.1
    have hlt := kid_width_lt hp
    exact ⟨P, ⟨by omega, fwd_mem_cycle_iff.mpr hp⟩,
      fun R hr => hu R (fwd_mem_cycle_iff.mp hr.2)⟩
  · exact ⟨Q, ⟨(back_mem_darts hn D Q).mp hd, back_mem_cycle_iff.mpr rfl⟩,
      fun R hr => (back_mem_cycle_iff.mp hr.2).symm⟩

/-- Bundle the face of a nonunit span. -/
noncomputable def spanFace (hn : 2 ≤ n) (P : Span D) (hP : 1 < width P) : faces D :=
  ⟨faceOf D (back P), mem_faces.mpr
    ⟨back P, (back_mem_darts hn D P).mpr hP, rfl⟩⟩

/-- Nonunit spans and interior faces correspond bijectively. -/
noncomputable def spanFaceEquiv (hn : 2 ≤ n) (D : PolygonDissection n) :
    {P : Span D // 1 < width P} ≃ faces D := by
  refine Equiv.ofBijective (fun P => spanFace hn P.1 P.2) ⟨?_, ?_⟩
  · intro P Q h
    apply Subtype.ext
    have hface : faceOf D (back P.1) = faceOf D (back Q.1) := congrArg Subtype.val h
    rw [faceOf_back hn D P.1 P.2, faceOf_back hn D Q.1 Q.2] at hface
    apply back_mem_cycle_iff.mp
    apply List.mem_toFinset.mp
    rw [← hface]
    exact List.mem_toFinset.mpr (back_mem_cycle_iff.mpr rfl)
  · intro F
    obtain ⟨d, hdF⟩ := nonempty_of_mem_faces F.2
    have hd := mem_darts_of_mem_faces F.2 hdF
    obtain ⟨P, ⟨hP, hdP⟩, _⟩ := existsUnique_span_of_dart hn d hd
    refine ⟨⟨P,hP⟩, Subtype.ext (eq_of_mem_faces_of_mem_inter (spanFace hn P hP).2 F.2 ?_ hdF)⟩
    change d ∈ faceOf D (back P)
    rw [faceOf_back hn D P hP]
    exact List.mem_toFinset.mpr hdP

/-- The plane tree obtained by subdividing an interval into maximal proper spans. -/
noncomputable def spanTree (P : Span D) : BGW.PlaneTree :=
  node ((kids P).attach.map fun Q =>
    have _h := kid_width_lt Q.2
    spanTree Q.1)
termination_by width P

/-- The ordered subtrees of the interval tree are the trees of the child intervals. -/
theorem children_spanTree (P : Span D) :
    (spanTree P).children = (kids P).map spanTree := by
  conv_lhs => rw [spanTree]
  simp [List.map_subtype]

/-- Resolve an address by following the ordered maximal subintervals. -/
noncomputable def spanAt (P : Span D) : List ℕ → Option (Span D)
  | [] => some P
  | i :: a => (kids P)[i]?.bind (fun Q => spanAt Q a)

/-- Resolving an appended address continues from the span found at its prefix. -/
theorem spanAt_append (P : Span D) (a b : List ℕ) :
    spanAt P (a ++ b) = (spanAt P a).bind (fun Q => spanAt Q b) := by
  induction a generalizing P with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, spanAt, Option.bind_assoc]
    congr 1
    funext Q
    exact ih Q

/-- Address resolution commutes with taking fringe subtrees. -/
theorem fringe?_spanTree (P : Span D) (a : List ℕ) :
    (spanTree P).fringe? a = (spanAt P a).map spanTree := by
  induction a generalizing P with
  | nil => rfl
  | cons i a ih =>
    simp only [fringe?_cons, children_spanTree, List.getElem?_map, spanAt]
    cases h : (kids P)[i]? <;> simp [ih]

/-- Any span reached by following an address is contained in the starting interval. -/
theorem inside_of_spanAt {P Q : Span D} {a : List ℕ}
    (h : spanAt P a = some Q) : inside Q P := by
  induction a generalizing P with
  | nil =>
    have heq : P = Q := Option.some.inj h
    subst Q
    exact ⟨le_rfl, le_rfl⟩
  | cons i a ih =>
    obtain ⟨R, hR, ha⟩ := Option.bind_eq_some_iff.mp h
    have hp := ((mem_kids).mp (List.mem_of_getElem? hR)).2.1
    have hq := ih ha
    exact ⟨hp.1.trans hq.1, hq.2.trans hp.2⟩

/-- Each contained span occurs at precisely one address of the outer span's tree. -/
theorem existsUnique_spanAt (P Q : Span D) (hQP : inside Q P) :
    ∃! a : List ℕ, spanAt P a = some Q := by
  induction h : width P using Nat.strong_induction_on generalizing P with
  | h w ih =>
    by_cases heq : Q = P
    · subst Q
      refine ⟨[], rfl, ?_⟩
      intro a ha
      cases a with
      | nil => rfl
      | cons i a =>
        obtain ⟨R, hR, ha⟩ := Option.bind_eq_some_iff.mp ha
        have hlt := kid_width_lt (List.mem_of_getElem? hR)
        have hin := inside_of_spanAt ha
        have hw : width P ≤ width R := by
          unfold width
          have hl := Fin.le_def.mp hin.1
          have hr := Fin.le_def.mp hin.2
          omega
        omega
    · obtain ⟨R, ⟨hR, hQR⟩, hu⟩ := existsUnique_kid_containing hQP heq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hR
      obtain ⟨a, ha, hau⟩ := ih (width R) (h ▸ kid_width_lt hR) R hQR rfl
      refine ⟨i :: a, by simp [spanAt, hi, ha], ?_⟩
      intro b hb
      cases b with
      | nil => exact (heq (Option.some.inj hb).symm).elim
      | cons j b =>
        obtain ⟨S, hS, hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain rfl : S = R := hu S ⟨List.mem_of_getElem? hS, inside_of_spanAt hb⟩
        have hil := (List.getElem?_eq_some_iff.mp hi).1
        have hij : i = j := (List.Nodup.getElem?_inj hil (nodup_kids P)).mp (hi.trans hS.symm)
        rw [hij, hau b hb]

/-- Vertices of the interval tree are in bijection with the spans it contains. -/
noncomputable def spanVertexEquiv (P : Span D) :
    (spanTree P).Vertex ≃ {Q : Span D // inside Q P} := by
  have his (u : (spanTree P).Vertex) : (spanAt P u.1).isSome := by
    obtain ⟨t, ht⟩ := u.2
    rw [fringe?_spanTree] at ht
    simpa only [Option.isSome_map] using Option.isSome_of_eq_some ht
  let value (u : (spanTree P).Vertex) : Span D := (spanAt P u.1).get (his u)
  have hv (u : (spanTree P).Vertex) : spanAt P u.1 = some (value u) :=
    (Option.some_get (his u)).symm
  refine Equiv.ofBijective (fun u => ⟨value u, inside_of_spanAt (hv u)⟩) ⟨?_, ?_⟩
  · intro u v huv
    apply Subtype.ext
    have he : value u = value v := congrArg Subtype.val huv
    obtain ⟨a, _, hu⟩ := existsUnique_spanAt P (value u) (inside_of_spanAt (hv u))
    exact (hu _ (hv u)).trans (hu _ (he ▸ hv v)).symm
  · rintro ⟨Q, hQ⟩
    obtain ⟨a, ha, _⟩ := existsUnique_spanAt P Q hQ
    let u : (spanTree P).Vertex := ⟨a, spanTree Q, by simp [fringe?_spanTree, ha]⟩
    have hu : spanAt P u.1 = some Q := ha
    exact ⟨u, Subtype.ext (Option.some.inj ((hv u).symm.trans hu))⟩

/-- The vertex equivalence resolves the same addresses as the recursive lookup. -/
theorem spanAt_eq_spanVertexEquiv (P : Span D) (u : (spanTree P).Vertex) :
    spanAt P u.1 = some (spanVertexEquiv P u).1 := by
  unfold spanVertexEquiv
  exact (Option.some_get _).symm

/-- The span labelling at the root of the polygon's interval tree. -/
noncomputable def topVertexEquiv (hn : 2 ≤ n) (D : PolygonDissection n) :
    (spanTree (top hn D)).Vertex ≃ Span D :=
  (spanVertexEquiv (top hn D)).trans (Equiv.subtypeUnivEquiv (span_inside_top hn D))

/-- Under the labelling, appending a child index looks up the corresponding proper subinterval. -/
theorem topVertexEquiv_child (hn : 2 ≤ n) (D : PolygonDissection n)
    (u v : (spanTree (top hn D)).Vertex) (i : ℕ) :
    v.1 = u.1 ++ [i] ↔ (kids (topVertexEquiv hn D u))[i]? = some (topVertexEquiv hn D v) := by
  have hu := spanAt_eq_spanVertexEquiv (top hn D) u
  have hv := spanAt_eq_spanVertexEquiv (top hn D) v
  constructor
  · intro h
    rw [h, spanAt_append, hu, Option.bind_some] at hv
    simpa [topVertexEquiv, spanAt] using hv
  · intro h
    have he : spanAt (top hn D) (u.1 ++ [i]) = spanAt (top hn D) v.1 := by
      rw [spanAt_append, hu, hv, Option.bind_some]
      simpa [topVertexEquiv, spanAt] using h
    have his : (spanTree (top hn D)).IsVertex (u.1 ++ [i]) := by
      obtain ⟨t, ht⟩ := v.2
      refine ⟨t, ?_⟩
      rwa [fringe?_spanTree, he, ← fringe?_spanTree]
    let w : (spanTree (top hn D)).Vertex := ⟨u.1 ++ [i], his⟩
    have hl : (spanVertexEquiv (top hn D) w).1 = (spanVertexEquiv (top hn D) v).1 :=
      Option.some.inj ((spanAt_eq_spanVertexEquiv _ w).symm.trans (he.trans hv))
    exact congrArg Subtype.val ((spanVertexEquiv (top hn D)).injective (Subtype.ext hl)).symm

end BGW.Combinatorics.Dissection.Internal
