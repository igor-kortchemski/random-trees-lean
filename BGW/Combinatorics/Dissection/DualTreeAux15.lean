/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux7

/-!
# Ordered face labellings

These lemmas identify the face-order specification with the ordered span labelling.
The specification is also used when transporting a clockwise labelling.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

/-- Internal faces and retained exterior sides. -/
abbrev FaceSideLabel {n : ℕ} (D : PolygonDissection n) :=
  (faces D) ⊕ {i : Fin (n+1) // i ≠ 0}

/-- The internal root face as a face-or-side label. -/
noncomputable def faceRoot {n : ℕ} (D : PolygonDissection n) : FaceSideLabel D :=
  Sum.inl ⟨rootFace D, rootFace_mem_faces⟩

/-- Adjacency of the rooted dual graph after deleting the exterior root-side vertex. -/
def faceSideAdj {n : ℕ} (D : PolygonDissection n) : FaceSideLabel D → FaceSideLabel D → Prop
  | Sum.inl F, Sum.inl G =>
      ∃ d ∈ F.1, s(d.1,d.2) ∈ D.diagonals ∧ (d.2,d.1) ∈ G.1
  | Sum.inl F, Sum.inr i => ∃ d ∈ F.1, d = (i.1,i.1+1)
  | Sum.inr _, Sum.inr _ => False
  | Sum.inr i, Sum.inl F => ∃ d ∈ F.1, d = (i.1,i.1+1)

/-- A dart connects a face to an adjacent internal face or exterior side. -/
def dualConnects {n : ℕ} (D : PolygonDissection n) : Dart n → FaceSideLabel D → Prop :=
  fun d x => match x with
    | Sum.inl G => s(d.1,d.2) ∈ D.diagonals ∧ (d.2,d.1) ∈ G.1
    | Sum.inr i => d = (i.1,i.1+1)

/-- Darts of a face incident on one specified adjacent dual node. -/
noncomputable def incidentDarts {n : ℕ} (D : PolygonDissection n) (F : faces D) :
    FaceSideLabel D → Finset (Dart n) := by
  classical
  exact fun x => F.1.filter (fun d => dualConnects D d x)

/-- Two darts occur positively and in the specified order after an anchor in a face. -/
def faceBefore {n : ℕ} (D : PolygonDissection n) (F : faces D) :
    Dart n → Dart n → Dart n → Prop := fun a b c =>
  a ∈ F.1 ∧ ∃ j k : ℕ, 0 < j ∧ j < k ∧ k < F.1.card ∧
    (nextDart D)^[j] a = b ∧ (nextDart D)^[k] a = c

/-- Child indices match the positive face-successor order from an anchor dart. -/
def childrenOrderedFrom {n : ℕ} (D : PolygonDissection n) (t : BGW.PlaneTree)
    (F : faces D) (a : Dart n) (label : t.Vertex ≃ FaceSideLabel D) (u : t.Vertex) : Prop :=
  ∀ (v w : t.Vertex) (i j : ℕ),
    v.1 = u.1 ++ [i] → w.1 = u.1 ++ [j] →
    (i < j ↔ ∃ b ∈ incidentDarts D F (label v),
      ∃ c ∈ incidentDarts D F (label w), faceBefore D F a b c)

/-- Duality specified by a bijection that preserves the root, adjacency and local order. -/
def OrderedFaceDual {n : ℕ} (D : PolygonDissection n) (t : BGW.PlaneTree) : Prop :=
  ∃ label : t.Vertex ≃ FaceSideLabel D,
    label ⟨[], isVertex_nil t⟩ = faceRoot D ∧
    (∀ u v, t.vertexGraph.Adj u v ↔ faceSideAdj D (label u) (label v)) ∧
    (∀ u F, u.1 = [] → label u = Sum.inl F →
      childrenOrderedFrom D t F (rootDart n) label u) ∧
    (∀ p u k F, p.1 ++ [k] = u.1 → label u = Sum.inl F →
      ∀ a ∈ incidentDarts D F (label p), childrenOrderedFrom D t F a label u)

/-- Adjacency of face and side labels is symmetric. -/
theorem faceSideAdj_comm {n : ℕ} {D : PolygonDissection n} {x y : FaceSideLabel D} :
    faceSideAdj D x y ↔ faceSideAdj D y x := by
  cases x with
  | inl F =>
    cases y with
    | inl G =>
      constructor
      · rintro ⟨d, hdF, hd, hrG⟩
        exact ⟨(d.2,d.1), hrG, by simpa only [Sym2.eq_swap] using hd, by simpa using hdF⟩
      · rintro ⟨d, hdG, hd, hrF⟩
        exact ⟨(d.2,d.1), hrF, by simpa only [Sym2.eq_swap] using hd, by simpa using hdG⟩
    | inr i => rfl
  | inr i =>
    cases y with
    | inl F => rfl
    | inr j => rfl

open BGW.PlaneTree

variable {n : ℕ} {D : PolygonDissection n}

private theorem spanNode_top (hn : 2 ≤ n) (D : PolygonDissection n) :
    spanNodeEquiv hn D (top hn D) = faceRoot D := by
  rw [spanNodeEquiv_face hn _ (by rw [width_top]; omega), faceRoot]
  congr 1
  apply Subtype.ext
  change faceOf D (back (top hn D)) = rootFace D
  rw [back_top_eq_rootDart, rootFace]

private theorem mem_incident_span (hn : 2 ≤ n) {P Q : Span D} (hP : 1 < width P)
    (d : Dart n) :
    d ∈ incidentDarts D (spanFace hn P hP) (spanNodeEquiv hn D Q) ↔
      (Q ∈ kids P ∧ d = fwd Q) ∨ (P ∈ kids Q ∧ d = back P) := by
  classical
  rw [incidentDarts, Finset.mem_filter]
  exact span_incidence hn P Q hP d

private theorem dualAdj_face_span (hn : 2 ≤ n) (P Q : Span D) (hP : 1 < width P) :
    faceSideAdj D (spanNodeEquiv hn D P) (spanNodeEquiv hn D Q) ↔
      Q ∈ kids P ∨ P ∈ kids Q := by
  rw [spanNodeEquiv_face hn P hP]
  have hinc : faceSideAdj D (Sum.inl (spanFace hn P hP)) (spanNodeEquiv hn D Q) ↔
      ∃ d, d ∈ incidentDarts D (spanFace hn P hP) (spanNodeEquiv hn D Q) := by
    classical
    simp only [incidentDarts, Finset.mem_filter]
    cases spanNodeEquiv hn D Q <;> rfl
  simp only [hinc, mem_incident_span hn hP]
  constructor
  · rintro ⟨d, ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨fwd Q, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨back P, Or.inr ⟨h, rfl⟩⟩

private theorem dualAdj_span (hn : 2 ≤ n) (P Q : Span D) :
    faceSideAdj D (spanNodeEquiv hn D P) (spanNodeEquiv hn D Q) ↔
      Q ∈ kids P ∨ P ∈ kids Q := by
  by_cases hP : 1 < width P
  · exact dualAdj_face_span hn P Q hP
  by_cases hQ : 1 < width Q
  · rw [faceSideAdj_comm, dualAdj_face_span hn Q P hQ, or_comm]
  · rw [spanNodeEquiv_side hn P hP, spanNodeEquiv_side hn Q hQ]
    change False ↔ Q ∈ kids P ∨ P ∈ kids Q
    exact ⟨False.elim, fun h => h.elim (hP ∘ width_one_lt_of_mem_kids)
      (hQ ∘ width_one_lt_of_mem_kids)⟩

private theorem children_span_order (hn : 2 ≤ n) (P : Span D) (hP : 1 < width P)
    (r s : Fin (kids P).length) :
    r < s ↔
      ∃ b ∈ incidentDarts D (spanFace hn P hP) (spanNodeEquiv hn D ((kids P).get r)),
        ∃ c ∈ incidentDarts D (spanFace hn P hP) (spanNodeEquiv hn D ((kids P).get s)),
          faceBefore D (spanFace hn P hP) (back P) b c := by
  have h₁ := List.get_mem (kids P) r
  have h₂ := List.get_mem (kids P) s
  have hroot : back P ∈ (spanFace hn P hP).1 :=
    mem_faceOf_self ((back_mem_darts hn D P).mpr hP)
  constructor
  · intro h
    exact ⟨_, (mem_incident_span hn hP _).mpr (Or.inl ⟨h₁,rfl⟩),
      _, (mem_incident_span hn hP _).mpr (Or.inl ⟨h₂,rfl⟩),
      hroot, (span_order hn P hP r s).mp h⟩
  · rintro ⟨b,hb,c,hc,_,h⟩
    classical
    rw [incidentDarts, Finset.mem_filter] at hb hc
    rw [eq_fwd_of_span_incidence hn hP h₁ hb, eq_fwd_of_span_incidence hn hP h₂ hc] at h
    exact (span_order hn P hP r s).mpr h

/-- A face label belongs to a nonunit span and identifies its cycle. -/
theorem face_label_of_eq (hn : 2 ≤ n) {P : Span D} {F : faces D}
    (h : spanNodeEquiv hn D P = Sum.inl F) :
    ∃ hP : 1 < width P, F = spanFace hn P hP := by
  by_cases hP : 1 < width P
  · rw [spanNodeEquiv_face hn P hP] at h
    exact ⟨hP, (Sum.inl.inj h).symm⟩
  · rw [spanNodeEquiv_side hn P hP] at h
    cases h

/-- The span tree has the ordered face labelling. -/
theorem spanTree_orderedFaceDual (hn : 2 ≤ n) (D : PolygonDissection n) :
    OrderedFaceDual D (spanTree (top hn D)) := by
  classical
  let t := spanTree (top hn D)
  let e := topVertexEquiv hn D
  let label := e.trans (spanNodeEquiv hn D)
  have hroot : e ⟨[], isVertex_nil t⟩ = top hn D := topVertexEquiv_root hn D
  have horder (u : t.Vertex) (F : faces D) (hu : label u = Sum.inl F) :
      childrenOrderedFrom D t F (back (e u)) label u := by
    obtain ⟨hP, rfl⟩ := face_label_of_eq hn hu
    intro v w i j hi hj
    obtain ⟨hir, hv⟩ := List.getElem?_eq_some_iff.mp ((topVertexEquiv_child hn D u v i).mp hi)
    obtain ⟨hjr, hw⟩ := List.getElem?_eq_some_iff.mp ((topVertexEquiv_child hn D u w j).mp hj)
    have hv' : label v = spanNodeEquiv hn D ((kids (e u)).get ⟨i,hir⟩) :=
      congrArg (spanNodeEquiv hn D) hv.symm
    have hw' : label w = spanNodeEquiv hn D ((kids (e u)).get ⟨j,hjr⟩) :=
      congrArg (spanNodeEquiv hn D) hw.symm
    rw [hv', hw']
    exact children_span_order hn _ hP ⟨i,hir⟩ ⟨j,hjr⟩
  refine ⟨label, ?_, fun u v => (topVertexEquiv_adj hn D u v).trans
    (dualAdj_span hn (e u) (e v)).symm, ?_, ?_⟩
  · change spanNodeEquiv hn D (e ⟨[], isVertex_nil t⟩) = faceRoot D
    rw [hroot, spanNode_top]
  · intro u F hu hf
    have he : e u = top hn D := (congrArg e (Subtype.ext hu)).trans hroot
    change childrenOrderedFrom D t F (rootDart n) label u
    simpa only [he, back_top_eq_rootDart] using horder u F hf
  · intro p u k F hu hf a ha
    change a ∈ incidentDarts D F (label p) at ha
    obtain ⟨hP, rfl⟩ := face_label_of_eq hn hf
    have hk := List.mem_of_getElem? ((topVertexEquiv_child hn D p u k).mp hu.symm)
    have he := eq_back_of_span_incidence hn hP hk (Finset.mem_filter.mp ha)
    rw [he]
    exact horder u _ hf

/-- An ordered face labelling determines an ordered span labelling. -/
theorem ordered_span_label (hn : 2 ≤ n) {t : BGW.PlaneTree}
    (label : t.Vertex ≃ FaceSideLabel D)
    (hr : label ⟨[], isVertex_nil t⟩ = faceRoot D)
    (ha : ∀ u v, t.vertexGraph.Adj u v ↔ faceSideAdj D (label u) (label v))
    (hro : ∀ u F, u.1 = [] → label u = Sum.inl F →
      childrenOrderedFrom D t F (rootDart n) label u)
    (hco : ∀ p u k F, p.1 ++ [k] = u.1 → label u = Sum.inl F →
      ∀ a ∈ incidentDarts D F (label p), childrenOrderedFrom D t F a label u) :
    let e := label.trans (spanNodeEquiv hn D).symm
    e ⟨[], isVertex_nil t⟩ = top hn D ∧
    (∀ u v, t.vertexGraph.Adj u v ↔ e v ∈ kids (e u) ∨ e u ∈ kids (e v)) ∧
    SpanLabelOrdered e := by
  let e := label.trans (spanNodeEquiv hn D).symm
  change e ⟨[], isVertex_nil t⟩ = _ ∧ _ ∧ SpanLabelOrdered e
  have hl (u : t.Vertex) : spanNodeEquiv hn D (e u) = label u := Equiv.apply_symm_apply _ _
  have he : e ⟨[], isVertex_nil t⟩ = top hn D := by
    apply (spanNodeEquiv hn D).injective
    exact (hl (⟨[], isVertex_nil t⟩ : t.Vertex)).trans (hr.trans (spanNode_top hn D).symm)
  have hg (u v : t.Vertex) : t.vertexGraph.Adj u v ↔
      e v ∈ kids (e u) ∨ e u ∈ kids (e v) := by
    rw [ha, ← hl u, ← hl v, dualAdj_span]
  refine ⟨he, hg, ?_⟩
  intro u v w i j r s hi hj hv hw
  have hP := width_one_lt_of_mem_kids (label_mem_kids_of_child hn e he hg u v i hi)
  have hu : label u = Sum.inl (spanFace hn (e u) hP) := (hl u).symm.trans
    (spanNodeEquiv_face hn _ hP)
  have ho : childrenOrderedFrom D t (spanFace hn (e u) hP) (back (e u)) label u := by
    rcases List.eq_nil_or_concat' u.1 with hn' | ⟨a,k,hk⟩
    · have ht : e u = top hn D := (congrArg e (Subtype.ext hn')).trans he
      simpa only [ht, back_top_eq_rootDart] using hro u _ hn' hu
    · let p : t.Vertex := ⟨a, (hk ▸ u.2).prefix⟩
      have hp := label_mem_kids_of_child hn e he hg p u k hk
      apply hco p u k _ hk.symm hu
      rw [← hl p, mem_incident_span hn hP]
      exact Or.inr ⟨hp,rfl⟩
  have hord := ho v w i j hi hj
  rw [← hl v, ← hl w, hv, hw] at hord
  exact hord.trans (children_span_order hn _ hP r s).symm

end BGW.Combinatorics.Dissection.Internal
