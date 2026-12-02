/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux6
public import Mathlib.Order.Preorder.Finite

/-!
# Uniqueness of the ordered span labelling

The root determines the orientation of each edge of a span-labelled tree. At each vertex an
increasing bijection on child indices must be the identity, so the span at every address is
forced by the labelling at the root.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

variable {n : ℕ} {D : PolygonDissection n} {t : BGW.PlaneTree}

/-- A vertex is adjacent to any child obtained by appending one index. -/
theorem adj_of_child_address {u v : t.Vertex} {i : ℕ} (h : v.1 = u.1 ++ [i]) :
    t.vertexGraph.Adj u v := by
  refine (vertexGraph_adj_iff t u v).mpr ⟨?_, Or.inl ⟨i, h⟩⟩
  intro he
  have hl := congrArg List.length (he ▸ h)
  simp at hl

/-- The interval tree has the correct root span. -/
theorem topVertexEquiv_root (hn : 2 ≤ n) (D : PolygonDissection n) :
    topVertexEquiv hn D ⟨[], isVertex_nil _⟩ = top hn D := by
  exact (Option.some.inj (spanAt_eq_spanVertexEquiv (top hn D)
    ⟨[], isVertex_nil _⟩)).symm

/-- Ordered child labels in the interval tree give the undirected parent-child graph. -/
theorem topVertexEquiv_adj (hn : 2 ≤ n) (D : PolygonDissection n)
    (u v : (spanTree (top hn D)).Vertex) :
    (spanTree (top hn D)).vertexGraph.Adj u v ↔
      topVertexEquiv hn D v ∈ kids (topVertexEquiv hn D u) ∨
      topVertexEquiv hn D u ∈ kids (topVertexEquiv hn D v) := by
  constructor
  · intro h
    rcases ((vertexGraph_adj_iff _ _ _).mp h).2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl (List.mem_of_getElem? ((topVertexEquiv_child hn D u v i).mp hi))
    · exact Or.inr (List.mem_of_getElem? ((topVertexEquiv_child hn D v u i).mp hi))
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      exact adj_of_child_address ((topVertexEquiv_child hn D u v i).mpr hi)
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      exact (adj_of_child_address ((topVertexEquiv_child hn D v u i).mpr hi)).symm

variable (hn : 2 ≤ n) (e : t.Vertex ≃ Span D)
variable (hroot : e ⟨[], isVertex_nil _⟩ = top hn D)
variable (hadj : ∀ u v, t.vertexGraph.Adj u v ↔ e v ∈ kids (e u) ∨ e u ∈ kids (e v))

include hroot hadj in
/-- A root-preserving graph labelling must carry a child to a child span. -/
theorem label_mem_kids_of_child :
    ∀ (u v : t.Vertex) (i : ℕ), v.1 = u.1 ++ [i] → e v ∈ kids (e u) := by
  suffices H : ∀ (a : List ℕ) (ha : t.IsVertex a) (v : t.Vertex) (i : ℕ),
      v.1 = a ++ [i] → e v ∈ kids (e ⟨a, ha⟩) by
    exact fun u => H u.1 u.2
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro ha v i hv
    rcases (hadj ⟨[], ha⟩ v).mp (adj_of_child_address hv) with h | h
    · exact h
    · exact (ne_top_of_kid hn h hroot).elim
  | append_singleton a k ih =>
    intro ha v i hv
    let p : t.Vertex := ⟨a, ha.prefix⟩
    let u : t.Vertex := ⟨a ++ [k], ha⟩
    have hpu : e u ∈ kids (e p) := ih p.2 u k rfl
    rcases (hadj u v).mp (adj_of_child_address hv) with h | h
    · exact h
    · obtain ⟨R, _, huniq⟩ := existsUnique_parent hn D (e u) (ne_top_of_kid hn hpu)
      have he : v = p := e.injective ((huniq _ h).trans (huniq _ hpu).symm)
      have hl := congrArg List.length hv
      rw [he] at hl
      simp [p] at hl

include hroot hadj in
/-- Conversely, any child span comes from a child of the labelled vertex. -/
theorem exists_child_of_label_mem_kids {u : t.Vertex} {Q : Span D} (hQ : Q ∈ kids (e u)) :
    ∃ (v : t.Vertex) (i : ℕ), v.1 = u.1 ++ [i] ∧ e v = Q := by
  obtain ⟨v, rfl⟩ := e.surjective Q
  have h := (hadj u v).mpr (Or.inl hQ)
  rcases ((vertexGraph_adj_iff t _ _).mp h).2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨v, i, hi, rfl⟩
  · have hu := label_mem_kids_of_child hn e hroot hadj v u i hi
    exact (lt_asymm (kid_width_lt hQ) (kid_width_lt hu)).elim

/-- Agreement of sibling order with the order in each list of child spans. -/
def SpanLabelOrdered (e : t.Vertex ≃ Span D) : Prop :=
  ∀ (u v w : t.Vertex) (i j : ℕ) (r s : Fin (kids (e u)).length),
    v.1 = u.1 ++ [i] → w.1 = u.1 ++ [j] →
    e v = (kids (e u)).get r → e w = (kids (e u)).get s → (i < j ↔ r < s)

include hroot hadj in
/-- Ordered graph labellings preserve child indices and the number of children. -/
theorem spanLabel_child_indices (horder : SpanLabelOrdered e)
    (u : t.Vertex) {s : BGW.PlaneTree} (hs : t.fringe? u.1 = some s) :
    s.rootDegree = (kids (e u)).length ∧
      ∀ (v : t.Vertex) (i : ℕ), v.1 = u.1 ++ [i] → (kids (e u))[i]? = some (e v) := by
  classical
  let v (i : Fin s.rootDegree) : t.Vertex :=
    ⟨u.1 ++ [i.1], (isVertex_append_singleton_iff hs _).mpr i.2⟩
  have hmem (i : Fin s.rootDegree) : e (v i) ∈ kids (e u) :=
    label_mem_kids_of_child hn e hroot hadj u (v i) i.1 rfl
  have hex (i : Fin s.rootDegree) :
      ∃ r : Fin (kids (e u)).length, (kids (e u)).get r = e (v i) :=
    List.mem_iff_get.mp (hmem i)
  let f (i : Fin s.rootDegree) : Fin (kids (e u)).length := Classical.choose (hex i)
  have hf (i : Fin s.rootDegree) : (kids (e u)).get (f i) = e (v i) :=
    Classical.choose_spec (hex i)
  have hmono : StrictMono f := by
    unfold SpanLabelOrdered at horder
    intro i j h
    exact (horder u (v i) (v j) i.1 j.1 (f i) (f j) rfl rfl (hf i).symm (hf j).symm).mp h
  have hsurj : Function.Surjective f := by
    intro r
    obtain ⟨w, i, hi, hw⟩ :=
      exists_child_of_label_mem_kids hn e hroot hadj (List.get_mem _ r)
    have hi' : i < s.rootDegree :=
      (isVertex_append_singleton_iff hs i).mp (hi ▸ w.2)
    let j : Fin s.rootDegree := ⟨i, hi'⟩
    have he : v j = w := Subtype.ext hi.symm
    exact ⟨j, (nodup_kids (e u)).get_inj_iff.mp ((hf j).trans (he ▸ hw))⟩
  have hlen : s.rootDegree = (kids (e u)).length := by
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨hmono.injective, hsurj⟩)
  refine ⟨hlen, ?_⟩
  intro w i hi
  have hi' : i < s.rootDegree := (isVertex_append_singleton_iff hs i).mp (hi ▸ w.2)
  let j : Fin s.rootDegree := ⟨i,hi'⟩
  have hval : (f j).1 = i := by
    have hcast : StrictMono (fun k => (f k).cast hlen.symm) :=
      (Fin.cast_strictMono hlen.symm).comp hmono
    exact congrArg Fin.val (hcast.apply_eq (x := j))
  have he : v j = w := Subtype.ext hi.symm
  have hget : (kids (e u))[(f j).1]? = some (e w) :=
    List.getElem?_eq_some_iff.mpr ⟨(f j).2, (hf j).trans (congrArg e he)⟩
  rwa [hval] at hget

private theorem eq_of_same_vertex_addresses {t s : BGW.PlaneTree}
    (h : ∀ a, t.IsVertex a ↔ s.IsVertex a) : t = s := by
  induction t generalizing s with
  | node ts ih =>
    have hlen : ts.length = s.children.length := by
      have hdeg (i : ℕ) : i < ts.length ↔ i < s.children.length := by
        simpa [rootDegree] using h [i]
      have h₁ := (hdeg ts.length).not.mp (Nat.lt_irrefl _)
      have h₂ := (hdeg s.children.length).not.mpr (Nat.lt_irrefl _)
      omega
    apply BGW.PlaneTree.ext
    rw [children_node]
    apply List.ext_getElem hlen
    intro i hi hj
    apply ih _ (List.getElem_mem hi)
    intro a
    simpa [IsVertex, fringe?_cons, List.getElem?_eq_getElem, hi, hj] using h (i :: a)

include hroot hadj in
/-- Each address in an ordered labelling has the span determined by recursive lookup. -/
theorem label_eq_spanAt (horder : SpanLabelOrdered e) :
    ∀ (u : t.Vertex), spanAt (top hn D) u.1 = some (e u) := by
  suffices H : ∀ (a : List ℕ) (ha : t.IsVertex a),
      spanAt (top hn D) a = some (e ⟨a,ha⟩) by
    exact fun u => H u.1 u.2
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro ha
    exact congrArg some hroot.symm
  | append_singleton a i ih =>
    intro ha
    let u : t.Vertex := ⟨a, ha.prefix⟩
    let v : t.Vertex := ⟨a ++ [i], ha⟩
    obtain ⟨s, hs⟩ := u.2
    have hget := (spanLabel_child_indices hn e hroot hadj horder u hs).2 v i rfl
    rw [spanAt_append, ih u.2, Option.bind_some]
    simpa [spanAt] using hget

include hroot hadj in
/-- The labelled ordered tree is the canonical interval tree. -/
theorem eq_spanTree_of_ordered_label (horder : SpanLabelOrdered e) :
    t = spanTree (top hn D) := by
  apply eq_of_same_vertex_addresses
  intro a
  constructor
  · intro ha
    have h := label_eq_spanAt hn e hroot hadj horder ⟨a,ha⟩
    change spanAt (top hn D) a = _ at h
    exact ⟨spanTree (e ⟨a,ha⟩), by simp [fringe?_spanTree, h]⟩
  · intro ha
    let v : (spanTree (top hn D)).Vertex := ⟨a,ha⟩
    obtain ⟨u, hu⟩ := e.surjective (topVertexEquiv hn D v)
    have h : spanAt (top hn D) u.1 = spanAt (top hn D) a :=
      (label_eq_spanAt hn e hroot hadj horder u).trans
        ((congrArg some hu).trans (spanAt_eq_spanVertexEquiv _ v).symm)
    have ha' := spanAt_eq_spanVertexEquiv (top hn D) v
    obtain ⟨b, _, huniq⟩ := existsUnique_spanAt (top hn D) (topVertexEquiv hn D v)
      (span_inside_top hn D _)
    have he : u.1 = a := (huniq _ (h.trans ha')).trans (huniq _ ha').symm
    exact he ▸ u.2

end BGW.Combinatorics.Dissection.Internal
