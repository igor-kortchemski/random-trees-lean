/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux7

/-!
# Reversing and planting vertex addresses

Reflection reverses the finite initial segment of child indices at each vertex. Planting prefixes
a zero to every address and adds one new vertex at the empty address.
-/

@[expose] public section

namespace BGW.PlaneTree.Internal

variable {t s : PlaneTree}

/-- The opposite index in a vertex’s ordered list of children. -/
def reversedIndex (t : PlaneTree) (i : ℕ) : ℕ := t.rootDegree - 1 - i

/-- Reflect an address by reversing its index at each successive fringe subtree. -/
def reverseAddress (t : PlaneTree) : List ℕ → Option (List ℕ)
  | [] => some []
  | i :: a =>
    t.children[i]?.bind (fun s => (reverseAddress s a).map (reversedIndex t i :: ·))

section Reverse

variable (M : PlaneTree → PlaneTree)
variable (hM : ∀ xs, M (node xs) = node (xs.map M).reverse)

include hM in
private theorem children_map_reverse (t : PlaneTree) :
    (M t).children = (t.children.map M).reverse := by
  have h := hM t.children
  simpa using congrArg children h

include hM in
private theorem rootDegree_reverse (t : PlaneTree) : (M t).rootDegree = t.rootDegree := by
  simp [rootDegree, children_map_reverse M hM]

include hM in
private theorem reverse_child_get {i : ℕ} (h : t.children[i]? = some s) :
    (M t).children[reversedIndex t i]? = some (M s) := by
  obtain ⟨hi,hs⟩ := List.getElem?_eq_some_iff.mp h
  rw [children_map_reverse M hM]
  have hl : reversedIndex t i < (t.children.map M).reverse.length := by
    simp only [rootDegree, reversedIndex, List.length_reverse, List.length_map]
    omega
  apply List.getElem?_eq_some_iff.mpr
  refine ⟨hl, ?_⟩
  rw [List.getElem_reverse, List.getElem_map]
  have he : (t.children.map M).length - 1 - reversedIndex t i = i := by
    simp only [List.length_map, reversedIndex, rootDegree]
    omega
  exact congrArg M ((getElem_congr rfl he _).trans hs)

include hM in
/-- Reversing the order at every node is an involution. -/
theorem reverse_involutive : Function.Involutive M := by
  intro t
  induction t with
  | node ts ih =>
    rw [hM, hM, List.map_reverse, List.reverse_reverse, List.map_map]
    congr 1
    exact (List.map_congr_left fun s hs => ih s hs).trans (List.map_id ts)

private theorem reverseAddress_isSome_iff (t : PlaneTree) (a : List ℕ) :
    (reverseAddress t a).isSome ↔ t.IsVertex a := by
  induction a generalizing t with
  | nil => simp [reverseAddress]
  | cons i a ih =>
    simp only [reverseAddress, IsVertex, fringe?_cons]
    cases hc : t.children[i]? with
    | none => simp
    | some s => simpa only [Option.bind_some, Option.isSome_map, IsVertex] using ih s

include hM in
private theorem reverseAddress_fringe {a b : List ℕ} (h : reverseAddress t a = some b) :
    (M t).fringe? b = (t.fringe? a).map M ∧ reverseAddress (M t) b = some a := by
  induction a generalizing t b with
  | nil =>
    have he : [] = b := Option.some.inj h
    subst b
    exact ⟨rfl,rfl⟩
  | cons i a ih =>
    obtain ⟨s,hs,hsa⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hsa
    have hget := reverse_child_get M hM hs
    obtain ⟨hfringe, hrev⟩ := ih hc
    have hi := (List.getElem?_eq_some_iff.mp hs).1
    have he : reversedIndex (M t) (reversedIndex t i) = i := by
      unfold reversedIndex
      rw [rootDegree_reverse M hM]
      change i < t.rootDegree at hi
      omega
    constructor
    · simpa only [fringe?_cons, hget, hs, Option.bind_some] using hfringe
    · simp [reverseAddress, hget, hrev, he]

private theorem reverseAddress_append {a b : List ℕ} (h : t.fringe? a = some s) :
    reverseAddress t (a ++ b) =
      (reverseAddress t a).bind (fun q => (reverseAddress s b).map (q ++ ·)) := by
  induction a generalizing t with
  | nil => cases Option.some.inj h; simp [reverseAddress]
  | cons i a ih =>
    obtain ⟨v,hv,ha⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append, reverseAddress, hv, Option.bind_some, ih ha]
    cases hq : reverseAddress v a <;> simp [reverseAddress,hv,hq,Option.map_map,Function.comp_def]

/-- The reflection of a certified address is defined. -/
theorem reverseAddress_valid (u : t.Vertex) : (reverseAddress t u.1).isSome :=
  (reverseAddress_isSome_iff t u.1).mpr u.2

include hM in
/-- Reflecting indices gives a bijection onto the reflected tree's vertices. -/
@[no_expose] noncomputable def reverseVertexEquiv (t : PlaneTree) : t.Vertex ≃ (M t).Vertex := by
  let addr (u : t.Vertex) := (reverseAddress t u.1).get (reverseAddress_valid u)
  have haddr (u : t.Vertex) : reverseAddress t u.1 = some (addr u) := (Option.some_get _).symm
  have hv (u : t.Vertex) : (M t).IsVertex (addr u) := by
    obtain ⟨r,hr⟩ := u.2
    exact ⟨M r, (reverseAddress_fringe M hM (haddr u)).1.trans
      (by rw [hr]; rfl)⟩
  refine Equiv.ofBijective (fun u => ⟨addr u,hv u⟩) ⟨?_,?_⟩
  · intro u v he
    have haddr' : addr u = addr v := congrArg (fun x : (M t).Vertex => x.1) he
    apply Subtype.ext
    exact Option.some.inj (((reverseAddress_fringe M hM (haddr u)).2.symm.trans
      (congrArg (reverseAddress (M t)) haddr')).trans (reverseAddress_fringe M hM (haddr v)).2)
  · intro v
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (reverseAddress_valid v)
    have hb' : reverseAddress t b = some v.1 := by
      have h := (reverseAddress_fringe M hM hb).2
      rwa [reverse_involutive M hM t] at h
    let u : t.Vertex := ⟨b, (reverseAddress_isSome_iff t b).mp (Option.isSome_of_eq_some hb')⟩
    exact ⟨u, Subtype.ext (Option.some.inj ((haddr u).symm.trans hb'))⟩

include hM in
/-- The vertex bijection reads the reflected address. -/
theorem reverseAddress_eq_reverseVertexEquiv (u : t.Vertex) :
    reverseAddress t u.1 = some ((reverseVertexEquiv M hM t u).1) :=
  (Option.some_get _).symm

include hM in
/-- The root address is preserved by reflection. -/
theorem reverseVertexEquiv_root :
    reverseVertexEquiv M hM t ⟨[], isVertex_nil _⟩ = ⟨[], isVertex_nil _⟩ := by
  apply Subtype.ext
  have h := reverseAddress_eq_reverseVertexEquiv M hM (⟨[],isVertex_nil t⟩ : t.Vertex)
  exact (Option.some.inj h).symm

include hM in
/-- The fringe at the reflected address is the mirror of the original fringe. -/
theorem fringe_reverseVertexEquiv (u : t.Vertex) :
    (M t).fringe? (reverseVertexEquiv M hM t u).1 = (t.fringe? u.1).map M :=
  (reverseAddress_fringe M hM (reverseAddress_eq_reverseVertexEquiv M hM u)).1

include hM in
/-- Appending a child index corresponds to appending its reversed index. -/
theorem reverseVertexEquiv_child {u v : t.Vertex} {i : ℕ} (hs : t.fringe? u.1 = some s)
    (h : v.1 = u.1 ++ [i]) :
    (reverseVertexEquiv M hM t v).1 =
      (reverseVertexEquiv M hM t u).1 ++ [s.rootDegree - 1 - i] := by
  have hi := (isVertex_append_singleton_iff hs i).mp (h ▸ v.2)
  have hil : i < s.children.length := hi
  have hget := List.getElem?_eq_getElem (l := s.children) hil
  have hr := reverseAddress_eq_reverseVertexEquiv M hM v
  rw [h, reverseAddress_append hs, reverseAddress_eq_reverseVertexEquiv M hM u,
    Option.bind_some, reverseAddress, hget] at hr
  exact (Option.some.inj hr).symm

include hM in
/-- Reflecting addresses preserves adjacency in both directions. -/
theorem reverseVertexEquiv_adj (u v : t.Vertex) :
    (M t).vertexGraph.Adj (reverseVertexEquiv M hM t u) (reverseVertexEquiv M hM t v) ↔
      t.vertexGraph.Adj u v := by
  have hforward (r : PlaneTree) (x y : r.Vertex) (h : r.vertexGraph.Adj x y) :
      (M r).vertexGraph.Adj (reverseVertexEquiv M hM r x) (reverseVertexEquiv M hM r y) := by
    rcases ((vertexGraph_adj_iff _ _ _).mp h).2 with ⟨i, hi⟩ | ⟨i,hi⟩
    · obtain ⟨s,hs⟩ := x.2
      exact Combinatorics.Dissection.Internal.adj_of_child_address
        (reverseVertexEquiv_child M hM hs hi)
    · obtain ⟨s,hs⟩ := y.2
      exact (Combinatorics.Dissection.Internal.adj_of_child_address
        (reverseVertexEquiv_child M hM hs hi)).symm
  refine ⟨?_, hforward t u v⟩
  intro h
  have h' := hforward (M t) _ _ h
  have hu := reverseAddress_eq_reverseVertexEquiv M hM u
  have hv := reverseAddress_eq_reverseVertexEquiv M hM v
  have hu' := Option.some.inj ((reverseAddress_eq_reverseVertexEquiv M hM
    (reverseVertexEquiv M hM t u)).symm.trans (reverseAddress_fringe M hM hu).2)
  have hv' := Option.some.inj ((reverseAddress_eq_reverseVertexEquiv M hM
    (reverseVertexEquiv M hM t v)).symm.trans (reverseAddress_fringe M hM hv).2)
  rcases ((vertexGraph_adj_iff _ _ _).mp h').2 with ⟨i,hi⟩ | ⟨i,hi⟩
  · rw [hu', hv'] at hi
    exact Combinatorics.Dissection.Internal.adj_of_child_address hi
  · rw [hu', hv'] at hi
    exact (Combinatorics.Dissection.Internal.adj_of_child_address hi).symm


include hM in
/-- A child of a reflected vertex comes from the original vertex's opposite child index. -/
theorem reverseVertexEquiv_child_inv {u v : t.Vertex} {j : ℕ}
    (hs : t.fringe? u.1 = some s)
    (h : (reverseVertexEquiv M hM t v).1 = (reverseVertexEquiv M hM t u).1 ++ [j]) :
    ∃ i : ℕ, v.1 = u.1 ++ [i] ∧ j = reversedIndex s i := by
  have hAdj := (reverseVertexEquiv_adj M hM u v).mp
    (Combinatorics.Dissection.Internal.adj_of_child_address h)
  rcases ((vertexGraph_adj_iff _ _ _).mp hAdj).2 with ⟨i,hi⟩ | ⟨i,hi⟩
  · have he := reverseVertexEquiv_child M hM hs hi
    exact ⟨i,hi, List.singleton_inj.mp (List.append_cancel_left (h.symm.trans he))⟩
  · obtain ⟨r,hr⟩ := v.2
    have hu := reverseVertexEquiv_child M hM hr hi
    have h₁ := congrArg List.length h
    have h₂ := congrArg List.length hu
    simp only [List.length_append,List.length_singleton] at h₁ h₂
    omega

end Reverse

/-- Root insertion sends every old address to its zero-prefixed address. -/
def prefixedVertex (t : PlaneTree) (u : t.Vertex) : (node [t]).Vertex :=
  ⟨0 :: u.1, by obtain ⟨s,hs⟩ := u.2; exact ⟨s, by simpa [fringe?_node_cons] using hs⟩⟩

/-- Adding a unary root splits the vertex type into the root and the old vertices. -/
noncomputable def prefixedVertexEquiv (t : PlaneTree) : Unit ⊕ t.Vertex ≃ (node [t]).Vertex := by
  let f : Unit ⊕ t.Vertex → (node [t]).Vertex
    | Sum.inl _ => ⟨[], isVertex_nil _⟩
    | Sum.inr u => prefixedVertex t u
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    have hh := congrArg (fun z : (node [t]).Vertex => z.1) h
    cases x <;> cases y <;> simp [f,prefixedVertex] at hh ⊢
    exact Subtype.ext hh
  · rintro ⟨a,ha⟩
    cases a with
    | nil => exact ⟨Sum.inl (),rfl⟩
    | cons i a =>
      obtain ⟨s,hs⟩ := ha
      cases i with
      | zero =>
        exact ⟨Sum.inr ⟨a,s,by simpa [fringe?_node_cons] using hs⟩,rfl⟩
      | succ i =>
        simp at hs

/-- Edges between two old vertices are preserved by planting. -/
theorem prefixedVertex_adj (u v : t.Vertex) :
    (node [t]).vertexGraph.Adj (prefixedVertex t u) (prefixedVertex t v) ↔
      t.vertexGraph.Adj u v := by
  rw [vertexGraph_adj_iff,vertexGraph_adj_iff]
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨fun he => hne (congrArg (prefixedVertex t) he), ?_⟩
    simpa [prefixedVertex] using h
  · rintro ⟨hne,h⟩
    refine ⟨?_, by simpa [prefixedVertex] using h⟩
    intro he
    apply hne
    apply Subtype.ext
    have h' := congrArg (fun z : (node [t]).Vertex => z.1) he
    simpa [prefixedVertex] using h'

/-- The added root is adjacent only to the old root. -/
theorem prefixedVertex_root_adj (u : t.Vertex) :
    (node [t]).vertexGraph.Adj ⟨[], isVertex_nil _⟩ (prefixedVertex t u) ↔ u.1 = [] := by
  constructor
  · intro h
    rcases ((vertexGraph_adj_iff _ _ _).mp h).2 with ⟨i,hi⟩ | ⟨i,hi⟩
    · have hlen := congrArg List.length hi
      simp [prefixedVertex] at hlen
      exact hlen
    · simp [prefixedVertex] at hi
  · intro h
    apply Combinatorics.Dissection.Internal.adj_of_child_address (i := 0)
    simp [prefixedVertex,h]

end BGW.PlaneTree.Internal
