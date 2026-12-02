/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.ShapeExploration

/-!
# Concrete test fixtures for Find and OFind

All terminal computations use the public reachability characterizations. Finite plane trees are
viewed in positive-address coordinates, and no classical step choice is evaluated by computation.
-/

noncomputable section

open Filter Set
open BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine

private def fixtureEligible (inc : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent x.1 v w ∧ ∀ r, b = some r →
    if inc then r < edgeLabel x v w else edgeLabel x v w < r

private def fixtureCandidate (inc : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option ℝ) (v w : Address) : Prop :=
  fixtureEligible inc x b v w ∧ ∀ z, fixtureEligible inc x b v z →
    if inc then edgeLabel x v w ≤ edgeLabel x v z else edgeLabel x v z ≤ edgeLabel x v w

private def fixtureTransition (inc : Bool) (x : EdgeMarkedTree ℝ)
    (s t : Option ℝ × Address) : Prop :=
  (∃! w, fixtureCandidate inc x s.1 s.2 w) ∧ fixtureCandidate inc x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)

private theorem fixtureTransition_of_one {inc : Bool} {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (h : fixtureEligible inc x b v w)
    (huniq : ∀ z, fixtureEligible inc x b v z → z = w) :
    fixtureTransition inc x (b, v) (some (edgeLabel x v w), w) := by
  have hc : fixtureCandidate inc x b v w := ⟨h, fun z hz => by
    rw [huniq z hz]
    cases inc <;> simp⟩
  exact ⟨⟨w, hc, fun z hz => huniq z hz.1⟩, hc, rfl⟩

private theorem fixtureTransition_of_candidate {inc : Bool} {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (hc : fixtureCandidate inc x b v w)
    (huniq : ∀ z, fixtureCandidate inc x b v z → z = w) :
    fixtureTransition inc x (b, v) (some (edgeLabel x v w), w) :=
  ⟨⟨w, hc, huniq⟩, hc, rfl⟩

private theorem fixtureTransition_of_find_min {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (hw : fixtureEligible true x b v w)
    (hmin : ∀ z, fixtureEligible true x b v z → z ≠ w →
      edgeLabel x v w < edgeLabel x v z) :
    fixtureTransition true x (b, v) (some (edgeLabel x v w), w) := by
  apply fixtureTransition_of_candidate
  · refine ⟨hw, fun z hz => ?_⟩
    by_cases hzw : z = w
    · subst z; exact le_rfl
    · exact (hmin z hz hzw).le
  · intro z hz
    by_contra hzw
    have hlt := hmin z hz.1 hzw
    exact (not_le_of_gt hlt) (hz.2 w hw)

private theorem fixtureTransition_of_ofind_max {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (hw : fixtureEligible false x b v w)
    (hmax : ∀ z, fixtureEligible false x b v z → z ≠ w →
      edgeLabel x v z < edgeLabel x v w) :
    fixtureTransition false x (b, v) (some (edgeLabel x v w), w) := by
  apply fixtureTransition_of_candidate
  · refine ⟨hw, fun z hz => ?_⟩
    by_cases hzw : z = w
    · subst z; exact le_rfl
    · exact (hmax z hz hzw).le
  · intro z hz
    by_contra hzw
    have hlt := hmax z hz.1 hzw
    exact (not_le_of_gt hlt) (hz.2 w hw)

private theorem fixtureTerminal_unique {inc : Bool} {x : EdgeMarkedTree ℝ}
    {p s t : Option ℝ × Address} (hs : Relation.ReflTransGen (fixtureTransition inc x) p s)
    (ht : Relation.ReflTransGen (fixtureTransition inc x) p t)
    (hs' : ∀ z, ¬fixtureEligible inc x s.1 s.2 z)
    (ht' : ∀ z, ¬fixtureEligible inc x t.1 t.2 z) : s = t := by
  induction hs using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl =>
    rcases ht.cases_head with h | ⟨_, h, _⟩
    · exact h
    · exact (hs' _ h.2.1.1).elim
  | @head p q hp hq ih =>
    rcases ht.cases_head with rfl | ⟨b, hb, hbt⟩
    · exact (ht' _ hp.2.1.1).elim
    · obtain ⟨w, _, huniq⟩ := hp.1
      have hqb : q.2 = b.2 := (huniq _ hp.2.1).trans (huniq _ hb.2.1).symm
      have heq : q = b := Prod.ext (by rw [hp.2.2, hb.2.2, hqb]) hqb
      exact ih (heq.symm ▸ hbt) ht'

private theorem fixtureFindStep {x : EdgeMarkedTree ℝ} {v w : Address} {b : Option ℝ}
    (hchain : Relation.ReflTransGen (fixtureTransition true x) (none, v) (b, w))
    (hp : Present x.1 w) (hstop : ∀ z, ¬fixtureEligible true x b w z) :
    findStep x v = w := by
  have hreach : FindReaches x v w := (findReaches_iff _ _ _).mpr ⟨b, hchain, hp, hstop⟩
  refine findStep_eq ⟨_, hreach, fun z hz => ?_⟩ hreach
  obtain ⟨c, hzc, _, hzs⟩ := (findReaches_iff _ _ _).mp hz
  exact congrArg Prod.snd (fixtureTerminal_unique (inc := true) (x := x) hzc hchain hzs hstop)

private theorem fixtureOFindStep {x : EdgeMarkedTree ℝ} {v w : Address} {b : Option ℝ}
    (hchain : Relation.ReflTransGen (fixtureTransition false x) (none, v) (b, w))
    (hp : Present x.1 w) (hstop : ∀ z, ¬fixtureEligible false x b w z) :
    ofindStep x v = w := by
  have hreach : OFindReaches x v w := (ofindReaches_iff _ _ _).mpr ⟨b, hchain, hp, hstop⟩
  refine ofindStep_eq ⟨_, hreach, fun z hz => ?_⟩ hreach
  obtain ⟨c, hzc, _, hzs⟩ := (ofindReaches_iff _ _ _).mp hz
  exact congrArg Prod.snd (fixtureTerminal_unique (inc := false) (x := x) hzc hchain hzs hstop)

private theorem not_findReaches_of_two_candidates {x : EdgeMarkedTree ℝ} {v a b : Address}
    (ha : fixtureCandidate true x none v a) (hb : fixtureCandidate true x none v b)
    (hab : a ≠ b) : ¬∃ w, FindReaches x v w := by
  rintro ⟨w, h⟩
  obtain ⟨c, hchain, _, hstop⟩ := (findReaches_iff _ _ _).mp h
  rcases hchain.cases_head with heq | ⟨_, hfirst, _⟩
  · cases heq
    exact hstop a ha.1
  · obtain ⟨u, _, huniq⟩ := hfirst.1
    exact hab ((huniq a ha).trans (huniq b hb).symm)

private theorem not_ofindReaches_of_two_candidates {x : EdgeMarkedTree ℝ} {v a b : Address}
    (ha : fixtureCandidate false x none v a) (hb : fixtureCandidate false x none v b)
    (hab : a ≠ b) : ¬∃ w, OFindReaches x v w := by
  rintro ⟨w, h⟩
  obtain ⟨c, hchain, _, hstop⟩ := (ofindReaches_iff _ _ _).mp h
  rcases hchain.cases_head with heq | ⟨_, hfirst, _⟩
  · cases heq
    exact hstop a ha.1
  · obtain ⟨u, _, huniq⟩ := hfirst.1
    exact hab ((huniq a ha).trans (huniq b hb).symm)

private theorem present_finite (t : PlaneTree) (u : Address) :
    Present t.toLocallyFinite u ↔ u ∈ t.vertices.map PlaneTree.positiveAddress := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present h
    exact List.mem_map.mpr ⟨v, (PlaneTree.mem_vertices_iff _ _).mpr
      ((PlaneTree.present_toLocallyFinite _ _).mp h), rfl⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact (PlaneTree.present_toLocallyFinite _ _).mpr ((PlaneTree.mem_vertices_iff _ _).mp hv)

private noncomputable def finiteNeighbors (t : PlaneTree) (u : Address) : List Address :=
  (t.vertices.map PlaneTree.positiveAddress).filter fun v =>
    u ∈ t.vertices.map PlaneTree.positiveAddress ∧
      ((u ≠ [] ∧ u.dropLast = v) ∨ (v ≠ [] ∧ v.dropLast = u))

private theorem mem_finiteNeighbors {t : PlaneTree} {u v : Address} :
    v ∈ finiteNeighbors t u ↔ TreeAdjacent t.toLocallyFinite u v := by
  simp only [finiteNeighbors, List.mem_filter]
  rw [TreeAdjacent, present_finite, present_finite]
  aesop

private theorem fixtureTreeAdjacent_comm {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) : TreeAdjacent T v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem fixtureEdgeLabel_eq_left {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hu : u ≠ []) (h : v = u.dropLast) :
    edgeLabel x u v = x.2 u := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_left ⟨hu, h⟩]

private theorem fixtureEdgeLabel_eq_right {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hv : v ≠ []) (h : u = v.dropLast) :
    edgeLabel x u v = x.2 v := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_right]
  rintro ⟨-, heq⟩
  have hlen := congrArg List.length heq
  have hlen' := congrArg List.length h
  simp only [List.length_dropLast] at hlen hlen'
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  omega

private theorem fixtureEdgeLabel_comm {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeLabel x u v = edgeLabel x v u := by
  have hs := fixtureTreeAdjacent_comm h
  rcases h.2.2 with huv | hvu
  · rw [fixtureEdgeLabel_eq_left h huv.1 huv.2.symm,
      fixtureEdgeLabel_eq_right hs huv.1 huv.2.symm]
  · rw [fixtureEdgeLabel_eq_right h hvu.1 hvu.2.symm,
      fixtureEdgeLabel_eq_left hs hvu.1 hvu.2.symm]

private def singletonPlane : PlaneTree := .leaf
private def singletonTree : EdgeMarkedTree ℝ := (singletonPlane.toLocallyFinite, fun _ => 0)

private theorem singleton_noNeighbor (z : Address) : ¬TreeAdjacent singletonTree.1 [] z := by
  intro h
  have hz := mem_finiteNeighbors.mpr h
  simp [finiteNeighbors, singletonPlane] at hz

private theorem singleton_find : findStep singletonTree [] = [] := by
  apply fixtureFindStep (b := none) Relation.ReflTransGen.refl (present_nil _)
  intro z hz
  exact singleton_noNeighbor z hz.1

private theorem singleton_ofind : ofindStep singletonTree [] = [] := by
  apply fixtureOFindStep (b := none) Relation.ReflTransGen.refl (present_nil _)
  intro z hz
  exact singleton_noNeighbor z hz.1

example : findOFindLabel 0 0 singletonTree [] = some 0 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, singleton_ofind]

example : (pointedEVTruncate 0 (pointedFindOFind 0 0 (pointedShape singletonTree))).1 =
    some 0 := by
  change findOFindLabel 0 0 singletonTree [] = some 0
  norm_num [findOFindLabel, findLabel, ofindLabel, singleton_ofind]

example (u : Address) (hu : Present (truncate 0 singletonTree.1).toLocallyFinite u) : u = [] := by
  rw [present_finite] at hu
  simpa [singletonTree, singletonPlane, truncate] using hu

private theorem singleton_distinct : GenuineLabelsDistinct singletonTree := by
  intro u v hu hv hp hq _
  change Present singletonPlane.toLocallyFinite u at hp
  rw [present_finite] at hp
  simp [singletonPlane, PlaneTree.positiveAddress] at hp
  exact (hu hp).elim

example : ∃! i : Fin (vertexCount singletonTree.1),
    (findStep singletonTree)^[i.1] [] = [] :=
  findStep_iterate_unique_of_finite singletonTree
    (PlaneTree.finiteVertices_toLocallyFinite _) singleton_distinct (present_nil _)

example : ofindLabel (vertexCount singletonTree.1 - 1) singletonTree [] =
    some (1 - (vertexCount singletonTree.1 : ℤ)) :=
  ofindLabel_card_sub_one_root singletonTree
    (PlaneTree.finiteVertices_toLocallyFinite _) singleton_distinct

private def tiedBranchPlane : PlaneTree := .node [.leaf, .node [.leaf]]

private def tiedBranchMark (u : Address) : ℝ :=
  if u = [1] ∨ u = [2] then 1 else if u = [2, 1] then 2 else 0

private def tiedBranch : EdgeMarkedTree ℝ := (tiedBranchPlane.toLocallyFinite, tiedBranchMark)

private theorem tiedBranch_adjacent_root_one : TreeAdjacent tiedBranch.1 [] [1] := by
  change TreeAdjacent tiedBranchPlane.toLocallyFinite [] [1]
  rw [← mem_finiteNeighbors]
  simp [finiteNeighbors, tiedBranchPlane, PlaneTree.positiveAddress]

private theorem tiedBranch_adjacent_root_two : TreeAdjacent tiedBranch.1 [] [2] := by
  change TreeAdjacent tiedBranchPlane.toLocallyFinite [] [2]
  rw [← mem_finiteNeighbors]
  simp [finiteNeighbors, tiedBranchPlane, PlaneTree.positiveAddress]

private theorem tiedBranch_edge_one : edgeLabel tiedBranch [] [1] = 1 := by
  rw [edgeLabel, ite_eq_left tiedBranch_adjacent_root_one]
  simp [tiedBranch, tiedBranchMark]

private theorem tiedBranch_edge_two : edgeLabel tiedBranch [] [2] = 1 := by
  rw [edgeLabel, ite_eq_left tiedBranch_adjacent_root_two]
  simp [tiedBranch, tiedBranchMark]

private theorem tiedBranch_candidate_one : fixtureCandidate true tiedBranch none [] [1] := by
  refine ⟨⟨tiedBranch_adjacent_root_one, by simp⟩, ?_⟩
  intro z hz
  simp [tiedBranch_edge_one]
  have hzn := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, tiedBranchPlane, PlaneTree.positiveAddress] at hzn
  rcases hzn with rfl | rfl
  · simp [tiedBranch_edge_one]
  · simp [tiedBranch_edge_two]

private theorem tiedBranch_candidate_two : fixtureCandidate true tiedBranch none [] [2] := by
  refine ⟨⟨tiedBranch_adjacent_root_two, by simp⟩, ?_⟩
  intro z hz
  simp [tiedBranch_edge_two]
  have hzn := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, tiedBranchPlane, PlaneTree.positiveAddress] at hzn
  rcases hzn with rfl | rfl
  · simp [tiedBranch_edge_one]
  · simp [tiedBranch_edge_two]

example : ¬∃ w, FindReaches tiedBranch [] w :=
  not_findReaches_of_two_candidates tiedBranch_candidate_one tiedBranch_candidate_two (by simp)

example : findStep tiedBranch [] = [] :=
  findStep_eq_self (fun h => not_findReaches_of_two_candidates tiedBranch_candidate_one
    tiedBranch_candidate_two (by simp) h.exists)


private def siblingPlane : PlaneTree := .node [.leaf, .leaf]

private def siblingMark (a b : ℝ) (u : Address) : ℝ :=
  if u = [1] then a else if u = [2] then b else 0

private def siblingTree (a b : ℝ) : EdgeMarkedTree ℝ :=
  (siblingPlane.toLocallyFinite, siblingMark a b)

private theorem present_sibling (a b : ℝ) (u : Address) :
    Present (siblingTree a b).1 u ↔ u = [] ∨ u = [1] ∨ u = [2] := by
  change Present siblingPlane.toLocallyFinite u ↔ _
  rw [present_finite]
  simp [siblingPlane, PlaneTree.positiveAddress]

private theorem sibling_neighbors_root (a b : ℝ) (z : Address) :
    TreeAdjacent (siblingTree a b).1 [] z ↔ z = [1] ∨ z = [2] := by
  change TreeAdjacent siblingPlane.toLocallyFinite [] z ↔ _
  rw [← mem_finiteNeighbors]
  simp [finiteNeighbors, siblingPlane, PlaneTree.positiveAddress]

private theorem sibling_neighbors_one (a b : ℝ) (z : Address) :
    TreeAdjacent (siblingTree a b).1 [1] z ↔ z = [] := by
  change TreeAdjacent siblingPlane.toLocallyFinite [1] z ↔ _
  rw [← mem_finiteNeighbors]
  simp [finiteNeighbors, siblingPlane, PlaneTree.positiveAddress]

private theorem sibling_neighbors_two (a b : ℝ) (z : Address) :
    TreeAdjacent (siblingTree a b).1 [2] z ↔ z = [] := by
  change TreeAdjacent siblingPlane.toLocallyFinite [2] z ↔ _
  rw [← mem_finiteNeighbors]
  simp [finiteNeighbors, siblingPlane, PlaneTree.positiveAddress]

private theorem sibling_edge_root_one (a b : ℝ) : edgeLabel (siblingTree a b) [] [1] = a := by
  have h := (sibling_neighbors_root a b [1]).mpr (Or.inl rfl)
  rw [edgeLabel, ite_eq_left h]
  simp [siblingTree, siblingMark]

private theorem sibling_edge_root_two (a b : ℝ) : edgeLabel (siblingTree a b) [] [2] = b := by
  have h := (sibling_neighbors_root a b [2]).mpr (Or.inr rfl)
  rw [edgeLabel, ite_eq_left h]
  simp [siblingTree, siblingMark]

private theorem sibling_edge_one_root (a b : ℝ) : edgeLabel (siblingTree a b) [1] [] = a := by
  have h := (sibling_neighbors_one a b []).mpr rfl
  rw [edgeLabel, ite_eq_left h]
  simp [siblingTree, siblingMark]

private theorem sibling_edge_two_root (a b : ℝ) : edgeLabel (siblingTree a b) [2] [] = b := by
  have h := (sibling_neighbors_two a b []).mpr rfl
  rw [edgeLabel, ite_eq_left h]
  simp [siblingTree, siblingMark]

private theorem sibling_find_root {a b : ℝ} (hab : a < b) :
    findStep (siblingTree a b) [] = [1] := by
  have he1 : fixtureEligible true (siblingTree a b) none [] [1] :=
    ⟨(sibling_neighbors_root a b _).mpr (Or.inl rfl), by simp⟩
  have he2 : fixtureEligible true (siblingTree a b) none [] [2] :=
    ⟨(sibling_neighbors_root a b _).mpr (Or.inr rfl), by simp⟩
  have hc : fixtureCandidate true (siblingTree a b) none [] [1] := by
    refine ⟨he1, fun z hz => ?_⟩
    rcases (sibling_neighbors_root a b z).mp hz.1 with rfl | rfl
    · exact le_rfl
    · rw [sibling_edge_root_one, sibling_edge_root_two]
      exact hab.le
  have ht : fixtureTransition true (siblingTree a b) (none, [])
      (some (edgeLabel (siblingTree a b) [] [1]), [1]) := by
    apply fixtureTransition_of_candidate hc
    intro z hz
    rcases (sibling_neighbors_root a b z).mp hz.1.1 with rfl | rfl
    · rfl
    · have hle := hz.2 _ he1
      rw [sibling_edge_root_one, sibling_edge_root_two] at hle
      exact (not_le_of_gt hab hle).elim
  apply fixtureFindStep (Relation.ReflTransGen.single ht)
    ((present_sibling a b _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hzz : z = [] := (sibling_neighbors_one a b z).mp hz.1
  subst z
  have hlt : _ < _ := hz.2 _ rfl
  rw [sibling_edge_root_one, sibling_edge_one_root] at hlt
  exact (lt_irrefl a hlt).elim

private theorem sibling_ofind_root {a b : ℝ} (hab : a < b) :
    ofindStep (siblingTree a b) [] = [2] := by
  have he1 : fixtureEligible false (siblingTree a b) none [] [1] :=
    ⟨(sibling_neighbors_root a b _).mpr (Or.inl rfl), by simp⟩
  have he2 : fixtureEligible false (siblingTree a b) none [] [2] :=
    ⟨(sibling_neighbors_root a b _).mpr (Or.inr rfl), by simp⟩
  have hc : fixtureCandidate false (siblingTree a b) none [] [2] := by
    refine ⟨he2, fun z hz => ?_⟩
    rcases (sibling_neighbors_root a b z).mp hz.1 with rfl | rfl
    · rw [sibling_edge_root_one, sibling_edge_root_two]
      exact hab.le
    · exact le_rfl
  have ht : fixtureTransition false (siblingTree a b) (none, [])
      (some (edgeLabel (siblingTree a b) [] [2]), [2]) := by
    apply fixtureTransition_of_candidate hc
    intro z hz
    rcases (sibling_neighbors_root a b z).mp hz.1.1 with rfl | rfl
    · have hle := hz.2 _ he2
      rw [sibling_edge_root_one, sibling_edge_root_two] at hle
      exact (not_le_of_gt hab hle).elim
    · rfl
  apply fixtureOFindStep (Relation.ReflTransGen.single ht)
    ((present_sibling a b _).mpr (Or.inr (Or.inr rfl)))
  intro z hz
  have hzz : z = [] := (sibling_neighbors_two a b z).mp hz.1
  subst z
  have hlt : _ < _ := hz.2 _ rfl
  rw [sibling_edge_root_two, sibling_edge_two_root] at hlt
  exact (lt_irrefl b hlt).elim

private theorem sibling_ofind_high {a b : ℝ} (hab : a < b) :
    ofindStep (siblingTree a b) [2] = [1] := by
  have h0 : fixtureTransition false (siblingTree a b) (none, [2])
      (some (edgeLabel (siblingTree a b) [2] []), []) := by
    apply fixtureTransition_of_one
    · exact ⟨(sibling_neighbors_two a b _).mpr rfl, by simp⟩
    · intro z hz
      exact (sibling_neighbors_two a b z).mp hz.1
  have h1 : fixtureTransition false (siblingTree a b)
      (some (edgeLabel (siblingTree a b) [2] []), [])
      (some (edgeLabel (siblingTree a b) [] [1]), [1]) := by
    apply fixtureTransition_of_one
    · refine ⟨(sibling_neighbors_root a b _).mpr (Or.inl rfl), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      rw [sibling_edge_root_one, sibling_edge_two_root]
      exact hab
    · intro z hz
      rcases (sibling_neighbors_root a b z).mp hz.1 with rfl | rfl
      · rfl
      · have hlt : _ < _ := hz.2 _ rfl
        rw [sibling_edge_root_two, sibling_edge_two_root] at hlt
        exact (lt_irrefl b hlt).elim
  apply fixtureOFindStep ((Relation.ReflTransGen.single h0).tail h1)
    ((present_sibling a b _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hzz : z = [] := (sibling_neighbors_one a b z).mp hz.1
  subst z
  have hlt : _ < _ := hz.2 _ rfl
  rw [sibling_edge_root_one, sibling_edge_one_root] at hlt
  exact (lt_irrefl a hlt).elim

private theorem sibling_labels_low_high {a b : ℝ} (hab : a < b) :
    findOFindLabel 1 1 (siblingTree a b) [] = some 1 ∧
      findOFindLabel 1 1 (siblingTree a b) [1] = some (-1) ∧
      findOFindLabel 1 1 (siblingTree a b) [2] = some 0 := by
  have hf := sibling_find_root hab
  have ho := sibling_ofind_root hab
  have hh := sibling_ofind_high hab
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop, List.find?,
      Function.iterate_succ_apply',
      hf, ho, hh]

example :
    findOFindLabel 1 1 (siblingTree (2 / 10) (8 / 10)) [] = some 1 ∧
      findOFindLabel 1 1 (siblingTree (2 / 10) (8 / 10)) [2] = some 0 ∧
      findOFindLabel 1 1 (siblingTree (2 / 10) (8 / 10)) [1] = some (-1) := by
  have h := sibling_labels_low_high (show (2 : ℝ) / 10 < 8 / 10 by norm_num)
  exact ⟨h.1, h.2.2, h.2.1⟩


private noncomputable def siblingSwapEquiv (a b : ℝ) :
    {u : Address // Present (siblingTree a b).1 u} ≃
      {u : Address // Present (siblingTree b a).1 u} :=
  (Equiv.swap [1] [2]).subtypeEquiv (fun u => by
    rw [present_sibling, present_sibling]
    by_cases h1 : u = [1]
    · subst u; simp
    by_cases h2 : u = [2]
    · subst u; simp
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2])

private theorem siblingSwap_root (a b : ℝ) :
    (siblingSwapEquiv a b ⟨[], present_nil _⟩).1 = [] := by
  simp [siblingSwapEquiv, Equiv.swap_apply_of_ne_of_ne]

private theorem siblingSwap_one (a b : ℝ) (hu : Present (siblingTree a b).1 [1]) :
    (siblingSwapEquiv a b ⟨[1], hu⟩).1 = [2] := by
  change (Equiv.swap [1] [2]) [1] = [2]
  simp

private theorem siblingSwap_two (a b : ℝ) (hu : Present (siblingTree a b).1 [2]) :
    (siblingSwapEquiv a b ⟨[2], hu⟩).1 = [1] := by
  change (Equiv.swap [1] [2]) [2] = [1]
  simp

private theorem siblingSwap_adj (a b : ℝ) (u v : {x // Present (siblingTree a b).1 x}) :
    TreeAdjacent (siblingTree a b).1 u.1 v.1 ↔
      TreeAdjacent (siblingTree b a).1 (siblingSwapEquiv a b u).1
        (siblingSwapEquiv a b v).1 := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  rw [present_sibling] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [siblingSwap_root, siblingSwap_one, siblingSwap_two] <;>
    simp [TreeAdjacent, siblingTree, siblingPlane]

private theorem siblingSwap_marks (a b : ℝ) (u : Address) (hu : Present (siblingTree a b).1 u)
    (hne : u ≠ []) : (siblingTree a b).2 u =
      (siblingTree b a).2 (siblingSwapEquiv a b ⟨u, hu⟩).1 := by
  rw [present_sibling] at hu
  rcases hu with rfl | rfl | rfl
  · exact (hne rfl).elim
  · rw [siblingSwap_one]
    simp [siblingTree, siblingMark]
  · rw [siblingSwap_two]
    simp [siblingTree, siblingMark]

private theorem siblingSwap_iso (a b : ℝ) :
    PointedMarkedIso (siblingTree a b) (siblingTree b a) := by
  exact ⟨siblingSwapEquiv a b,
    ⟨Subtype.ext (siblingSwap_root a b), siblingSwap_adj a b⟩, siblingSwap_marks a b⟩

private theorem sibling_labels_swapped {a b : ℝ} (hab : a < b) :
    findOFindLabel 1 1 (siblingTree b a) [] = some 1 ∧
      findOFindLabel 1 1 (siblingTree b a) [1] = some 0 ∧
      findOFindLabel 1 1 (siblingTree b a) [2] = some (-1) := by
  let f := siblingSwapEquiv a b
  have hf : IsRootedTreeIso f := ⟨Subtype.ext (siblingSwap_root a b), siblingSwap_adj a b⟩
  have hm : ∀ (u : Address) (hu : Present (siblingTree a b).1 u), u ≠ [] →
      (siblingTree a b).2 u = (siblingTree b a).2 (f ⟨u, hu⟩).1 := siblingSwap_marks a b
  have hr : (f ⟨[], present_nil (siblingTree a b).1⟩).1 = [] := siblingSwap_root a b
  have h0 := findOFindLabel_map_iso hf hm 1 1 [] (present_nil _)
  have h1 := findOFindLabel_map_iso hf hm 1 1 [1]
    ((present_sibling a b _).mpr (Or.inr (Or.inl rfl)))
  have h2 := findOFindLabel_map_iso hf hm 1 1 [2]
    ((present_sibling a b _).mpr (Or.inr (Or.inr rfl)))
  have hl := sibling_labels_low_high hab
  rw [siblingSwap_one] at h1
  rw [siblingSwap_two] at h2
  exact ⟨h0.symm.trans hl.1, h2.symm.trans hl.2.2, h1.symm.trans hl.2.1⟩

example :
    findOFindLabel 1 1 (siblingTree (8 / 10) (2 / 10)) [] = some 1 ∧
      findOFindLabel 1 1 (siblingTree (8 / 10) (2 / 10)) [1] = some 0 ∧
      findOFindLabel 1 1 (siblingTree (8 / 10) (2 / 10)) [2] = some (-1) :=
  sibling_labels_swapped (show (2 : ℝ) / 10 < 8 / 10 by norm_num)

example : pointedFindOFind 1 1 (pointedShape (siblingTree (2 / 10) (8 / 10))) =
    pointedFindOFind 1 1 (pointedShape (siblingTree (8 / 10) (2 / 10))) := by
  obtain ⟨f, hf, hm⟩ := siblingSwap_iso (2 / 10) (8 / 10)
  simp only [pointedFindOFind_shape]
  apply PointedEVTree.ext
  · change findOFindLabel 1 1 (siblingTree (2 / 10) (8 / 10)) [] =
      findOFindLabel 1 1 (siblingTree (8 / 10) (2 / 10)) []
    have hroot : (f ⟨[], present_nil _⟩).1 = [] := congrArg Subtype.val hf.1
    simpa only [hroot] using findOFindLabel_map_iso hf hm 1 1 [] (present_nil _)
  · apply (pointedShape_eq_iff _ _).mpr
    refine ⟨f, hf, fun u hu hne => ?_⟩
    apply Prod.ext
    · exact hm u hu hne
    · have hne' : (f ⟨u, hu⟩).1 ≠ [] := by
        intro himg
        have hroot : f ⟨u, hu⟩ = f ⟨[], present_nil _⟩ :=
          Subtype.ext (himg.trans (congrArg Subtype.val hf.1).symm)
        exact hne (congrArg Subtype.val (f.injective hroot))
      change (if u = [] then none else findOFindLabel 1 1 (siblingTree (2 / 10) (8 / 10)) u) =
        if (f ⟨u, hu⟩).1 = [] then none else
          findOFindLabel 1 1 (siblingTree (8 / 10) (2 / 10)) (f ⟨u, hu⟩).1
      rw [ite_eq_right hne, ite_eq_right hne']
      exact findOFindLabel_map_iso hf hm 1 1 u hu

private def figurePlane : PlaneTree :=
  .node [.node [.node [.leaf], .leaf, .leaf], .node [.leaf, .leaf], .leaf]

private def figureMark (u : Address) : ℝ :=
  if u = [1] then 4 / 10 else if u = [1, 1] then 7 / 10 else
    if u = [1, 1, 1] then 5 / 10 else if u = [1, 2] then 2 / 10 else
    if u = [1, 3] then 9 / 10 else if u = [2] then 6 / 10 else
    if u = [2, 1] then 1 / 10 else if u = [2, 2] then 8 / 10 else
    if u = [3] then 95 / 100 else 0

private def figure : EdgeMarkedTree ℝ := (figurePlane.toLocallyFinite, figureMark)

private theorem figure_edge_forward {u v : Address} (h : TreeAdjacent figure.1 u v)
    (hv : v ≠ []) (hp : u = v.dropLast) : edgeLabel figure u v = figureMark v :=
  fixtureEdgeLabel_eq_right h hv hp

private theorem figure_adjacent {u v : Address} (h : v ∈ finiteNeighbors figurePlane u) :
    TreeAdjacent figure.1 u v :=
  mem_finiteNeighbors.mp h

private theorem figure_edge_root_one : edgeLabel figure [] [1] = 4 / 10 := by
  have h : TreeAdjacent figure.1 [] [1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_one_eleven : edgeLabel figure [1] [1, 1] = 7 / 10 := by
  have h : TreeAdjacent figure.1 [1] [1, 1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_eleven_deep : edgeLabel figure [1, 1] [1, 1, 1] = 5 / 10 := by
  have h : TreeAdjacent figure.1 [1, 1] [1, 1, 1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_one_twelve : edgeLabel figure [1] [1, 2] = 2 / 10 := by
  have h : TreeAdjacent figure.1 [1] [1, 2] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_one_thirteen : edgeLabel figure [1] [1, 3] = 9 / 10 := by
  have h : TreeAdjacent figure.1 [1] [1, 3] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_root_two : edgeLabel figure [] [2] = 6 / 10 := by
  have h : TreeAdjacent figure.1 [] [2] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_two_twentyone : edgeLabel figure [2] [2, 1] = 1 / 10 := by
  have h : TreeAdjacent figure.1 [2] [2, 1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_two_twentytwo : edgeLabel figure [2] [2, 2] = 8 / 10 := by
  have h : TreeAdjacent figure.1 [2] [2, 2] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_root_three : edgeLabel figure [] [3] = 95 / 100 := by
  have h : TreeAdjacent figure.1 [] [3] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [figure_edge_forward h (by simp) rfl]
  norm_num [figureMark]

private theorem figure_edge_root_one_rev : edgeLabel figure [1] [] = 4 / 10 := by
  have h : TreeAdjacent figure.1 [] [1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_one_eleven_rev : edgeLabel figure [1, 1] [1] = 7 / 10 := by
  have h : TreeAdjacent figure.1 [1] [1, 1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_eleven_deep_rev : edgeLabel figure [1, 1, 1] [1, 1] = 5 / 10 := by
  have h : TreeAdjacent figure.1 [1, 1] [1, 1, 1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_one_twelve_rev : edgeLabel figure [1, 2] [1] = 2 / 10 := by
  have h : TreeAdjacent figure.1 [1] [1, 2] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_one_thirteen_rev : edgeLabel figure [1, 3] [1] = 9 / 10 := by
  have h : TreeAdjacent figure.1 [1] [1, 3] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_root_two_rev : edgeLabel figure [2] [] = 6 / 10 := by
  have h : TreeAdjacent figure.1 [] [2] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_two_twentyone_rev : edgeLabel figure [2, 1] [2] = 1 / 10 := by
  have h : TreeAdjacent figure.1 [2] [2, 1] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_two_twentytwo_rev : edgeLabel figure [2, 2] [2] = 8 / 10 := by
  have h : TreeAdjacent figure.1 [2] [2, 2] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_edge_root_three_rev : edgeLabel figure [3] [] = 95 / 100 := by
  have h : TreeAdjacent figure.1 [] [3] := figure_adjacent (by
    simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left (fixtureTreeAdjacent_comm h) (by simp) rfl]
  norm_num [figure, figureMark]

private theorem figure_present (u : Address) :
    Present figure.1 u ↔ u ∈ figurePlane.vertices.map PlaneTree.positiveAddress := by
  change Present figurePlane.toLocallyFinite u ↔ _
  exact present_finite _ _

private theorem figure_finite : FiniteVertices figure.1 :=
  PlaneTree.finiteVertices_toLocallyFinite _

private theorem figure_root_two : findStep figure [] = [1, 1] := by
  have h0 : fixtureTransition true figure (none, [])
      (some (edgeLabel figure [] [1]), [1]) := by
    apply fixtureTransition_of_find_min
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl
      · exact (hne rfl).elim
      · norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev]
      · norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev]
  have h1 : fixtureTransition true figure (some (edgeLabel figure [] [1]), [1])
      (some (edgeLabel figure [1] [1, 1]), [1, 1]) := by
    apply fixtureTransition_of_find_min
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev]
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl | rfl
      · have hbound : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev] at hbound
      · exact (hne rfl).elim
      · have hbound : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev] at hbound
      · have hbound : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev] at hbound ⊢
  apply fixtureFindStep ((Relation.ReflTransGen.single h0).tail h1)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl
  · norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev] at hlt
  · norm_num [figure_edge_root_one,
          figure_edge_one_eleven,
          figure_edge_eleven_deep,
          figure_edge_one_twelve,
          figure_edge_one_thirteen,
          figure_edge_root_two,
          figure_edge_two_twentyone,
          figure_edge_two_twentytwo,
          figure_edge_root_three,
          figure_edge_root_one_rev,
          figure_edge_one_eleven_rev,
          figure_edge_eleven_deep_rev,
          figure_edge_one_twelve_rev,
          figure_edge_one_thirteen_rev,
          figure_edge_root_two_rev,
          figure_edge_two_twentyone_rev,
          figure_edge_two_twentytwo_rev,
          figure_edge_root_three_rev] at hlt


private def pathPlane : PlaneTree := .node [.node [.leaf]]

private def pathMark (a b : ℝ) (u : Address) : ℝ :=
  if u = [1] then a else if u = [1, 1] then b else 0

private def pathTree₂ (a b : ℝ) : EdgeMarkedTree ℝ :=
  (pathPlane.toLocallyFinite, pathMark a b)

private theorem path_adjacent {a b : ℝ} {u v : Address}
    (h : v ∈ finiteNeighbors pathPlane u) : TreeAdjacent (pathTree₂ a b).1 u v :=
  mem_finiteNeighbors.mp h

private theorem path_present (a b : ℝ) (u : Address) :
    Present (pathTree₂ a b).1 u ↔ u = [] ∨ u = [1] ∨ u = [1, 1] := by
  change Present pathPlane.toLocallyFinite u ↔ _
  rw [present_finite]
  simp [pathPlane, PlaneTree.positiveAddress]

private theorem path_edge_root_one (a b : ℝ) : edgeLabel (pathTree₂ a b) [] [1] = a := by
  have h : TreeAdjacent (pathTree₂ a b).1 [] [1] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_right h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_edge_one_root (a b : ℝ) : edgeLabel (pathTree₂ a b) [1] [] = a := by
  have h : TreeAdjacent (pathTree₂ a b).1 [1] [] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_edge_one_two (a b : ℝ) : edgeLabel (pathTree₂ a b) [1] [1, 1] = b := by
  have h : TreeAdjacent (pathTree₂ a b).1 [1] [1, 1] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_right h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_edge_two_one (a b : ℝ) : edgeLabel (pathTree₂ a b) [1, 1] [1] = b := by
  have h : TreeAdjacent (pathTree₂ a b).1 [1, 1] [1] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_initial (inc : Bool) (a b : ℝ) :
    fixtureTransition inc (pathTree₂ a b) (none, [])
      (some (edgeLabel (pathTree₂ a b) [] [1]), [1]) := by
  apply fixtureTransition_of_one
  · exact ⟨path_adjacent (by
      simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), by simp⟩
  · intro z hz
    have hzz := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using hzz

private theorem path_ofind_root_of_lt {a b : ℝ} (hab : a < b) :
    ofindStep (pathTree₂ a b) [] = [1] := by
  apply fixtureOFindStep (Relation.ReflTransGen.single (path_initial false a b))
    ((path_present a b _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl
  · rw [path_edge_root_one, path_edge_one_root] at hlt
    exact (lt_irrefl a hlt).elim
  · rw [path_edge_root_one, path_edge_one_two] at hlt
    exact (not_lt_of_ge hab.le hlt).elim

private theorem path_ofind_middle_of_lt {a b : ℝ} (hab : a < b) :
    ofindStep (pathTree₂ a b) [1] = [1, 1] := by
  have h0 : fixtureTransition false (pathTree₂ a b) (none, [1])
      (some (edgeLabel (pathTree₂ a b) [1] [1, 1]), [1, 1]) := by
    apply fixtureTransition_of_ofind_max
    · exact ⟨path_adjacent (by
        simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl
      · rw [path_edge_one_root, path_edge_one_two]
        exact hab
      · exact (hne rfl).elim
  apply fixtureOFindStep (Relation.ReflTransGen.single h0)
    ((path_present a b _).mpr (Or.inr (Or.inr rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz : z = [1] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using h
  subst z
  rw [path_edge_one_two, path_edge_two_one] at hlt
  exact (lt_irrefl b hlt).elim

private theorem path_ofind_root_of_gt {a b : ℝ} (hba : b < a) :
    ofindStep (pathTree₂ a b) [] = [1, 1] := by
  have h1 : fixtureTransition false (pathTree₂ a b)
      (some (edgeLabel (pathTree₂ a b) [] [1]), [1])
      (some (edgeLabel (pathTree₂ a b) [1] [1, 1]), [1, 1]) := by
    apply fixtureTransition_of_one
    · refine ⟨path_adjacent (by
        simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      rw [path_edge_root_one, path_edge_one_two]
      exact hba
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl
      · have hlt : _ < _ := hz.2 _ rfl
        rw [path_edge_root_one, path_edge_one_root] at hlt
        exact (lt_irrefl a hlt).elim
      · rfl
  apply fixtureOFindStep ((Relation.ReflTransGen.single (path_initial false a b)).tail h1)
    ((path_present a b _).mpr (Or.inr (Or.inr rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz : z = [1] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using h
  subst z
  rw [path_edge_one_two, path_edge_two_one] at hlt
  exact (lt_irrefl b hlt).elim

private theorem path_ofind_last_of_gt {a b : ℝ} (hba : b < a) :
    ofindStep (pathTree₂ a b) [1, 1] = [1] := by
  have h0 : fixtureTransition false (pathTree₂ a b) (none, [1, 1])
      (some (edgeLabel (pathTree₂ a b) [1, 1] [1]), [1]) := by
    apply fixtureTransition_of_one
    · exact ⟨path_adjacent (by
        simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using hzz
  apply fixtureOFindStep (Relation.ReflTransGen.single h0)
    ((path_present a b _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl
  · rw [path_edge_two_one, path_edge_one_root] at hlt
    exact (not_lt_of_ge hba.le hlt).elim
  · rw [path_edge_two_one, path_edge_one_two] at hlt
    exact (lt_irrefl b hlt).elim

example :
    findOFindLabel 1 1 (pathTree₂ (3 / 10) (7 / 10)) [1] = some 0 ∧
      findOFindLabel 1 1 (pathTree₂ (3 / 10) (7 / 10)) [1, 1] = some (-1) := by
  have h0 := path_ofind_root_of_lt (show (3 : ℝ) / 10 < 7 / 10 by norm_num)
  have h1 := path_ofind_middle_of_lt (show (3 : ℝ) / 10 < 7 / 10 by norm_num)
  constructor <;>
    norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop, List.find?,
      Function.iterate_succ_apply', h0, h1]

example :
    findOFindLabel 1 1 (pathTree₂ (7 / 10) (3 / 10)) [1, 1] = some 0 ∧
      findOFindLabel 1 1 (pathTree₂ (7 / 10) (3 / 10)) [1] = some (-1) := by
  have h0 := path_ofind_root_of_gt (show (3 : ℝ) / 10 < 7 / 10 by norm_num)
  have h1 := path_ofind_last_of_gt (show (3 : ℝ) / 10 < 7 / 10 by norm_num)
  constructor <;>
    norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop, List.find?,
      Function.iterate_succ_apply', h0, h1]

private def tiedPath : EdgeMarkedTree ℝ := pathTree₂ 1 1

private theorem tied_find_root : findStep tiedPath [] = [1] := by
  apply fixtureFindStep (Relation.ReflTransGen.single (path_initial true 1 1))
    ((path_present 1 1 _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl
  · norm_num [tiedPath, path_edge_root_one, path_edge_one_root] at hlt
  · norm_num [tiedPath, path_edge_root_one, path_edge_one_two] at hlt

private theorem tied_ofind_root : ofindStep tiedPath [] = [1] := by
  apply fixtureOFindStep (Relation.ReflTransGen.single (path_initial false 1 1))
    ((path_present 1 1 _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl
  · norm_num [tiedPath, path_edge_root_one, path_edge_one_root] at hlt
  · norm_num [tiedPath, path_edge_root_one, path_edge_one_two] at hlt

private theorem tied_middle_candidate (inc : Bool) (v : Address) (hv : v = [] ∨ v = [1, 1]) :
    fixtureCandidate inc tiedPath none [1] v := by
  have hadj : TreeAdjacent tiedPath.1 [1] v := by
    apply path_adjacent
    rcases hv with rfl | rfl <;>
      simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]
  refine ⟨⟨hadj, by simp⟩, fun z hz => ?_⟩
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
  rcases hv with rfl | rfl <;> rcases hzz with rfl | rfl <;>
    norm_num [tiedPath, path_edge_one_root, path_edge_one_two]

example : ¬∃ w, FindReaches tiedPath [1] w := by
  apply not_findReaches_of_two_candidates
    (tied_middle_candidate true [] (Or.inl rfl))
    (tied_middle_candidate true [1, 1] (Or.inr rfl))
  simp

example : findStep tiedPath [1] = [1] := by
  apply findStep_eq_self
  intro h
  exact not_findReaches_of_two_candidates (tied_middle_candidate true [] (Or.inl rfl))
    (tied_middle_candidate true [1, 1] (Or.inr rfl)) (by simp) h.exists

example : ofindStep tiedPath [1] = [1] := by
  apply ofindStep_eq_self
  intro h
  exact not_ofindReaches_of_two_candidates (tied_middle_candidate false [] (Or.inl rfl))
    (tied_middle_candidate false [1, 1] (Or.inr rfl)) (by simp) h.exists

example : findStep tiedPath (ofindStep tiedPath []) ≠ [] := by
  rw [tied_ofind_root]
  have h : findStep tiedPath [1] = [1] := by
    apply findStep_eq_self
    intro h
    exact not_findReaches_of_two_candidates (tied_middle_candidate true [] (Or.inl rfl))
      (tied_middle_candidate true [1, 1] (Or.inr rfl)) (by simp) h.exists
  rw [h]
  simp

example : ofindStep tiedPath (findStep tiedPath []) ≠ [] := by
  rw [tied_find_root]
  have h : ofindStep tiedPath [1] = [1] := by
    apply ofindStep_eq_self
    intro h
    exact not_ofindReaches_of_two_candidates (tied_middle_candidate false [] (Or.inl rfl))
      (tied_middle_candidate false [1, 1] (Or.inr rfl)) (by simp) h.exists
  rw [h]
  simp


private theorem figure_find_two_three : findStep figure [1, 1] = [1, 1, 1] := by
  have h0 : fixtureTransition true figure (none, [1, 1])
      (some (edgeLabel figure [1, 1] [1, 1, 1]), [1, 1, 1]) := by
    apply fixtureTransition_of_find_min
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl
      · norm_num [figure_edge_one_eleven_rev, figure_edge_eleven_deep]
      · exact (hne rfl).elim
  apply fixtureFindStep (Relation.ReflTransGen.single h0)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hzz : z = [1, 1] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using h
  subst z
  have hlt : _ < _ := hz.2 _ rfl
  norm_num [figure_edge_eleven_deep, figure_edge_eleven_deep_rev] at hlt

private theorem figure_find_three_four : findStep figure [1, 1, 1] = [1, 3] := by
  have h0 : fixtureTransition true figure (none, [1, 1, 1])
      (some (edgeLabel figure [1, 1, 1] [1, 1]), [1, 1]) := by
    apply fixtureTransition_of_one
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using hzz
  have h1 : fixtureTransition true figure
      (some (edgeLabel figure [1, 1, 1] [1, 1]), [1, 1])
      (some (edgeLabel figure [1, 1] [1]), [1]) := by
    apply fixtureTransition_of_find_min
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_eleven_deep_rev, figure_edge_one_eleven_rev]
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl
      · exact (hne rfl).elim
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_eleven_deep_rev, figure_edge_eleven_deep] at hb
  have h2 : fixtureTransition true figure (some (edgeLabel figure [1, 1] [1]), [1])
      (some (edgeLabel figure [1] [1, 3]), [1, 3]) := by
    apply fixtureTransition_of_one
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_one_eleven_rev, figure_edge_one_thirteen]
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl | rfl
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_one_eleven_rev, figure_edge_root_one_rev] at hb
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_one_eleven_rev, figure_edge_one_eleven] at hb
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_one_eleven_rev, figure_edge_one_twelve] at hb
      · rfl
  apply fixtureFindStep (((Relation.ReflTransGen.single h0).tail h1).tail h2)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hzz : z = [1] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using h
  subst z
  have hb : _ < _ := hz.2 _ rfl
  norm_num [figure_edge_one_thirteen, figure_edge_one_thirteen_rev] at hb

private theorem figure_find_four_five : findStep figure [1, 3] = [1] := by
  have h0 : fixtureTransition true figure (none, [1, 3])
      (some (edgeLabel figure [1, 3] [1]), [1]) := by
    apply fixtureTransition_of_one
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using hzz
  apply fixtureFindStep (Relation.ReflTransGen.single h0)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hb : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl | rfl | rfl <;>
    norm_num [figure_edge_one_thirteen, figure_edge_one_thirteen_rev,
      figure_edge_eleven_deep_rev, figure_edge_one_twelve, figure_edge_root_one_rev,
      figure_edge_one_eleven] at hb

private theorem figure_find_nine_ten : findStep figure [2, 1] = [3] := by
  have h0 : fixtureTransition true figure (none, [2, 1])
      (some (edgeLabel figure [2, 1] [2]), [2]) := by
    apply fixtureTransition_of_one
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using hzz
  have h1 : fixtureTransition true figure (some (edgeLabel figure [2, 1] [2]), [2])
      (some (edgeLabel figure [2] []), []) := by
    apply fixtureTransition_of_find_min
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_two_twentyone_rev, figure_edge_root_two_rev]
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl
      · exact (hne rfl).elim
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_two_twentyone_rev, figure_edge_two_twentyone] at hb
      · norm_num [figure_edge_root_two_rev, figure_edge_two_twentytwo]
  have h2 : fixtureTransition true figure (some (edgeLabel figure [2] []), [])
      (some (edgeLabel figure [] [3]), [3]) := by
    apply fixtureTransition_of_one
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_root_two_rev, figure_edge_root_three]
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_two_rev, figure_edge_root_one] at hb
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_two_rev, figure_edge_root_two] at hb
      · rfl
  apply fixtureFindStep (((Relation.ReflTransGen.single h0).tail h1).tail h2)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hzz : z = [] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using h
  subst z
  have hb : _ < _ := hz.2 _ rfl
  norm_num [figure_edge_root_three, figure_edge_root_three_rev] at hb

private theorem figure_find_eight_nine : findStep figure [2] = [2, 1] := by
  have h0 : fixtureTransition true figure (none, [2])
      (some (edgeLabel figure [2] [2, 1]), [2, 1]) := by
    apply fixtureTransition_of_find_min
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl
      · norm_num [figure_edge_two_twentyone, figure_edge_root_two_rev]
      · exact (hne rfl).elim
      · norm_num [figure_edge_two_twentyone, figure_edge_two_twentytwo]
  apply fixtureFindStep (Relation.ReflTransGen.single h0)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hzz : z = [2] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using h
  subst z
  have hb : _ < _ := hz.2 _ rfl
  norm_num [figure_edge_two_twentyone, figure_edge_two_twentyone_rev] at hb

private theorem figure_find_seven_eight : findStep figure [2, 2] = [2] := by
  have h0 : fixtureTransition true figure (none, [2, 2])
      (some (edgeLabel figure [2, 2] [2]), [2]) := by
    apply fixtureTransition_of_one
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using hzz
  apply fixtureFindStep (Relation.ReflTransGen.single h0)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hb : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl | rfl <;>
    norm_num [figure_edge_two_twentytwo, figure_edge_two_twentytwo_rev,
      figure_edge_root_two_rev, figure_edge_two_twentyone] at hb

private theorem figure_find_six_seven : findStep figure [1, 2] = [2, 2] := by
  have h0 : fixtureTransition true figure (none, [1, 2])
      (some (edgeLabel figure [1, 2] [1]), [1]) := by
    apply fixtureTransition_of_one
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using hzz
  have h1 : fixtureTransition true figure (some (edgeLabel figure [1, 2] [1]), [1])
      (some (edgeLabel figure [1] []), []) := by
    apply fixtureTransition_of_find_min
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_one_twelve_rev, figure_edge_root_one_rev]
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · norm_num [figure_edge_root_one_rev, figure_edge_one_eleven]
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_one_twelve_rev, figure_edge_one_twelve] at hb
      · norm_num [figure_edge_root_one_rev, figure_edge_one_thirteen]
  have h2 : fixtureTransition true figure (some (edgeLabel figure [1] []), [])
      (some (edgeLabel figure [] [2]), [2]) := by
    apply fixtureTransition_of_find_min
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_root_one_rev, figure_edge_root_two]
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_one_rev, figure_edge_root_one] at hb
      · exact (hne rfl).elim
      · norm_num [figure_edge_root_two, figure_edge_root_three]
  have h3 : fixtureTransition true figure (some (edgeLabel figure [] [2]), [2])
      (some (edgeLabel figure [2] [2, 2]), [2, 2]) := by
    apply fixtureTransition_of_one
    · refine ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      norm_num [figure_edge_root_two, figure_edge_two_twentytwo]
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_two_rev, figure_edge_root_two] at hb
      · have hb : _ < _ := hz.2 _ rfl
        norm_num [figure_edge_root_two, figure_edge_two_twentyone] at hb
      · rfl
  apply fixtureFindStep ((((Relation.ReflTransGen.single h0).tail h1).tail h2).tail h3)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hzz : z = [2] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using h
  subst z
  have hb : _ < _ := hz.2 _ rfl
  norm_num [figure_edge_two_twentytwo, figure_edge_two_twentytwo_rev] at hb

private theorem figure_ofind_root : ofindStep figure [] = [3] := by
  have h0 : fixtureTransition false figure (none, [])
      (some (edgeLabel figure [] [3]), [3]) := by
    apply fixtureTransition_of_ofind_max
    · exact ⟨figure_adjacent (by
        simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl | rfl
      · norm_num [figure_edge_root_one, figure_edge_root_three]
      · norm_num [figure_edge_root_two, figure_edge_root_three]
      · exact (hne rfl).elim
  apply fixtureOFindStep (Relation.ReflTransGen.single h0)
    ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  intro z hz
  have hzz : z = [] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, figurePlane, PlaneTree.positiveAddress] using h
  subst z
  have hb : _ < _ := hz.2 _ rfl
  norm_num [figure_edge_root_three, figure_edge_root_three_rev] at hb

private theorem figure_distinct : GenuineLabelsDistinct figure := by
  intro u v hu hv hpu hpv hne
  rw [figure_present] at hpu hpv
  simp [figurePlane, PlaneTree.positiveAddress] at hpu hpv
  rcases hpu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hpv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [figure, figureMark] at *

private theorem figure_ofind_ten : ofindStep figure [3] = [2, 1] := by
  have h := ofindStep_findStep_of_finite figure figure_finite figure_distinct
    (v := [2, 1]) ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  rwa [figure_find_nine_ten] at h

private theorem figure_ofind_nine : ofindStep figure [2, 1] = [2] := by
  have h := ofindStep_findStep_of_finite figure figure_finite figure_distinct
    (v := [2]) ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  rwa [figure_find_eight_nine] at h

private theorem figure_ofind_eight : ofindStep figure [2] = [2, 2] := by
  have h := ofindStep_findStep_of_finite figure figure_finite figure_distinct
    (v := [2, 2]) ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  rwa [figure_find_seven_eight] at h

private theorem figure_ofind_seven : ofindStep figure [2, 2] = [1, 2] := by
  have h := ofindStep_findStep_of_finite figure figure_finite figure_distinct
    (v := [1, 2]) ((figure_present _).mpr (by simp [figurePlane, PlaneTree.positiveAddress]))
  rwa [figure_find_six_seven] at h

example : findOFindLabel 5 4 figure [] = some 1 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven]
example : findOFindLabel 5 4 figure [1, 1] = some 2 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven]
example : findOFindLabel 5 4 figure [1, 1, 1] = some 3 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven]
example : findOFindLabel 5 4 figure [1, 3] = some 4 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven]
example : findOFindLabel 5 4 figure [1] = some 5 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven]
example : findOFindLabel 5 4 figure [3] = some 0 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven,
    figure_find_seven_eight, figure_find_eight_nine, figure_find_nine_ten,
    figure_ofind_root, figure_ofind_ten, figure_ofind_nine, figure_ofind_eight,
    figure_ofind_seven]
example : findOFindLabel 5 4 figure [2, 1] = some (-1) := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven,
    figure_find_seven_eight, figure_find_eight_nine, figure_find_nine_ten,
    figure_ofind_root, figure_ofind_ten, figure_ofind_nine, figure_ofind_eight,
    figure_ofind_seven]
example : findOFindLabel 5 4 figure [2] = some (-2) := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven,
    figure_find_seven_eight, figure_find_eight_nine, figure_find_nine_ten,
    figure_ofind_root, figure_ofind_ten, figure_ofind_nine, figure_ofind_eight,
    figure_ofind_seven]
example : findOFindLabel 5 4 figure [2, 2] = some (-3) := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven,
    figure_find_seven_eight, figure_find_eight_nine, figure_find_nine_ten,
    figure_ofind_root, figure_ofind_ten, figure_ofind_nine, figure_ofind_eight,
    figure_ofind_seven]
example : findOFindLabel 5 4 figure [1, 2] = some (-4) := by
  norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop,
    List.find?, Function.iterate_succ_apply', figure_root_two, figure_find_two_three,
    figure_find_three_four, figure_find_four_five, figure_find_six_seven,
    figure_find_seven_eight, figure_find_eight_nine, figure_find_nine_ten,
    figure_ofind_root, figure_ofind_ten, figure_ofind_nine, figure_ofind_eight,
    figure_ofind_seven]

end BGW.Spine

end
