/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Joining trees on ordered blocks

An edge from each nonterminal block to a later block produces a connected graph.
Counting the internal and joining edges proves that the assembled graph is a tree.
-/

namespace BGW.Fragmentation.CayleyCutComparisonAux

open SimpleGraph

/-- A graph obtained by attaching each nonterminal tree to a later block is a tree. -/
public theorem orderedAssembly_isTree {α : Type*} [Fintype α] {q : ℕ}
    (B : Fin (q + 1) → Finset α) (H : Fin (q + 1) → SimpleGraph α)
    (u v : Fin q → α) (root : α)
    (cover : ∀ a, ∃ j, a ∈ B j) (disjoint : Pairwise fun i j => Disjoint (B i) (B j))
    (support : ∀ j, (H j).support ⊆ (B j : Set α))
    (tree : ∀ j, ((H j).induce (B j : Set α)).IsTree)
    (hu : ∀ j, u j ∈ B j.castSucc)
    (hv : ∀ j, ∃ l, j.succ ≤ l ∧ v j ∈ B l)
    (hroot : root ∈ B (Fin.last q)) :
    (SimpleGraph.fromRel fun a b => (∃ j, (H j).Adj a b) ∨ ∃ j, a = u j ∧ b = v j).IsTree := by
  classical
  let G := SimpleGraph.fromRel fun a b => (∃ j, (H j).Adj a b) ∨
    ∃ j, a = u j ∧ b = v j
  change G.IsTree
  have hle (j : Fin (q + 1)) : H j ≤ G :=
    fun a b hab => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab.ne, Or.inl (Or.inl ⟨j, hab⟩)⟩
  have hjoin (j : Fin q) : G.Adj (u j) (v j) := by
    obtain ⟨l, hl, hvl⟩ := hv j
    have hne : j.castSucc ≠ l := by
      intro he
      rw [← he] at hl
      have hbad : j.val + 1 ≤ j.val := hl
      omega
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, Or.inl (Or.inr ⟨j, rfl, rfl⟩)⟩
    exact fun he => Finset.disjoint_left.mp (disjoint hne) (hu j) (he ▸ hvl)
  have hinside (j : Fin (q + 1)) {a b : α} (ha : a ∈ B j) (hb : b ∈ B j) :
      G.Reachable a b :=
    ((tree j).connected ⟨a, ha⟩ ⟨b, hb⟩).map
      ⟨Subtype.val, fun hab => hle j hab⟩
  have hreach (m : ℕ) : ∀ j : Fin (q + 1), q - j.val = m →
      ∀ a ∈ B j, G.Reachable root a := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro j hj a ha
      have hjle : j.val ≤ q := Nat.le_of_lt_succ j.isLt
      by_cases hlast : j.val = q
      · have he : j = Fin.last q := Fin.ext hlast
        subst j
        exact hinside (Fin.last q) hroot ha
      have hjlt : j.val < q := lt_of_le_of_ne hjle hlast
      let i : Fin q := ⟨j.val, hjlt⟩
      obtain ⟨l, hl, hvl⟩ := hv i
      have hjl : j.val + 1 ≤ l.val := hl
      exact (ih (q - l.val) (by omega) l rfl _ hvl).trans
        ((hjoin i).reachable.symm.trans (hinside j (hu i) ha))
  have hconn : G.Connected := (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
    ⟨root, fun a => let ⟨j, h⟩ := cover a; hreach _ j rfl a h⟩
  let internal := Finset.univ.biUnion (fun j => (H j).edgeFinset)
  let joining := Finset.univ.image (fun j : Fin q => s(u j, v j))
  have hsub : G.edgeFinset ⊆ internal ∪ joining := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.fromRel_adj] at he
      rcases he.2 with (⟨j, hj⟩ | ⟨j, rfl, rfl⟩) | (⟨j, hj⟩ | ⟨j, rfl, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mpr hj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mpr hj.symm⟩)
      · rw [Sym2.eq_swap]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hjcard : joining.card ≤ q := Finset.card_image_le.trans_eq (by simp)
  have hbcard (j : Fin (q + 1)) : (H j).edgeFinset.card + 1 = (B j).card := by
    have hc := SimpleGraph.card_edgeFinset_induce_of_support_subset (support j)
    simp only [SimpleGraph.edgeFinset, ← Nat.card_eq_card_toFinset] at hc ⊢
    rw [← hc, (SimpleGraph.isTree_iff_connected_and_card.mp (tree j)).2]
    exact Nat.subtype_card (B j) (fun _ => Iff.rfl)
  have hcover : Finset.univ.biUnion B = Finset.univ := by
    ext a
    simp [cover a]
  have hsum : (∑ j, (H j).edgeFinset.card) + (q + 1) = Fintype.card α := by
    calc
      _ = ∑ j, ((H j).edgeFinset.card + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ j, (B j).card := Finset.sum_congr rfl fun j _ => hbcard j
      _ = (Finset.univ.biUnion B).card :=
        (Finset.card_biUnion (fun i _ j _ hij => disjoint hij)).symm
      _ = _ := by rw [hcover, Finset.card_univ]
  have hbound : G.edgeFinset.card ≤ (∑ j, (H j).edgeFinset.card) + q :=
    (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add Finset.card_biUnion_le hjcard
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- The ordered assembly restricted to the union of its blocks. -/
public theorem orderedAssembly_isTreeOn {α : Type*} {q : ℕ}
    (V : Finset α) (B : Fin (q + 1) → Finset α) (H : Fin (q + 1) → SimpleGraph α)
    (u v : Fin q → α) (root : α)
    (cover : ∀ a, a ∈ V ↔ ∃ j, a ∈ B j)
    (disjoint : Pairwise fun i j => Disjoint (B i) (B j))
    (support : ∀ j, (H j).support ⊆ (B j : Set α))
    (tree : ∀ j, ((H j).induce (B j : Set α)).IsTree)
    (hu : ∀ j, u j ∈ B j.castSucc)
    (hv : ∀ j, ∃ l, j.succ ≤ l ∧ v j ∈ B l)
    (hroot : root ∈ B (Fin.last q)) :
    ((SimpleGraph.fromRel fun a b => (∃ j, (H j).Adj a b) ∨ ∃ j, a = u j ∧ b = v j)
      |>.comap (fun a : V => a.val)).IsTree := by
  classical
  let embed (j : Fin (q + 1)) (a : (B j : Set α)) : V :=
    ⟨a.val, (cover a.val).mpr ⟨j, a.property⟩⟩
  let B' (j : Fin (q + 1)) : Finset V := (B j).preimage Subtype.val
    Subtype.val_injective.injOn
  let H' (j : Fin (q + 1)) : SimpleGraph V := (H j).comap Subtype.val
  let u' (j : Fin q) : V := embed j.castSucc ⟨u j, hu j⟩
  let v' (j : Fin q) : V := ⟨v j, (cover _).mpr (by
    obtain ⟨l, _, hl⟩ := hv j
    exact ⟨l, hl⟩)⟩
  let r' := embed (Fin.last q) ⟨root, hroot⟩
  have hmem {j : Fin (q + 1)} {a : V} : a ∈ B' j ↔ a.val ∈ B j :=
    Finset.mem_preimage
  have hcover (a : V) : ∃ j, a ∈ B' j := by
    obtain ⟨j, hj⟩ := (cover a.val).mp a.property
    exact ⟨j, hmem.mpr hj⟩
  have hdis : Pairwise fun i j => Disjoint (B' i) (B' j) :=
    fun _ _ hij => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      Finset.disjoint_left.mp (disjoint hij) (hmem.mp h₁) (hmem.mp h₂)
  have hsup (j : Fin (q + 1)) : (H' j).support ⊆ (B' j : Set V) := by
    intro a ha
    obtain ⟨b, hb⟩ := (SimpleGraph.mem_support (G := H' j)).mp ha
    exact hmem.mpr (support j ((SimpleGraph.mem_support (G := H j)).mpr ⟨b.val, hb⟩))
  have htree (j : Fin (q + 1)) : ((H' j).induce (B' j : Set V)).IsTree := by
    let e : (H j).induce (B j : Set α) ≃g (H' j).induce (B' j : Set V) :=
      { toFun := fun a => ⟨embed j a, hmem.mpr a.property⟩
        invFun := fun a => ⟨a.val.val, hmem.mp a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact e.isTree_iff.mp (tree j)
  have heq : ((SimpleGraph.fromRel fun a b =>
      (∃ j, (H j).Adj a b) ∨ ∃ j, a = u j ∧ b = v j).comap (fun a : V => a.val)) =
      SimpleGraph.fromRel (fun a b => (∃ j, (H' j).Adj a b) ∨ ∃ j, a = u' j ∧ b = v' j) := by
    ext a b
    simp only [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, H', u', v', embed,
      Subtype.ext_iff]
    exact and_congr Subtype.coe_ne_coe Iff.rfl
  rw [heq]
  apply orderedAssembly_isTree B' H' u' v' r' hcover hdis hsup htree
  · intro j
    exact hmem.mpr (hu j)
  · intro j
    obtain ⟨l, hl, hvl⟩ := hv j
    exact ⟨l, hl, hmem.mpr hvl⟩
  · exact hmem.mpr hroot

/-- Adjacency in the assembly is either internal or one of the joining edges. -/
public theorem orderedAssembly_adj {α : Type*} {q : ℕ}
    (H : Fin (q + 1) → SimpleGraph α) (u v : Fin q → α) (hne : ∀ j, u j ≠ v j)
    (a b : α) :
    (SimpleGraph.fromRel fun a b => (∃ j, (H j).Adj a b) ∨ ∃ j, a = u j ∧ b = v j).Adj a b ↔
      (∃ j, (H j).Adj a b) ∨
      ∃ j, (a = u j ∧ b = v j) ∨ (b = u j ∧ a = v j) := by
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | ⟨j, h⟩) | (⟨j, h⟩ | ⟨j, h⟩)⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, Or.inl h⟩
    · exact Or.inl ⟨j, h.symm⟩
    · exact Or.inr ⟨j, Or.inr h⟩
  · rintro (⟨j, h⟩ | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact ⟨h.ne, Or.inl (Or.inl ⟨j, h⟩)⟩
    · exact ⟨hne j, Or.inl (Or.inr ⟨j, rfl, rfl⟩)⟩
    · exact ⟨(hne j).symm, Or.inr (Or.inr ⟨j, rfl, rfl⟩)⟩

/-- Two vertices in the same block are adjacent precisely when internally adjacent. -/
public theorem orderedAssembly_adj_block {α : Type*} {q : ℕ}
    (B : Fin (q + 1) → Finset α) (H : Fin (q + 1) → SimpleGraph α)
    (u v : Fin q → α) (disjoint : Pairwise fun i j => Disjoint (B i) (B j))
    (support : ∀ j, (H j).support ⊆ (B j : Set α))
    (hu : ∀ j, u j ∈ B j.castSucc)
    (hv : ∀ j, ∃ l, j.succ ≤ l ∧ v j ∈ B l)
    {i : Fin (q + 1)} {a b : α} (ha : a ∈ B i) (hb : b ∈ B i) :
    (SimpleGraph.fromRel fun a b => (∃ j, (H j).Adj a b) ∨ ∃ j, a = u j ∧ b = v j).Adj a b ↔
      (H i).Adj a b := by
  have unique {z : α} {i j : Fin (q + 1)} (hi : z ∈ B i) (hj : z ∈ B j) : i = j :=
    by_contra fun h => Finset.disjoint_left.mp (disjoint h) hi hj
  have split (j : Fin q) : ∀ l, u j ∈ B l → v j ∈ B l → False := by
    intro l hul hvl
    obtain ⟨p, hp, hvp⟩ := hv j
    have he := (unique (hu j) hul).trans (unique hvl hvp)
    rw [← he] at hp
    have hbad : j.val + 1 ≤ j.val := hp
    omega
  have hne (j : Fin q) : u j ≠ v j := by
    intro he
    exact split j _ (hu j) (he ▸ hu j)
  rw [orderedAssembly_adj H u v hne]
  constructor
  · rintro (⟨j, h⟩ | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · have he := unique ha (support j h.mem_support_left)
      subst j
      exact h
    · exact (split j _ ha hb).elim
    · exact (split j _ hb ha).elim
  · exact fun h => Or.inl ⟨i, h⟩

/-- The extension of a block tree has the given support and restricts back to that tree. -/
public theorem spanningBlockData {α : Type*} (B : Finset α)
    (T : SimpleGraph B) (hT : T.IsTree) (r : B) :
    (T.spanningCoe.induce (B : Set α)).IsTree ∧ r.val ∈ B ∧
      T.spanningCoe.support ⊆ (B : Set α) := by
  rw [SimpleGraph.induce_spanningCoe]
  refine ⟨hT, r.property, ?_⟩
  rw [SimpleGraph.support_spanningCoe]
  rintro _ ⟨w, _, rfl⟩
  exact w.property

/-- A nonempty finite set admits a tree on its elements. -/
public theorem nonempty_blockTree {α : Type*} (B : Finset α) (h : B.Nonempty) :
    Nonempty {G : SimpleGraph B // G.IsTree} := by
  obtain ⟨r, hr⟩ := h
  let _ : Nonempty (↥B) := ⟨⟨r, hr⟩⟩
  obtain ⟨G, _, hG⟩ := (SimpleGraph.connected_top (V := ↥B)).exists_isTree_le
  exact ⟨⟨G, hG⟩⟩

private theorem path_length_eq_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨w, hw, hlen⟩ := hG.connected.exists_path_of_dist a b
  have he := (hG.isAcyclic.subsingleton_path a b).elim (⟨p, hp⟩ : G.Path a b) ⟨w, hw⟩
  have he' : p = w := congrArg Subtype.val he
  exact he' ▸ hlen

private theorem mem_support_iff_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath) :
    z ∈ p.support ↔ G.dist a z + G.dist z b = G.dist a b := by
  constructor
  · intro hz
    obtain ⟨q, r, hq, hr, hpqr⟩ := hp.mem_support_iff_exists_append.mp hz
    rw [← path_length_eq_dist hG q hq, ← path_length_eq_dist hG r hr, ← Walk.length_append,
      ← hpqr, path_length_eq_dist hG p hp]
  · intro hz
    obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist a z
    obtain ⟨r, hr⟩ := hG.connected.exists_walk_length_eq_dist z b
    have hlen : (q.append r).length = G.dist a b := by rwa [Walk.length_append, hq, hr]
    exact p.mem_support_iff_exists_append.mpr ⟨q, r, congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path a b).elim (⟨p, hp⟩ : G.Path a b)
        ⟨q.append r, (q.append r).isPath_of_length_eq_dist hlen⟩)⟩

/-- An edge belongs to a tree path precisely when both its endpoints lie on the geodesic. -/
public theorem mem_pathEdges_iff {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b u v : α} (p : G.Walk a b) (hp : p.IsPath) :
    s(u, v) ∈ p.edges ↔ G.Adj u v ∧
      (G.dist a u + G.dist u b = G.dist a b) ∧ (G.dist a v + G.dist v b = G.dist a b) := by
  classical
  constructor
  · intro h
    exact ⟨p.adj_of_mem_edges h,
      (mem_support_iff_dist hG p hp).mp (p.fst_mem_support_of_mem_edges h),
      (mem_support_iff_dist hG p hp).mp (p.snd_mem_support_of_mem_edges h)⟩
  · rintro ⟨hadj, hu, hv⟩
    by_contra he
    have reach (x : α) (hx : x ∈ p.support) : (G.deleteEdges {s(u, v)}).Reachable a x := by
      refine ((p.takeUntil x hx).transfer _ (fun e h => ?_)).reachable
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨(p.takeUntil x hx).edges_subset_edgeSet h, ?_⟩
      intro he'
      exact he ((Set.mem_singleton_iff.mp he') ▸ p.edges_takeUntil_subset_edges hx h)
    have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj
    exact hbridge ((reach u ((mem_support_iff_dist hG p hp).mpr hu)).symm.trans
      (reach v ((mem_support_iff_dist hG p hp).mpr hv)))

/-- The unique path between two specified vertices of a tree. -/
@[expose] public noncomputable def treePath {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (a b : α) : G.Path a b :=
  ⟨(hG.existsUnique_path a b).exists.choose, (hG.existsUnique_path a b).exists.choose_spec⟩

/-- The edges of the unique path are the adjacent pairs satisfying both distance equalities. -/
public theorem mem_treePathEdges_iff {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b u v : α} :
    s(u, v) ∈ (treePath hG a b).val.edges ↔ G.Adj u v ∧
      (G.dist a u + G.dist u b = G.dist a b) ∧ (G.dist a v + G.dist v b = G.dist a b) :=
  mem_pathEdges_iff hG (treePath hG a b).val (treePath hG a b).property

private theorem parent_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b : α} (hab : a ≠ b) :
    G.dist a (treePath hG a b).val.penultimate + 1 = G.dist a b := by
  let p := (treePath hG a b).val
  have hn := Walk.not_nil_of_ne (p := p) hab
  have h := (mem_pathEdges_iff hG p (treePath hG a b).property).mp
    (Walk.mk_penultimate_end_mem_edges hn)
  simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr h.1] using h.2.1

/-- Index the edges of a rooted tree by the endpoint farther from the root. -/
public noncomputable def rootedEdgeEquiv {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (a : α) : {v : α // v ≠ a} ≃ G.edgeSet := by
  let f (z : {v : α // v ≠ a}) : G.edgeSet :=
    ⟨s((treePath hG a z.val).val.penultimate, z.val),
      Walk.adj_penultimate (Walk.not_nil_of_ne z.property.symm)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    have hs := congrArg Subtype.val he
    change s((treePath hG a x.val).val.penultimate, x.val) =
      s((treePath hG a y.val).val.penultimate, y.val) at hs
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨hx, hy⟩
    · exact h
    · have h₁ := parent_dist hG x.property.symm
      have h₂ := parent_dist hG y.property.symm
      rw [hx] at h₁
      rw [← hy] at h₂
      omega
  · have pick {u v : α} (h : G.Adj u v) (hd : G.dist a u + 1 = G.dist a v) :
        ∃ z, f z = ⟨s(u, v), h⟩ := by
      have hva : v ≠ a := by
        intro he
        rw [he, SimpleGraph.dist_self] at hd
        omega
      refine ⟨⟨v, hva⟩, Subtype.ext ?_⟩
      have hm : u ∈ (treePath hG a v).val.support :=
        (mem_support_iff_dist hG _ (treePath hG a v).property).mpr <| by
          simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr h] using hd
      have hp := hG.isAcyclic.eq_penultimate_of_adj_end (treePath hG a v).property h.symm hm
      change s((treePath hG a v).val.penultimate, v) = s(u, v)
      rw [← hp]
    rintro ⟨⟨u, v⟩, h⟩
    change G.Adj u v at h
    rcases hG.dist_eq_dist_add_one_of_adj a h with hd | hd
    · obtain ⟨z, hz⟩ := pick h.symm hd.symm
      exact ⟨z, hz.trans (Subtype.ext Sym2.eq_swap)⟩
    · exact pick h hd.symm

/-- The edge associated to a nonroot vertex is the last edge of its root path. -/
public theorem rootedEdgeEquiv_val {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (a : α) (z : {v : α // v ≠ a}) :
    (rootedEdgeEquiv hG a z).val = s((treePath hG a z.val).val.penultimate, z.val) := by
  unfold rootedEdgeEquiv
  rfl

/-- The path to a nonroot vertex extends the path to its parent by one edge. -/
public theorem parent_pathEdges_subset {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b : α} (hab : a ≠ b) :
    (treePath hG a (treePath hG a b).val.penultimate).val.edges ⊆
      (treePath hG a b).val.edges := by
  let q := treePath hG a b
  let p := treePath hG a q.val.penultimate
  have hn := Walk.not_nil_of_ne (p := q.val) hab
  have ha := Walk.adj_penultimate hn
  have hm := (mem_pathEdges_iff hG q.val q.property).mp (Walk.mk_penultimate_end_mem_edges hn)
  have he := hG.isAcyclic.path_concat p.property q.property ha
    ((mem_support_iff_dist hG q.val q.property).mpr hm.2.1)
  change p.val.edges ⊆ q.val.edges
  have he' := (congrArg Walk.edges he).trans (p.val.edges_concat ha)
  rw [he']
  rw [List.concat_eq_append]
  exact List.subset_append_left _ _

/-- The path has as many distinct edges as the graph distance. -/
public theorem treePath_card_edges {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (hG : G.IsTree) (a b : α) :
    (treePath hG a b).val.edges.toFinset.card = G.dist a b := by
  rw [List.toFinset_card_of_nodup (treePath hG a b).property.isTrail.edges_nodup,
    Walk.length_edges, path_length_eq_dist hG _ (treePath hG a b).property]

/-- Every undirected edge admits exactly one representation by an increasing pair. -/
public noncomputable def increasingEdgeEquiv {α : Type*} [LinearOrder α]
    (G : SimpleGraph α) : {e : α × α // e.1 < e.2 ∧ G.Adj e.1 e.2} ≃ G.edgeSet :=
  Equiv.ofBijective (fun e => ⟨s(e.val.1, e.val.2), e.property.2⟩) <| by
    constructor
    · intro p q hpq
      have h := Sym2.eq_iff.mp (congrArg Subtype.val hpq)
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Subtype.ext (Prod.ext ha hb)
      · exfalso
        exact (not_lt_of_ge p.property.1.le) (ha.symm ▸ hb.symm ▸ q.property.1)
    · rintro ⟨⟨a, b⟩, h⟩
      change G.Adj a b at h
      rcases lt_or_gt_of_ne h.ne with hab | hba
      · exact ⟨⟨(a, b), hab, h⟩, rfl⟩
      · exact ⟨⟨(b, a), hba, h.symm⟩, Subtype.ext Sym2.eq_swap⟩

/-- The increasing representative has the same undirected edge. -/
public theorem increasingEdgeEquiv_val {α : Type*} [LinearOrder α] (G : SimpleGraph α)
    (p : {e : α × α // e.1 < e.2 ∧ G.Adj e.1 e.2}) :
    (increasingEdgeEquiv G p).val = s(p.val.1, p.val.2) := by
  unfold increasingEdgeEquiv
  rfl

/-- Every old connection can use at most two components after deleting an edge,
each represented by an endpoint of that edge. -/
public theorem reachable_delete_edge_or {α : Type*} {G : SimpleGraph α} {u v x : α}
    (h : G.Reachable u x) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x := by
  let H := G.deleteEdges {s(u, v)}
  obtain ⟨w⟩ := h
  have step {a b : α} (p : G.Walk a b)
      (ha : H.Reachable u a ∨ H.Reachable v a) :
      H.Reachable u b ∨ H.Reachable v b := by
    induction p with
    | nil => exact ha
    | @cons c d _ hcd p ih =>
      apply ih
      by_cases he : s(c, d) = s(u, v)
      · rcases Sym2.eq_iff.mp he with he | he
        · exact Or.inr (he.2.symm ▸ SimpleGraph.Reachable.rfl (G := H))
        · exact Or.inl (he.2.symm ▸ SimpleGraph.Reachable.rfl (G := H))
      · have h : H.Adj c d := SimpleGraph.deleteEdges_adj.mpr ⟨hcd, by simpa using he⟩
        exact ha.imp (fun hr => hr.trans h.reachable) (fun hr => hr.trans h.reachable)
  exact step w (Or.inl SimpleGraph.Reachable.rfl)

/-- A walk starting in a set closed under adjacency can be used inside that set. -/
public theorem reachable_induce_of_closed {α : Type*} {G : SimpleGraph α} {S : Set α}
    (hclosed : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : G.Reachable a b) :
    (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact .rfl
  | @cons u v _ huv _ ih =>
    have hv := hclosed ha huv
    have hu : (G.induce S).Adj ⟨u, ha⟩ ⟨v, hv⟩ := huv
    exact hu.reachable.trans (ih hv hb)

/-- A bridge in a connected induced graph splits its vertex set into two nonempty
connected sets, one containing each endpoint. The kept side is the pivot's component. -/
public theorem cut_side_properties {α : Type*} {G : SimpleGraph α} {V : Set α}
    {x u v : α} (hx : x ∈ V) (hu : u ∈ V) (hv : v ∈ V)
    (hconn : (G.induce V).Preconnected) (hbridge : G.IsBridge s(u, v)) :
    let H := (G.induce V).spanningCoe.deleteEdges {s(u, v)}
    let stay := {a ∈ V | H.Reachable x a}
    let gone := V \ stay
    (u ∈ stay ∧ v ∈ gone ∨ v ∈ stay ∧ u ∈ gone) ∧
      (G.induce stay).Preconnected ∧ (G.induce gone).Preconnected := by
  let F := (G.induce V).spanningCoe
  let H := F.deleteEdges {s(u, v)}
  let stay := {a ∈ V | H.Reachable x a}
  let gone := V \ stay
  change (_ ∨ _) ∧ (G.induce stay).Preconnected ∧ (G.induce gone).Preconnected
  have hF : F ≤ G := G.spanningCoe_induce_le V
  have hHV : ∀ ⦃a b⦄, H.Adj a b → b ∈ V := by
    intro a b hab
    obtain ⟨_, z, _, _, hz⟩ := (SimpleGraph.map_adj _ _ _ _).mp
      (show F.Adj a b from SimpleGraph.deleteEdges_le _ hab)
    exact hz ▸ z.property
  have hnot : ¬ H.Reachable u v := SimpleGraph.isBridge_iff.mp (hbridge.anti hF)
  have hor (a : α) (ha : a ∈ V) : H.Reachable u a ∨ H.Reachable v a := by
    apply reachable_delete_edge_or
    exact (hconn ⟨u, hu⟩ ⟨a, ha⟩).map
      (SimpleGraph.Embedding.map _ _).toHom
  have hmono : H ≤ G := (SimpleGraph.deleteEdges_le _).trans hF
  have hstay : ∀ ⦃a b⦄, a ∈ stay → H.Adj a b → b ∈ stay :=
    fun _ _ ha hab => ⟨hHV hab, ha.2.trans hab.reachable⟩
  have hgone : ∀ ⦃a b⦄, a ∈ gone → H.Adj a b → b ∈ gone := by
    intro a b ha hab
    exact ⟨hHV hab, fun hb => ha.2 ⟨ha.1, hb.2.trans hab.symm.reachable⟩⟩
  have lift {S : Set α} (hS : ∀ ⦃a b⦄, a ∈ S → H.Adj a b → b ∈ S)
      (a b : S) (h : H.Reachable a.val b.val) : (G.induce S).Reachable a b :=
    (reachable_induce_of_closed hS a.property b.property h).mono (fun _ _ hab => hmono hab)
  refine ⟨?_, fun a b => lift hstay a b (a.property.2.symm.trans b.property.2), ?_⟩
  rcases hor x hx with hux | hvx
  · have hg (a : gone) : H.Reachable v a.val :=
      (hor _ a.property.1).resolve_left fun hra =>
        a.property.2 ⟨a.property.1, hux.symm.trans hra⟩
    exact Or.inl ⟨⟨hu, hux.symm⟩, hv, fun h => hnot (hux.trans h.2)⟩
  · exact Or.inr ⟨⟨hv, hvx.symm⟩, hu, fun h => hnot (h.2.symm.trans hvx.symm)⟩
  intro a b
  apply lift hgone a b
  rcases hor x hx with hux | hvx
  · have hg (c : gone) : H.Reachable v c.val :=
      (hor _ c.property.1).resolve_left fun h => c.property.2 ⟨c.property.1, hux.symm.trans h⟩
    exact (hg a).symm.trans (hg b)
  · have hg (c : gone) : H.Reachable u c.val :=
      (hor _ c.property.1).resolve_right fun h => c.property.2 ⟨c.property.1, hvx.symm.trans h⟩
    exact (hg a).symm.trans (hg b)

end BGW.Fragmentation.CayleyCutComparisonAux
