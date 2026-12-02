/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric
import BGW.Fragmentation.CayleyCutComparisonAuxGraph

/-!
# Ordered chain decompositions of rooted trees

A rooted tree on a finite block, together with a pivot, splits uniquely into ordered blocks
whose roots form the path from the root to the pivot. This is the decomposition produced by the
recursive cutting output, and its uniqueness recovers the ordered blocks from the output.
-/

@[expose] public section

namespace BGW.Fragmentation.CayleyCutComparisonAux

open SimpleGraph

variable {α : Type*}

/-- A graph is a tree on a finite block when its edges stay in the block and its restriction
to the block is a tree. -/
def TreeOn (V : Finset α) (G : SimpleGraph α) : Prop :=
  (G.induce (V : Set α)).IsTree ∧ G.support ⊆ (V : Set α)

/-- Ordered blocks with internal trees, whose roots are joined in order, the first root being
`r` and the last one the pivot `x`. -/
structure IsChainDecomp (V : Finset α) (G : SimpleGraph α) (r x : α) (q : ℕ)
    (B : Fin (q + 1) → Finset α) (p : Fin (q + 1) → α) (H : Fin (q + 1) → SimpleGraph α) :
    Prop where
  disjoint : Pairwise fun i j => Disjoint (B i) (B j)
  cover : ∀ a, a ∈ V ↔ ∃ j, a ∈ B j
  mem : ∀ j, p j ∈ B j
  support : ∀ j, (H j).support ⊆ (B j : Set α)
  tree : ∀ j, ((H j).induce (B j : Set α)).IsTree
  first : p 0 = r
  last : p (Fin.last q) = x
  graph : G = SimpleGraph.fromRel fun a b =>
    (∃ j, (H j).Adj a b) ∨ ∃ j : Fin q, a = p j.castSucc ∧ b = p j.succ

/-- Two vertices of a tree on a block are connected. -/
theorem TreeOn.reachable {V : Finset α} {G : SimpleGraph α} (h : TreeOn V G) {a b : α}
    (ha : a ∈ V) (hb : b ∈ V) : G.Reachable a b :=
  (h.1.connected ⟨a, ha⟩ ⟨b, hb⟩).map (Embedding.induce _).toHom

namespace IsChainDecomp

variable {V : Finset α} {G : SimpleGraph α} {r x : α} {q : ℕ} {B : Fin (q + 1) → Finset α}
  {p : Fin (q + 1) → α} {H : Fin (q + 1) → SimpleGraph α}

theorem eq_of_mem (D : IsChainDecomp V G r x q B p H) {a : α} {i j : Fin (q + 1)}
    (hi : a ∈ B i) (hj : a ∈ B j) : i = j :=
  by_contra fun h => Finset.disjoint_left.mp (D.disjoint h) hi hj

private theorem chain_ne (D : IsChainDecomp V G r x q B p H) (j : Fin q) :
    p j.castSucc ≠ p j.succ := by
  intro he
  have hj := D.eq_of_mem (D.mem j.castSucc) (he ▸ D.mem j.succ)
  have hv := congrArg Fin.val hj
  simp at hv

private theorem le_graph (D : IsChainDecomp V G r x q B p H) (j : Fin (q + 1)) : H j ≤ G := by
  intro a b h
  rw [D.graph]
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h.ne, Or.inl (Or.inl ⟨j, h⟩)⟩

private theorem chain_adj (D : IsChainDecomp V G r x q B p H) (j : Fin q) :
    G.Adj (p j.castSucc) (p j.succ) := by
  rw [D.graph]
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨D.chain_ne j, Or.inl (Or.inr ⟨j, rfl, rfl⟩)⟩

private theorem graph_adj (D : IsChainDecomp V G r x q B p H) {a b : α} :
    G.Adj a b ↔ (∃ j, (H j).Adj a b) ∨
      ∃ j : Fin q, (a = p j.castSucc ∧ b = p j.succ) ∨ (b = p j.castSucc ∧ a = p j.succ) := by
  rw [D.graph]
  exact orderedAssembly_adj H _ _ D.chain_ne a b

theorem treeOn (D : IsChainDecomp V G r x q B p H) : TreeOn V G := by
  refine ⟨?_, ?_⟩
  · rw [D.graph]
    exact orderedAssembly_isTreeOn V B H _ _ x D.cover D.disjoint D.support D.tree
      (fun j => D.mem j.castSucc) (fun j => ⟨j.succ, le_rfl, D.mem j.succ⟩)
      (D.last ▸ D.mem (Fin.last q))
  · intro a ha
    obtain ⟨b, hab⟩ := (SimpleGraph.mem_support (G := G)).mp ha
    rcases D.graph_adj.mp hab with ⟨j, hj⟩ | ⟨j, (⟨rfl, -⟩ | ⟨-, rfl⟩)⟩
    · exact (D.cover a).mpr ⟨j, D.support j hj.mem_support_left⟩
    · exact (D.cover _).mpr ⟨_, D.mem _⟩
    · exact (D.cover _).mpr ⟨_, D.mem _⟩

theorem adj_iff (D : IsChainDecomp V G r x q B p H) (j : Fin (q + 1)) {a b : α} :
    (H j).Adj a b ↔ G.Adj a b ∧ a ∈ B j ∧ b ∈ B j := by
  constructor
  · intro h
    exact ⟨D.le_graph j h, D.support j h.mem_support_left, D.support j h.mem_support_right⟩
  · rintro ⟨h, ha, hb⟩
    rw [D.graph] at h
    exact (orderedAssembly_adj_block B H _ _ D.disjoint D.support (fun j => D.mem j.castSucc)
      (fun j => ⟨j.succ, le_rfl, D.mem j.succ⟩) ha hb).mp h

private theorem block_reachable (D : IsChainDecomp V G r x q B p H) (j : Fin (q + 1)) {a : α}
    (ha : a ∈ B j) : (H j).Reachable (p j) a :=
  ((D.tree j).connected ⟨p j, D.mem j⟩ ⟨a, ha⟩).map (Embedding.induce _).toHom

private theorem chain_dist (D : IsChainDecomp V G r x q B p H) :
    ∀ (m i : ℕ) (h : i + m < q + 1), G.dist (p ⟨i, by omega⟩) (p ⟨i + m, h⟩) ≤ m := by
  intro m
  induction m with
  | zero => intro i h; simp
  | succ m ih =>
    intro i h
    have hT := D.treeOn
    let c : Fin q := ⟨i + m, by omega⟩
    have hc := D.chain_adj c
    have e1 : c.castSucc = ⟨i + m, by omega⟩ := rfl
    have e2 : c.succ = ⟨i + (m + 1), h⟩ := Fin.ext (by simp [c]; omega)
    rw [e1, e2] at hc
    have hr : G.Reachable (p ⟨i, by omega⟩) (p ⟨i + m, by omega⟩) :=
      hT.reachable ((D.cover _).mpr ⟨_, D.mem _⟩) ((D.cover _).mpr ⟨_, D.mem _⟩)
    have := hr.dist_triangle_left (p ⟨i + (m + 1), h⟩)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hc] at this
    have := ih i (by omega)
    omega

private theorem chain_dist' (D : IsChainDecomp V G r x q B p H)
    (i k : Fin (q + 1)) (hik : i ≤ k) : G.dist (p i) (p k) ≤ k.val - i.val := by
  have hik' : i.val ≤ k.val := hik
  have h := chain_dist D (k.val - i.val) i.val (by omega)
  have e2 : (⟨i.val + (k.val - i.val), by omega⟩ : Fin (q + 1)) = k := Fin.ext (by simp; omega)
  rw [e2] at h
  exact h

/-- Distances from the root and from the pivot to a vertex of block `j`. -/
theorem dist_eq (D : IsChainDecomp V G r x q B p H) {j : Fin (q + 1)} {v : α}
    (hv : v ∈ B j) :
    G.dist r v = j.val + (H j).dist (p j) v ∧ G.dist x v = (q - j.val) + (H j).dist (p j) v := by
  classical
  have hT := D.treeOn
  have hV (i : Fin (q + 1)) (a : α) (ha : a ∈ B i) : a ∈ V := (D.cover a).mpr ⟨i, ha⟩
  let idx : α → Fin (q + 1) := fun a => if h : ∃ i, a ∈ B i then h.choose else 0
  have hidx {a : α} {i : Fin (q + 1)} (h : a ∈ B i) : idx a = i := by
    simp only [idx]
    split_ifs with hex
    · exact D.eq_of_mem hex.choose_spec h
    · exact absurd ⟨i, h⟩ hex
  let φ : α → ℕ := fun a => (idx a).val + (H (idx a)).dist (p (idx a)) a
  let ψ : α → ℕ := fun a => (q - (idx a).val) + (H (idx a)).dist (p (idx a)) a
  have hlip (i : Fin (q + 1)) {a b : α} (h : (H i).Adj a b) (ha : a ∈ B i) :
      (H i).dist (p i) b ≤ (H i).dist (p i) a + 1 := by
    have := (D.block_reachable i ha).dist_triangle_left b
    rwa [SimpleGraph.dist_eq_one_iff_adj.mpr h] at this
  have step (a b : α) (h : G.Adj a b) : φ b ≤ φ a + 1 ∧ ψ b ≤ ψ a + 1 := by
    rcases D.graph_adj.mp h with ⟨i, hi⟩ | ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · have ha := D.support i hi.mem_support_left
      have hb := D.support i hi.mem_support_right
      have := hlip i hi ha
      simp only [φ, ψ, hidx ha, hidx hb]
      omega
    · simp only [φ, ψ, hidx (D.mem _), SimpleGraph.dist_self, Fin.val_castSucc, Fin.val_succ]
      omega
    · simp only [φ, ψ, hidx (D.mem _), SimpleGraph.dist_self, Fin.val_castSucc, Fin.val_succ]
      have := i.isLt
      omega
  have lower (f : α → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1) (a b : α)
      (hab : G.Reachable a b) : f b ≤ f a + G.dist a b := by
    obtain ⟨w, hw⟩ := hab.exists_walk_length_eq_dist
    rw [← hw]
    clear hw hab
    induction w with
    | nil => simp
    | cons h w ih =>
      rw [Walk.length_cons]
      have := hf _ _ h
      omega
  have hφr : φ r = 0 := by
    rw [← D.first]
    simp only [φ, hidx (D.mem 0), SimpleGraph.dist_self, Fin.val_zero]
  have hψx : ψ x = 0 := by
    rw [← D.last]
    simp only [ψ, hidx (D.mem _), SimpleGraph.dist_self, Fin.val_last]
    omega
  have hrV : r ∈ V := hV 0 r (D.first ▸ D.mem 0)
  have hxV : x ∈ V := hV _ x (D.last ▸ D.mem (Fin.last q))
  have hvV := hV j v hv
  have l1 := lower φ (fun a b h => (step a b h).1) r v (hT.reachable hrV hvV)
  have l2 := lower ψ (fun a b h => (step a b h).2) x v (hT.reachable hxV hvV)
  simp only [φ, ψ, hidx hv, hφr, hψx] at l1 l2
  have hpj : p j ∈ V := hV j _ (D.mem j)
  have hup : G.dist (p j) v ≤ (H j).dist (p j) v := by
    obtain ⟨w, hw⟩ := (D.block_reachable j hv).exists_walk_length_eq_dist
    rw [← hw, ← Walk.length_mapLe (D.le_graph j) w]
    exact SimpleGraph.dist_le _
  have hjq := j.isLt
  have c1 := chain_dist' D 0 j (Fin.zero_le _)
  have c2 := chain_dist' D j (Fin.last q) (Fin.le_last _)
  rw [D.first] at c1
  rw [D.last, Fin.val_last] at c2
  simp only [Fin.val_zero, Nat.sub_zero] at c1
  have t1 := (hT.reachable hrV hpj).dist_triangle_left v
  have t2 := (hT.reachable hvV hpj).dist_triangle_left x
  rw [SimpleGraph.dist_comm (u := v) (v := x), SimpleGraph.dist_comm (u := v) (v := p j)] at t2
  constructor <;> omega

/-- The block of a vertex, the number of blocks, the roots and the block graphs are determined
by the graph, its root and the pivot. -/
theorem unique {q' : ℕ} {B' : Fin (q' + 1) → Finset α} {p' : Fin (q' + 1) → α}
    {H' : Fin (q' + 1) → SimpleGraph α}
    (D : IsChainDecomp V G r x q B p H) (D' : IsChainDecomp V G r x q' B' p' H') :
    q = q' ∧ ∀ (j : Fin (q + 1)) (j' : Fin (q' + 1)), j.val = j'.val →
      B j = B' j' ∧ p j = p' j' ∧ H j = H' j' := by
  have hx : x ∈ B (Fin.last q) := D.last ▸ D.mem _
  have hx' : x ∈ B' (Fin.last q') := D'.last ▸ D'.mem _
  have hq : q = q' := by
    have h1 := (D.dist_eq hx).1
    have h2 := (D'.dist_eq hx').1
    have z1 : (H (Fin.last q)).dist (p (Fin.last q)) x = 0 := by
      rw [D.last, SimpleGraph.dist_self]
    have z2 : (H' (Fin.last q')).dist (p' (Fin.last q')) x = 0 := by
      rw [D'.last, SimpleGraph.dist_self]
    rw [z1] at h1
    rw [z2] at h2
    simp only [Fin.val_last] at h1 h2
    omega
  have key {a : α} {j : Fin (q + 1)} {j' : Fin (q' + 1)} (ha : a ∈ B j) (ha' : a ∈ B' j') :
      j.val = j'.val := by
    have h1 := D.dist_eq ha
    have h2 := D'.dist_eq ha'
    have := j.isLt
    have := j'.isLt
    omega
  refine ⟨hq, fun j j' hjj => ?_⟩
  have hB : B j = B' j' := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := (D'.cover a).mp ((D.cover a).mpr ⟨j, ha⟩)
      have := key ha hi
      rwa [show j' = i from Fin.ext (by omega)]
    · intro ha
      obtain ⟨i, hi⟩ := (D.cover a).mp ((D'.cover a).mpr ⟨j', ha⟩)
      have := key hi ha
      rwa [show j = i from Fin.ext (by omega)]
  refine ⟨hB, ?_, ?_⟩
  · have hm : p' j' ∈ B j := hB ▸ D'.mem j'
    have h1 := (D.dist_eq hm).1
    have h2 := (D'.dist_eq (D'.mem j')).1
    rw [SimpleGraph.dist_self] at h2
    have h0 : (H j).dist (p j) (p' j') = 0 := by omega
    exact ((D.block_reachable j hm).dist_eq_zero_iff).mp h0
  · ext a b
    rw [D.adj_iff j, D'.adj_iff j', hB]

end IsChainDecomp

/-- The graph restricted to the edges with both endpoints in `S`. -/
private def restrictTo (G : SimpleGraph α) (S : Finset α) : SimpleGraph α where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- A component, closed under the adjacency of a subgraph, carries a tree. -/
private theorem treeOn_restrictTo {V S : Finset α} {G E : SimpleGraph α} (hT : TreeOn V G)
    (hS : S ⊆ V) (hE : E ≤ G) {c : α} (hc : c ∈ S)
    (hclosed : ∀ ⦃a b⦄, a ∈ (S : Set α) → E.Adj a b → b ∈ (S : Set α))
    (hreach : ∀ a ∈ S, E.Reachable c a) : TreeOn S (restrictTo G S) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨c, hc⟩⟩
    have hab : E.Reachable a.1 b.1 := (hreach a.1 a.2).symm.trans (hreach b.1 b.2)
    exact (reachable_induce_of_closed hclosed a.2 b.2 hab).mono
      (fun u v h => ⟨hE h, u.2, v.2⟩)
  · let f : (restrictTo G S).induce (S : Set α) →g G.induce (V : Set α) :=
      ⟨fun a => ⟨a.1, hS a.2⟩, fun h => h.1⟩
    exact hT.1.isAcyclic.comap f
      (fun a b h => Subtype.ext (by have e := congrArg Subtype.val h; exact e))
  · intro a ha
    obtain ⟨b, hab⟩ := (SimpleGraph.mem_support (G := restrictTo G S)).mp ha
    exact hab.2.1

/-- Bounded induction used to construct an ordered chain decomposition. -/
private theorem exists_chainDecomp_of_card_le [DecidableEq α] :
    ∀ (N : ℕ) (V : Finset α) (G : SimpleGraph α) (r x : α), V.card ≤ N → TreeOn V G →
      r ∈ V → x ∈ V → ∃ (q : ℕ) (B : Fin (q + 1) → Finset α) (p : Fin (q + 1) → α)
        (H : Fin (q + 1) → SimpleGraph α), IsChainDecomp V G r x q B p H := by
  intro N
  induction N with
  | zero =>
    intro V G r x hc _ hr _
    rw [Nat.le_zero, Finset.card_eq_zero] at hc
    simp [hc] at hr
  | succ N ih =>
    intro V G r x hc hT hr hx
    by_cases hrx : r = x
    · subst hrx
      refine ⟨0, fun _ => V, fun _ => r, fun _ => G, ?_⟩
      refine ⟨fun i j hij => absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij,
        fun a => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩, fun _ => hr, fun _ => hT.2,
        fun _ => hT.1, rfl, rfl, ?_⟩
      ext a b
      rw [SimpleGraph.fromRel_adj]
      constructor
      · exact fun h => ⟨h.ne, Or.inl (Or.inl ⟨0, h⟩)⟩
      · rintro ⟨-, (⟨-, h⟩ | ⟨j, -⟩) | (⟨-, h⟩ | ⟨j, -⟩)⟩
        · exact h
        · exact j.elim0
        · exact h.symm
        · exact j.elim0
    classical
    obtain ⟨P, hP⟩ : ∃ P : G.Walk r x, P.IsPath :=
      let ⟨w⟩ := hT.reachable hr hx
      ⟨w.bypass, w.bypass_isPath⟩
    cases P with
    | nil => exact (hrx rfl).elim
    | @cons _ u _ hru P' =>
    rw [Walk.cons_isPath_iff] at hP
    let E := G.deleteEdges {s(r, u)}
    have hEG : E ≤ G := SimpleGraph.deleteEdges_le _
    have huV : u ∈ V := hT.2 hru.mem_support_right
    have hux : E.Reachable u x :=
      (P'.toDeleteEdge s(r, u) (fun he => hP.2 (P'.fst_mem_support_of_mem_edges he))).reachable
    have hbridge : ¬ E.Reachable r u := by
      intro hE
      have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.1.isAcyclic
        (v := ⟨r, hr⟩) (w := ⟨u, huV⟩) hru
      rw [isBridge_iff] at hb
      apply hb
      have hclosed : ∀ ⦃a b⦄, a ∈ (V : Set α) → E.Adj a b → b ∈ (V : Set α) :=
        fun _ _ _ h => hT.2 (hEG h).mem_support_right
      refine (reachable_induce_of_closed hclosed hr huV hE).mono ?_
      intro a b h
      change E.Adj a.1 b.1 at h
      rw [SimpleGraph.deleteEdges_adj] at h ⊢
      refine ⟨h.1, fun he => h.2 ?_⟩
      rw [Set.mem_singleton_iff] at he ⊢
      simpa using congrArg (Sym2.map Subtype.val) he
    let Cs := V.filter fun a => E.Reachable r a
    let Ds := V.filter fun a => E.Reachable u a
    have hCs {a : α} : a ∈ Cs ↔ a ∈ V ∧ E.Reachable r a := Finset.mem_filter
    have hDs {a : α} : a ∈ Ds ↔ a ∈ V ∧ E.Reachable u a := Finset.mem_filter
    have hdisj {a : α} (h1 : a ∈ Cs) (h2 : a ∈ Ds) : False :=
      hbridge ((hCs.mp h1).2.trans (hDs.mp h2).2.symm)
    have hcov {a : α} (ha : a ∈ V) : a ∈ Cs ∨ a ∈ Ds := by
      rcases reachable_delete_edge_or (v := u) (hT.reachable hr ha) with h | h
      · exact Or.inl (hCs.mpr ⟨ha, h⟩)
      · exact Or.inr (hDs.mpr ⟨ha, h⟩)
    have hrC : r ∈ Cs := hCs.mpr ⟨hr, .rfl⟩
    have huD : u ∈ Ds := hDs.mpr ⟨huV, .rfl⟩
    have hxD : x ∈ Ds := hDs.mpr ⟨hx, hux⟩
    have hTD : TreeOn Ds (restrictTo G Ds) :=
      treeOn_restrictTo hT (Finset.filter_subset _ _) hEG huD
        (fun a b ha h => hDs.mpr ⟨hT.2 (hEG h).mem_support_right,
          (hDs.mp ha).2.trans h.reachable⟩) (fun a ha => (hDs.mp ha).2)
    have hTC : TreeOn Cs (restrictTo G Cs) :=
      treeOn_restrictTo hT (Finset.filter_subset _ _) hEG hrC
        (fun a b ha h => hCs.mpr ⟨hT.2 (hEG h).mem_support_right,
          (hCs.mp ha).2.trans h.reachable⟩) (fun a ha => (hCs.mp ha).2)
    have hDcard : Ds.card ≤ N := by
      have : Ds ⊂ V := Finset.filter_ssubset.mpr ⟨r, hr, fun h => hbridge h.symm⟩
      have := Finset.card_lt_card this
      omega
    obtain ⟨q', B', p', H', D'⟩ := ih Ds (restrictTo G Ds) u x hDcard hTD huD hxD
    have hB'D {a : α} {j : Fin (q' + 1)} (h : a ∈ B' j) : a ∈ Ds := (D'.cover a).mpr ⟨j, h⟩
    have hR' {a b : α} (hne : a ≠ b)
        (h : (∃ j, (H' j).Adj a b) ∨ ∃ j : Fin q', a = p' j.castSucc ∧ b = p' j.succ) :
        G.Adj a b := by
      have hD : (restrictTo G Ds).Adj a b := by
        rw [D'.graph, SimpleGraph.fromRel_adj]
        exact ⟨hne, Or.inl h⟩
      exact hD.1
    have hcross {a b : α} (h : G.Adj a b) (ha : a ∈ Cs) (hb : b ∈ Ds) : a = r ∧ b = u := by
      by_cases he : s(a, b) = s(r, u)
      · rcases Sym2.eq_iff.mp he with h' | ⟨rfl, rfl⟩
        · exact h'
        · exact (hdisj ha huD).elim
      · have hE : E.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨h, by simpa using he⟩
        exact (hdisj (hCs.mpr ⟨(hDs.mp hb).1, (hCs.mp ha).2.trans hE.reachable⟩) hb).elim
    refine ⟨q' + 1, Fin.cons Cs B', Fin.cons r p', Fin.cons (restrictTo G Cs) H', ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_left.mpr fun a h1 h2 => hdisj h1 (hB'D h2)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_left.mpr fun a h1 h2 => hdisj h2 (hB'D h1)
        | succ j =>
          simp only [Fin.cons_succ]
          exact D'.disjoint fun h => hij (congrArg Fin.succ h)
    · intro a
      rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← D'.cover]
      constructor
      · intro ha
        exact hcov ha
      · rintro (h | h)
        · exact (hCs.mp h).1
        · exact (hDs.mp h).1
    · intro j
      induction j using Fin.cases with
      | zero => exact hrC
      | succ j => exact D'.mem j
    · intro j
      induction j using Fin.cases with
      | zero => exact hTC.2
      | succ j => exact D'.support j
    · intro j
      induction j using Fin.cases with
      | zero => exact hTC.1
      | succ j => exact D'.tree j
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact D'.last
    · ext a b
      have hchain (a b : α) : (∃ j : Fin (q' + 1),
          a = (Fin.cons r p' : Fin (q' + 2) → α) j.castSucc ∧
            b = (Fin.cons r p' : Fin (q' + 2) → α) j.succ) ↔
          (a = r ∧ b = u) ∨ ∃ j : Fin q', a = p' j.castSucc ∧ b = p' j.succ := by
        rw [Fin.exists_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc,
          D'.first]
      have hblock (a b : α) : (∃ j : Fin (q' + 2),
          ((Fin.cons (restrictTo G Cs) H' : Fin (q' + 2) → SimpleGraph α) j).Adj a b) ↔
          (restrictTo G Cs).Adj a b ∨ ∃ j, (H' j).Adj a b := by
        rw [Fin.exists_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [SimpleGraph.fromRel_adj, hchain, hchain, hblock, hblock]
      constructor
      · intro h
        refine ⟨h.ne, ?_⟩
        have ha : a ∈ V := hT.2 h.mem_support_left
        have hb : b ∈ V := hT.2 h.mem_support_right
        rcases hcov ha with haC | haD <;> rcases hcov hb with hbC | hbD
        · exact Or.inl (Or.inl (Or.inl ⟨h, haC, hbC⟩))
        · obtain ⟨rfl, rfl⟩ := hcross h haC hbD
          exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · obtain ⟨rfl, rfl⟩ := hcross h.symm hbC haD
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · have hD : (restrictTo G Ds).Adj a b := ⟨h, haD, hbD⟩
          rw [D'.graph, SimpleGraph.fromRel_adj] at hD
          rcases hD.2 with (⟨j, hj⟩ | ⟨j, hj⟩) | (⟨j, hj⟩ | ⟨j, hj⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨j, hj⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨j, hj⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨j, hj⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨j, hj⟩))
      · have one {a b : α} (hne : a ≠ b)
            (h : ((restrictTo G Cs).Adj a b ∨ ∃ j, (H' j).Adj a b) ∨
              (a = r ∧ b = u) ∨ ∃ j : Fin q', a = p' j.castSucc ∧ b = p' j.succ) :
            G.Adj a b := by
          rcases h with (h | h) | (⟨rfl, rfl⟩ | h)
          · exact h.1
          · exact hR' hne (Or.inl h)
          · exact hru
          · exact hR' hne (Or.inr h)
        rintro ⟨hne, h | h⟩
        · exact one hne h
        · exact (one (Ne.symm hne) h).symm

/-- Every rooted tree on a block admits an ordered chain decomposition towards any pivot. -/
theorem exists_chainDecomp [DecidableEq α] (V : Finset α) (G : SimpleGraph α) (r x : α)
    (hT : TreeOn V G) (hr : r ∈ V) (hx : x ∈ V) :
    ∃ (q : ℕ) (B : Fin (q + 1) → Finset α) (p : Fin (q + 1) → α)
      (H : Fin (q + 1) → SimpleGraph α), IsChainDecomp V G r x q B p H :=
  exists_chainDecomp_of_card_le V.card V G r x le_rfl hT hr hx

end BGW.Fragmentation.CayleyCutComparisonAux
