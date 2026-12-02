/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finset.SymmDiff

/-!
# Edge labels for the Cayley comparison

A rooted output can encode each vertex by a finite set of original edge labels. Along an
output edge exactly one label changes, and distinct output edges change distinct labels.
-/

@[expose] public section

namespace BGW.Fragmentation.CayleyCutComparisonAux.Error
open SimpleGraph
open scoped symmDiff

noncomputable section

/-- In a tree the threshold components are determined by the unique path. -/
theorem reachable_deleteEdges_iff {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (F : Set (Sym2 α)) (a b : α) :
    (G.deleteEdges F).Reachable a b ↔ ∀ e ∈ (treePath hG a b).val.edges, e ∉ F := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.exists_isPath
    have hle : G.deleteEdges F ≤ G := deleteEdges_le F
    have he := (hG.isAcyclic.subsingleton_path a b).elim (treePath hG a b)
      ⟨w.mapLe hle, hw.mapLe hle⟩
    intro e he'
    rw [he, Walk.edges_mapLe_eq_edges] at he'
    exact ((edgeSet_deleteEdges (G := G) F) ▸ w.edges_subset_edgeSet he').2
  · intro h
    exact ((treePath hG a b).val.transfer _ fun e he => by
      rw [edgeSet_deleteEdges]
      exact ⟨(treePath hG a b).val.edges_subset_edgeSet he, h e he⟩).reachable

/-- Two threshold-connected endpoints can be substituted in a reachability test. -/
theorem reachable_iff_of_reachable {α : Type*} {G : SimpleGraph α} {a b c : α}
    (h : G.Reachable b c) : G.Reachable a b ↔ G.Reachable a c :=
  ⟨fun hab => hab.trans h, fun hac => hac.trans h.symm⟩

private theorem reach_delete_edge_flip {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (r : α) {a b : α} (h : G.Adj a b) :
    ((G.deleteEdges {s(a, b)}).Reachable r a ∧
        ¬(G.deleteEdges {s(a, b)}).Reachable r b) ∨
      ((G.deleteEdges {s(a, b)}).Reachable r b ∧
        ¬(G.deleteEdges {s(a, b)}).Reachable r a) := by
  have hn := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic h
  rcases reachable_delete_edge_or (hG.connected a r) with ha | hb
  · exact Or.inl ⟨ha.symm, fun h' => hn (ha.trans h')⟩
  · exact Or.inr ⟨hb.symm, fun h' => hn (h'.symm.trans hb.symm)⟩

/-- A set of original edge labels for each vertex of one rooted output component. -/
structure RootCode {n : ℕ} (H G : SimpleGraph (Fin n)) (r : Fin n) where
  /-- Original edge labels coding the path from the distinguished root to each vertex. -/
  code : Fin n → Finset (Sym2 (Fin n))
  root : code r = ∅
  support : ∀ a e, e ∈ code a → e ∈ G.edgeSet
  step : ∀ {a b}, H.Adj a b → ∃ e, code a ∆ code b = {e}
  unique : ∀ {a b c d e}, H.Adj a b → H.Adj c d →
    e ∈ code a ∆ code b → e ∈ code c ∆ code d → s(a, b) = s(c, d)

private theorem symmDiff_singleton_of_path {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.IsTree) (r : Fin n) {a b : Fin n}
    (hab : G.Adj a b) :
    (treePath hG r a).val.edges.toFinset ∆ (treePath hG r b).val.edges.toFinset =
      {s(a, b)} := by
  classical
  ext e
  have reach (x : Fin n) : e ∉ (treePath hG r x).val.edges ↔
      (G.deleteEdges {e}).Reachable r x := by
    rw [reachable_deleteEdges_iff hG]
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h f hf he => h (he ▸ hf), fun h he => h e he rfl⟩
  simp only [Finset.mem_symmDiff, List.mem_toFinset, Finset.mem_singleton]
  by_cases he : e = s(a, b)
  · subst e
    rcases reach_delete_edge_flip hG r hab with h | h
    · exact iff_of_true
        (Or.inr ⟨Classical.byContradiction fun hn => h.2 ((reach b).mp hn), (reach a).mpr h.1⟩) rfl
    · exact iff_of_true
        (Or.inl ⟨Classical.byContradiction fun hn => h.2 ((reach a).mp hn), (reach b).mpr h.1⟩) rfl
  · have h : (G.deleteEdges {e}).Adj a b := deleteEdges_adj.mpr
      ⟨hab, fun h => he (Set.mem_singleton_iff.mp h).symm⟩
    have hiff := (reach a).trans ((reachable_iff_of_reachable h.reachable).trans (reach b).symm)
    tauto

/-- A block that is left unchanged uses the original edge labels. The code is empty for
vertices outside `B`. -/
def RootCode.ofSubgraph {n : ℕ} {G H : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hle : H ≤ G) (r : Fin n) (B : Finset (Fin n)) (hr : r ∈ B)
    (hreach : ∀ a ∈ B, H.Reachable r a)
    (hs : ∀ {a b}, H.Adj a b → a ∈ B ∧ b ∈ B) : RootCode H H r where
  code a := if a ∈ B then (treePath hG r a).val.edges.toFinset else ∅
  root := by
    rw [ite_eq_left hr]
    exact Finset.card_eq_zero.mp (by rw [treePath_card_edges, dist_self])
  support a e he := by
    split at he
    · have hEq : G.deleteEdges (G.edgeSet \ H.edgeSet) = H := by
        ext u v
        rw [deleteEdges_adj]
        exact ⟨fun h => by by_contra h'; exact h.2 ⟨h.1, h'⟩,
          fun h => ⟨hle h, fun h' => h'.2 h⟩⟩
      have hh := (reachable_deleteEdges_iff hG _ _ _).mp (hEq ▸ hreach a ‹a ∈ B›)
      have hem := List.mem_toFinset.mp he
      by_contra hen
      exact hh e hem ⟨(treePath hG r a).val.edges_subset_edgeSet hem, hen⟩
    · simp at he
  step {a b} hab := ⟨s(a, b), by
    simp only [ite_eq_left (hs hab).1, ite_eq_left (hs hab).2]
    exact symmDiff_singleton_of_path hG r (hle hab)⟩
  unique hab hcd he hf := by
    simp only [ite_eq_left (hs hab).1, ite_eq_left (hs hab).2,
      symmDiff_singleton_of_path hG r (hle hab), Finset.mem_singleton] at he
    simp only [ite_eq_left (hs hcd).1, ite_eq_left (hs hcd).2,
      symmDiff_singleton_of_path hG r (hle hcd), Finset.mem_singleton] at hf
    exact he.symm.trans hf

private theorem RootCode.walk_card {n : ℕ} {H G : SimpleGraph (Fin n)} {r : Fin n}
    (C : RootCode H G r) {a b : Fin n} (w : H.Walk a b) (hw : w.edges.Nodup) :
    (C.code a ∆ C.code b).card = w.length := by
  have used {u v : Fin n} (p : H.Walk u v) (e : Sym2 (Fin n))
      (he : e ∈ C.code u ∆ C.code v) :
      ∃ (x y : Fin n), H.Adj x y ∧ s(x, y) ∈ p.edges ∧ e ∈ C.code x ∆ C.code y := by
    induction p with
    | nil => simp [symmDiff_self] at he
    | @cons x y _ h p ih =>
      have hm := Finset.mem_union.mp (symmDiff_triangle (C.code x) (C.code y) _ he)
      rcases hm with hm | hm
      · exact ⟨x, y, h, by simp, hm⟩
      · obtain ⟨u, v, huv, hp, he⟩ := ih hm
        exact ⟨u, v, huv, List.mem_cons_of_mem _ hp, he⟩
  induction w with
  | nil => simp [symmDiff_self]
  | @cons a c b h w ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hw
    obtain ⟨e, he⟩ := C.step h
    have hn : e ∉ C.code c ∆ C.code b := by
      intro hm
      obtain ⟨x, y, hxy, hp, hx⟩ := used w e hm
      exact hw.1 (C.unique h hxy (by simp [he]) hx ▸ hp)
    have hEq : C.code a ∆ C.code b = {e} ∆ (C.code c ∆ C.code b) := by
      rw [← he, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    rw [hEq, Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr hn),
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hn),
      Finset.card_singleton, ih hw.2, Walk.length_cons, Nat.add_comm]

/-- Code distance is graph distance between reachable vertices. -/
theorem RootCode.card_eq_dist {n : ℕ} {H G : SimpleGraph (Fin n)} {r a b : Fin n}
    (C : RootCode H G r) (h : H.Reachable a b) : (C.code a ∆ C.code b).card = H.dist a b := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact (C.walk_card p (p.edges_nodup_of_support_nodup
    (p.isPath_of_length_eq_dist hp).support_nodup)).trans hp

end

end BGW.Fragmentation.CayleyCutComparisonAux.Error
