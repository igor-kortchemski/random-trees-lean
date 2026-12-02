/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.LabelledTreeCount
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! Narrow consumer for labelled trees and Cayley's formula. -/

namespace BGW.Combinatorics

open scoped BGW.Combinatorics SimpleGraph

private def possibleEdges (k : ℕ) : Finset (Sym2 (Fin k)) :=
  (⊤ : SimpleGraph (Fin k)).edgeFinset

private def graphOfEdges {k : ℕ} (s : Finset (Sym2 (Fin k))) : SimpleGraph (Fin k) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin k)))

private instance (k : ℕ) (s : Finset (Sym2 (Fin k))) :
    DecidableRel (graphOfEdges s).Adj := by
  rw [graphOfEdges]
  infer_instance

private instance (k : ℕ) (s : Finset (Sym2 (Fin k))) :
    Fintype (graphOfEdges s).edgeSet :=
  SimpleGraph.fintypeEdgeSet (graphOfEdges s)

private lemma edgeFinset_graphOfEdges {k : ℕ} {s : Finset (Sym2 (Fin k))}
    [Fintype (graphOfEdges s).edgeSet]
    (hs : s ⊆ possibleEdges k) : (graphOfEdges s).edgeFinset = s := by
  apply Finset.ext
  intro e
  rw [SimpleGraph.mem_edgeFinset, graphOfEdges, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff]
  constructor
  · exact fun h => h.1
  · intro he
    refine ⟨he, fun hdiag => (⊤ : SimpleGraph (Fin k)).not_isDiag_of_mem_edgeFinset
      (hs he) hdiag⟩

private lemma isTree_graphOfEdges {k : ℕ} {s : Finset (Sym2 (Fin k))}
    (hs : s ⊆ possibleEdges k) :
    (graphOfEdges s).IsTree ↔ (graphOfEdges s).Connected ∧ s.card + 1 = k := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    edgeFinset_graphOfEdges hs, Fintype.card_fin]

private def treeEdgeSets (k : ℕ) : Finset (Finset (Sym2 (Fin k))) :=
  (possibleEdges k).powerset.filter fun s =>
    (graphOfEdges s).Connected ∧ s.card + 1 = k

private noncomputable def treeEquivTreeEdgeSets (k : ℕ) :
    LabelledTree k ≃ {s // s ∈ treeEdgeSets k} where
  toFun T := by
    letI : DecidableRel T.1.Adj := Classical.decRel _
    have hsub : T.1.edgeFinset ⊆ possibleEdges k :=
      SimpleGraph.edgeFinset_subset_edgeFinset.mpr le_top
    have hgraph : graphOfEdges T.1.edgeFinset = T.1 := by
      simp [graphOfEdges]
    have htree : (graphOfEdges T.1.edgeFinset).IsTree := hgraph.symm ▸ T.2
    exact ⟨T.1.edgeFinset, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hsub, (isTree_graphOfEdges hsub).mp htree⟩⟩
  invFun s := by
    have hs := Finset.mem_filter.mp s.2
    exact ⟨graphOfEdges s.1, (isTree_graphOfEdges (Finset.mem_powerset.mp hs.1)).mpr hs.2⟩
  left_inv T := by
    apply Subtype.ext
    simp [graphOfEdges]
  right_inv s := by
    have hs : s.1 ⊆ possibleEdges k :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp s.2).1
    apply Subtype.ext
    dsimp only
    exact @edgeFinset_graphOfEdges k s.1
      (@SimpleGraph.fintypeEdgeSet (Fin k) (graphOfEdges s.1) Sym2.instFintype
        (Classical.decRel (graphOfEdges s.1).Adj)) hs

example : Fintype.card (LabelledTree 0) = 0 := card_labelledTree_zero
example : Fintype.card (LabelledTree 1) = 1 := card_labelledTree (by omega)
example : Fintype.card (LabelledTree 2) = 1 := card_labelledTree (by omega)
example : Fintype.card (LabelledTree 3) = 3 := card_labelledTree (by omega)
example : Fintype.card (LabelledTree 4) = 16 := card_labelledTree (by omega)
example : Fintype.card (LabelledTree 5) = 125 := card_labelledTree (by omega)

example (T : LabelledTree 1) : T = ⟨⊥, .of_subsingleton⟩ := by
  apply Subtype.ext
  ext u v
  have huv : u = v := Subsingleton.elim _ _
  subst v
  simp

/-- The unique tree on two distinct labels. -/
private def oneEdge : SimpleGraph (Fin 2) := SimpleGraph.edge 0 1

private theorem oneEdge_isTree : oneEdge.IsTree := by
  classical
  refine { connected := ?_, isAcyclic := ?_ }
  · refine { preconnected := fun u v => ?_, nonempty := ⟨0⟩ }
    have hu : u = 0 ∨ u = 1 := by
      have h := u.isLt
      have h' := v.isLt
      omega
    have hv : v = 0 ∨ v = 1 := by
      have h := v.isLt
      omega
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by simp [oneEdge, SimpleGraph.edge_adj])
    · exact SimpleGraph.Adj.reachable (by simp [oneEdge, SimpleGraph.edge_adj])
    · exact SimpleGraph.Reachable.rfl
  · have hn : ¬(⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := by simp
    simpa [oneEdge] using SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hn
      (SimpleGraph.isAcyclic_bot (V := Fin 2))

private theorem twoUnique (T : LabelledTree 2) : T = ⟨oneEdge, oneEdge_isTree⟩ := by
  let _ : T.1.LocallyFinite := fun _ => Fintype.ofFinite _
  obtain ⟨u, v, huv, hu, hv⟩ := T.2.exists_ne_and_degree_eq_one
  apply Subtype.ext
  have hu0 : u = 0 ∨ u = 1 := by have h := u.isLt; omega
  have hv0 : v = 0 ∨ v = 1 := by have h := v.isLt; omega
  rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
  · exact (huv rfl).elim
  · ext x y
    obtain ⟨w, hw, hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
    have hwv : w = 1 := by
      have hw0 : w = 0 ∨ w = 1 := by have h := w.isLt; omega
      rcases hw0 with rfl | rfl
      · exact (hw.ne rfl).elim
      · rfl
    have hadj : T.1.Adj 0 1 := by rwa [hwv] at hw
    constructor
    · intro hxy
      have hx : x = 0 ∨ x = 1 := by have h := x.isLt; omega
      have hy : y = 0 ∨ y = 1 := by have h := y.isLt; omega
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy.ne rfl).elim
      · simp [oneEdge, SimpleGraph.edge_adj]
      · simp [oneEdge, SimpleGraph.edge_adj]
      · exact (hxy.ne rfl).elim
    · intro hxy
      simp only [oneEdge, SimpleGraph.edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  · ext x y
    obtain ⟨w, hw, hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    have hwv : w = 1 := by
      have hw0 : w = 0 ∨ w = 1 := by have h := w.isLt; omega
      rcases hw0 with rfl | rfl
      · exact (hw.ne rfl).elim
      · rfl
    have hadj : T.1.Adj 0 1 := by rwa [hwv] at hw
    constructor
    · intro hxy
      have hx : x = 0 ∨ x = 1 := by have h := x.isLt; omega
      have hy : y = 0 ∨ y = 1 := by have h := y.isLt; omega
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy.ne rfl).elim
      · simp [oneEdge, SimpleGraph.edge_adj]
      · simp [oneEdge, SimpleGraph.edge_adj]
      · exact (hxy.ne rfl).elim
    · intro hxy
      simp only [oneEdge, SimpleGraph.edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  · exact (huv rfl).elim

example (T : LabelledTree 2) : T = ⟨oneEdge, oneEdge_isTree⟩ := twoUnique T

example : Fintype.card (LabelledTree 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun T => T.2.connected.nonempty.elim Fin.elim0⟩

example : Fintype.card (LabelledTree 1) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨⊥, .of_subsingleton⟩, fun T => Subsingleton.elim _ _⟩

example : Fintype.card (LabelledTree 2) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨oneEdge, oneEdge_isTree⟩, twoUnique⟩

example : Fintype.card (LabelledTree 3) = 3 := by
  rw [Fintype.card_congr (treeEquivTreeEdgeSets 3)]
  decide

example : Fintype.card (LabelledTree 4) = 16 := by
  rw [Fintype.card_congr (treeEquivTreeEdgeSets 4)]
  decide

example : ¬(⊥ : SimpleGraph (Fin 2)).Connected := by
  intro h
  have hr := h.preconnected (0 : Fin 2) 1
  simp at hr

example : ¬(⊤ : SimpleGraph (Fin 3)).IsTree := by
  intro h
  obtain ⟨u, v, huv, hu, hv⟩ := h.exists_ne_and_degree_eq_one
  have hdu : (⊤ : SimpleGraph (Fin 3)).degree u = 2 := calc
    (⊤ : SimpleGraph (Fin 3)).degree u = Fintype.card (Fin 3) - 1 :=
      SimpleGraph.complete_graph_degree u
    _ = 2 := by decide
  rw [hdu] at hu
  omega

example : IsEmpty (LabelledTree 0) :=
  ⟨fun T => T.2.connected.nonempty.elim Fin.elim0⟩

end BGW.Combinatorics
