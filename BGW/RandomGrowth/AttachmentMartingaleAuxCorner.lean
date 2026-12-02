/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.DecoratedEmbedding
public import BGW.RandomGrowth.PlanePreferential
import BGW.RandomGrowth.DecoratedEmbeddingAux

/-!
# Eligible corners in the unplanted attachment step

Deleting the root's last insertion slot leaves one eligible corner per incident edge.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingale

open BGW.Looptrees
open scoped BigOperators ENNReal

/-- The subtype obtained by deleting the root's last insertion slot. -/
abbrev EligibleCorner (t : PlaneTree) : Type :=
  {c : PlaneCorner t // c ≠
    ⟨⟨[], PlaneTree.isVertex_nil t⟩, ⟨childCount t [], Nat.lt_succ_self _⟩⟩}
open scoped Classical

/-- Trees of size at least two have an eligible corner. -/
theorem eligibleCorner_nonempty {t : PlaneTree} (ht : 2 ≤ t.size) :
    Nonempty (EligibleCorner t) := by
  let c : PlaneCorner t :=
    ⟨⟨[0], BGW.Looptrees.isVertex_zero_of_size_ne_one (by omega)⟩, 0⟩
  refine ⟨⟨c, ?_⟩⟩
  intro h
  have ha := congrArg (fun d : PlaneCorner t => d.1.1) h
  simp [c] at ha
private theorem lpamCorner_not_root_last {t : PlaneTree} {u : t.Vertex} (c : EligibleCorner t)
    (hc : c.1.1 = u) (hj : c.1.2.val = childCount t u.1) : u.val ≠ [] := by
  intro hu
  rcases c with ⟨⟨v, j⟩, hne⟩
  apply hne
  have hvu : v = u := hc
  have hv : v = ⟨[], PlaneTree.isVertex_nil t⟩ := by
    apply Subtype.ext
    rw [congrArg Subtype.val hvu]
    exact hu
  subst v
  have huu : u = ⟨[], PlaneTree.isVertex_nil t⟩ := Subtype.ext hu
  subst u
  have hj' : j = ⟨childCount t [], Nat.lt_succ_self _⟩ := Fin.ext hj
  subst j
  rfl

private noncomputable def lpamNeighbor (t : PlaneTree) (u : t.Vertex)
    (c : {c : EligibleCorner t // c.1.1 = u}) : t.vertexGraph.neighborSet u := by
  classical
  by_cases hj : c.1.1.2.val = childCount t u.1
  · let z : DecoratedEmbeddingAux.Nonroot t :=
      ⟨u, lpamCorner_not_root_last c.1 c.2 hj⟩
    refine ⟨DecoratedEmbeddingAux.parent t z, ?_⟩
    change t.vertexGraph.Adj u (DecoratedEmbeddingAux.parent t z)
    apply (PlaneTree.vertexGraph_adj_iff t _ _).mpr
    have hz : u.val ≠ [] := lpamCorner_not_root_last c.1 c.2 hj
    refine ⟨?_, Or.inr ⟨u.val.getLast hz, ?_⟩⟩
    · intro h
      have hl := congrArg (fun v : t.Vertex => v.val.length) h
      simp only [DecoratedEmbeddingAux.parent, List.length_dropLast] at hl
      have hzlen := List.length_pos_of_ne_nil hz
      generalize u.val.length = n at hl hzlen
      omega
    · change u.val = u.val.dropLast ++ [u.val.getLast hz]
      exact (List.dropLast_append_getLast hz).symm
  · let r := Classical.choose u.property
    have hr : t.fringe? u.1 = some r := Classical.choose_spec u.property
    have hjle : c.1.1.2.val ≤ childCount t u.1 := by
      have h := Nat.le_of_lt_succ c.1.1.2.isLt
      simpa only [c.2] using h
    have hjlt : c.1.1.2.val < r.rootDegree := by
      have h : c.1.1.2.val < childCount t u.1 := by omega
      simpa [childCount, hr] using h
    refine ⟨⟨u.val ++ [c.1.1.2.val],
      (PlaneTree.isVertex_append_singleton_iff hr _).mpr hjlt⟩, ?_⟩
    change t.vertexGraph.Adj u _
    apply (PlaneTree.vertexGraph_adj_iff t _ _).mpr
    refine ⟨?_, Or.inl ⟨c.1.1.2.val, rfl⟩⟩
    intro h
    have hl := congrArg (fun v : t.Vertex => v.val.length) h
    simp at hl
private theorem lpamCorner_eq {t : PlaneTree} {c d : EligibleCorner t}
    (hv : c.1.1 = d.1.1) (hi : c.1.2.val = d.1.2.val) : c = d := by
  rcases c with ⟨⟨v, j⟩, hc⟩
  rcases d with ⟨⟨w, k⟩, hd⟩
  dsimp at hv hi ⊢
  have hvw : v = w := hv
  subst w
  have hjk : j = k := Fin.ext hi
  subst j
  rfl
private theorem lpamNeighbor_injective (t : PlaneTree) (u : t.Vertex) :
    Function.Injective (lpamNeighbor t u) := by
  intro c d hcd
  by_cases hc : c.1.1.2.val = childCount t u.1
  · by_cases hd : d.1.1.2.val = childCount t u.1
    · apply Subtype.ext
      apply lpamCorner_eq (c.2.trans d.2.symm)
      exact hc.trans hd.symm
    · have h := congrArg (fun v : t.vertexGraph.neighborSet u => v.1.val.length) hcd
      simp [lpamNeighbor, hc, hd, DecoratedEmbeddingAux.parent,
        List.length_dropLast] at h
  · by_cases hd : d.1.1.2.val = childCount t u.1
    · have h := congrArg (fun v : t.vertexGraph.neighborSet u => v.1.val.length) hcd
      simp [lpamNeighbor, hc, hd, DecoratedEmbeddingAux.parent,
        List.length_dropLast] at h
      omega
    · have h := congrArg (fun v : t.vertexGraph.neighborSet u => v.1.val) hcd
      simp [lpamNeighbor, hc, hd] at h
      apply Subtype.ext
      exact lpamCorner_eq (c.2.trans d.2.symm) h
private theorem lpamNeighbor_surjective (t : PlaneTree) (u : t.Vertex) :
    Function.Surjective (lpamNeighbor t u) := by
  intro v
  have hv := (PlaneTree.vertexGraph_adj_iff t u v.1).mp v.2
  rcases hv.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · let r := Classical.choose u.property
    have hr : t.fringe? u.1 = some r := Classical.choose_spec u.property
    have hvi : t.IsVertex (u.val ++ [i]) := hi ▸ v.1.property
    have hilt : i < r.rootDegree := (PlaneTree.isVertex_append_singleton_iff hr _).mp hvi
    have hcc : i < childCount t u.1 := by simpa [childCount, hr] using hilt
    let pc : PlaneCorner t := ⟨u, ⟨i, Nat.lt_succ_of_lt hcc⟩⟩
    have hne : pc ≠ ⟨⟨[], PlaneTree.isVertex_nil t⟩,
        ⟨childCount t [], Nat.lt_succ_self _⟩⟩ := by
      intro h
      have hidx := congrArg (fun d : PlaneCorner t => d.2.val) h
      simp [pc] at hidx
      have ha := congrArg (fun d : PlaneCorner t => d.1.1) h
      change u.val = [] at ha
      rw [ha, hidx] at hcc
      omega
    let c : {c : EligibleCorner t // c.1.1 = u} := ⟨⟨pc, hne⟩, rfl⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp [lpamNeighbor, c, pc, hi, Nat.ne_of_lt hcc]
  · have hur : u.val ≠ [] := by rw [hi]; simp
    let pc : PlaneCorner t := ⟨u, ⟨childCount t u.1, Nat.lt_succ_self _⟩⟩
    have hne : pc ≠ ⟨⟨[], PlaneTree.isVertex_nil t⟩,
        ⟨childCount t [], Nat.lt_succ_self _⟩⟩ := by
      intro h
      have ha := congrArg (fun d : PlaneCorner t => d.1.1) h
      exact hur ha
    let c : {c : EligibleCorner t // c.1.1 = u} := ⟨⟨pc, hne⟩, rfl⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp [lpamNeighbor, c, pc, DecoratedEmbeddingAux.parent, hi]
open scoped Classical in
/-- The eligible corners at a fixed vertex are counted by its graph degree. -/
theorem card_eligibleCorner (t : PlaneTree) (u : t.Vertex) :
    Fintype.card {c : EligibleCorner t // c.1.1 = u} = t.vertexGraph.degree u := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective (lpamNeighbor t u)
    ⟨lpamNeighbor_injective t u, lpamNeighbor_surjective t u⟩)
end BGW.RandomGrowth.AttachmentMartingale
