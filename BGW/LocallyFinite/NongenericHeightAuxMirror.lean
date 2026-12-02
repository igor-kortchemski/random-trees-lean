/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxForest
import BGW.LocallyFinite.MirrorSizeLaw

/-!
Mirroring for the upper bound on the attached height.

The address transport follows the proof in NongenericAttachedForestAuxReverse, with the
height in a mirrored child used in place of its size.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory ProbabilityTheory BGW.PlaneTree
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

noncomputable section

private def mirrorAddress (t : PlaneTree) : List ℕ → List ℕ
  | [] => []
  | i :: u => (t.children.length - 1 - i) ::
      mirrorAddress (t.children[i]?.getD PlaneTree.leaf) u

private theorem children_mirror (t : PlaneTree) :
    t.mirror.children = (t.children.map PlaneTree.mirror).reverse := by
  cases t with
  | node ts => simp [PlaneTree.mirror_node]

private theorem rootDegree_mirror (t : PlaneTree) : t.mirror.rootDegree = t.rootDegree := by
  simp [PlaneTree.rootDegree, children_mirror]

private theorem mirror_child {t r : PlaneTree} {i : ℕ} (hi : t.children[i]? = some r) :
    t.mirror.children[t.children.length - 1 - i]? = some r.mirror := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [children_mirror, List.getElem?_reverse']
  · rw [List.getElem?_map, hi]
    rfl
  · simp only [List.length_map]
    omega

private theorem mirrorAddress_spec {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) :
    t.mirror.fringe? (mirrorAddress t u) = some s.mirror := by
  induction u generalizing t s with
  | nil =>
    have heq : t = s := by simpa using hu
    subst s
    rfl
  | cons i u ih =>
    rw [PlaneTree.fringe?_cons] at hu
    cases hi : t.children[i]? with
    | none => simp [hi] at hu
    | some r =>
      simp only [hi, Option.bind_some] at hu
      rw [mirrorAddress, hi, Option.getD_some, PlaneTree.fringe?_cons, mirror_child hi,
        Option.bind_some, ih hu]

private theorem maxDegree_mirror_le (t : PlaneTree) : t.mirror.maxDegree ≤ t.maxDegree := by
  obtain ⟨s, hs⟩ := t.mirror.maxDegreeVertex_isVertex
  have hmirror := mirrorAddress_spec hs
  rw [PlaneTree.mirror_mirror] at hmirror
  have hdeg := PlaneTree.degreeAt_of_fringe hs
  rw [PlaneTree.degreeAt_maxDegreeVertex, ← rootDegree_mirror s,
    ← PlaneTree.degreeAt_of_fringe hmirror] at hdeg
  rw [hdeg]
  exact PlaneTree.degreeAt_le_maxDegree ⟨_, hmirror⟩

private theorem maxDegree_mirror (t : PlaneTree) : t.mirror.maxDegree = t.maxDegree := by
  have h := maxDegree_mirror_le t.mirror
  rw [PlaneTree.mirror_mirror] at h
  exact (maxDegree_mirror_le t).antisymm h

/-- At a unique maximum-degree vertex the mirrored fringe is the mirror of the original fringe. -/
private lemma maxDegreeFringe_mirror (t : PlaneTree) (ht : t.maximalVertices.card = 1) :
    t.mirror.maxDegreeFringe = t.maxDegreeFringe.mirror := by
  have hfr := PlaneTree.fringe_maxDegreeVertex t.mirror
  let u := mirrorAddress t.mirror t.mirror.maxDegreeVertex
  have hu : t.fringe? u = some t.mirror.maxDegreeFringe.mirror := by
    simpa only [u, PlaneTree.mirror_mirror] using mirrorAddress_spec hfr
  have hdeg : t.degreeAt u = t.maxDegree := by
    rw [PlaneTree.degreeAt_of_fringe hu, rootDegree_mirror, PlaneTree.rootDegree_maxDegreeFringe,
      maxDegree_mirror]
  have humem : u ∈ t.maximalVertices := by
    simp only [PlaneTree.maximalVertices, Finset.mem_filter, List.mem_toFinset,
      PlaneTree.mem_vertices_iff]
    exact ⟨⟨_, hu⟩, hdeg⟩
  have heq := Finset.card_le_one_iff.mp ht.le humem t.maxDegreeVertex_mem
  rw [heq, PlaneTree.fringe_maxDegreeVertex] at hu
  simpa only [PlaneTree.mirror_mirror] using
    (congrArg PlaneTree.mirror (Option.some.inj hu)).symm

private lemma mirrorAddress_length (t : PlaneTree) (u : List ℕ) :
    (mirrorAddress t u).length = u.length := by
  induction u generalizing t with
  | nil => rfl
  | cons i u ih => simp [mirrorAddress, ih]

private lemma height_mirror_le (t : PlaneTree) : t.mirror.treeHeight ≤ t.treeHeight := by
  rw [PlaneTree.treeHeight_eq_vertices_sup]
  apply Finset.sup_le
  intro u hu
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff _ _).mp (List.mem_toFinset.mp hu)
  have hm := mirrorAddress_spec hs
  rw [PlaneTree.mirror_mirror] at hm
  simpa only [mirrorAddress_length] using
    (PlaneTree.vertex_length_le_treeHeight (show t.IsVertex _ from ⟨_, hm⟩))

private lemma height_mirror (t : PlaneTree) : t.mirror.treeHeight = t.treeHeight := by
  refine (height_mirror_le t).antisymm ?_
  simpa only [PlaneTree.mirror_mirror] using height_mirror_le t.mirror

-- The third alternative is the far half, read from the mirror.
lemma tall_attached_half (t : PlaneTree) (k b : ℕ) (hb : 0 < b)
    (hu : t.maximalVertices.card = 1) (hk : t.maxDegree ≤ 2 * k)
    (ht : b ≤ t.attachedForestHeight) :
    attachedTreePrefix t k ∈ tallSlots k 1 b ∨
      attachedTreePrefix t.mirror k ∈ tallSlots k 1 b := by
  classical
  have hne : t.attachedForest.toFinset.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    change b ≤ t.attachedForest.toFinset.sup PlaneTree.treeHeight at ht
    rw [he, Finset.sup_empty] at ht
    exact hb.not_ge (show b ≤ 0 from ht)
  obtain ⟨s, hs, hh⟩ := Finset.exists_mem_eq_sup t.attachedForest.toFinset hne PlaneTree.treeHeight
  have hs' : s ∈ t.attachedForest := List.mem_toFinset.mp hs
  have hhs : b ≤ s.treeHeight := by
    rw [← hh]
    exact ht
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hs'
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have pk (u r : PlaneTree) (i : ℕ) (hi : i < k)
      (hr : u.attachedForest[i]? = some r) (hh : b ≤ r.treeHeight) :
      attachedTreePrefix u k ∈ tallSlots k 1 b := by
    let slot : Fin 1 ↪ Fin k := ⟨fun _ => ⟨i, hi⟩, fun _ _ _ => Subsingleton.elim _ _⟩
    refine ⟨slot, fun _ => r, fun l => ⟨?_, hh⟩⟩
    change u.attachedForest[i + 1 - 1]? = some r
    rwa [Nat.add_sub_cancel]
  by_cases h : j < k
  · exact Or.inl (pk t s j h hj hhs)
  · let i := t.attachedForest.length - 1 - j
    have hi : i < k := by
      have he := t.length_attachedForest
      dsimp [i]
      omega
    have hm : t.mirror.attachedForest[i]? = some s.mirror := by
      have hij : i + j + 1 = (t.maxDegreeFringe.children.map PlaneTree.mirror).length := by
        change j < t.maxDegreeFringe.children.length at hj'
        simp only [List.length_map, i, PlaneTree.attachedForest]
        omega
      rw [PlaneTree.attachedForest, maxDegreeFringe_mirror t hu, children_mirror,
        List.getElem?_reverse' hij, List.getElem?_map,
        show t.maxDegreeFringe.children[j]? = some s from hj]
      rfl
    exact Or.inr (pk t.mirror s.mirror i hi hm (by rwa [height_mirror]))

/-- The probability of a finite-tree event evaluated after mirroring equals its original mass. -/
lemma conditioned_mirror_real (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (Q : PlaneTree → Prop) :
    ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent fun t => Q t.mirror) =
      ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent Q) := by
  have hset : {t : PlaneTree | Q t.mirror} = PlaneTree.mirror '' {t : PlaneTree | Q t} := by
    ext t
    constructor
    · intro ht
      exact ⟨t.mirror, ht, PlaneTree.mirror_mirror t⟩
    · rintro ⟨s, hs, rfl⟩
      simpa only [Set.mem_ofPred_eq, PlaneTree.mirror_mirror] using hs
  apply congrArg ENNReal.toReal
  have heq (P : PlaneTree → Prop) :
      finiteTreeEvent P = PlaneTree.toLocallyFinite '' {t | P t} := by
    ext T
    simp only [finiteTreeEvent, Set.mem_ofPred_eq, Set.mem_image]
    exact exists_congr fun _ => and_comm
  rw [heq, hset, cond_sizeEvent_mirror, ← heq]


end

end BGW.LocallyFinite.NongenericHeight
