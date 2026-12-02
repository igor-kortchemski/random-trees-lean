/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.AttachedForestHeight
import BGW.Tree.ForestCycle
public import BGW.Spine.Trunk

/-!
# Mirror-index helpers for Gaussian trunk identification

These private deterministic lemmas transport a uniform depth-first vertex to the mirrored tree
and reindex the corresponding finite vertex sums.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGW.Looptrees

/-- The sequence of vertex outdegrees in reverse-lexicographic (right-first depth-first) order. -/
private def reverseDegreesLocal : PlaneTree → List ℕ :=
  fold fun ds => ds.length :: ds.reverse.flatten

/-- The reverse degree word of a node is its outdegree followed by its children's reverse degree
blocks in right-to-left order. -/
@[simp] private theorem reverseDegreesLocal_node (ts : List PlaneTree) :
    reverseDegreesLocal (node ts) =
      ts.length :: (ts.map reverseDegreesLocal).reverse.flatten := by
  simp only [reverseDegreesLocal, fold_node, List.length_map]

/-- Reverse-lexicographic degrees agree with ordinary depth-first degrees of the mirrored tree. -/
private theorem reverseDegreesLocal_eq_degrees_mirror (t : PlaneTree) :
    reverseDegreesLocal t = t.mirror.degrees := by
  induction t with
  | node ts ih =>
    rw [reverseDegreesLocal_node, mirror_node, degrees_node]
    simp only [List.length_reverse, List.length_map, List.map_reverse, List.map_map,
      Function.comp_def]
    rw [List.map_congr_left ih]

/-- The degree-minus-one coding walk in reverse-lexicographic (right-first depth-first) order.
The root is visited first, followed recursively by the child subtrees from right to left. The
value at `k` is the sum of increments strictly before `k`; `List.take` saturates the path at its
terminal value after the tree's size. -/
private def reverseLexWalkLocal (t : PlaneTree) (k : ℕ) : ℤ :=
  (((reverseDegreesLocal t).map fun d => (d : ℤ) - 1).take k).sum

/-- The reverse-lexicographic walk of a tree is the ordinary Łukasiewicz walk of its mirror at
every index, including the terminal index and indices beyond the tree size. -/
private theorem reverseLexWalkLocal_eq_lukasiewicz_mirror (t : PlaneTree) (k : ℕ) :
    reverseLexWalkLocal t k = t.mirror.lukasiewicz k := by
  have hcast : (t.mirror.degrees : List ℤ) =
      t.mirror.degrees.map (fun d : ℕ => (d : ℤ)) :=
    List.map_eq_flatMap.symm
  rw [reverseLexWalkLocal, reverseDegreesLocal_eq_degrees_mirror, hcast, List.map_map]
  rfl

private def rightBranchingOffLocal (t : PlaneTree) (v : List ℕ) : ℤ :=
  ((List.range v.length).map fun l =>
    (PlaneTree.degreeAt t (v.take l) : ℤ) - 1 - (v.getD l 0 : ℤ)).sum

/-- Integer left-branching count at strict ancestors, equal to the integer sum of the address
coordinates; this total formula also has the same value at absent addresses. -/
private def leftBranchingOffLocal (v : List ℕ) : ℤ :=
  ((List.range v.length).map fun l => (v.getD l 0 : ℤ)).sum

private theorem rightBO_consLocal {ts : List PlaneTree} {s : PlaneTree} {j : ℕ} {w : List ℕ}
    (hj : ts[j]? = some s) :
    rightBranchingOffLocal (node ts) (j :: w) =
      ((ts.length : ℤ) - 1 - j) + rightBranchingOffLocal s w := by
  unfold rightBranchingOffLocal
  simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, List.take_zero, List.getD_cons_zero]
  congr 1
  · simp [degreeAt]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    simp only [List.take_succ_cons, List.getD_cons_succ]
    have hf : (node ts).fringe? (j :: w.take l) = s.fringe? (w.take l) := by
      simp [hj]
    cases h : s.fringe? (w.take l) <;> simp [degreeAt, hf, h]

private theorem forest_decomposeLocal (ts : List PlaneTree)
    (ih : ∀ t ∈ ts, ∀ (i : ℕ) (w : List ℕ), t.vertices[i]? = some w →
      t.lukasiewicz i = rightBranchingOffLocal t w)
    (off i : ℕ) (v : List ℕ)
    (hi : (ts.mapIdx (fun j t => t.vertices.map (fun w => (off + j) :: w))).flatten[i]? =
      some v) :
    ∃ (j : ℕ) (s : PlaneTree) (k : ℕ) (w : List ℕ),
      ts[j]? = some s ∧ v = (off + j) :: w ∧ s.vertices[k]? = some w ∧
        (((ts.map increments).flatten.take i).sum) = s.lukasiewicz k - (j : ℤ) := by
  induction ts generalizing off i v with
  | nil => simp at hi
  | cons t ts iht =>
    simp only [List.mapIdx_cons, List.map_cons, List.flatten_cons] at hi ⊢
    by_cases hit : i < t.vertices.length
    · rw [List.getElem?_append_left (by simpa using hit)] at hi
      rw [List.getElem?_map] at hi
      obtain ⟨w, hw, hvw⟩ := Option.map_eq_some_iff.mp hi
      refine ⟨0, t, i, w, by simp, ?_, hw, ?_⟩
      · simpa using hvw.symm
      · rw [List.take_append_of_le_length
          (by simpa only [length_increments, length_vertices] using hit.le)]
        simp only [Int.natCast_zero, sub_zero]
        rfl
    · have hit' : t.vertices.length ≤ i := by omega
      rw [List.getElem?_append_right (by simpa using hit')] at hi
      have hfun : (fun (j : ℕ) (t : PlaneTree) =>
          t.vertices.map (fun w => (off + (j + 1)) :: w)) =
          (fun j t => t.vertices.map (fun w => (off + 1 + j) :: w)) := by
        funext j t
        apply List.map_congr_left
        intro w hw
        simp only [Nat.add_assoc, Nat.add_comm 1]
      obtain ⟨j, s, k, w, hj, hvw, hk, hsum⟩ := iht
        (fun r hr => ih r (by simp [hr])) (off + 1) (i - t.vertices.length) v (by
          rw [← hfun]
          simpa using hi)
      refine ⟨j + 1, s, k, w, by simpa using hj, ?_, hk, ?_⟩
      · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hvw
      · rw [List.take_append, List.take_of_length_le
          (by simpa only [length_increments, length_vertices] using hit'),
          List.sum_append, sum_increments]
        simp only [length_increments]
        rw [show i - t.size = i - t.vertices.length by rw [length_vertices], hsum]
        push_cast
        ring

private theorem lukasiewicz_eq_rightBOLocal (t : PlaneTree) (i : ℕ) (v : List ℕ)
    (hi : t.vertices[i]? = some v) : t.lukasiewicz i = rightBranchingOffLocal t v := by
  induction t generalizing i v with
  | node ts ih =>
    cases i with
    | zero =>
      have hv : v = [] := by simpa using hi.symm
      subst v
      simp [lukasiewicz, rightBranchingOffLocal]
    | succ i =>
      rw [vertices_node, List.getElem?_cons_succ] at hi
      obtain ⟨j, s, k, w, hj, hvw, hk, hsum⟩ := forest_decomposeLocal ts ih 0 i v (by
        simpa only [zero_add] using hi)
      simp only [zero_add] at hvw
      subst v
      rw [lukasiewicz, increments_node, List.take_succ_cons, List.sum_cons, hsum,
        ih s (List.mem_of_getElem? hj) k w hk,
        rightBO_consLocal hj]
      ring

private theorem leftBranchingOffLocal_cons (j : ℕ) (w : List ℕ) :
    leftBranchingOffLocal (j :: w) = (j : ℤ) + leftBranchingOffLocal w := by
  simp [leftBranchingOffLocal, List.range_succ_eq_map, List.map_map, Function.comp_def]

/-- The mirror of a valid address, expressed using totalized degrees. -/
private def mirrorAddress (τ : PlaneTree) (u : List ℕ) : List ℕ :=
  (List.range u.length).map fun l => τ.degreeAt (u.take l) - 1 - u.getD l 0

private theorem mirrorAddress_cons {ts : PlaneForest} {τ : PlaneTree} {j : ℕ}
    {u : List ℕ} (hj : ts[j]? = some τ) :
    mirrorAddress (PlaneTree.node ts) (j :: u) =
      (ts.length - 1 - j) :: mirrorAddress τ u := by
  rw [mirrorAddress, List.length_cons, List.range_succ_eq_map, List.map_cons]
  simp only [List.take_zero, PlaneTree.degreeAt, PlaneTree.fringe?_nil, Option.map_some,
    PlaneTree.rootDegree_node, Option.getD_some, List.getD_cons_zero]
  congr 1
  rw [mirrorAddress]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro l hl
  simp only [List.take_succ_cons, List.getD_cons_succ]
  have hf : (PlaneTree.node ts).fringe? (j :: u.take l) = τ.fringe? (u.take l) := by
    simp [hj]
  cases h : τ.fringe? (u.take l) <;> simp [PlaneTree.degreeAt, hf, h]

private theorem mirror_size' (τ : PlaneTree) : τ.mirror.size = τ.size := by
  induction τ with
  | node ts ih =>
      rw [PlaneTree.mirror_node, PlaneTree.size_node, PlaneTree.size_node]
      simp only [List.map_reverse, List.map_map, List.sum_reverse]
      congr 2
      exact List.map_congr_left ih

private theorem mirror_lookup_consLocal {ts : List PlaneTree} {r : PlaneTree} {i : ℕ}
    (hi : ts[i]? = some r) :
    (ts.map mirror).reverse[ts.length - 1 - i]? = some r.mirror := by
  have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_reverse']
  · rw [List.getElem?_map, hi]
    rfl
  · simp only [List.length_map]
    omega

private theorem fringe_mirrorLocal {t s : PlaneTree} {v : List ℕ} (hv : t.fringe? v = some s) :
    t.mirror.fringe? (mirrorAddress t v) = some s.mirror := by
  induction v generalizing t s with
  | nil =>
    have hts : t = s := by simpa using hv
    subst s
    rfl
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [fringe?_node_cons] at hv
      cases hi : ts[i]? with
      | none => simp [hi] at hv
      | some r =>
        simp only [hi, Option.bind_some] at hv
        rw [mirrorAddress_cons hi, mirror_node, fringe?_node_cons, mirror_lookup_consLocal hi]
        simp only [Option.bind_some]
        exact ih hv

private theorem rightBO_mirrorLocal {t s : PlaneTree} {v : List ℕ} (hv : t.fringe? v = some s) :
    rightBranchingOffLocal t.mirror (mirrorAddress t v) = leftBranchingOffLocal v := by
  induction v generalizing t s with
  | nil => simp [mirrorAddress, rightBranchingOffLocal, leftBranchingOffLocal]
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [fringe?_node_cons] at hv
      cases hi : ts[i]? with
      | none => simp [hi] at hv
      | some r =>
        simp only [hi, Option.bind_some] at hv
        have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
        rw [mirrorAddress_cons hi, mirror_node,
          rightBO_consLocal (mirror_lookup_consLocal hi), ih hv,
          leftBranchingOffLocal_cons]
        simp only [List.length_reverse, List.length_map]
        omega

private theorem exists_reverseLocal (t : PlaneTree) (i : ℕ) (v : List ℕ)
    (hi : t.vertices[i]? = some v) :
    ∃ j : Fin t.size,
      t.mirror.vertices[j.val]? = some (mirrorAddress t v) ∧
      reverseLexWalkLocal t j = leftBranchingOffLocal v := by
  obtain ⟨s, hs⟩ := (mem_vertices_iff t v).mp (List.mem_of_getElem? hi)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_vertices_iff t.mirror _).mpr
    ⟨s.mirror, fringe_mirrorLocal hs⟩)
  have hjlt : j < t.size := by
    rw [← mirror_size' t, ← length_vertices]
    exact (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨⟨j, hjlt⟩, hj, ?_⟩
  rw [reverseLexWalkLocal_eq_lukasiewicz_mirror, lukasiewicz_eq_rightBOLocal _ _ _ hj,
    rightBO_mirrorLocal hs]

/-- [Kortchemski2017], `lem:cod`(ii): a bounded reverse-lex index represents the same vertex,
with mirrored address and reverse-walk prefix equal to the left-branching count. -/
private theorem exists_reverseLexWalk_eq_leftBranchingLocal (t : PlaneTree) (i : Fin t.size) :
    let v : List ℕ :=
      t.vertices[i.val]'(by simpa only [length_vertices] using i.isLt)
    ∃ j : Fin t.size,
      t.mirror.vertices[j.val]? = some
        ((List.range v.length).map fun l =>
          PlaneTree.degreeAt t (v.take l) - 1 - v.getD l 0) ∧
      reverseLexWalkLocal t j = leftBranchingOffLocal v := by
  exact exists_reverseLocal t i.val _
    (List.getElem?_eq_getElem (by simpa only [length_vertices] using i.isLt))

private theorem mirrorAddress_injective (τ : PlaneTree) {u v : List ℕ}
    (hu : τ.IsVertex u) (hv : τ.IsVertex v)
    (h : mirrorAddress τ u = mirrorAddress τ v) : u = v := by
  induction τ generalizing u v with
  | node ts ih =>
      cases u with
      | nil =>
          cases v with
          | nil => rfl
          | cons j w => simp [mirrorAddress, List.range_succ_eq_map] at h
      | cons j w =>
          cases v with
          | nil => simp [mirrorAddress, List.range_succ_eq_map] at h
          | cons l z =>
              have hj : j < ts.length := by
                by_contra hj
                simp [PlaneTree.IsVertex, hj] at hu
              have hl : l < ts.length := by
                by_contra hl
                simp [PlaneTree.IsVertex, hl] at hv
              have hw : ts[j].IsVertex w := by
                simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hj] using hu
              have hz : ts[l].IsVertex z := by
                simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hl] using hv
              rw [mirrorAddress_cons (List.getElem?_eq_getElem hj),
                mirrorAddress_cons (List.getElem?_eq_getElem hl)] at h
              have hjl : j = l := by
                have hh := congrArg List.head? h
                simp only [List.head?_cons, Option.some.injEq] at hh
                omega
              subst l
              have htail := congrArg List.tail h
              simp only [List.tail_cons] at htail
              rw [ih _ (List.getElem_mem hj) hw hz htail]

private noncomputable def mirrorVertexIndex (τ : PlaneTree) (i : Fin τ.size) : Fin τ.size :=
  Classical.choose (exists_reverseLexWalk_eq_leftBranchingLocal τ i)

private theorem mirrorVertexIndex_address (τ : PlaneTree) (i : Fin τ.size) :
    τ.mirror.vertices[(mirrorVertexIndex τ i).1]? =
      some (mirrorAddress τ (τ.dfsEquiv i).1) := by
  simpa only [mirrorVertexIndex, PlaneTree.dfsEquiv_apply_val, mirrorAddress] using
    (Classical.choose_spec (exists_reverseLexWalk_eq_leftBranchingLocal τ i)).1

private theorem mirrorVertexIndex_injective (τ : PlaneTree) :
    Function.Injective (mirrorVertexIndex τ) := by
  intro i j hij
  have haddr : mirrorAddress τ (τ.dfsEquiv i).1 = mirrorAddress τ (τ.dfsEquiv j).1 := by
    have hi := mirrorVertexIndex_address τ i
    rw [hij] at hi
    exact Option.some.inj (hi.symm.trans (mirrorVertexIndex_address τ j))
  apply τ.dfsEquiv.injective
  apply Subtype.ext
  exact mirrorAddress_injective τ (τ.dfsEquiv i).2 (τ.dfsEquiv j).2 haddr

private theorem mirrorVertexIndex_lukasiewicz
    (f : (τ : PlaneTree) → Fin τ.size → ℕ)
    (hf : ∀ τ i, (f τ i : ℤ) = leftBranchingOffLocal (τ.dfsEquiv i).1)
    (τ : PlaneTree) (i : Fin τ.size) :
    τ.mirror.lukasiewicz (mirrorVertexIndex τ i) = (f τ i : ℤ) := by
  rw [← reverseLexWalkLocal_eq_lukasiewicz_mirror]
  rw [hf]
  simpa only [mirrorVertexIndex, PlaneTree.dfsEquiv_apply_val, mirrorAddress] using
    (Classical.choose_spec (exists_reverseLexWalk_eq_leftBranchingLocal τ i)).2

private theorem average_leftBranching_eq_mirror
    (f : (τ : PlaneTree) → Fin τ.size → ℕ)
    (hf : ∀ τ i, (f τ i : ℤ) = leftBranchingOffLocal (τ.dfsEquiv i).1)
    (τ : PlaneTree) (S : Set ℤ) :
    (∑ i : Fin τ.size, if (f τ i : ℤ) ∈ S then (1 : ℝ) else 0) =
      ∑ j : Fin τ.mirror.size,
        if τ.mirror.lukasiewicz j ∈ S then (1 : ℝ) else 0 := by
  rw [mirror_size' τ]
  let e : Fin τ.size ≃ Fin τ.size := Equiv.ofBijective (mirrorVertexIndex τ)
    (Finite.injective_iff_bijective.mp (mirrorVertexIndex_injective τ))
  calc
    _ = ∑ i : Fin τ.size,
        if τ.mirror.lukasiewicz (mirrorVertexIndex τ i) ∈ S then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mirrorVertexIndex_lukasiewicz f hf]
    _ = _ := by
      simpa only [e, Equiv.ofBijective_apply] using Equiv.sum_comp e
        (fun j : Fin τ.size => if τ.mirror.lukasiewicz j ∈ S then (1 : ℝ) else 0)
end BGW.Looptrees
