/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.AttachedForestHeight
public import BGW.Tree.ReverseLexWalk
public import BGW.Tree.ForestCycle

/-!
# Branching off an ancestral path

Branching-off counts, their identifications with the two depth-first coding walks, and the
interaction with fringe decomposition and generation heights.
-/

@[expose] public section

noncomputable section

open scoped BigOperators


namespace BGW.PlaneTree

/-- Number of children of strict ancestors of `v` which do not lie on the path to `v`.
Absent addresses use the totalized `degreeAt`; identities involving paths carry vertex
premises. -/
def branchingOff (t : PlaneTree) (v : List ℕ) : ℕ :=
  ((List.range v.length).map fun l => t.degreeAt (v.take l) - 1).sum

/-- Integer right-branching count at strict ancestors. Coding identities use genuine addresses;
at absent addresses the totalized `degreeAt` can make a summand negative. -/
def rightBranchingOff (t : PlaneTree) (v : List ℕ) : ℤ :=
  ((List.range v.length).map fun l =>
    (t.degreeAt (v.take l) : ℤ) - 1 - (v.getD l 0 : ℤ)).sum

/-- Integer left-branching count at strict ancestors, equal to the integer sum of the address
coordinates; this total formula also has the same value at absent addresses. -/
def leftBranchingOff (v : List ℕ) : ℤ :=
  ((List.range v.length).map fun l => (v.getD l 0 : ℤ)).sum

private theorem rightBO_cons {ts : List PlaneTree} {s : PlaneTree} {j : ℕ} {w : List ℕ}
    (hj : ts[j]? = some s) :
    rightBranchingOff (node ts) (j :: w) =
      ((ts.length : ℤ) - 1 - j) + rightBranchingOff s w := by
  unfold rightBranchingOff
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

private theorem forest_decompose (ts : List PlaneTree)
    (ih : ∀ t ∈ ts, ∀ (i : ℕ) (w : List ℕ), t.vertices[i]? = some w →
      t.lukasiewicz i = rightBranchingOff t w)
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

private theorem lukasiewicz_eq_rightBO (t : PlaneTree) (i : ℕ) (v : List ℕ)
    (hi : t.vertices[i]? = some v) : t.lukasiewicz i = rightBranchingOff t v := by
  induction t generalizing i v with
  | node ts ih =>
    cases i with
    | zero =>
      have hv : v = [] := by simpa using hi.symm
      subst v
      simp [lukasiewicz, rightBranchingOff]
    | succ i =>
      rw [vertices_node, List.getElem?_cons_succ] at hi
      obtain ⟨j, s, k, w, hj, hvw, hk, hsum⟩ := forest_decompose ts ih 0 i v (by
        simpa only [zero_add] using hi)
      simp only [zero_add] at hvw
      subst v
      rw [lukasiewicz, increments_node, List.take_succ_cons, List.sum_cons, hsum,
        ih s (List.mem_of_getElem? hj) k w hk,
        rightBO_cons hj]
      ring

private theorem leftBranchingOff_cons (j : ℕ) (w : List ℕ) :
    leftBranchingOff (j :: w) = (j : ℤ) + leftBranchingOff w := by
  simp [leftBranchingOff, List.range_succ_eq_map, List.map_map, Function.comp_def]

private def mirrorAddress (t : PlaneTree) (v : List ℕ) : List ℕ :=
  (List.range v.length).map fun l => t.degreeAt (v.take l) - 1 - v.getD l 0

private theorem mirror_size (t : PlaneTree) : t.mirror.size = t.size := by
  induction t with
  | node ts ih =>
    rw [mirror_node, size_node, size_node]
    simp only [List.map_reverse, List.map_map, List.sum_reverse]
    congr 2
    exact List.map_congr_left ih

private theorem mirror_rootDegree (t : PlaneTree) : t.mirror.rootDegree = t.rootDegree := by
  cases t with
  | node ts => simp [mirror_node]

private theorem mirrorAddress_cons {ts : List PlaneTree} {r : PlaneTree} {i : ℕ}
    {w : List ℕ} (hi : ts[i]? = some r) :
    mirrorAddress (node ts) (i :: w) =
      (ts.length - 1 - i) :: mirrorAddress r w := by
  rw [mirrorAddress, List.length_cons, List.range_succ_eq_map, List.map_cons]
  simp only [List.take_zero, degreeAt, fringe?_nil, Option.map_some, rootDegree_node,
    Option.getD_some, List.getD_cons_zero]
  congr 1
  rw [mirrorAddress]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro l hl
  simp only [List.take_succ_cons, List.getD_cons_succ]
  have hf : (node ts).fringe? (i :: w.take l) = r.fringe? (w.take l) := by
    simp [hi]
  cases h : r.fringe? (w.take l) <;> simp [degreeAt, hf, h]

private theorem mirror_lookup_cons {ts : List PlaneTree} {r : PlaneTree} {i : ℕ}
    (hi : ts[i]? = some r) :
    (ts.map mirror).reverse[ts.length - 1 - i]? = some r.mirror := by
  have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_reverse']
  · rw [List.getElem?_map, hi]
    rfl
  · simp only [List.length_map]
    omega

private theorem fringe_mirror {t s : PlaneTree} {v : List ℕ} (hv : t.fringe? v = some s) :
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
        rw [mirrorAddress_cons hi, mirror_node, fringe?_node_cons, mirror_lookup_cons hi]
        simp only [Option.bind_some]
        exact ih hv

private theorem rightBO_mirror {t s : PlaneTree} {v : List ℕ} (hv : t.fringe? v = some s) :
    rightBranchingOff t.mirror (mirrorAddress t v) = leftBranchingOff v := by
  induction v generalizing t s with
  | nil => simp [mirrorAddress, rightBranchingOff, leftBranchingOff]
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [fringe?_node_cons] at hv
      cases hi : ts[i]? with
      | none => simp [hi] at hv
      | some r =>
        simp only [hi, Option.bind_some] at hv
        have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
        rw [mirrorAddress_cons hi, mirror_node, rightBO_cons (mirror_lookup_cons hi), ih hv,
          leftBranchingOff_cons]
        simp only [List.length_reverse, List.length_map]
        omega

private theorem exists_reverse (t : PlaneTree) (i : ℕ) (v : List ℕ)
    (hi : t.vertices[i]? = some v) :
    ∃ j : Fin t.size,
      t.mirror.vertices[j.val]? = some (mirrorAddress t v) ∧
      t.reverseLexWalk j = leftBranchingOff v := by
  obtain ⟨s, hs⟩ := (mem_vertices_iff t v).mp (List.mem_of_getElem? hi)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_vertices_iff t.mirror _).mpr
    ⟨s.mirror, fringe_mirror hs⟩)
  have hjlt : j < t.size := by
    rw [← mirror_size t, ← length_vertices]
    exact (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨⟨j, hjlt⟩, hj, ?_⟩
  rw [reverseLexWalk_eq_lukasiewicz_mirror, lukasiewicz_eq_rightBO _ _ _ hj,
    rightBO_mirror hs]


private theorem natBO_cons {ts : List PlaneTree} {s : PlaneTree} {j : ℕ} {w : List ℕ}
    (hj : ts[j]? = some s) :
    branchingOff (node ts) (j :: w) = (ts.length - 1) + branchingOff s w := by
  unfold branchingOff
  simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, List.take_zero]
  congr 1
  · simp [degreeAt]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    simp only [List.take_succ_cons]
    have hf : (node ts).fringe? (j :: w.take l) = s.fringe? (w.take l) := by
      simp [hj]
    cases h : s.fringe? (w.take l) <;> simp [degreeAt, hf, h]

private theorem natBO_cast {t s : PlaneTree} {v : List ℕ} (hv : t.fringe? v = some s) :
    (branchingOff t v : ℤ) = rightBranchingOff t v + leftBranchingOff v := by
  induction v generalizing t s with
  | nil => simp [branchingOff, rightBranchingOff, leftBranchingOff]
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [fringe?_node_cons] at hv
      cases hi : ts[i]? with
      | none => simp [hi] at hv
      | some r =>
        simp only [hi, Option.bind_some] at hv
        have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
        have hd : 1 ≤ ts.length := by omega
        rw [natBO_cons hi, rightBO_cons hi, leftBranchingOff_cons]
        push_cast
        rw [ih hv]
        omega

private theorem rightBO_nonneg {t s : PlaneTree} {v : List ℕ} (hv : t.fringe? v = some s) :
    0 ≤ rightBranchingOff t v := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ((mem_vertices_iff t v).mpr ⟨s, hv⟩)
  rw [← lukasiewicz_eq_rightBO t i v hi]
  exact sum_take_increments_nonneg t (by
    simpa only [length_increments, ← length_vertices] using
      (List.getElem?_eq_some_iff.mp hi).1)

private theorem leftBO_nonneg (v : List ℕ) : 0 ≤ leftBranchingOff v := by
  unfold leftBranchingOff
  apply List.sum_nonneg
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  exact Int.natCast_nonneg _

private theorem natBO_le_of_vertex {t s : PlaneTree} {v : List ℕ} (hv : t.fringe? v = some s) :
    branchingOff t v ≤
      (Finset.range (t.size + 1)).sup (fun i => (t.lukasiewicz i).toNat) +
        (Finset.range (t.mirror.size + 1)).sup (fun i => (t.mirror.lukasiewicz i).toNat) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ((mem_vertices_iff t v).mpr ⟨s, hv⟩)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_vertices_iff t.mirror _).mpr
    ⟨s.mirror, fringe_mirror hv⟩)
  have hsum := natBO_cast hv
  have hr0 := rightBO_nonneg hv
  have hl0 := leftBO_nonneg v
  have hr : (rightBranchingOff t v).toNat ≤
      (Finset.range (t.size + 1)).sup (fun i => (t.lukasiewicz i).toNat) := by
    rw [← lukasiewicz_eq_rightBO t i v hi]
    apply Finset.le_sup (f := fun i => (t.lukasiewicz i).toNat)
    apply Finset.mem_range.mpr
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa only [length_vertices] using Nat.lt_succ_of_lt this
  have hl : (leftBranchingOff v).toNat ≤
      (Finset.range (t.mirror.size + 1)).sup (fun i => (t.mirror.lukasiewicz i).toNat) := by
    rw [← rightBO_mirror hv, ← lukasiewicz_eq_rightBO _ _ _ hj]
    apply Finset.le_sup (f := fun i => (t.mirror.lukasiewicz i).toNat)
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_lt
    simpa only [length_vertices] using (List.getElem?_eq_some_iff.mp hj).1
  omega

private theorem natBO_take_succ {t : PlaneTree} {v : List ℕ} {r : ℕ}
    (hr : r + 1 ≤ v.length) :
    branchingOff t (v.take (r + 1)) = branchingOff t (v.take r) + (t.degreeAt (v.take r) - 1) := by
  unfold branchingOff
  rw [List.length_take_of_le hr, List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_singleton, List.sum_singleton,
    List.length_take_of_le (by omega : r ≤ v.length), List.take_take,
    Nat.min_eq_left (Nat.le_succ r)]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  rw [List.mem_range] at hl
  simp only [Nat.min_eq_left (by omega : l ≤ r), Nat.min_eq_left (by omega : l ≤ r + 1)]

private theorem branchingOff_le (t : PlaneTree) (v : List ℕ) :
    branchingOff t v ≤
      (Finset.range (t.size + 1)).sup (fun i => (t.lukasiewicz i).toNat) +
        (Finset.range (t.mirror.size + 1)).sup (fun i => (t.mirror.lukasiewicz i).toNat) := by
  classical
  by_cases hv : t.IsVertex v
  · obtain ⟨s, hs⟩ := hv
    exact natBO_le_of_vertex hs
  · have hex : ∃ k, ¬t.IsVertex (v.take k) := ⟨v.length, by simpa using hv⟩
    let k := Nat.find hex
    have hk : ¬t.IsVertex (v.take k) := Nat.find_spec hex
    have hkpos : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro hk0
      apply hk
      rw [hk0]
      exact isVertex_nil t
    have hklen : k ≤ v.length := Nat.find_le (by simpa using hv)
    let r := k - 1
    have hrk : r < k := by dsimp [r]; omega
    have hk_r : k = r + 1 := (Nat.sub_add_cancel hkpos).symm
    have hr : t.IsVertex (v.take r) := not_not.mp (Nat.find_min hex hrk)
    have hsplit : List.range v.length =
        List.range k ++ List.range' k (v.length - k) := by
      rw [List.range_eq_range', List.range_eq_range',
        show v.length = k + (v.length - k) by omega, ← List.range'_append]
      simp
    have heq : branchingOff t v = branchingOff t (v.take k) := by
      unfold branchingOff
      simp only [List.length_take_of_le hklen]
      rw [hsplit, List.map_append, List.sum_append]
      have hfirst : ((List.range k).map fun l => t.degreeAt (v.take l) - 1).sum =
          ((List.range k).map fun l => t.degreeAt ((v.take k).take l) - 1).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro l hl
        rw [List.mem_range] at hl
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hsecond : ((List.range' k (v.length - k)).map
          fun l => t.degreeAt (v.take l) - 1).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        have hkl : k ≤ l := by
          rw [List.mem_range'] at hl
          omega
        have hnot : ¬t.IsVertex (v.take l) := by
          intro hvl
          apply hk
          have ht : v.take k = (v.take l).take k := by
            rw [List.take_take, Nat.min_eq_left hkl]
          rw [ht]
          apply IsVertex.prefix (v := (v.take l).drop k)
          simpa using hvl
        cases h : t.fringe? (v.take l) with
        | none =>
          change t.degreeAt (v.take l) - 1 = 0
          rw [degreeAt, h]
          rfl
        | some s => exact (hnot ⟨s, h⟩).elim
      rw [hfirst, hsecond, add_zero]
    rw [heq]
    obtain ⟨s, hs⟩ := hr
    by_cases hd : s.rootDegree = 0
    · rw [hk_r, natBO_take_succ (by simpa [← hk_r] using hklen), degreeAt_of_fringe hs, hd]
      simp only [Nat.zero_sub, Nat.add_zero]
      exact natBO_le_of_vertex hs
    · let w := v.take r ++ [s.rootDegree - 1]
      have hw : t.IsVertex w := by
        apply (isVertex_append_singleton_iff hs (s.rootDegree - 1)).mpr
        omega
      have hrlen : r ≤ v.length := by omega
      have hwlen : w.length = k := by simp [w, hk_r, hrlen]
      have hweq : branchingOff t (v.take k) = branchingOff t w := by
        unfold branchingOff
        rw [List.length_take_of_le hklen, hwlen]
        apply congrArg List.sum
        apply List.map_congr_left
        intro l hl
        rw [List.mem_range] at hl
        have hlr : l ≤ r := by omega
        have ht1 : (v.take k).take l = v.take l := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have ht2 : w.take l = v.take l := by
          dsimp [w]
          rw [List.take_append_of_le_length
            (by simpa using show l ≤ r ∧ l ≤ v.length from ⟨hlr, by omega⟩),
            List.take_take, Nat.min_eq_left hlr]
        rw [ht1, ht2]
      rw [hweq]
      obtain ⟨u, hu⟩ := hw
      exact natBO_le_of_vertex hu

private theorem generation_test (t : PlaneTree) (h : ℕ) :
    0 < t.generationSize h ↔ h ≤ t.treeHeight := by
  rw [treeHeight_eq_vertices_sup]
  constructor
  · intro hp
    have hex : ∃ u ∈ t.vertices, u.length = h := by
      by_contra hn
      push Not at hn
      have hz : t.vertices.countP (fun u => decide (u.length = h)) = 0 :=
        List.countP_eq_zero.mpr fun u hu hh => hn u hu (decide_eq_true_eq.mp hh)
      rw [generationSize, hz] at hp
      exact (lt_irrefl 0 hp).elim
    obtain ⟨u, hu, hh⟩ := hex
    rw [← hh]
    exact Finset.le_sup (f := List.length) (List.mem_toFinset.mpr hu)
  · intro hh
    obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup t.vertices.toFinset
      (vertices_nonempty t) List.length
    have hulen : h ≤ u.length := by rw [← hsup]; exact hh
    have huvertex : t.IsVertex u := (mem_vertices_iff t u).mp (List.mem_toFinset.mp hu)
    have hp : t.IsVertex (u.take h) := by
      apply IsVertex.prefix (v := u.drop h)
      simpa using huvertex
    rw [generationSize, Nat.pos_iff_ne_zero, ne_eq, List.countP_eq_zero]
    push Not
    exact ⟨u.take h, (mem_vertices_iff t _).mpr hp,
      decide_eq_true (List.length_take_of_le hulen)⟩


private theorem branchingOff_append_aux {t s : PlaneTree} {u v : List ℕ}
    (hu : t.fringe? u = some s) :
    branchingOff t (u ++ v) = branchingOff t u + branchingOff s v := by
  unfold branchingOff
  have hsplit : List.range (u ++ v).length =
      List.range u.length ++ (List.range v.length).map (u.length + ·) := by
    simp only [List.length_append, List.range_eq_range', ← List.range'_append]
    simp [List.map_add_range']
  rw [hsplit, List.map_append, List.sum_append]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    rw [List.mem_range] at hl
    rw [List.take_append_of_le_length (by omega)]
  · apply congrArg List.sum
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_def]
    have ht : (u ++ v).take (u.length + j) = u ++ v.take j := by
      simp [List.take_add]
    rw [ht]
    unfold degreeAt
    rw [fringe?_append, hu]
    rfl

/-- [Kortchemski2017], `lem:cod`(i): at a DFS vertex, the Łukasiewicz prefix is the
right-branching count along that vertex's ancestry. -/
theorem lukasiewicz_eq_rightBranching (t : PlaneTree) (i : Fin t.size) :
    t.lukasiewicz i = rightBranchingOff t
      (t.vertices[i.val]'(by simpa only [length_vertices] using i.isLt)) := by
  exact lukasiewicz_eq_rightBO t i.val _
    (List.getElem?_eq_getElem (by simpa only [length_vertices] using i.isLt))

/-- [Kortchemski2017], `lem:cod`(ii): a bounded reverse-lex index represents the same vertex,
with mirrored address and reverse-walk prefix equal to the left-branching count. -/
theorem exists_reverseLexWalk_eq_leftBranching (t : PlaneTree) (i : Fin t.size) :
    let v : List ℕ :=
      t.vertices[i.val]'(by simpa only [length_vertices] using i.isLt)
    ∃ j : Fin t.size,
      t.mirror.vertices[j.val]? = some
        ((List.range v.length).map fun l =>
          t.degreeAt (v.take l) - 1 - v.getD l 0) ∧
      t.reverseLexWalk j = leftBranchingOff v := by
  exact exists_reverse t i.val _
    (List.getElem?_eq_getElem (by simpa only [length_vertices] using i.isLt))

/-- [Kortchemski2017], `M(z)`: every branching-off count is at most the sum of the two natural
coding suprema through size. An absent address is truncated at its first missing child, which can be
replaced by a genuine child if one exists, and the bound is applied to this longest genuine prefix;
on a cherry, `[2]` has count `1`, while its longest genuine prefix `[]` has count `0`. -/
theorem branchingOff_le_max_lukasiewicz_add_max_reverseLex (t : PlaneTree) (v : List ℕ) :
    branchingOff t v ≤
      (Finset.range (t.size + 1)).sup (fun i => (t.lukasiewicz i).toNat) +
        (Finset.range (t.size + 1)).sup (fun i => (t.reverseLexWalk i).toNat) := by
  simpa only [reverseLexWalk_eq_lukasiewicz_mirror, mirror_size] using branchingOff_le t v

/-- Branching off splits at an existing fringe address, without double-counting the split. -/
theorem branchingOff_append {t s : PlaneTree} {u v : List ℕ}
    (hu : t.fringe? u = some s) :
    branchingOff t (u ++ v) = branchingOff t u + branchingOff s v := by
  exact branchingOff_append_aux hu

/-- A finite plane tree survives to generation `h` exactly when its height is at least `h`. -/
theorem generationSize_pos_iff (t : PlaneTree) (h : ℕ) :
    0 < t.generationSize h ↔ h ≤ t.treeHeight := by
  exact generation_test t h

end BGW.PlaneTree

