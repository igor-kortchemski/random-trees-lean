/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.CodedDist
public import BGW.Tree.DegreeStatistics

/-!
# The looptree height process of a finite plane tree

For a finite plane tree `τ` with vertices `u_0 = ∅, u_1, …, u_{|τ|-1}` in depth-first order,
the looptree height `Hc_i(τ)` is the graph distance in `Loop′(τ)` from the root to `u_i`, and
`0` for `i ≥ |τ|`. It is the sum, over the strict ancestors of `u_i`, of the cycle distances from
the ancestor to the branch through `u_i`, and it adds along ancestral lines. At every vertex
`u_i`, `i < |τ|`, it lies between the height `H_i` and `H_i + W_i`, where `W` is the Łukasiewicz
path, and it equals the height when every vertex has at most two children.

On a depth-first window `p ≤ q < |τ|`, the `Loop′` distance between `u_p` and `u_q` is at most
twice the oscillation of `W` on `[p, q]`, plus twice the oscillation of `H` on `[p, q]`, plus the
largest outdegree of `τ`. The same bound controls the increments of the looptree height.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.Looptrees

/-- [KortchemskiRichier2020], eq. (`eqn:DefHrond`), l. 690–692: the looptree height `Hc_i(τ)`
is the graph distance in
`Loop′(τ)` from the root to the `i`-th vertex in depth-first order for `i < |τ|`, and `0` for
`i ≥ |τ|`. The value `0` for `i ≥ |τ|` is the source's convention, not a distance; statements
about actual vertices take `i : Fin τ.size`. This is the discrete process; its linear
interpolation is not defined here. -/
noncomputable def loopHeight (τ : PlaneTree) (i : ℕ) : ℕ :=
  if h : i < τ.size then
    (loopPrimeGraph τ).dist ⟨⟨[], isVertex_nil τ⟩⟩ ⟨τ.dfsEquiv ⟨i, h⟩⟩
  else 0

/-- At an actual vertex the looptree height is the `Loop′` distance from the root. -/
theorem loopHeight_eq_dist (τ : PlaneTree) (i : Fin τ.size) :
    loopHeight τ i =
      (loopPrimeGraph τ).dist ⟨⟨[], isVertex_nil τ⟩⟩ ⟨τ.dfsEquiv i⟩ := by
  simp only [loopHeight, i.2, ↓reduceDIte]

/-- The looptree height vanishes from `|τ|` onward ([KortchemskiRichier2020], l. 692). -/
@[simp]
theorem loopHeight_of_size_le {τ : PlaneTree} {i : ℕ} (hi : τ.size ≤ i) :
    loopHeight τ i = 0 := by
  simp [loopHeight, Nat.not_lt.mpr hi]

private def rootIndex (τ : PlaneTree) : Fin τ.size := ⟨0, τ.size_pos⟩

private theorem rootIndex_val (τ : PlaneTree) : (τ.dfsEquiv (rootIndex τ)).1 = [] :=
  dfsEquiv_zero_val τ

private theorem root_prefix (τ : PlaneTree) (j : Fin τ.size) :
    (τ.dfsEquiv (rootIndex τ)).1 <+: (τ.dfsEquiv j).1 := by
  rw [rootIndex_val]
  exact List.nil_prefix

private theorem root_point (τ : PlaneTree) :
    (⟨⟨[], isVertex_nil τ⟩⟩ : LoopPrimePoint τ) = ⟨τ.dfsEquiv (rootIndex τ)⟩ := by
  apply LoopPrimePoint.ext
  exact Subtype.ext (rootIndex_val τ).symm

/-- The looptree height of the root is zero. -/
@[simp]
theorem loopHeight_zero (τ : PlaneTree) : loopHeight τ 0 = 0 := by
  change loopHeight τ (rootIndex τ : ℕ) = 0
  rw [loopHeight_eq_dist τ (rootIndex τ), ← root_point, SimpleGraph.dist_self]

/-- [CurienKortchemski2014] [CurienKortchemski2014], eq. (ddiscret) from the root:
`Hc_j = Σ_{u_l ≺ u_j} δ_l(0, x_l^j)`, where `δ_l` is the cycle distance on `k(u_l) + 1`
points and `x_l^j` the Łukasiewicz coordinate. -/
theorem loopHeight_eq_sum (τ : PlaneTree) (j : Fin τ.size) :
    loopHeight τ j =
      ∑ l : Fin τ.size with (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l j).toNat := by
  rw [loopHeight_eq_dist, root_point, dist_loopPrime_eq_of_prefix τ (rootIndex τ) j
    (root_prefix τ j)]
  have hset : (Finset.univ.filter (fun l : Fin τ.size =>
      (τ.dfsEquiv (rootIndex τ)).1 <+: (τ.dfsEquiv l).1 ∧
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)) =
      Finset.univ.filter (fun l : Fin τ.size =>
        (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j) := by
    ext l
    simp [rootIndex_val]
  rw [hset]

private theorem strict_prefix_length_lt {τ : PlaneTree} {i j : Fin τ.size}
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    (τ.dfsEquiv i).1.length < (τ.dfsEquiv j).1.length := by
  have hle := hij.length_le
  have hneaddr : (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
    intro h
    exact hne (τ.dfsEquiv.injective (Subtype.ext h))
  have hnlt : (τ.dfsEquiv i).1.length ≠ (τ.dfsEquiv j).1.length := by
    intro h
    exact hneaddr (hij.eq_of_length h)
  omega

private theorem card_strict_ancestors (τ : PlaneTree) (j : Fin τ.size) :
    (Finset.univ.filter (fun i : Fin τ.size =>
      (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j)).card = τ.height j := by
  let u := (τ.dfsEquiv j).1
  let S := Finset.univ.filter (fun i : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j)
  have hcard : S.card = (Finset.range u.length).card := by
    apply Finset.card_bij (fun i _ => (τ.dfsEquiv i).1.length)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (strict_prefix_length_lt hi.2.1 hi.2.2)
    · intro i hi k hk heq
      rw [Finset.mem_filter] at hi hk
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      calc
        (τ.dfsEquiv i).1 = ((τ.dfsEquiv j).1).take (τ.dfsEquiv i).1.length :=
          List.prefix_iff_eq_take.mp hi.2.1
        _ = ((τ.dfsEquiv j).1).take (τ.dfsEquiv k).1.length := by rw [heq]
        _ = (τ.dfsEquiv k).1 := (List.prefix_iff_eq_take.mp hk.2.1).symm
    · intro l hl
      rw [Finset.mem_range] at hl
      have hpre : τ.IsVertex (u.take l) := by
        apply IsVertex.prefix (t := τ) (u := u.take l) (v := u.drop l)
        simpa only [List.take_append_drop, u] using (τ.dfsEquiv j).2
      let i : Fin τ.size := τ.dfsEquiv.symm ⟨u.take l, hpre⟩
      have hiv : (τ.dfsEquiv i).1 = u.take l :=
        congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply ⟨u.take l, hpre⟩)
      have hipref : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 := by
        rw [hiv]
        exact List.take_prefix _ _
      have hine : i ≠ j := by
        intro heq
        have hlen : l = u.length := by
          calc
            l = (u.take l).length := (List.length_take_of_le hl.le).symm
            _ = (τ.dfsEquiv i).1.length := (congrArg List.length hiv).symm
            _ = (τ.dfsEquiv j).1.length := congrArg (fun x => (τ.dfsEquiv x).1.length) heq
            _ = u.length := rfl
        exact hl.ne hlen
      refine ⟨i, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hipref, hine⟩
      · rw [hiv, List.length_take_of_le hl.le]
  simpa only [S, Finset.card_range, u, PlaneTree.height, dfsEquiv_apply_val] using hcard

private theorem coord_mem_of_strict (τ : PlaneTree) {i j : Fin τ.size}
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    1 ≤ (lukasiewiczCoord τ i j).toNat ∧
      (lukasiewiczCoord τ i j).toNat ≤ childCount τ (τ.dfsEquiv i).1 := by
  rw [lukasiewiczCoord_eq_ancestorCoord τ i j hij hne, Int.toNat_natCast]
  exact ancestorCoord_mem_Icc τ (τ.dfsEquiv j).2 hij (by
    intro h
    exact hne (τ.dfsEquiv.injective (Subtype.ext h)))

private theorem one_le_cycleDist_of_strict (τ : PlaneTree) {i j : Fin τ.size}
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    1 ≤ cycleDist (childCount τ (τ.dfsEquiv i).1 + 1) 0
      (lukasiewiczCoord τ i j).toNat := by
  obtain ⟨hlo, hhi⟩ := coord_mem_of_strict τ hij hne
  simp only [cycleDist, Nat.dist_zero_left]
  omega

private theorem cycleDist_eq_one_of_maxDegree_le_two {τ : PlaneTree}
    (hτ : τ.maxDegree ≤ 2) {i j : Fin τ.size}
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    cycleDist (childCount τ (τ.dfsEquiv i).1 + 1) 0
      (lukasiewiczCoord τ i j).toNat = 1 := by
  obtain ⟨hlo, hhi⟩ := coord_mem_of_strict τ hij hne
  have hdeg : childCount τ (τ.dfsEquiv i).1 ≤ τ.maxDegree := by
    rw [childCount_dfsEquiv]
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.getElem_mem _))
  simp only [cycleDist, Nat.dist_zero_left]
  omega

private theorem ancestorCoord_extension_aux (τ : PlaneTree) (w v u : List ℕ)
    (hv : τ.IsVertex v) (hwv : w <+: v) (hne : w ≠ v) (hu : τ.IsVertex u)
    (hvu : v <+: u) : ancestorCoord τ w v = ancestorCoord τ w u := by
  obtain ⟨r, rfl⟩ := hvu
  obtain ⟨tail, htail⟩ := hwv
  cases tail with
  | nil => exact (hne (by simpa using htail)).elim
  | cons a s =>
    rw [← htail] at hv hu ⊢
    obtain ⟨_, hcoordv⟩ := ancestorCoord_append_cons τ w s a hv
    have hu' : τ.IsVertex (w ++ a :: (s ++ r)) := by
      simpa only [List.append_assoc, List.cons_append] using hu
    obtain ⟨_, hcoordu⟩ := ancestorCoord_append_cons τ w (s ++ r) a hu'
    rw [hcoordv]
    simpa only [List.append_assoc, List.cons_append] using hcoordu.symm

/-- Along an ancestral line the looptree height is additive: for `u_i ≼ u_j`,
`Hc_j = Hc_i + d′(u_i, u_j)`. With `dist_loopPrime_le_of_prefix` this is [KortchemskiRichier2020]
[KortchemskiRichier2020], Lemma `lem:particulierementutile`. -/
theorem loopHeight_eq_add_dist_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    loopHeight τ j =
      loopHeight τ i + (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ := by
  rw [loopHeight_eq_sum, loopHeight_eq_sum, dist_loopPrime_eq_of_prefix τ i j hij]
  let A := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let B := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i)
  let C := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j)
  let f : Fin τ.size → ℕ := fun l =>
    cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l j).toNat
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro l hlB hlC
    rw [Finset.mem_filter] at hlB hlC
    apply hlB.2.2
    apply τ.dfsEquiv.injective
    exact Subtype.ext (hlB.2.1.eq_of_length
      (hlB.2.1.length_le.antisymm hlC.2.1.length_le))
  have hunion : B ∪ C = A := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C]
    constructor
    · rintro (⟨hpre, hne⟩ | ⟨hip, hjp, hne⟩)
      · refine ⟨hpre.trans hij, ?_⟩
        intro heq
        subst l
        apply hne
        apply τ.dfsEquiv.injective
        apply Subtype.ext
        exact hpre.eq_of_length (hpre.length_le.antisymm hij.length_le)
      · exact ⟨hjp, hne⟩
    · intro hl
      by_cases hlen : (τ.dfsEquiv l).1.length < (τ.dfsEquiv i).1.length
      · left
        have hpre := List.prefix_of_prefix_length_le hl.1 hij hlen.le
        refine ⟨hpre, ?_⟩
        intro heq
        have haddreq := congrArg (fun k => (τ.dfsEquiv k).1) heq
        have hleneq := congrArg List.length haddreq
        exact hlen.ne hleneq
      · right
        exact ⟨List.prefix_of_prefix_length_le hij hl.1 (by omega), hl.1, hl.2⟩
  have hB : (∑ l ∈ B, f l) = ∑ l ∈ B,
      cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0 (lukasiewiczCoord τ l i).toNat := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_filter] at hl
    change cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
      (lukasiewiczCoord τ l j).toNat = _
    have hlj : l ≠ j := by
      intro heq
      subst l
      apply hl.2.2
      apply τ.dfsEquiv.injective
      apply Subtype.ext
      exact (hij.eq_of_length (hij.length_le.antisymm hl.2.1.length_le)).symm
    rw [lukasiewiczCoord_eq_ancestorCoord τ l j (hl.2.1.trans hij) hlj,
      lukasiewiczCoord_eq_ancestorCoord τ l i hl.2.1 hl.2.2]
    have hanc : ancestorCoord τ (τ.dfsEquiv l).1 (τ.dfsEquiv i).1 =
        ancestorCoord τ (τ.dfsEquiv l).1 (τ.dfsEquiv j).1 := by
      apply ancestorCoord_extension_aux τ (τ.dfsEquiv l).1 (τ.dfsEquiv i).1
        (τ.dfsEquiv j).1 (τ.dfsEquiv i).2 hl.2.1
      · intro heq
        exact hl.2.2 (τ.dfsEquiv.injective (Subtype.ext heq))
      · exact (τ.dfsEquiv j).2
      · exact hij
    rw [hanc]
  have hsum := Finset.sum_union hdisj (f := f)
  rw [hunion] at hsum
  change (∑ l ∈ A, f l) = (∑ l ∈ B, _) + ∑ l ∈ C, f l
  rw [← hB, ← hsum]

/-- The looptree height dominates the height: `H_i ≤ Hc_i`. -/
theorem height_le_loopHeight (τ : PlaneTree) (i : Fin τ.size) :
    τ.height i ≤ loopHeight τ i := by
  rw [loopHeight_eq_sum, ← card_strict_ancestors τ i, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact one_le_cycleDist_of_strict τ hl.1 hl.2

/-- At an actual vertex, `Hc_i ≤ H_i + W_i` ([KortchemskiRichier2020], Lemma
`lem:particulierementutile` from the root). -/
theorem loopHeight_le_height_add_lukasiewicz (τ : PlaneTree) (i : Fin τ.size) :
    (loopHeight τ i : ℤ) ≤ τ.height i + τ.lukasiewicz i := by
  have h := dist_loopPrime_le_of_prefix τ (rootIndex τ) i (root_prefix τ i)
  rw [← root_point, ← loopHeight_eq_dist] at h
  have hheight : τ.height (rootIndex τ) = 0 := by
    change (τ.dfsEquiv (rootIndex τ)).1.length = 0
    rw [rootIndex_val]
    rfl
  have hwalk : τ.lukasiewicz (rootIndex τ) = 0 := by simp [PlaneTree.lukasiewicz, rootIndex]
  rw [hheight, hwalk] at h
  simpa using h

/-- If every vertex has at most two children, every cycle of `Loop′(τ)` has at most three points
and the looptree height is the height. -/
theorem loopHeight_eq_height_of_maxDegree_le_two {τ : PlaneTree} (hτ : τ.maxDegree ≤ 2)
    (i : Fin τ.size) : loopHeight τ i = τ.height i := by
  rw [loopHeight_eq_sum, ← card_strict_ancestors τ i, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact cycleDist_eq_one_of_maxDegree_le_two hτ hl.1 hl.2

private theorem dfs_le_of_prefix (τ : PlaneTree) {i j : Fin τ.size}
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) : i ≤ j := by
  obtain ⟨root, hs⟩ := (τ.dfsEquiv i).2
  cases root with
  | node ts =>
    exact ((isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv τ i)
      (getElem?_vertices_dfsEquiv τ j) hs).mp hij).1

private def lhChildStart (ts : List PlaneTree) (a : ℕ) : ℕ :=
  1 + PlaneForest.size (ts.take a)

private theorem lh_vertices_node_childStart {ts : List PlaneTree} {a : ℕ} (ha : a < ts.length) :
    (PlaneTree.node ts).vertices[lhChildStart ts a]? = some [a] := by
  let f := fun (i : ℕ) (t : PlaneTree) => t.vertices.map (fun u => i :: u)
  have hsplit : ts.mapIdx f = (ts.take a).mapIdx f ++
      (ts.drop a).mapIdx (fun i t => f (i + a) t) := by
    apply List.mapIdx_eq_append_iff.mpr
    exact ⟨ts.take a, ts.drop a, (List.take_append_drop a ts).symm, rfl, by
      simp [List.length_take_of_le ha.le]⟩
  have hmap (l : List PlaneTree) (n : ℕ) :
      (l.mapIdx (fun i t => t.vertices.map (fun u => (i + n) :: u))).map List.length =
        l.map PlaneTree.size := by
    induction l generalizing n with
    | nil => simp
    | cons t tail ih =>
      simp only [List.mapIdx_cons, List.map_cons, List.length_map, PlaneTree.length_vertices]
      have htail := ih (n + 1)
      simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail
  have hpre : ((ts.take a).mapIdx f).flatten.length = PlaneForest.size (ts.take a) := by
    rw [List.length_flatten]
    simpa [f, PlaneForest.size] using congrArg List.sum (hmap (ts.take a) 0)
  have hdrop : (PlaneTree.node ts).vertices.drop (lhChildStart ts a) =
      ((ts.drop a).mapIdx (fun i t => f (i + a) t)).flatten := by
    simp only [PlaneTree.vertices_node]
    rw [show lhChildStart ts a = 1 + ((ts.take a).mapIdx f).flatten.length by
      simp [lhChildStart, hpre, f, PlaneForest.size]]
    rw [show 1 + ((ts.take a).mapIdx f).flatten.length =
      ((ts.take a).mapIdx f).flatten.length + 1 by omega]
    rw [List.drop_succ_cons, hsplit, List.flatten_append]
    simp
  obtain ⟨t, tail, htail⟩ := List.exists_cons_of_ne_nil (l := ts.drop a) (by
    simp only [ne_eq, List.drop_eq_nil_iff]
    omega)
  have htv : t.vertices[0]? = some [] := by cases t; simp [PlaneTree.vertices]
  have hzero : ((ts.drop a).mapIdx (fun i t => f (i + a) t)).flatten[0]? = some [a] := by
    rw [htail]
    simp only [List.mapIdx_cons, List.flatten_cons, f, Nat.zero_add]
    rw [List.getElem?_append_left (by simpa using t.size_pos)]
    rw [List.getElem?_map, htv]
    simp
  have hd := congrArg (fun l => l[0]?) hdrop
  rw [List.getElem?_drop] at hd
  simpa using hd.trans hzero

private theorem lh_getElem_vertices_fringe_add {t s : PlaneTree} {u : List ℕ} {i k : ℕ}
    {v : List ℕ} (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s)
    (hv : s.vertices[k]? = some v) : t.vertices[i + k]? = some (u ++ v) := by
  obtain ⟨rest, hrest⟩ := vertices_fringe_prefix hi hs
  have hk : k < s.vertices.length := (List.getElem?_eq_some_iff.mp hv).1
  have heq : (s.vertices.map (fun v => u ++ v))[k]? = some (u ++ v) := by simp [hv]
  have heqdrop : (t.vertices.drop i)[k]? = some (u ++ v) := by
    rw [← hrest, List.getElem?_append_left (by simpa using hk)]
    exact heq
  simpa only [List.getElem?_drop] using heqdrop

private theorem lh_getElem_vertices_at_child {τ : PlaneTree} (w : Fin τ.size)
    {ts : List PlaneTree} (hs : τ.fringe? (τ.dfsEquiv w).1 = some (PlaneTree.node ts))
    {a : ℕ} (ha : a < ts.length) :
    τ.vertices[w.1 + lhChildStart ts a]? = some ((τ.dfsEquiv w).1 ++ [a]) := by
  exact lh_getElem_vertices_fringe_add (getElem?_vertices_dfsEquiv τ w) hs
    (lh_vertices_node_childStart ha)

private theorem lhChildStart_succ (ts : List PlaneTree) (a : ℕ) (ha : a < ts.length) :
    lhChildStart ts (a + 1) = lhChildStart ts a + ts[a].size := by
  induction ts generalizing a with
  | nil => simp at ha
  | cons t ts ih =>
    cases a with
    | zero => simp [lhChildStart, PlaneForest.size]
    | succ a =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at ha
      simp only [List.take_succ_cons, lhChildStart, PlaneForest.size, List.map_cons,
        List.sum_cons, List.getElem_cons_succ]
      have h := ih a ha
      simp only [lhChildStart, PlaneForest.size] at h
      omega

private theorem lhChildStart_lt (ts : List PlaneTree) {a b : ℕ} (hab : a < b)
    (hb : b < ts.length) : lhChildStart ts a < lhChildStart ts b := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    have hs := lhChildStart_succ ts b (by omega)
    by_cases heq : a = b
    · subst a
      have hpos := ts[b].size_pos
      omega
    · have hlt := ih (a := a) (by omega) (by omega)
      omega

private theorem sibling_dfs_lt (τ : PlaneTree) (m c d : Fin τ.size) {a b : ℕ}
    (hc : (τ.dfsEquiv c).1 = (τ.dfsEquiv m).1 ++ [a])
    (hd : (τ.dfsEquiv d).1 = (τ.dfsEquiv m).1 ++ [b]) (hab : a < b) : c < d := by
  obtain ⟨root, hs⟩ := (τ.dfsEquiv m).2
  cases root with
  | node ts =>
    have ha : a < ts.length := by
      have hv : τ.IsVertex ((τ.dfsEquiv m).1 ++ [a]) := by rw [← hc]; exact (τ.dfsEquiv c).2
      simpa [childCount, hs] using (isVertex_append_singleton_iff hs a).mp hv
    have hb : b < ts.length := by
      have hv : τ.IsVertex ((τ.dfsEquiv m).1 ++ [b]) := by rw [← hd]; exact (τ.dfsEquiv d).2
      simpa [childCount, hs] using (isVertex_append_singleton_iff hs b).mp hv
    have hca := lh_getElem_vertices_at_child m hs ha
    have hdb := lh_getElem_vertices_at_child m hs hb
    have hcidx : c.1 = m.1 + lhChildStart ts a := by
      apply (nodup_vertices τ).eq_of_getElem?_eq (by simpa only [length_vertices] using c.2)
      rw [getElem?_vertices_dfsEquiv τ c, hc]
      exact hca.symm
    have hdidx : d.1 = m.1 + lhChildStart ts b := by
      apply (nodup_vertices τ).eq_of_getElem?_eq (by simpa only [length_vertices] using d.2)
      rw [getElem?_vertices_dfsEquiv τ d, hd]
      exact hdb.symm
    have hlt := lhChildStart_lt ts hab hb
    omega

private theorem lca_direct_child_window (τ : PlaneTree) {m p q : Fin τ.size}
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv p).1 (τ.dfsEquiv q).1)
    (hpq : p ≤ q) (hmqlt : m.1 < q.1) :
    ∃ d : Fin τ.size, p < d ∧ d ≤ q ∧ τ.height d = τ.height m + 1 ∧
      ∃ b s, (τ.dfsEquiv q).1 = (τ.dfsEquiv m).1 ++ b :: s ∧
        (τ.dfsEquiv d).1 = (τ.dfsEquiv m).1 ++ [b] := by
  have hmqpre : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv q).1 := by
    rw [hm]
    exact lca_prefix_right _ _
  obtain ⟨tail, htail⟩ := hmqpre
  cases tail with
  | nil =>
    have heq : m = q := τ.dfsEquiv.injective (Subtype.ext (by simpa using htail))
    omega
  | cons b s =>
    let caddr := (τ.dfsEquiv m).1 ++ [b]
    have hcpre : caddr <+: (τ.dfsEquiv q).1 := by
      rw [show (τ.dfsEquiv q).1 = (τ.dfsEquiv m).1 ++ b :: s from htail.symm]
      simpa only [caddr, List.append_assoc, List.singleton_append] using
        List.prefix_append ((τ.dfsEquiv m).1 ++ [b]) s
    have hcvert : τ.IsVertex caddr := by
      apply IsVertex.prefix (t := τ) (u := caddr) (v := s)
      simpa only [caddr, List.append_assoc, List.singleton_append,
        show (τ.dfsEquiv q).1 = (τ.dfsEquiv m).1 ++ b :: s from htail.symm] using
        (τ.dfsEquiv q).2
    let c : Fin τ.size := τ.dfsEquiv.symm ⟨caddr, hcvert⟩
    have hcval : (τ.dfsEquiv c).1 = caddr :=
      congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply _)
    have hcq : c ≤ q := by
      rw [← hcval] at hcpre
      exact dfs_le_of_prefix τ hcpre
    have hnp : ¬ caddr <+: (τ.dfsEquiv p).1 := by
      intro hcp
      have hclca : caddr <+: lca (τ.dfsEquiv p).1 (τ.dfsEquiv q).1 :=
        (prefix_lca_iff _ _ _).mpr ⟨hcp, hcpre⟩
      rw [← hm] at hclca
      have hmc : (τ.dfsEquiv m).1 <+: caddr := List.prefix_append _ _
      have heq := hmc.eq_of_length (hmc.length_le.antisymm hclca.length_le)
      have hlen := congrArg List.length heq
      simp only [caddr, List.length_append, List.length_singleton] at hlen
      omega
    obtain ⟨t, ht⟩ := hcvert
    have ht' : τ.fringe? (τ.dfsEquiv c).1 = some t := by rw [hcval]; exact ht
    have hpc : p < c := by
      by_contra h
      have hcp : c ≤ p := by omega
      have hprange := (isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv τ c)
        (getElem?_vertices_dfsEquiv τ p) ht')
      have hqrange := (isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv τ c)
        (getElem?_vertices_dfsEquiv τ q) ht')
      have hpnot : ¬ (c.1 ≤ p.1 ∧ p.1 < c.1 + t.size) := by
        intro hp
        apply hnp
        rw [← hcval]
        exact hprange.mpr hp
      have hqinside := hqrange.mp (by rw [hcval]; exact hcpre)
      omega
    refine ⟨c, hpc, hcq, ?_, b, s, htail.symm, ?_⟩
    · change (τ.dfsEquiv c).1.length = (τ.dfsEquiv m).1.length + 1
      rw [hcval]
      simp [caddr]
    · simpa only [caddr] using hcval

private theorem lca_coord_lt (τ : PlaneTree) {m p q : Fin τ.size}
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv p).1 (τ.dfsEquiv q).1)
    (hmp : m ≠ p) (hpq : p ≤ q) (hmqlt : m.1 < q.1) :
    lukasiewiczCoord τ m q < lukasiewiczCoord τ m p := by
  have hmpre : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv p).1 := by
    rw [hm]
    exact lca_prefix_left _ _
  obtain ⟨d, hpd, hdq, hdheight, b, t, hqaddr, hdaddr⟩ :=
    lca_direct_child_window τ hm hpq hmqlt
  have hmprefix := hmpre
  obtain ⟨tail, htail⟩ := hmpre
  cases tail with
  | nil => exact (hmp (τ.dfsEquiv.injective (Subtype.ext (by simpa using htail)))).elim
  | cons a s =>
    let caddr := (τ.dfsEquiv m).1 ++ [a]
    have hcpre : caddr <+: (τ.dfsEquiv p).1 := by
      rw [show (τ.dfsEquiv p).1 = (τ.dfsEquiv m).1 ++ a :: s from htail.symm]
      simpa only [caddr, List.append_assoc, List.singleton_append] using
        List.prefix_append ((τ.dfsEquiv m).1 ++ [a]) s
    have hcvert : τ.IsVertex caddr := by
      apply IsVertex.prefix (t := τ) (u := caddr) (v := s)
      simpa only [caddr, List.append_assoc, List.singleton_append,
        show (τ.dfsEquiv p).1 = (τ.dfsEquiv m).1 ++ a :: s from htail.symm] using
        (τ.dfsEquiv p).2
    let c : Fin τ.size := τ.dfsEquiv.symm ⟨caddr, hcvert⟩
    have hcval : (τ.dfsEquiv c).1 = caddr :=
      congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply _)
    have hcp : c ≤ p := by rw [← hcval] at hcpre; exact dfs_le_of_prefix τ hcpre
    have hcd : c < d := by
      by_contra h
      have hle : d ≤ c := by omega
      have hne : a ≠ b := by
        intro heq
        subst b
        have haddr : (τ.dfsEquiv c).1 = (τ.dfsEquiv d).1 := by
          rw [hcval, hdaddr]
        exact (show c ≠ d by omega) (τ.dfsEquiv.injective (Subtype.ext haddr))
      have hba : b < a := by omega
      have hlt : d < c :=
        sibling_dfs_lt τ m d c hdaddr (by simpa only [caddr] using hcval) hba
      omega
    have hab : a < b := by
      by_contra h
      have hba : b < a := by
        have hne : a ≠ b := by
          intro heq
          subst b
          have haddr : (τ.dfsEquiv c).1 = (τ.dfsEquiv d).1 := by
            rw [hcval, hdaddr]
          exact (show c ≠ d by omega) (τ.dfsEquiv.injective (Subtype.ext haddr))
        omega
      have hlt : d < c := sibling_dfs_lt τ m d c hdaddr (by simpa only [caddr] using hcval) hba
      omega
    have hpvert : τ.IsVertex ((τ.dfsEquiv m).1 ++ a :: s) := by
      rw [htail]
      exact (τ.dfsEquiv p).2
    have hqvert : τ.IsVertex ((τ.dfsEquiv m).1 ++ b :: t) := by
      rw [← hqaddr]
      exact (τ.dfsEquiv q).2
    obtain ⟨ha, hpa⟩ := ancestorCoord_append_cons τ (τ.dfsEquiv m).1 s a hpvert
    obtain ⟨hb, hqb⟩ := ancestorCoord_append_cons τ (τ.dfsEquiv m).1 t b hqvert
    have hmq : m ≠ q := by intro heq; subst q; omega
    rw [lukasiewiczCoord_eq_ancestorCoord τ m p hmprefix hmp,
      lukasiewiczCoord_eq_ancestorCoord τ m q (by rw [hm]; exact lca_prefix_right _ _) hmq]
    rw [show (τ.dfsEquiv p).1 = (τ.dfsEquiv m).1 ++ a :: s from htail.symm, hpa,
      hqaddr, hqb]
    exact_mod_cast (show childCount τ (τ.dfsEquiv m).1 - b <
      childCount τ (τ.dfsEquiv m).1 - a by omega)

private theorem inf_mem_window_of_lt (τ : PlaneTree) {m p q : Fin τ.size}
    (hmqlt : m.1 < q.1) (hmplt : m.1 < p.1)
    (hBA : (Finset.Ioc m.1 q.1).inf' (Finset.nonempty_Ioc.2 hmqlt) τ.lukasiewicz <
      (Finset.Ioc m.1 p.1).inf' (Finset.nonempty_Ioc.2 hmplt) τ.lukasiewicz) :
    ∃ r : ℕ, p.1 < r ∧ r ≤ q.1 ∧
      (Finset.Ioc m.1 q.1).inf' (Finset.nonempty_Ioc.2 hmqlt) τ.lukasiewicz =
        τ.lukasiewicz r := by
  obtain ⟨r, hr, hBr⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_Ioc.2 hmqlt) τ.lukasiewicz
  rw [Finset.mem_Ioc] at hr
  have hpr : p.1 < r := by
    by_contra h
    have hrle : r ≤ p.1 := by omega
    have hrmem : r ∈ Finset.Ioc m.1 p.1 := Finset.mem_Ioc.mpr ⟨hr.1, hrle⟩
    have hAr : (Finset.Ioc m.1 p.1).inf' (Finset.nonempty_Ioc.2 hmplt)
        τ.lukasiewicz ≤ τ.lukasiewicz r := Finset.inf'_le τ.lukasiewicz hrmem
    exact (not_le_of_gt hBA) (hAr.trans_eq hBr.symm)
  exact ⟨r, hpr, hr.2, hBr⟩

/-- Window bound: for `p ≤ q < |τ|`, if every difference of `W` on `[p, q]` is at most `a` and
every difference of `H` on `[p, q]` is at most `b` in absolute value, then
`d′(u_p, u_q) ≤ 2a + 2b + maxDegree τ`. With the oscillations as `a`, `b`, the bound is
`2 osc_{[p,q]} W + 2 osc_{[p,q]} H + maxDegree τ`. -/
theorem dist_loopPrime_le_window (τ : PlaneTree) {p q : Fin τ.size} (hpq : p ≤ q) {a b : ℤ}
    (hW : ∀ r ∈ Set.Icc (p : ℕ) q, ∀ s ∈ Set.Icc (p : ℕ) q,
      |τ.lukasiewicz r - τ.lukasiewicz s| ≤ a)
    (hH : ∀ r ∈ Set.Icc p q, ∀ s ∈ Set.Icc p q, |(τ.height r : ℤ) - τ.height s| ≤ b) :
    ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv p⟩ ⟨τ.dfsEquiv q⟩ : ℤ) ≤
      2 * a + 2 * b + τ.maxDegree := by
  have ha : 0 ≤ a := by
    have h := hW p ⟨le_rfl, hpq⟩ p ⟨le_rfl, hpq⟩
    simpa using h
  have hb : 0 ≤ b := by
    have h := hH p ⟨le_rfl, hpq⟩ p ⟨le_rfl, hpq⟩
    simpa using h
  let m : Fin τ.size := τ.dfsEquiv.symm
    ⟨lca (τ.dfsEquiv p).1 (τ.dfsEquiv q).1,
      isVertex_lca (τ.dfsEquiv p).2 (τ.dfsEquiv q).2⟩
  have hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv p).1 (τ.dfsEquiv q).1 :=
    congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply _)
  have hmpre : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv p).1 := by
    rw [hm]
    exact lca_prefix_left _ _
  have hmqpre : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv q).1 := by
    rw [hm]
    exact lca_prefix_right _ _
  have hmple : m ≤ p := dfs_le_of_prefix τ hmpre
  have hmqle : m ≤ q := dfs_le_of_prefix τ hmqpre
  by_cases hmeq : m = p
  · have hpaddr : (τ.dfsEquiv p).1 = lca (τ.dfsEquiv p).1 (τ.dfsEquiv q).1 := by
      have heq := congrArg (fun k => (τ.dfsEquiv k).1) hmeq
      exact heq.symm.trans hm
    have hpref : (τ.dfsEquiv p).1 <+: (τ.dfsEquiv q).1 :=
      (lca_eq_left_iff _ _).mp hpaddr.symm
    have hdist := dist_loopPrime_le_of_prefix τ p q hpref
    have hwalk := hW q ⟨hpq, le_rfl⟩ p ⟨le_rfl, hpq⟩
    have hheight := hH q ⟨hpq, le_rfl⟩ p ⟨le_rfl, hpq⟩
    rw [abs_le] at hwalk hheight
    obtain ⟨hwalk0, hwalk1⟩ := hwalk
    obtain ⟨hheight0, hheight1⟩ := hheight
    have hdeg : (0 : ℤ) ≤ τ.maxDegree := by positivity
    linarith
  have hmpq : m ≠ q := by
    intro heq
    apply hmeq
    exact le_antisymm hmple (heq ▸ hpq)
  have hmplt : m.1 < p.1 := by omega
  have hmqlt : m.1 < q.1 := by omega
  obtain ⟨d, hpd, hdq, hdheight, bchild, tchild, hqaddr, hdaddr⟩ :=
    lca_direct_child_window τ hm hpq hmqlt
  have hdist := dist_loopPrime_le_lca τ p q m hm
  have hX : lukasiewiczCoord τ m p =
      (Finset.Ioc m.1 p.1).inf' (Finset.nonempty_Ioc.2 hmplt) τ.lukasiewicz -
        τ.lukasiewicz m + 1 := by
    rw [lukasiewiczCoord]
    simp only [hmplt, ↓reduceDIte]
  have hY : lukasiewiczCoord τ m q =
      (Finset.Ioc m.1 q.1).inf' (Finset.nonempty_Ioc.2 hmqlt) τ.lukasiewicz -
        τ.lukasiewicz m + 1 := by
    rw [lukasiewiczCoord]
    simp only [hmqlt, ↓reduceDIte]
  have hYX : lukasiewiczCoord τ m q < lukasiewiczCoord τ m p :=
    lca_coord_lt τ hm hmeq hpq hmqlt
  have hBA : (Finset.Ioc m.1 q.1).inf' (Finset.nonempty_Ioc.2 hmqlt) τ.lukasiewicz <
      (Finset.Ioc m.1 p.1).inf' (Finset.nonempty_Ioc.2 hmplt) τ.lukasiewicz := by
    rw [hX, hY] at hYX
    linarith
  obtain ⟨r, hpr, hrq, hBr⟩ := inf_mem_window_of_lt τ hmqlt hmplt hBA
  have hXnonneg : 0 ≤ lukasiewiczCoord τ m p := by
    rw [lukasiewiczCoord_eq_ancestorCoord τ m p hmpre hmeq]
    positivity
  have hYnonneg : 0 ≤ lukasiewiczCoord τ m q := by
    rw [lukasiewiczCoord_eq_ancestorCoord τ m q hmqpre hmpq]
    positivity
  have hXcast : ((lukasiewiczCoord τ m p).toNat : ℤ) = lukasiewiczCoord τ m p :=
    Int.toNat_of_nonneg hXnonneg
  have hYcast : ((lukasiewiczCoord τ m q).toNat : ℤ) = lukasiewiczCoord τ m q :=
    Int.toNat_of_nonneg hYnonneg
  have hynat : (lukasiewiczCoord τ m q).toNat ≤ (lukasiewiczCoord τ m p).toNat := by
    omega
  have hcycleNat : cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
      (lukasiewiczCoord τ m p).toNat (lukasiewiczCoord τ m q).toNat ≤
      (lukasiewiczCoord τ m p).toNat - (lukasiewiczCoord τ m q).toNat := by
    simp only [cycleDist, Nat.dist]
    omega
  have hcycle : (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
      (lukasiewiczCoord τ m p).toNat (lukasiewiczCoord τ m q).toNat : ℤ) ≤
      lukasiewiczCoord τ m p - lukasiewiczCoord τ m q := by
    have hcast : (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
        (lukasiewiczCoord τ m p).toNat (lukasiewiczCoord τ m q).toNat : ℤ) ≤
        (((lukasiewiczCoord τ m p).toNat - (lukasiewiczCoord τ m q).toNat : ℕ) : ℤ) := by
      exact_mod_cast hcycleNat
    rwa [Nat.cast_sub hynat, hXcast, hYcast] at hcast
  have hWp := hW p ⟨le_rfl, hpq⟩ r ⟨hpr.le, hrq⟩
  have hWq := hW q ⟨hpq, le_rfl⟩ r ⟨hpr.le, hrq⟩
  rw [abs_le] at hWp hWq
  have hHp := hH p ⟨le_rfl, hpq⟩ d ⟨hpd.le, hdq⟩
  have hHq := hH q ⟨hpq, le_rfl⟩ d ⟨hpd.le, hdq⟩
  rw [abs_le] at hHp hHq
  rw [hdheight] at hHp hHq
  obtain ⟨hWp0, hWp1⟩ := hWp
  obtain ⟨hWq0, hWq1⟩ := hWq
  obtain ⟨hHp0, hHp1⟩ := hHp
  obtain ⟨hHq0, hHq1⟩ := hHq
  simp only [Nat.cast_add, Nat.cast_one] at hHp0 hHp1 hHq0 hHq1
  have hdeg : (0 : ℤ) ≤ τ.maxDegree := by positivity
  rw [hY, hBr] at hcycle hdist
  linarith

/-- Window bound for the looptree height: under the hypotheses of `dist_loopPrime_le_window`,
`|Hc_p - Hc_q| ≤ 2a + 2b + maxDegree τ`. -/
theorem abs_loopHeight_sub_le_window (τ : PlaneTree) {p q : Fin τ.size} (hpq : p ≤ q)
    {a b : ℤ}
    (hW : ∀ r ∈ Set.Icc (p : ℕ) q, ∀ s ∈ Set.Icc (p : ℕ) q,
      |τ.lukasiewicz r - τ.lukasiewicz s| ≤ a)
    (hH : ∀ r ∈ Set.Icc p q, ∀ s ∈ Set.Icc p q, |(τ.height r : ℤ) - τ.height s| ≤ b) :
    |(loopHeight τ p : ℤ) - loopHeight τ q| ≤ 2 * a + 2 * b + τ.maxDegree := by
  have hdist := dist_loopPrime_le_window τ hpq hW hH
  rw [loopHeight_eq_dist, loopHeight_eq_dist]
  have hp := (loopPrimeGraph_connected τ).dist_triangle
    (u := (⟨⟨[], isVertex_nil τ⟩⟩ : LoopPrimePoint τ)) (v := ⟨τ.dfsEquiv q⟩)
    (w := ⟨τ.dfsEquiv p⟩)
  have hq := (loopPrimeGraph_connected τ).dist_triangle
    (u := (⟨⟨[], isVertex_nil τ⟩⟩ : LoopPrimePoint τ)) (v := ⟨τ.dfsEquiv p⟩)
    (w := ⟨τ.dfsEquiv q⟩)
  rw [SimpleGraph.dist_comm (G := loopPrimeGraph τ) (u := ⟨τ.dfsEquiv q⟩)
    (v := ⟨τ.dfsEquiv p⟩)] at hp
  have hp' : ((loopPrimeGraph τ).dist
      ⟨⟨[], isVertex_nil τ⟩⟩ ⟨τ.dfsEquiv p⟩ : ℤ) ≤
      (loopPrimeGraph τ).dist ⟨⟨[], isVertex_nil τ⟩⟩ ⟨τ.dfsEquiv q⟩ +
        (loopPrimeGraph τ).dist ⟨τ.dfsEquiv p⟩ ⟨τ.dfsEquiv q⟩ := by exact_mod_cast hp
  have hq' : ((loopPrimeGraph τ).dist
      ⟨⟨[], isVertex_nil τ⟩⟩ ⟨τ.dfsEquiv q⟩ : ℤ) ≤
      (loopPrimeGraph τ).dist ⟨⟨[], isVertex_nil τ⟩⟩ ⟨τ.dfsEquiv p⟩ +
        (loopPrimeGraph τ).dist ⟨τ.dfsEquiv p⟩ ⟨τ.dfsEquiv q⟩ := by exact_mod_cast hq
  rw [abs_le]
  constructor <;> linarith

end BGW.Looptrees
