/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossingTree.Basic
public import BGW.Tree.Height
public import BGW.Laminations.DecoratedFaces
public import BGW.Laminations.CadlagApproximation
public import BGW.Laminations.Brownian
public import BGW.Skorokhod.Continuous
import BGW.Laminations.ChordCrossing
import BGW.Tree.Forest
import BGW.Tree.ForestCycle
import all BGW.Laminations.NoncrossingTreeCodingAuxJumpGrid
import all BGW.Combinatorics.NonCrossingTree.Basic

/-!
# Chord coding of embedded noncrossing trees

Deterministic coding of embedded noncrossing trees by boundary chords, the integer
clock estimates, and the continuous and decorated càdlàg convergence criteria.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators
open BGW BGW.Skorokhod BGW.Combinatorics.NonCrossingTree

namespace BGW.Laminations

noncomputable section

/-! ## §A `NoncrossingTreeCoding`: chord coding and the embedding criteria -/

/-- The boundary time `j / n` of the clockwise label `j`. Unlike `labelTime`, there is no
`+ 1` shift; this agrees with `idxTime` without importing its `ContinuumTrees` home. -/
def clockTime {n : ℕ} (j : Fin n) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)

/-- The clock time at the root is zero. -/
theorem clockTime_zero {n : ℕ} (hn : 0 < n) : clockTime (⟨0, hn⟩ : Fin n) = 0 := by
  apply Subtype.ext
  simp [clockTime]

/-- The clock time is `j / n` without clamping. -/
@[simp] theorem coe_clockTime {n : ℕ} (j : Fin n) : (clockTime j : ℝ) = (j : ℝ) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j : ℝ) / n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast j.isLt.le)
  have hj0 : 0 ≤ (j : ℝ) / n := div_nonneg (by positivity) hn.le
  change max 0 (min 1 ((j : ℝ) / n)) = (j : ℝ) / n
  rw [min_eq_right hj, max_eq_right hj0]

/-- Both orientations of every edge chord of an embedded noncrossing tree, as boundary
times. -/
def noncrossingTreeChordRelation {n : ℕ} (θ : NoncrossingTree n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ a b : Fin n, s(a, b) ∈ θ.edges ∧ p = (clockTime a, clockTime b)}

/-- The compact subset of the closed disk drawn by an embedded noncrossing tree. -/
def noncrossingTreeCompacts {n : ℕ} (θ : NoncrossingTree n) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (noncrossingTreeChordRelation θ)

/-- The coded compact is the union of the edge chords and the root point. -/
theorem coe_noncrossingTreeCompacts {n : ℕ} (θ : NoncrossingTree n) :
    (noncrossingTreeCompacts θ : Set ClosedDisk) =
      codedSet (noncrossingTreeChordRelation θ) := by
  change closure (codedSet (noncrossingTreeChordRelation θ)) = codedSet _
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  have hfin : (noncrossingTreeChordRelation θ).Finite := by
    apply Set.Finite.subset (Set.finite_range
      (fun p : Fin n × Fin n => (clockTime p.1, clockTime p.2)))
    rintro p ⟨a, b, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  exact hfin.isCompact_biUnion fun p _ => isCompact_chord p.1 p.2

/-- The edge chords of an embedded noncrossing tree form a noncrossing family. -/
private theorem clockTime_lt_iff {n : ℕ} {a b : Fin n} : clockTime a < clockTime b ↔ a < b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  constructor
  · intro h
    have h' : (clockTime a : ℝ) < (clockTime b : ℝ) := h
    rw [coe_clockTime, coe_clockTime, div_lt_div_iff_of_pos_right hn] at h'
    exact_mod_cast h'
  · intro h
    have h' : (a : ℝ) / n < (b : ℝ) / n :=
      (div_lt_div_iff_of_pos_right hn).2 (by exact_mod_cast h)
    change (clockTime a : ℝ) < (clockTime b : ℝ)
    rwa [coe_clockTime, coe_clockTime]

private theorem nonCrossingPair_of_ordered_tree_edges {m : ℕ} (θ : NoncrossingTree (m + 1))
    {a b c d : Fin (m + 1)} (hea : s(a, b) ∈ θ.edges) (hec : s(c, d) ∈ θ.edges)
    (hab : a < b) (hcd : c < d) :
    NonCrossingPair (clockTime a, clockTime b) (clockTime c, clockTime d) := by
  by_contra hnc
  have hne : chord (clockTime a) (clockTime b) ≠ chord (clockTime c) (clockTime d) :=
    fun h => hnc (Or.inl h)
  have hd : ¬Disjoint (openChord (clockTime a) (clockTime b))
      (openChord (clockTime c) (clockTime d)) := fun h => hnc (Or.inr h)
  obtain ⟨z, hzab, hzcd⟩ := Set.not_disjoint_iff.mp hd
  have hn : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  have hspan (x y : Fin (m + 1)) (hxy : x < y) :
      (clockTime y : ℝ) - clockTime x < 1 := by
    rw [coe_clockTime, coe_clockTime, div_sub_div_same, div_lt_one hn]
    have hx : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy.le
    have hy : (y : ℝ) < (m + 1 : ℕ) := by exact_mod_cast y.isLt
    linarith
  rcases BrownianAux.chord_eq_or_alternating_of_mem_openChord (clockTime_lt_iff.mpr hab)
      (hspan a b hab) (clockTime_lt_iff.mpr hcd) (hspan c d hcd) hzab hzcd with
    heq | h | h
  · exact hne heq
  · have hac : a < c := clockTime_lt_iff.mp h.1
    have hcb : c < b := clockTime_lt_iff.mp h.2.1
    have hbd : b < d := clockTime_lt_iff.mp h.2.2
    apply θ.noncrossing _ hea _ hec
    apply chordCross_iff_cross.mpr
    apply BGW.Combinatorics.Dissection.cross_iff_strictlyAlternating.mpr
    exact ⟨a, c, b, d, ⟨hac, hcb, hbd⟩, Or.inl ⟨rfl, rfl⟩⟩
  · have hca : c < a := clockTime_lt_iff.mp h.1
    have had : a < d := clockTime_lt_iff.mp h.2.1
    have hdb : d < b := clockTime_lt_iff.mp h.2.2
    apply θ.noncrossing _ hea _ hec
    apply chordCross_iff_cross.mpr
    apply BGW.Combinatorics.Dissection.cross_iff_strictlyAlternating.mpr
    exact ⟨c, a, d, b, ⟨hca, had, hdb⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The edge chords of an embedded noncrossing tree form a noncrossing family. -/
theorem nonCrossingFamily_noncrossingTreeChordRelation {n : ℕ} (θ : NoncrossingTree n) :
    NonCrossingFamily (noncrossingTreeChordRelation θ) := by
  cases n with
  | zero =>
    rintro p ⟨a, b, _, rfl⟩
    exact Fin.elim0 a
  | succ m =>
    rintro _ ⟨a, b, ha, rfl⟩ _ ⟨c, d, hc, rfl⟩
    have hab : a ≠ b := fun h => θ.noLoops _ ha (Sym2.mk_isDiag_iff.mpr h)
    have hcd : c ≠ d := fun h => θ.noLoops _ hc (Sym2.mk_isDiag_iff.mpr h)
    rcases lt_or_gt_of_ne hab with hab | hba
    · rcases lt_or_gt_of_ne hcd with hcd | hdc
      · exact nonCrossingPair_of_ordered_tree_edges θ ha hc hab hcd
      · apply BrownianAux.nonCrossingPair_swap_right
        exact nonCrossingPair_of_ordered_tree_edges θ ha (by simpa [Sym2.eq_swap] using hc)
          hab hdc
    · rcases lt_or_gt_of_ne hcd with hcd | hdc
      · apply BrownianAux.nonCrossingPair_swap_left
        exact nonCrossingPair_of_ordered_tree_edges θ (by simpa [Sym2.eq_swap] using ha) hc
          hba hcd
      · apply BrownianAux.nonCrossingPair_swap_left
        apply BrownianAux.nonCrossingPair_swap_right
        exact nonCrossingPair_of_ordered_tree_edges θ (by simpa [Sym2.eq_swap] using ha)
          (by simpa [Sym2.eq_swap] using hc) hba hdc

/-- The number of strict descendants of a depth-first vertex. -/
def descendantCount {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) : ℕ :=
  ((D.1.1.fringe? (vertexAddress D i)).getD PlaneTree.leaf).size - 1

/-- The largest size of a subtree grafted on a child of a depth-first vertex; zero at a
leaf. -/
def maxChildSubtreeSize {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) : ℕ :=
  ((((D.1.1.fringe? (vertexAddress D i)).getD PlaneTree.leaf).children.map
    PlaneTree.size).foldr max 0)

/-- Folding before a vertex counts at most its height. -/
private theorem foldedBefore_le_treeHeight {n : ℕ} (D : DecoratedPlaneTree n)
    (i : Fin n) : foldedBefore D (vertexAddress D i) ≤ D.1.1.treeHeight := by
  apply (foldedBefore_le_length D _).trans
  have hlen : i.1 < D.1.1.vertices.length := by
    rw [PlaneTree.length_vertices, D.1.2]
    exact i.isLt
  let j : Fin D.1.1.size := ⟨i.1, by rw [D.1.2]; exact i.isLt⟩
  have hle := Finset.le_sup (f := D.1.1.height) (Finset.mem_univ j)
  simpa only [PlaneTree.treeHeight, PlaneTree.height, j, vertexAddress,
    List.getD_eq_getElem _ _ hlen] using hle

/-- Left-count clock identity: the clock of a vertex lies between its depth-first index plus
the sizes of its left child subtrees, minus the height, and that sum. The height error counts
ancestors folded to the right ([KortchemskiMarzouk2015], proof of `prop:invcadlag`). -/
theorem vertexClock_mem_Icc_leftSubtreeSize {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : Fin n) :
    (vertexClock hn D i : ℕ) ∈ Set.Icc
      (i.1 + leftSubtreeSize D i - D.1.1.treeHeight)
      (i.1 + leftSubtreeSize D i) := by
  have hf := foldedBefore_le_treeHeight D i
  rw [Set.mem_Icc]
  simp only [vertexClock_val]
  split_ifs with hi
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst i
    have hleft : leftSubtreeSize D ⟨0, hn⟩ = 0 := by
      rw [leftSubtreeSize, vertexAddress_root, D.2.2.2 hn]
      simp
    omega
  · omega

private theorem foldr_max_le_sum (xs : List ℕ) : xs.foldr max 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, List.sum_cons]
    exact max_le (by omega) (by omega)

private theorem sum_take_le_sum_nat (xs : List ℕ) (k : ℕ) : (xs.take k).sum ≤ xs.sum := by
  have h := congrArg List.sum (List.take_append_drop k xs)
  rw [List.sum_append] at h
  omega

private theorem left_or_right_le_sum_sub_foldr_max (xs : List ℕ) (k : ℕ) :
    (xs.take k).sum ≤ xs.sum - xs.foldr max 0 ∨
      xs.sum - (xs.take k).sum ≤ xs.sum - xs.foldr max 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    cases k with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.foldr_cons]
      have hm := foldr_max_le_sum xs
      have ht := sum_take_le_sum_nat xs k
      by_cases ha : a ≤ xs.foldr max 0
      · rw [max_eq_right ha]
        rcases ih k with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rw [max_eq_left (le_of_not_ge ha)]
        exact Or.inr (by omega)

/-- [KortchemskiMarzouk2015], Lemma `lem:nc`(i), exact integer form: a vertex is displaced from
its depth-first index by at most the height plus its number of strict descendants. -/
theorem natAbs_vertexClock_sub_le {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : Fin n) :
    (((vertexClock hn D i : ℕ) : ℤ) - (i : ℤ)).natAbs ≤
      D.1.1.treeHeight + descendantCount D i := by
  let s := (D.1.1.fringe? (vertexAddress D i)).getD PlaneTree.leaf
  have hleft : leftSubtreeSize D i + 1 ≤ s.size := by
    exact sum_take_children_add_one_le_size s (D.2.1 i)
  have hclock := vertexClock_mem_Icc_leftSubtreeSize hn D i
  rw [Set.mem_Icc] at hclock
  dsimp only [descendantCount]
  change (((vertexClock hn D i : ℕ) : ℤ) - (i : ℤ)).natAbs ≤
    D.1.1.treeHeight + (s.size - 1)
  omega

/-- [KortchemskiMarzouk2015], Lemma `lem:nc`(ii), exact integer form: a vertex is near its
depth-first index or near the end of its subtree, up to the height plus the descendants outside
its largest child subtree. -/
theorem min_natAbs_vertexClock_sub_le {n : ℕ} (hn : 0 < n) (D : DecoratedPlaneTree n)
    (i : Fin n) :
    min (((vertexClock hn D i : ℕ) : ℤ) - (i : ℤ)).natAbs
        (((vertexClock hn D i : ℕ) : ℤ) - ((i : ℤ) + descendantCount D i)).natAbs ≤
      D.1.1.treeHeight + (descendantCount D i - maxChildSubtreeSize D i) := by
  let s := (D.1.1.fringe? (vertexAddress D i)).getD PlaneTree.leaf
  have hleft : leftSubtreeSize D i + 1 ≤ s.size :=
    sum_take_children_add_one_le_size s (D.2.1 i)
  have hsize : (s.children.map PlaneTree.size).sum + 1 = s.size := by
    rw [← PlaneTree.node_children s, PlaneTree.size_node]
    simp
    omega
  have hcases := left_or_right_le_sum_sub_foldr_max
    (s.children.map PlaneTree.size) (D.2.1 i)
  have hclock := vertexClock_mem_Icc_leftSubtreeSize hn D i
  rw [Set.mem_Icc] at hclock
  dsimp only [descendantCount, maxChildSubtreeSize]
  have hdef : leftSubtreeSize D i =
      (((s.children.map PlaneTree.size).take (D.2.1 i)).sum) := by
    simp only [leftSubtreeSize, List.map_take]
    rfl
  dsimp only [s] at *
  rcases hcases with h | h
  · apply (min_le_left _ _).trans
    omega
  · apply (min_le_right _ _).trans
    omega

/-- The left subtrees end at the first Łukasiewicz time at or after `i + 1` at which the walk
reaches `W_{i+1} - L_i`, with `W_j` the sum of the first `j` increments. -/
private theorem sum_take_node_one_add_size_take (ts : List PlaneTree) {r : ℕ}
    (hr : r ≤ ts.length) :
    ((PlaneTree.node ts).increments.take (1 + PlaneForest.size (ts.take r))).sum =
      ((PlaneTree.node ts).increments.take 1).sum - (r : ℤ) := by
  rw [Nat.add_comm 1 (PlaneForest.size (ts.take r))]
  simp only [PlaneTree.increments_node, List.take_succ_cons, List.sum_cons,
    List.take_zero, List.sum_nil, add_zero]
  change ((ts.length : ℤ) - 1) +
      ((PlaneForest.increments ts).take (PlaneForest.size (ts.take r))).sum =
    ((ts.length : ℤ) - 1) - (r : ℤ)
  rw [PlaneForest.sum_take_increments_size_take ts hr]
  ring

private theorem sum_take_node_lt_before_one_add_size_take (ts : List PlaneTree) {r j : ℕ}
    (hr : r ≤ ts.length) (hj : 1 ≤ j) (hjt : j < 1 + PlaneForest.size (ts.take r)) :
    ((PlaneTree.node ts).increments.take 1).sum - (r : ℤ) <
      ((PlaneTree.node ts).increments.take j).sum := by
  have hj' : j = 1 + (j - 1) := by omega
  rw [hj', Nat.add_comm 1 (j - 1)]
  simp only [PlaneTree.increments_node, List.take_succ_cons, List.sum_cons,
    List.take_zero, List.sum_nil, add_zero]
  have hp := PlaneForest.sum_take_increments_gt_before_size_take ts hr (i := j - 1) (by omega)
  change ((ts.length : ℤ) - 1) - (r : ℤ) < ((ts.length : ℤ) - 1) +
    ((PlaneForest.increments ts).take (j - 1)).sum
  omega

/-- The left subtrees end at the first Łukasiewicz time at or after `i + 1` at which the walk
reaches `W_{i+1} - L_i`, with `W_j` the sum of the first `j` increments. -/
theorem isLeast_leftCornerHit {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    IsLeast {j : ℕ | i + 1 ≤ j ∧
        ((D.1.1.increments.take j).sum : ℤ) =
          (D.1.1.increments.take (i + 1)).sum - (D.2.1 i : ℤ)}
      (i + 1 + leftSubtreeSize D i) := by
  obtain ⟨ts, hs⟩ := exists_node_fringe D i
  have hr : D.2.1 i ≤ ts.length := by
    rw [← fringe_degree D i hs]
    exact D.2.2.1 i
  have hL : leftSubtreeSize D i = PlaneForest.size (ts.take (D.2.1 i)) := by
    simp only [leftSubtreeSize, hs, Option.getD_some, PlaneTree.children_node,
      PlaneForest.size]
  have hhit : 1 + leftSubtreeSize D i ≤ (PlaneTree.node ts).size := by
    rw [hL]
    have ht := sum_take_children_add_one_le_size (PlaneTree.node ts) (D.2.1 i)
    simpa only [PlaneForest.size, PlaneTree.children_node, Nat.add_comm] using ht
  have hsplit (j : ℕ) (hj : j ≤ (PlaneTree.node ts).size) :
      (D.1.1.increments.take (i.1 + j)).sum =
        (D.1.1.increments.take i.1).sum + ((PlaneTree.node ts).increments.take j).sum := by
    simp only [List.take_add, List.sum_append]
    obtain ⟨rest, hrest⟩ := PlaneTree.increments_fringe_prefix
      (getElem?_vertexAddress D i) hs
    rw [← hrest, List.take_append_of_le_length
      (by simpa only [PlaneTree.length_increments] using hj)]
  have hsplit1 := hsplit 1 (by
    have h := PlaneTree.size_pos (PlaneTree.node ts)
    omega)
  constructor
  · refine ⟨by omega, ?_⟩
    rw [show i.1 + 1 + leftSubtreeSize D i = i.1 + (1 + leftSubtreeSize D i) by omega,
      hsplit _ hhit, hL, sum_take_node_one_add_size_take ts hr, hsplit1]
    ring
  · rintro j ⟨hij, heq⟩
    by_contra! hlt
    have hjs : j - i.1 ≤ (PlaneTree.node ts).size := by omega
    have hsj := hsplit (j - i.1) hjs
    have hlocal := sum_take_node_lt_before_one_add_size_take ts hr
      (j := j - i.1) (by omega) (by rw [← hL]; omega)
    rw [Nat.add_sub_of_le (by omega : i.1 ≤ j)] at hsj
    omega

/-- The number of children of a depth-first vertex in the shape of an embedded tree. -/
def childCount {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) (i : Fin n) : ℕ :=
  (shape hn θ).degrees.getD i.1 0

/-- The number of children of a depth-first vertex lying at smaller boundary labels. The
root value is zero and `leftCount_geometric` identifies the nonroot values geometrically. -/
def leftCount {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) (i : Fin n) : ℕ :=
  (leftCorners hn θ).1 i

/-- A left count is bounded by the total child count. -/
theorem leftCount_le_childCount {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) (i : Fin n) :
    leftCount hn θ i ≤ childCount hn θ i := by
  exact (leftCorners hn θ).2.1 i

/-- The root left count is zero; at a nonroot vertex it counts direct children with smaller
boundary clocks. -/
theorem leftCount_geometric {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    let D := noncrossingTreeEquiv_decoratedPlaneTree hn θ
    leftCount hn θ ⟨0, hn⟩ = 0 ∧
      ∀ i : {i : Fin n // i.1 ≠ 0},
        leftCount hn θ i.1 =
          (Finset.univ.filter fun j : Fin n =>
            (vertexAddress D j).dropLast = vertexAddress D i.1 ∧
            (vertexAddress D j).length = (vertexAddress D i.1).length + 1 ∧
            vertexClock hn D j < vertexClock hn D i.1).card := by
  exact leftCorners_geometric hn θ

/-- Divergence of the norming follows from endpoint evaluation: each rescaled walk ends at
`-1 / B k`, while the limit ends at zero. -/
private theorem tendsto_norming_atTop_of_walk_endpoints {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ) (hB : ∀ k, 0 < B k) (Z : D 1 ℝ)
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (hZ1 : Z 1 = 0) : Tendsto B atTop atTop := by
  have hterm : Tendsto (fun k => (-1 : ℝ) / B k) atTop (𝓝 (Z 1)) := by
    obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
    have h := jumpAligned_tendsto_terminal hσ
    convert h using 1
    ext k
    symm
    change (((shape (hq k) (θ k)).increments.take
      ⌊((shape (hq k) (θ k)).increments.length : ℝ) * 1⌋₊).sum : ℝ) / B k = -1 / B k
    rw [mul_one, Nat.floor_natCast, List.take_length, PlaneTree.sum_increments]
    norm_num
  apply tendsto_atTop.2
  intro C
  rw [hZ1] at hterm
  have hone : Tendsto (fun k => 1 / B k) atTop (𝓝 0) := by
    simpa only [neg_div, neg_neg, neg_zero] using hterm.neg
  have hC : 0 < max C 1 + 1 := by positivity
  filter_upwards [hone.eventually (Iio_mem_nhds
    (show 0 < (max C 1 + 1)⁻¹ by positivity))] with k hk
  rw [one_div] at hk
  have hlt : max C 1 + 1 < B k := (inv_lt_inv₀ (hB k) hC).mp hk
  exact (le_max_left C 1).trans (by linarith)

/-- A degree entry is bounded by the number of vertices. -/
private theorem degrees_getD_le_size (t : PlaneTree) (j : ℕ) :
    t.degrees.getD j 0 ≤ t.size := by
  by_cases hj : j < t.degrees.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hmem : t.degrees[j] ∈ t.degrees := List.getElem_mem hj
    have hle := List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
    have ht := PlaneTree.sum_degrees_add_one t
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    exact t.size_pos.le

/-- The first left-corner hit lies within the ambient tree. -/
private theorem leftCornerHit_le_size {n : ℕ} (D : DecoratedPlaneTree n) (i : Fin n) :
    i.1 + 1 + leftSubtreeSize D i ≤ n := by
  obtain ⟨ts, hs⟩ := exists_node_fringe D i
  have hr : D.2.1 i ≤ ts.length := by
    rw [← fringe_degree D i hs]
    exact D.2.2.1 i
  have hL : leftSubtreeSize D i = PlaneForest.size (ts.take (D.2.1 i)) := by
    simp only [leftSubtreeSize, hs, Option.getD_some, PlaneTree.children_node,
      PlaneForest.size]
  have hlocal : 1 + leftSubtreeSize D i ≤ (PlaneTree.node ts).size := by
    rw [hL]
    have ht := sum_take_children_add_one_le_size (PlaneTree.node ts) (D.2.1 i)
    simpa only [PlaneForest.size, PlaneTree.children_node, Nat.add_comm] using ht
  have hend := PlaneTree.fringe_end_le_size (getElem?_vertexAddress D i) hs
  rw [D.1.2] at hend
  omega

/-- If a later prefix reaches or crosses the left-corner level, the first exact hit is no
later. Skip-freeness turns the crossing into an exact hit. -/
private theorem leftCornerHit_le_of_sum_take_le {n : ℕ} (D : DecoratedPlaneTree n)
    (i : Fin n) {b : ℕ} (hib : i.1 + 1 ≤ b)
    (hb : (D.1.1.increments.take b).sum ≤
      (D.1.1.increments.take (i.1 + 1)).sum - (D.2.1 i : ℤ)) :
    i.1 + 1 + leftSubtreeSize D i ≤ b := by
  let a := i.1 + 1
  let v : ℤ := -(D.2.1 i : ℤ)
  have hsplit (j : ℕ) :
      (D.1.1.increments.take (a + j)).sum =
        (D.1.1.increments.take a).sum + ((D.1.1.increments.drop a).take j).sum := by
    rw [List.take_add, List.sum_append]
  have hb' : ((D.1.1.increments.drop a).take (b - a)).sum ≤ v := by
    have ha : b = a + (b - a) := by omega
    rw [ha, hsplit] at hb
    dsimp only [a, v] at hb ⊢
    omega
  obtain ⟨l, hl, hsum, -⟩ := exists_first_sum_take_eq
    (x := D.1.1.increments.drop a)
    (fun x hx => PlaneTree.neg_one_le_increment _ (List.mem_of_mem_drop hx))
    (v := v) (by exact neg_nonpos.mpr (Nat.cast_nonneg _)) hb'
  have hmem : a + l ∈ {j : ℕ | i.1 + 1 ≤ j ∧
      ((D.1.1.increments.take j).sum : ℤ) =
        (D.1.1.increments.take (i + 1)).sum - (D.2.1 i : ℤ)} := by
    refine ⟨by omega, ?_⟩
    rw [hsplit]
    dsimp only [a, v] at hsum ⊢
    omega
  exact ((isLeast_leftCornerHit D i).2 hmem).trans (by omega)

/-- A prefix index viewed as a time in the unit interval. -/
private def prefixTime (n j : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((j : ℝ) / n)

@[simp] private theorem coe_prefixTime_of_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (prefixTime n j : ℝ) = (j : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hj1 : (j : ℝ) / n ≤ 1 := (div_le_one hnR).2 (by exact_mod_cast hj)
  have hj0 : 0 ≤ (j : ℝ) / n := div_nonneg (by positivity) hnR.le
  change max 0 (min 1 ((j : ℝ) / n)) = (j : ℝ) / n
  rw [min_eq_right hj1, max_eq_right hj0]

private theorem floor_prefixTime_of_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ⌊(n : ℝ) * (prefixTime n j : ℝ)⌋₊ = j := by
  rw [coe_prefixTime_of_le hn hj, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), Nat.floor_natCast]

private theorem stepPath_prefixTime_of_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (x : List ℤ) (B : ℝ) (hx : x.length = n) :
    stepPath x B (prefixTime n j) = ((x.take j).sum : ℝ) / B := by
  change ((x.take ⌊(x.length : ℝ) * (prefixTime n j : ℝ)⌋₊).sum : ℝ) / B = _
  rw [hx, floor_prefixTime_of_le hn hj]

/-- At a positive grid time, a step path jumps by its current letter. -/
private theorem pathJump_stepPath_prefixTime {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (hj0 : 0 < j) (x : List ℤ) (B : ℝ) (hx : x.length = n) :
    pathJump (stepPath x B) (prefixTime n j) = (x[j - 1] : ℝ) / B := by
  have hm : (n : ℝ) * (prefixTime n j : ℝ) = j := by
    rw [coe_prefixTime_of_le hn hj, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  have hu : 0 < prefixTime n j := by
    change (0 : ℝ) < (prefixTime n j : ℝ)
    rw [coe_prefixTime_of_le hn hj]
    exact div_pos (by exact_mod_cast hj0) (by exact_mod_cast hn)
  have hleft := leftLim_stepPath_at_positive_time x B (by omega) hu
  rw [hx, hm, Int.ceil_natCast, show ((j : ℤ) - 1).toNat = j - 1 by omega] at hleft
  have hlt : j - 1 < x.length := by omega
  rw [pathJump, hleft, stepPath_prefixTime_of_le hn hj x B hx]
  have hsum := List.sum_take_succ x (j - 1) hlt
  rw [show j - 1 + 1 = j by omega] at hsum
  rw [hsum]
  push_cast
  ring

/-- The deterministic bridge from corner labels to vertex clocks. The three conclusions are
respectively `leftCount / B k → c * ℓ s`, convergence of the first-hit time
`(i + 1 + leftSubtreeSize) / q k`, and convergence of the vertex clock. The enclosing criterion's
H2 and H3 hypotheses of [KortchemskiMarzouk2015] ensure first-passage regularity. -/
theorem tendsto_vertexClock_div_jumpLabelPoint (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (s : unitInterval) (hs0 : 0 < s) (hs1 : s < 1)
    (i : (k : ℕ) → Fin (q k)) (c : ℝ) (hc : 0 < c)
    (hi : Tendsto (fun k => ((i k : ℕ) : ℝ) / q k) atTop (𝓝 (s : ℝ)))
    (hchild : Tendsto (fun k => (childCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 c))
    (hleft : Tendsto
      (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) / childCount (hq k) (θ k) (i k))
      atTop (𝓝 (ℓ s : ℝ)))
    (hlabel : ¬ IsLocalMin Z (jumpLabelPoint Z s (ℓ s))) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z) :
    Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) / B k) atTop
        (𝓝 (c * (ℓ s : ℝ))) ∧
      Tendsto (fun k =>
        (((i k : ℕ) + 1 +
          leftSubtreeSize (noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k))
            (i k) : ℕ) : ℝ) / q k) atTop (𝓝 (jumpLabelPoint Z s (ℓ s) : ℝ)) ∧
      Tendsto (fun k =>
        ((vertexClock (hq k) (noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k))
          (i k) : ℕ) : ℝ) / q k) atTop (𝓝 (jumpLabelPoint Z s (ℓ s) : ℝ)) := by
  have hprod := hchild.mul hleft
  let D := fun k => noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
  let j := fun k => (i k : ℕ) + 1 + leftSubtreeSize (D k) (i k)
  have hBtop := tendsto_norming_atTop_of_walk_endpoints hq θ B hB Z hwalk hZ1
  have hchildle (k : ℕ) : (childCount (hq k) (θ k) (i k) : ℝ) ≤ q k := by
    have hd := degrees_getD_le_size (shape (hq k) (θ k)) (i k).1
    rw [size_shape] at hd
    exact_mod_cast hd
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro C
    filter_upwards [hBtop.eventually_ge_atTop (C * (2 / c)),
      hchild.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hBk hk
    have hk' : B k * (c / 2) < childCount (hq k) (θ k) (i k) := by
      simpa only [mul_comm] using (lt_div_iff₀ (hB k)).mp hk
    have hle : B k * c ≤ 2 * (q k : ℝ) := by linarith [hchildle k]
    have hc' : 0 < 2 / c := div_pos (by norm_num) hc
    have hqc : B k ≤ (q k : ℝ) * (2 / c) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hc).2 (by linarith)
    have hcle : C * (2 / c) ≤ (q k : ℝ) * (2 / c) := hBk.trans hqc
    exact le_of_mul_le_mul_right hcle hc'
  have hhit : Tendsto (fun k => ((j k : ℕ) : ℝ) / q k) atTop
      (𝓝 (jumpLabelPoint Z s (ℓ s) : ℝ)) := by
    let x := fun k => (shape (hq k) (θ k)).increments
    let w := fun k => stepPath (x k) (B k)
    let a := fun k => prefixTime (q k) ((i k : ℕ) + 1)
    let b := fun k => prefixTime (q k) (j k)
    let y := jumpLabelPoint Z s (ℓ s)
    let Q := Z s - pathJump Z s * (ℓ s : ℝ)
    have hxlen (k : ℕ) : (x k).length = q k := by
      simp only [x, PlaneTree.length_increments, size_shape]
    have hale (k : ℕ) : (i k : ℕ) + 1 ≤ q k := (i k).isLt
    have hjle (k : ℕ) : j k ≤ q k := leftCornerHit_le_size (D k) (i k)
    have hone : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
    have ha : Tendsto a atTop (𝓝 s) := by
      apply tendsto_subtype_rng.mpr
      have h := hi.add hone
      simp only [add_zero] at h
      apply h.congr'
      filter_upwards [] with k
      simp only [a, coe_prefixTime_of_le (hq k) (hale k), Nat.cast_add, Nat.cast_one,
        add_div]
    have hdisc (k : ℕ) : pathJump (w k) (a k) =
        ((childCount (hq k) (θ k) (i k) : ℝ) - 1) / B k := by
      have hpos : 0 < (i k : ℕ) + 1 := by omega
      have hentry : (x k)[(i k).1]' (by rw [hxlen]; exact (i k).isLt) =
        (childCount (hq k) (θ k) (i k) : ℤ) - 1 := by
        have hdeg : (i k).1 < (shape (hq k) (θ k)).degrees.length := by
          rw [PlaneTree.length_degrees, size_shape]
          exact (i k).isLt
        simp only [x, PlaneTree.increments, List.getElem_map, childCount,
          List.getD_eq_getElem _ _ hdeg]
      rw [show w k = stepPath (x k) (B k) from rfl,
        show a k = prefixTime (q k) ((i k : ℕ) + 1) from rfl,
        pathJump_stepPath_prefixTime (hq k) (hale k) hpos (x k) (B k) (hxlen k)]
      simp only [Nat.add_sub_cancel, hentry]
      push_cast
      ring
    obtain ⟨σ, hσ⟩ := exists_jumpAligned (show Tendsto w atTop (𝓝 Z) from hwalk)
    have honeB : Tendsto (fun k => (1 : ℝ) / B k) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
    have hlarge : ∀ᶠ k in atTop, c / 2 ≤ |pathJump (w k) (a k)| := by
      filter_upwards [hchild.eventually
        (Ioi_mem_nhds (show 3 * c / 4 < c by linarith)),
        honeB.eventually (Iio_mem_nhds (show 0 < c / 4 by positivity))] with k hk hk1
      rw [hdisc, show ((childCount (hq k) (θ k) (i k) : ℝ) - 1) / B k =
        (childCount (hq k) (θ k) (i k) : ℝ) / B k - 1 / B k by ring,
        abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨hZne, hmatch⟩ := macroscopic_jump_eventually_matched hσ a s
      (c / 2) (half_pos hc) ha hlarge
    obtain ⟨-, hjumpvals, -⟩ := finite_jump_matching hσ {s} (by
      intro r hr
      have hrs : r = s := by simpa using hr
      subst r
      exact hZne)
    have hv := hjumpvals s (by simp)
    have hwStart : Tendsto (fun k => w k (a k)) atTop (𝓝 (Z s)) := by
      apply hv.2.1.congr'
      filter_upwards [hmatch] with k hk
      rw [hk]
    have hwJumps : Tendsto (fun k => pathJump (w k) (a k)) atTop
        (𝓝 (pathJump Z s)) := by
      apply hv.2.2.2.congr'
      filter_upwards [hmatch] with k hk
      rw [hk]
    have hdisclim : Tendsto (fun k => pathJump (w k) (a k)) atTop (𝓝 c) := by
      have hlim := hchild.sub honeB
      simp only [sub_zero] at hlim
      apply hlim.congr'
      filter_upwards [] with k
      rw [hdisc]
      ring
    have hcjump : c = pathJump Z s := tendsto_nhds_unique hdisclim hwJumps
    have hleftB : Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) / B k)
        atTop (𝓝 (c * (ℓ s : ℝ))) := by
      apply hprod.congr'
      filter_upwards [hchild.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hk
      have hkpos : 0 < (childCount (hq k) (θ k) (i k) : ℝ) / B k :=
        (half_pos hc).trans hk
      have hchildpos : 0 < (childCount (hq k) (θ k) (i k) : ℝ) :=
        (div_pos_iff_of_pos_right (hB k)).mp hkpos
      have hc0 : (childCount (hq k) (θ k) (i k) : ℝ) ≠ 0 := hchildpos.ne'
      have hB0 : B k ≠ 0 := (hB k).ne'
      field_simp
    have hwHit : Tendsto (fun k => w k (b k)) atTop (𝓝 Q) := by
      have hlim := hwStart.sub hleftB
      have hQ : Z s - c * (ℓ s : ℝ) = Q := by rw [hcjump]
      rw [hQ] at hlim
      apply hlim.congr'
      filter_upwards [] with k
      have hh := (isLeast_leftCornerHit (D k) (i k)).1.2
      change w k (a k) - (leftCount (hq k) (θ k) (i k) : ℝ) / B k = w k (b k)
      rw [show w k = stepPath (x k) (B k) from rfl,
        show b k = prefixTime (q k) (j k) from rfl,
        show a k = prefixTime (q k) ((i k : ℕ) + 1) from rfl,
        stepPath_prefixTime_of_le (hq k) (hjle k) (x k) (B k) (hxlen k),
        stepPath_prefixTime_of_le (hq k) (hale k) (x k) (B k) (hxlen k)]
      change ((D k).1.1.increments.take ((i k : ℕ) + 1)).sum / (B k : ℝ) -
        (D k).2.1 (i k) / (B k : ℝ) =
          ((D k).1.1.increments.take ((i k : ℕ) + 1 +
            leftSubtreeSize (D k) (i k))).sum / (B k : ℝ)
      rw [hh]
      push_cast
      ring
    have hbtime : Tendsto b atTop (𝓝 y) := by
      apply Filter.tendsto_of_subseq_tendsto
      intro ns hns
      obtain ⟨r, φ, hφ, hr⟩ := CompactSpace.tendsto_subseq (fun n => b (ns n))
      have hcomp := hns.comp hφ.tendsto_atTop
      have ha' := ha.comp hcomp
      have hwHit' := hwHit.comp hcomp
      have hsr : s ≤ r := by
        apply le_of_tendsto_of_tendsto ha' hr
        apply Eventually.of_forall
        intro n
        apply Subtype.coe_le_coe.mp
        change (a (ns (φ n)) : ℝ) ≤ (b (ns (φ n)) : ℝ)
        dsimp only [a, b]
        rw [coe_prefixTime_of_le (hq (ns (φ n))) (hale _),
          coe_prefixTime_of_le (hq (ns (φ n))) (hjle _)]
        apply (div_le_div_iff_of_pos_right (by exact_mod_cast hq (ns (φ n)))).2
        exact_mod_cast (show (i (ns (φ n)) : ℕ) + 1 ≤ j (ns (φ n)) by
          dsimp only [j]
          omega)
      have hry : r = y := by
        have hσsub : JumpAligned (w ∘ ns ∘ φ) Z (σ ∘ ns ∘ φ) :=
          ⟨hσ.1.comp hcomp, hσ.2.comp hcomp⟩
        have hQhit : Z y = Q := by
          simpa only [y, Q, pathJump] using jumpLabelPoint_hit Z hZ1 hZpos hjump s (ℓ s)
        apply le_antisymm
        · by_contra! hyr
          have hdrop : ∃ d ∈ Ioo y r, Z d < Q := by
            by_cases hys : y = s
            · have hyr' : s < r := hys ▸ hyr
              have hZsQ : Z s = Q := hys ▸ hQhit
              obtain ⟨m, hsm, hmr⟩ := exists_between hyr'
              have hdrop := hafter s hs0 hs1
                (by change 0 < pathJump Z s; rw [← hcjump]; exact hc)
                ((m : ℝ) - s) (sub_pos.mpr hsm)
                (sub_le_sub_right m.property.2 _)
              rw [add_comm, sub_add_cancel] at hdrop
              have hne : {t : unitInterval | (t : ℝ) ∈ Set.Icc (s : ℝ) (m : ℝ)}.Nonempty :=
                ⟨m, hsm.le, le_rfl⟩
              obtain ⟨_, ⟨d, hdIcc, rfl⟩, hdZ⟩ := exists_lt_of_csInf_lt (hne.image Z) hdrop
              have hd : d ∈ Ioo s r := by
                refine ⟨lt_of_le_of_ne hdIcc.1 ?_, hdIcc.2.trans_lt hmr⟩
                intro hds
                subst d
                exact lt_irrefl _ hdZ
              exact ⟨d, hys.symm ▸ hd, hZsQ ▸ hdZ⟩
            · have hsy : s < y :=
                lt_of_le_of_ne (le_jumpLabelPoint Z s (ℓ s)) (Ne.symm hys)
              obtain ⟨e, hse, hey⟩ := exists_between hsy
              by_contra! hno
              apply hlabel
              filter_upwards [Ioo_mem_nhds (hse.trans hey) hyr] with z hz
              rcases lt_trichotomy z y with hzy | rfl | hyz
              · have hQz : Q < Z z := by
                  by_contra! hle
                  have hyz' : y ≤ z := by
                    change jumpLabelPoint Z s (ℓ s) ≤ z
                    apply sInf_le
                    exact ⟨hz.1.le, hle⟩
                  exact (not_le_of_gt hzy) hyz'
                exact hQhit.trans_le hQz.le
              · exact le_rfl
              · exact hQhit.trans_le (hno z ⟨hyz, hz.2⟩)
          obtain ⟨d, hdr, hdQ⟩ := hdrop
          have htime (t : unitInterval) : Tendsto (fun k => σ k t) atTop (𝓝 t) := by
            apply tendsto_subtype_rng.mpr
            have ht : Tendsto (fun k => |(σ k t : ℝ) - (t : ℝ)|) atTop (𝓝 0) := by
              apply squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) hσ.1
              have hb : BddAbove (Set.range fun v : unitInterval =>
                  |(σ k v : ℝ) - (v : ℝ)|) := by
                refine ⟨1, ?_⟩
                rintro z ⟨v, rfl⟩
                exact TimeChange.abs_sub_le (σ k) zero_le_one v
              exact le_ciSup_of_le hb t le_rfl
            apply tendsto_iff_dist_tendsto_zero.mpr
            simpa only [Real.dist_eq, sub_zero] using ht
          have hbval := jumpAligned_tendsto_value hσ d
          have hlevel : Tendsto (fun k => w k (a k) -
              (leftCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 Q) := by
            have hlim := hwStart.sub hleftB
            have hQ : Z s - c * (ℓ s : ℝ) = Q := by rw [hcjump]
            exact hQ ▸ hlim
          have hcross : ∀ᶠ k in atTop, b k ≤ σ k d := by
            filter_upwards [hbval.eventually_lt hlevel hdQ,
              ha.eventually_lt (htime d)
                (show (s : ℝ) < d from (le_jumpLabelPoint Z s (ℓ s)).trans_lt hdr.1)]
              with k hkd has
            let m := ⌊(q k : ℝ) * (σ k d : ℝ)⌋₊
            have hmle : m ≤ q k := by
              apply Nat.floor_le_of_le
              simpa only [Nat.cast_mul, mul_one] using mul_le_mul_of_nonneg_left
                (σ k d).property.2 (Nat.cast_nonneg (q k))
            have hma : (i k : ℕ) + 1 ≤ m := by
              have hasR : (a k : ℝ) ≤ (σ k d : ℝ) := has.le
              have hm := Nat.floor_mono (mul_le_mul_of_nonneg_left hasR
                (Nat.cast_nonneg (q k)))
              change ⌊(q k : ℝ) * (a k : ℝ)⌋₊ ≤ m at hm
              rw [show a k = prefixTime (q k) ((i k : ℕ) + 1) from rfl,
                floor_prefixTime_of_le (hq k) (hale k)] at hm
              exact hm
            have hright : w k (a k) - (leftCount (hq k) (θ k) (i k) : ℝ) / B k =
                (((((x k).take ((i k : ℕ) + 1)).sum -
                  (leftCount (hq k) (θ k) (i k) : ℤ)) : ℤ) : ℝ) / B k := by
              rw [show w k = stepPath (x k) (B k) from rfl,
                show a k = prefixTime (q k) ((i k : ℕ) + 1) from rfl,
                stepPath_prefixTime_of_le (hq k) (hale k) (x k) (B k) (hxlen k)]
              push_cast
              ring
            have hcross := hkd
            rw [hright] at hcross
            dsimp only [w, stepPath] at hcross
            simp only [hxlen k] at hcross
            change (((x k).take m).sum : ℝ) / B k < _ at hcross
            have hcint : ((x k).take m).sum ≤ ((x k).take ((i k : ℕ) + 1)).sum -
                (D k).2.1 (i k) := by
              have hc := ((div_lt_div_iff_of_pos_right (hB k)).mp hcross).le
              exact_mod_cast hc
            have hjm : j k ≤ m := leftCornerHit_le_of_sum_take_le (D k) (i k) hma hcint
            apply Subtype.coe_le_coe.mp
            rw [show b k = prefixTime (q k) (j k) from rfl,
              coe_prefixTime_of_le (hq k) (hjle k)]
            calc
              (j k : ℝ) / q k ≤ (m : ℝ) / q k := by
                apply (div_le_div_iff_of_pos_right (by exact_mod_cast hq k)).2
                exact_mod_cast hjm
              _ ≤ (σ k d : ℝ) := by
                apply (div_le_iff₀ (by exact_mod_cast hq k : (0 : ℝ) < q k)).2
                have hfloor : (m : ℝ) ≤ (q k : ℝ) * (σ k d : ℝ) := by
                  have hnneg : 0 ≤ (q k : ℝ) * (σ k d : ℝ) :=
                    mul_nonneg (Nat.cast_nonneg _) (σ k d).property.1
                  exact_mod_cast Nat.floor_le hnneg
                simpa only [mul_comm] using hfloor
          have hle : r ≤ d := le_of_tendsto_of_tendsto hr ((htime d).comp hcomp)
            (hcomp.eventually hcross)
          exact (not_le_of_gt hdr.2) hle
        · by_contra! hry
          have hZgt : Q < Z r := by
            by_contra! hzr
            have hymem : y ≤ r := by
              apply sInf_le
              exact ⟨hsr, hzr⟩
            exact (not_le_of_gt hry) hymem
          rcases hsr.eq_or_lt with rfl | hsr
          · by_cases hl0 : ℓ s = 0
            · have hys : y = s := by simp [y, hl0]
              exact (lt_irrefl s) (hys ▸ hry)
            · let v := fun n => (σ (ns (φ n))).symm (b (ns (φ n)))
              have hvlim : Tendsto v atTop (𝓝 s) := by
                simpa only [v, Function.comp_def] using jumpAligned_tendsto_comp_symm hσsub hr
              have hvge : ∀ᶠ n in atTop, s ≤ v n := by
                filter_upwards [hcomp.eventually hmatch] with n hn
                have hab : a (ns (φ n)) ≤ b (ns (φ n)) := by
                  apply Subtype.coe_le_coe.mp
                  dsimp only [a, b]
                  rw [coe_prefixTime_of_le (hq (ns (φ n))) (hale _),
                    coe_prefixTime_of_le (hq (ns (φ n))) (hjle _)]
                  apply (div_le_div_iff_of_pos_right
                    (by exact_mod_cast hq (ns (φ n)))).2
                  exact_mod_cast (show (i (ns (φ n)) : ℕ) + 1 ≤ j (ns (φ n)) by
                    dsimp only [j]
                    omega)
                change a (ns (φ n)) = σ (ns (φ n)) s at hn
                rw [hn] at hab
                change s ≤ (σ (ns (φ n))).symm (b (ns (φ n)))
                simpa only [OrderIso.symm_apply_apply] using
                  (σ (ns (φ n))).symm.strictMono.monotone hab
              have hvIci : Tendsto v atTop (𝓝[Ici s] s) :=
                tendsto_nhdsWithin_iff.mpr ⟨hvlim, hvge⟩
              have hright : ContinuousWithinAt Z (Ici s) s := by
                rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton s, tendsto_sup]
                exact ⟨(isCadlag Z).isRightContinuous s,
                  by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z s⟩
              have hZv := hright.tendsto.comp hvIci
              have herr : Tendsto (fun n => |w (ns (φ n)) (b (ns (φ n))) - Z (v n)|)
                  atTop (𝓝 0) := by
                apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) (hσ.2.comp hcomp)
                have hb : BddAbove (Set.range fun t : unitInterval =>
                    |w (ns (φ n)) (σ (ns (φ n)) t) - Z t|) := by
                  simpa only [Real.dist_eq, abs_sub_comm] using
                    bddAbove_range_dist Z (w (ns (φ n))) (σ (ns (φ n)))
                have hle := le_ciSup_of_le hb (v n) le_rfl
                simpa only [Function.comp_def, v, OrderIso.apply_symm_apply] using hle
              have hwZ : Tendsto ((fun k => w k (b k)) ∘ ns ∘ φ) atTop (𝓝 (Z s)) := by
                apply hZv.congr_dist
                simpa only [Function.comp_def, Real.dist_eq, abs_sub_comm] using herr
              have hQs : Q = Z s := tendsto_nhds_unique hwHit' hwZ
              have hl0' : (ℓ s : ℝ) ≠ 0 := fun h => hl0 (Subtype.ext h)
              have hlpos : 0 < (ℓ s : ℝ) := lt_of_le_of_ne (ℓ s).property.1 (Ne.symm hl0')
              have hQlt : Q < Z s := by
                dsimp only [Q]
                rw [← hcjump]
                nlinarith [mul_pos hc hlpos]
              exact (ne_of_lt hQlt) hQs
          · rcases jumpAligned_leftLim_or_value hσsub hr hwHit' with hleft | hvalue
            · have hpos : 0 < Z r - Function.leftLim Z r := by
                rw [← hleft]
                exact sub_pos.mpr hZgt
              obtain ⟨m, hsm, hmr⟩ := exists_between hsr
              have hdrop := hbefore r (bot_le.trans_lt hsr) (hry.trans_le le_top) hpos
                ((r : ℝ) - m) (sub_pos.mpr hmr) (sub_le_self _ m.property.1)
              rw [sub_sub_cancel] at hdrop
              have hne : {t : unitInterval | (t : ℝ) ∈ Set.Icc (m : ℝ) (r : ℝ)}.Nonempty :=
                ⟨r, hmr.le, le_rfl⟩
              obtain ⟨_, ⟨d, hdIcc, rfl⟩, hdZ⟩ := exists_lt_of_csInf_lt (hne.image Z) hdrop
              have hdr : d ∈ Ioo s r := by
                refine ⟨hsm.trans_le hdIcc.1, lt_of_le_of_ne hdIcc.2 ?_⟩
                intro hdrf
                rw [hdrf] at hdZ
                exact lt_irrefl _ (hdZ.trans_le (sub_pos.mp hpos).le)
              have hyd : y ≤ d := by
                change jumpLabelPoint Z s (ℓ s) ≤ d
                apply sInf_le (s := {r : unitInterval | s ≤ r ∧ Z r ≤ Q})
                refine ⟨hdr.1.le, ?_⟩
                rw [hleft]
                exact hdZ.le
              exact (not_le_of_gt (hdr.2.trans hry)) hyd
            · exact (ne_of_gt hZgt) hvalue.symm
      refine ⟨φ, ?_⟩
      simpa only [Function.comp_def, hry] using hr
    apply tendsto_subtype_rng.mp hbtime |>.congr'
    filter_upwards [] with k
    exact coe_prefixTime_of_le (hq k) (hjle k)
  refine ⟨hprod.congr' ?_, ?_, ?_⟩
  · filter_upwards [hchild.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hk
    have hkpos : 0 < (childCount (hq k) (θ k) (i k) : ℝ) / B k := (half_pos hc).trans hk
    have hchildpos : 0 < (childCount (hq k) (θ k) (i k) : ℝ) :=
      (div_pos_iff_of_pos_right (hB k)).mp hkpos
    have hc0 : (childCount (hq k) (θ k) (i k) : ℝ) ≠ 0 := hchildpos.ne'
    have hB0 : B k ≠ 0 := (hB k).ne'
    field_simp
  · simpa only [D, j] using hhit
  · have hone : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
    apply Metric.tendsto_atTop.2
    intro ε hε
    apply eventually_atTop.1
    filter_upwards [hhit.eventually (Metric.ball_mem_nhds _ (half_pos hε)),
      hheight.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity)),
      hone.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity)),
      hqR.eventually_gt_atTop 0] with k hjk hHk h1k hqk
    rw [Real.dist_eq] at hjk hHk h1k ⊢
    rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤
      ((shape (hq k) (θ k)).treeHeight : ℝ) / q k)] at hHk
    rw [sub_zero, abs_of_pos (one_div_pos.mpr hqk)] at h1k
    have hc := vertexClock_mem_Icc_leftSubtreeSize (hq k) (D k) (i k)
    rw [Set.mem_Icc] at hc
    have hcj : (vertexClock (hq k) (D k) (i k) : ℕ) ≤ j k := by
      dsimp only [j]
      omega
    have hjc : j k ≤ (vertexClock (hq k) (D k) (i k) : ℕ) +
        (shape (hq k) (θ k)).treeHeight + 1 := by
      change j k ≤ (vertexClock (hq k) (D k) (i k) : ℕ) +
        (D k).1.1.treeHeight + 1
      dsimp only [j]
      omega
    have hclockdist : dist
        (((vertexClock (hq k) (D k) (i k) : ℕ) : ℝ) / q k) ((j k : ℝ) / q k) ≤
        ((shape (hq k) (θ k)).treeHeight : ℝ) / q k + 1 / q k := by
      rw [Real.dist_eq, div_sub_div_same, abs_div,
        abs_of_pos hqk]
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hcj :
        (((vertexClock (hq k) (D k) (i k) : ℕ) : ℝ)) ≤ (j k : ℝ)))]
      have hnum : -((((vertexClock (hq k) (D k) (i k) : ℕ) : ℝ)) - (j k : ℝ)) ≤
          ((shape (hq k) (θ k)).treeHeight : ℝ) + 1 := by
        have hcjR : (j k : ℝ) ≤ (vertexClock (hq k) (D k) (i k) : ℕ) +
            (shape (hq k) (θ k)).treeHeight + 1 := by exact_mod_cast hjc
        linarith
      calc
        _ ≤ (((shape (hq k) (θ k)).treeHeight : ℝ) + 1) / q k :=
          (div_le_div_iff_of_pos_right hqk).mpr hnum
        _ = _ := by ring
    have hdist : dist (((vertexClock (hq k) (D k) (i k) : ℕ) : ℝ) / q k)
        (jumpLabelPoint Z s (ℓ s) : ℝ) < ε := by
      calc
        _ ≤ dist (((vertexClock (hq k) (D k) (i k) : ℕ) : ℝ) / q k) ((j k : ℝ) / q k) +
            dist ((j k : ℝ) / q k) (jumpLabelPoint Z s (ℓ s) : ℝ) := dist_triangle _ _ _
        _ < (((shape (hq k) (θ k)).treeHeight : ℝ) / q k + 1 / q k) + ε / 2 :=
          add_lt_add_of_le_of_lt hclockdist (by simpa [Real.dist_eq] using hjk)
        _ < ε := by linarith
    simpa only [D, Real.dist_eq] using hdist


end

end BGW.Laminations
