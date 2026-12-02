/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.DFS
public import BGW.Tree.Finite
public import BGW.Tree.Mirror

/-!
# Finite plane trees with fixed leaf count and no unary vertices

The carrier records finite plane trees with a prescribed number of leaves and no vertices of
outdegree one. The size bound makes every such class finite. Mirroring preserves the class.
-/

@[expose] public section

noncomputable section

namespace BGW.PlaneTree

/-- The root with `n` leaf children; `leafStar 0` is `leaf`. -/
def leafStar (n : ℕ) : PlaneTree :=
  node (List.replicate n leaf)

/-- The leaf star is a root with a list of `n` copies of the leaf. -/
theorem leafStar_eq (n : ℕ) : leafStar n = node (List.replicate n leaf) := rfl

/-- The leaf star has `max 1 n` leaves: `n` leaf children, or the root itself when `n = 0`. -/
@[simp] theorem degreeCount_zero_leafStar (n : ℕ) : (leafStar n).degreeCount 0 = max 1 n := by
  cases n with
  | zero => rfl
  | succ n => simp [leafStar, degreeCount, leaf]

/-- The leaf star has no unary vertex when `n ≠ 1`, including the leaf at `n = 0`. -/
theorem degreeCount_one_leafStar {n : ℕ} (hn : n ≠ 1) : (leafStar n).degreeCount 1 = 0 := by
  rcases n with _ | _ | n
  · rfl
  · exact (hn rfl).elim
  · simp [leafStar, degreeCount, leaf]
    exact List.count_eq_zero_of_not_mem (by simp)

private theorem count_flatten_map {α : Type} (f g : α → List ℕ) (l : List α) (k : ℕ)
    (h : ∀ a ∈ l, (f a).count k = (g a).count k) :
    ((l.map f).flatten).count k = ((l.map g).flatten).count k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.count_append]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem count_flatten_reverse (bs : List (List ℕ)) (k : ℕ) :
    (bs.reverse.flatten).count k = (bs.flatten).count k := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.flatten_append, List.flatten_cons, List.count_append,
      List.count_append, ih]
    simp [Nat.add_comm]

/-- Mirroring preserves the number of vertices of each outdegree. -/
@[simp] theorem degreeCount_mirror (t : PlaneTree) (k : ℕ) :
    t.mirror.degreeCount k = t.degreeCount k := by
  induction t with
  | node ts ih =>
    rw [mirror_node, degreeCount, degreeCount, degrees_node, degrees_node]
    simp only [List.length_reverse, List.length_map, List.map_reverse]
    rw [List.count_cons, List.count_cons, count_flatten_reverse]
    congr 1
    simpa only [List.map_map, Function.comp_def] using
      count_flatten_map (fun s => s.mirror.degrees) degrees ts k
        (fun s hs => by simpa only [degreeCount] using ih s hs)

end BGW.PlaneTree

namespace BGW.LocallyFinite

/-- Finite plane trees with `n` leaves and no vertex of outdegree one. The class is empty for
`n = 0` and consists only of `BGW.PlaneTree.leaf` for `n = 1`. -/
abbrev LeafOnlyTree (n : ℕ) :=
  {t : BGW.PlaneTree // t.degreeCount 0 = n ∧ t.degreeCount 1 = 0}

/-- The size bound `|t| ≤ 2n - 1` on the fixed-leaf class. -/
theorem size_le_two_mul_sub_one {n : ℕ} (t : LeafOnlyTree n) : t.1.size ≤ 2 * n - 1 := by
  have h := BGW.PlaneTree.size_add_one_le_two_mul_degreeCount_zero t.1 t.2.2
  rw [t.2.1] at h
  have hp := BGW.PlaneTree.size_pos t.1
  omega

/-- Fixed-leaf classes are finite by the size bound; scoped, since the carrier is a subtype. -/
scoped instance fintypeLeafOnlyTree (n : ℕ) : Fintype (LeafOnlyTree n) :=
  Set.Finite.fintype ((BGW.PlaneTree.finite_size_le (2 * n - 1)).subset fun t ht => by
    exact size_le_two_mul_sub_one ⟨t, ht⟩)

/-- The leaf star in the fixed-leaf class, for `2 ≤ n`. -/
def leafOnlyStar {n : ℕ} (hn : 2 ≤ n) : LeafOnlyTree n :=
  ⟨BGW.PlaneTree.leafStar n,
    (BGW.PlaneTree.degreeCount_zero_leafStar n).trans (max_eq_right (by omega)),
    BGW.PlaneTree.degreeCount_one_leafStar (by omega)⟩

/-- Every fixed-leaf class with at least one leaf is nonempty: `leaf` for `n = 1`, the leaf star
otherwise. -/
theorem nonempty_leafOnlyTree {n : ℕ} (hn : 1 ≤ n) : Nonempty (LeafOnlyTree n) := by
  by_cases h1 : n = 1
  · subst n
    exact ⟨⟨BGW.PlaneTree.leaf, by simp [BGW.PlaneTree.leaf, BGW.PlaneTree.degreeCount]⟩⟩
  · exact ⟨leafOnlyStar (by omega)⟩

/-- The mirror image of a fixed-leaf tree, in the same class. -/
def LeafOnlyTree.mirror {n : ℕ} (t : LeafOnlyTree n) : LeafOnlyTree n :=
  ⟨t.1.mirror, (BGW.PlaneTree.degreeCount_mirror t.1 0).trans t.2.1,
    (BGW.PlaneTree.degreeCount_mirror t.1 1).trans t.2.2⟩

/-- The underlying tree of the mirror is the mirrored tree. -/
@[simp] theorem LeafOnlyTree.val_mirror {n : ℕ} (t : LeafOnlyTree n) :
    t.mirror.1 = t.1.mirror := by
  rfl

/-- Mirroring is an involution on each fixed-leaf class. -/
@[simp] theorem LeafOnlyTree.mirror_mirror {n : ℕ} (t : LeafOnlyTree n) :
    t.mirror.mirror = t := by
  apply Subtype.ext
  exact BGW.PlaneTree.mirror_mirror t.1

/-- Mirroring as a permutation of the fixed-leaf class. -/
def LeafOnlyTree.mirrorEquiv (n : ℕ) : LeafOnlyTree n ≃ LeafOnlyTree n :=
  Function.Involutive.toPerm LeafOnlyTree.mirror LeafOnlyTree.mirror_mirror

end BGW.LocallyFinite
