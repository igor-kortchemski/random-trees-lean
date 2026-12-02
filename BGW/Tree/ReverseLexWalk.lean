/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Height
public import BGW.Tree.Mirror

/-!
# Right-first depth-first coding

The reverse degree word lists each root outdegree before the recursively generated child blocks
from right to left. Its signed prefix sums give the reverse-lexicographic walk. Mirroring turns
this order into the ordinary depth-first order, identifying the walk with the mirrored tree's
Łukasiewicz path. This is the coding construction of [Kortchemski2017].
-/

@[expose] public section

namespace BGW.PlaneTree

/-- The sequence of vertex outdegrees in reverse-lexicographic (right-first depth-first) order. -/
def reverseDegrees : PlaneTree → List ℕ :=
  fold fun ds => ds.length :: ds.reverse.flatten

/-- The reverse degree word of a node is its outdegree followed by its children's reverse degree
blocks in right-to-left order. -/
@[simp] theorem reverseDegrees_node (ts : List PlaneTree) :
    (node ts).reverseDegrees =
      ts.length :: (ts.map reverseDegrees).reverse.flatten := by
  simp only [reverseDegrees, fold_node, List.length_map]

/-- Reverse-lexicographic degrees agree with ordinary depth-first degrees of the mirrored tree. -/
theorem reverseDegrees_eq_degrees_mirror (t : PlaneTree) :
    t.reverseDegrees = t.mirror.degrees := by
  induction t with
  | node ts ih =>
    rw [reverseDegrees_node, mirror_node, degrees_node]
    simp only [List.length_reverse, List.length_map, List.map_reverse, List.map_map,
      Function.comp_def]
    rw [List.map_congr_left ih]

/-- The reverse degree word has exactly one entry per vertex. -/
@[simp] theorem length_reverseDegrees (t : PlaneTree) :
    t.reverseDegrees.length = t.size := by
  rw [reverseDegrees_eq_degrees_mirror, length_degrees, PlaneTree.size_mirror]

/-- The degree-minus-one coding walk in reverse-lexicographic (right-first depth-first) order.
The root is visited first, followed recursively by the child subtrees from right to left. The
value at `k` is the sum of increments strictly before `k`; `List.take` saturates the path at its
terminal value after the tree's size. -/
def reverseLexWalk (t : PlaneTree) (k : ℕ) : ℤ :=
  ((t.reverseDegrees.map fun d => (d : ℤ) - 1).take k).sum

/-- The reverse-lexicographic walk of a tree is the ordinary Łukasiewicz walk of its mirror at
every index, including the terminal index and indices beyond the tree size. -/
theorem reverseLexWalk_eq_lukasiewicz_mirror (t : PlaneTree) (k : ℕ) :
    t.reverseLexWalk k = t.mirror.lukasiewicz k := by
  have hcast : (t.mirror.degrees : List ℤ) =
      t.mirror.degrees.map (fun d : ℕ => (d : ℤ)) :=
    List.map_eq_flatMap.symm
  rw [reverseLexWalk, reverseDegrees_eq_degrees_mirror, hcast, List.map_map]
  rfl

end BGW.PlaneTree

