/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Width
public import BGW.Tree.BreadthFirst.Basic
public import BGW.Tree.BreadthFirst.Decode
public import BGW.Tree.BreadthFirst.Weight
public import BGW.Tree.GraphMetric

/-!
# Narrow consumer for breadth-first tree coding

Concrete hand checks cover width, the queue-offset correction, BFS versus DFS degree order, and
successful and rejected decoding. The final example checks the graph-distance cast interface.
-/

@[expose] public section

namespace BGW.PlaneTree

/-- The leaf has maximum BFS walk zero and satisfies the bound. -/
example : leaf.maxBreadthFirstWalk = 0 ∧ leaf.treeWidth ≤ leaf.maxBreadthFirstWalk + 1 := by
  exact ⟨maxBreadthFirstWalk_leaf, treeWidth_le_maxBreadthFirstWalk_add_one leaf⟩

/-- A two-vertex chain has width one. -/
example : (node [leaf]).treeWidth = 1 := by
  simp [treeWidth, treeHeight_eq_vertices_sup]
  decide

/-- The root with two leaf children attains the sharp bound. -/
example :
    (node [leaf, leaf]).maxBreadthFirstWalk = 1 ∧ (node [leaf, leaf]).treeWidth = 2 := by
  constructor
  · decide
  · simp [treeWidth, treeHeight_eq_vertices_sup]
    decide

/-- The six-vertex example has distinct BFS and DFS degree words. -/
example :
    PlaneForest.breadthFirstDegrees [node [node [leaf], node [leaf, leaf]]] = [2, 1, 2, 0, 0, 0] ∧
      (node [node [leaf], node [leaf, leaf]]).degrees = [2, 1, 0, 2, 0, 0] := by
  constructor
  · simp [PlaneForest.breadthFirstDegrees, leaf]
  · simp [leaf]

/-- The BFS degree word decodes to the specified six-vertex tree. -/
example :
    PlaneTree.ofBreadthFirstDegrees? [2, 1, 2, 0, 0, 0] =
      some (node [node [leaf], node [leaf, leaf]]) := by
  rfl

/-- A strictly positive degree word without leaves is rejected. -/
example : PlaneTree.ofBreadthFirstDegrees? [1] = none := by
  rfl

/-- A two-root forest degree word is not accepted as a single tree. -/
example : PlaneTree.ofBreadthFirstDegrees? [0, 0] = none := by
  rfl

/-- The two child addresses of a binary root are at graph distance two. -/
example :
    ((vertexGraph (node [leaf, leaf])).dist
      (⟨[0], (mem_vertices_iff _ _).1 (by decide)⟩ :
        (node [leaf, leaf]).Vertex)
      (⟨[1], (mem_vertices_iff _ _).1 (by decide)⟩ :
        (node [leaf, leaf]).Vertex) : ℝ) = 2 := by
  exact (vertexGraph_dist_cast _ _ _).trans (by
    change (graphDist [0] [1] : ℝ) = 2
    norm_num [graphDist, lca])

/-- Graph distance casts to the pre-existing metric on vertex addresses. -/
example (t : PlaneTree) (u v : t.Vertex) :
    ((vertexGraph t).dist u v : ℝ) = dist u v := by
  exact vertexGraph_dist_cast t u v

end BGW.PlaneTree
