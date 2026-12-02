/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree

/-!
# Mirror images of finite plane trees

Mirroring reverses the children at every vertex. This is the shared finite-tree definition;
its contour and weight consequences live in the modules that use those notions.
-/

@[expose] public section

namespace BGW.PlaneTree

/-- **Mirror image** of a plane tree: the children of every vertex in reverse order
(`mirror (node ts) = node (ts.map mirror).reverse`). -/
def mirror : PlaneTree → PlaneTree := fold fun ts => node ts.reverse

/-- Mirroring a node reverses its children after mirroring each child. -/
theorem mirror_node (ts : List PlaneTree) : (node ts).mirror = node (ts.map mirror).reverse := by
  exact fold_node _ ts

/-- The mirror is an involution. -/
theorem mirror_mirror (t : PlaneTree) : t.mirror.mirror = t := by
  induction t with
  | node ts ih =>
    rw [mirror_node, mirror_node]
    simp only [List.map_reverse, List.map_map, List.reverse_reverse]
    congr 1
    exact (List.map_congr_left fun s hs => ih s hs).trans (List.map_id ts)

/-- The mirror preserves the size. -/
theorem size_mirror (t : PlaneTree) : t.mirror.size = t.size := by
  induction t with
  | node ts ih =>
    rw [mirror_node, size_node, size_node]
    simp only [List.map_reverse, List.sum_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun s hs => ih s hs

end BGW.PlaneTree
