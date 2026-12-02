/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.Basic

/-!
# The direct Janson–Stefánsson collapse

Transformed odd siblings form a last-child chain ending in the transformed old even vertex.
The inverse splits this chain at its marks: its last root child carries the remaining chain, and
its initial children reconstruct an odd vertex. Both maps preserve the total number of vertices.
-/

@[expose] public section

namespace BGW.Multitype.TwoType

/-- Append a tree as the final child of the root, preserving all preceding root children. -/
def appendLastChild (t c : BGW.PlaneTree) : BGW.PlaneTree :=
  BGW.PlaneTree.node (t.children ++ [c])

/-- Turn transformed odd siblings into the JS last-child chain, ending at the transformed old even
vertex, which is a leaf. The empty chain is the singleton even tree. -/
def jsChain : List BGW.PlaneTree → BGW.PlaneTree
  | [] => BGW.PlaneTree.leaf
  | t :: ts => appendLastChild t (jsChain ts)

/-- Simultaneously collapse a tree under the even-root and odd-root conventions. In the even
component, transformed odd children form `jsChain`; in the odd component, transformed even
children become the root children. -/
def jsCollapsePair : BGW.PlaneTree → BGW.PlaneTree × BGW.PlaneTree :=
  BGW.PlaneTree.fold fun rs =>
    (jsChain (rs.map Prod.snd), BGW.PlaneTree.node (rs.map Prod.fst))

/-- The direct JS collapse of an even-rooted alternating tree. -/
def jsCollapseEven (t : BGW.PlaneTree) : BGW.PlaneTree := (jsCollapsePair t).1

/-- The odd-root component of the simultaneous JS collapse. -/
def jsCollapseOdd (t : BGW.PlaneTree) : BGW.PlaneTree := (jsCollapsePair t).2

/-- Simultaneous inverse transformation. At a non-leaf output root, `dropLast` removes the chain
mark and the initial children reconstruct the odd vertex's even children; the even component
prepends this reconstructed odd vertex to the odd-child list recursively recovered from the last
child. A leaf is the terminal even singleton. -/
def jsExpandPair : BGW.PlaneTree → BGW.PlaneTree × BGW.PlaneTree :=
  BGW.PlaneTree.fold fun rs =>
    let o := BGW.PlaneTree.node (rs.dropLast.map Prod.fst)
    ((match rs.getLast? with
      | none => BGW.PlaneTree.leaf
      | some r => BGW.PlaneTree.node (o :: r.1.children)), o)

/-- The explicit inverse of `jsCollapseEven`, using last children as chain markers. -/
def jsExpandEven (t : BGW.PlaneTree) : BGW.PlaneTree := (jsExpandPair t).1

/-- At a node, the even collapse chains the odd-collapsed children. -/
@[simp] theorem jsCollapseEven_node (ts : List BGW.PlaneTree) :
    jsCollapseEven (BGW.PlaneTree.node ts) = jsChain (ts.map jsCollapseOdd) := by
  change (jsCollapsePair (BGW.PlaneTree.node ts)).1 = _
  rw [jsCollapsePair, BGW.PlaneTree.fold_node]
  dsimp only
  rw [List.map_map]
  change jsChain (ts.map (fun s => (jsCollapsePair s).2)) = _
  exact congrArg jsChain (List.map_congr_left fun _ _ => rfl)

/-- At a node, the odd collapse retains the even-collapsed children as root children. -/
@[simp] theorem jsCollapseOdd_node (ts : List BGW.PlaneTree) :
    jsCollapseOdd (BGW.PlaneTree.node ts) =
      BGW.PlaneTree.node (ts.map jsCollapseEven) := by
  change (jsCollapsePair (BGW.PlaneTree.node ts)).2 = _
  rw [jsCollapsePair, BGW.PlaneTree.fold_node]
  dsimp only
  rw [List.map_map]
  change BGW.PlaneTree.node (ts.map (fun s => (jsCollapsePair s).1)) = _
  exact congrArg BGW.PlaneTree.node (List.map_congr_left fun _ _ => rfl)

private theorem jsCollapseEven_eq_chain_children (t : BGW.PlaneTree) :
    jsCollapseEven t = jsChain (t.children.map jsCollapseOdd) := by
  rw [← BGW.PlaneTree.node_children t, jsCollapseEven_node, BGW.PlaneTree.children_node]

@[simp] private theorem size_appendLastChild (t c : BGW.PlaneTree) :
    (appendLastChild t c).size = t.size + c.size := by
  rw [appendLastChild, BGW.PlaneTree.size_node, List.map_append, List.sum_append]
  simp only [List.map_singleton, List.sum_singleton]
  have ht := BGW.PlaneTree.size_node t.children
  rw [BGW.PlaneTree.node_children] at ht
  omega

private theorem size_jsChain (ts : List BGW.PlaneTree) :
    (jsChain ts).size = 1 + (ts.map BGW.PlaneTree.size).sum := by
  induction ts with
  | nil => simp [jsChain, BGW.PlaneTree.leaf]
  | cons t ts ih =>
    rw [jsChain, size_appendLastChild, ih]
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem size_jsCollapsePair (t : BGW.PlaneTree) :
    (jsCollapseEven t).size = t.size ∧ (jsCollapseOdd t).size = t.size := by
  induction t with
  | node ts ih =>
    constructor
    · rw [jsCollapseEven_node, size_jsChain, BGW.PlaneTree.size_node, List.map_map]
      apply congrArg (1 + ·)
      exact congrArg List.sum (List.map_congr_left fun s hs => (ih s hs).2)
    · rw [jsCollapseOdd_node, BGW.PlaneTree.size_node, BGW.PlaneTree.size_node, List.map_map]
      apply congrArg (1 + ·)
      exact congrArg List.sum (List.map_congr_left fun s hs => (ih s hs).1)

private theorem jsExpandEven_concat (ts : List BGW.PlaneTree) (t : BGW.PlaneTree) :
    jsExpandEven (BGW.PlaneTree.node (ts ++ [t])) =
      BGW.PlaneTree.node
        (BGW.PlaneTree.node (ts.map jsExpandEven) :: (jsExpandEven t).children) := by
  simp [jsExpandEven, jsExpandPair, List.map_map, Function.comp_def]

private theorem jsExpandEven_appendLastChild_collapseOdd (s u : BGW.PlaneTree)
    (h : ∀ x ∈ s.children, jsExpandEven (jsCollapseEven x) = x) :
    jsExpandEven (appendLastChild (jsCollapseOdd s) u) =
      BGW.PlaneTree.node (s :: (jsExpandEven u).children) := by
  rw [← BGW.PlaneTree.node_children s, jsCollapseOdd_node, appendLastChild,
    BGW.PlaneTree.children_node, jsExpandEven_concat, List.map_map]
  have hmap : (s.children.map fun x => jsExpandEven (jsCollapseEven x)) = s.children := by
    simpa using (List.map_congr_left (g := id) fun x hx => h x hx)
  change BGW.PlaneTree.node (BGW.PlaneTree.node
    (s.children.map fun x => jsExpandEven (jsCollapseEven x)) :: (jsExpandEven u).children) = _
  rw [hmap, BGW.PlaneTree.node_children]

private theorem jsExpandEven_jsChain_map_collapseOdd (ts : List BGW.PlaneTree)
    (h : ∀ s ∈ ts, ∀ x ∈ s.children, jsExpandEven (jsCollapseEven x) = x) :
    jsExpandEven (jsChain (ts.map jsCollapseOdd)) = BGW.PlaneTree.node ts := by
  induction ts with
  | nil => simp [jsChain, BGW.PlaneTree.leaf, jsExpandEven, jsExpandPair]
  | cons s ts ih =>
    rw [List.map_cons, jsChain, jsExpandEven_appendLastChild_collapseOdd s _ (h s (by simp))]
    have htail : jsExpandEven (jsChain (ts.map jsCollapseOdd)) = BGW.PlaneTree.node ts := by
      apply ih
      intro u hu
      exact h u (by simp [hu])
    rw [htail, BGW.PlaneTree.children_node]

private theorem jsExpandEven_jsCollapseEven_with_children (t : BGW.PlaneTree) :
    jsExpandEven (jsCollapseEven t) = t ∧
      ∀ s ∈ t.children, jsExpandEven (jsCollapseEven s) = s := by
  induction t with
  | node ts ih =>
    refine ⟨?_, fun s hs => (ih s (by simpa using hs)).1⟩
    rw [jsCollapseEven_node]
    apply jsExpandEven_jsChain_map_collapseOdd
    intro s hs
    exact (ih s (by simpa using hs)).2

/-- Expanding a collapsed even-rooted tree recovers the original plane tree. -/
@[simp] theorem jsExpandEven_jsCollapseEven (t : BGW.PlaneTree) :
    jsExpandEven (jsCollapseEven t) = t := by
  exact (jsExpandEven_jsCollapseEven_with_children t).1

/-- Collapsing any expanded plane tree recovers that plane tree, so the direct JS map is onto the
full one-type tree space. -/
@[simp] theorem jsCollapseEven_jsExpandEven (t : BGW.PlaneTree) :
    jsCollapseEven (jsExpandEven t) = t := by
  induction t with
  | node ts ih =>
    induction ts using List.reverseRecOn with
    | nil => simp [jsExpandEven, jsExpandPair, jsCollapseEven, jsCollapsePair,
        BGW.PlaneTree.leaf, jsChain]
    | append_singleton ts s _ =>
      rw [jsExpandEven_concat, jsCollapseEven_node, List.map_cons, jsChain]
      have hmap : ts.map (fun u => jsCollapseEven (jsExpandEven u)) = ts := by
        simpa using (List.map_congr_left (g := id) fun u hu => ih u (by simp [hu]))
      rw [jsCollapseOdd_node, List.map_map]
      change appendLastChild (BGW.PlaneTree.node
        (ts.map fun u => jsCollapseEven (jsExpandEven u))) _ = _
      rw [hmap, ← jsCollapseEven_eq_chain_children, ih s (by simp), appendLastChild]
      simp [BGW.PlaneTree.children_node]

/-- The direct JS collapse preserves the total number of vertices. -/
@[simp] theorem size_jsCollapseEven (t : BGW.PlaneTree) :
    (jsCollapseEven t).size = t.size := by
  exact (size_jsCollapsePair t).1

/-- The explicit JS inverse preserves the total number of vertices. -/
@[simp] theorem size_jsExpandEven (t : BGW.PlaneTree) :
    (jsExpandEven t).size = t.size := by
  calc
    (jsExpandEven t).size = (jsCollapseEven (jsExpandEven t)).size :=
      (size_jsCollapseEven (jsExpandEven t)).symm
    _ = t.size := congrArg BGW.PlaneTree.size (jsCollapseEven_jsExpandEven t)

/-- Fixed-size even-rooted alternating trees are equivalent to one-type plane trees by the direct
collapse and its explicit inverse. -/
noncomputable def jsCollapseSizeEquiv (n : ℕ) :
    SizeCell .even n ≃ {t : BGW.PlaneTree // t.size = n} where
  toFun t := ⟨jsCollapseEven t.1.tree, by
    rw [size_jsCollapseEven]
    exact t.2.2⟩
  invFun t := ⟨⟨jsExpandEven t.1, .even⟩, rfl, by
    change (jsExpandEven t.1).size = n
    rw [size_jsExpandEven]
    exact t.2⟩
  left_inv t := by
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact jsExpandEven_jsCollapseEven t.1.tree
    · exact t.2.1.symm
  right_inv t := by
    apply Subtype.ext
    exact jsCollapseEven_jsExpandEven t.1

/-- The size-cell equivalence applies the direct collapse to the underlying plane tree. -/
@[simp] theorem jsCollapseSizeEquiv_apply (n : ℕ) (t : SizeCell .even n) :
    ((jsCollapseSizeEquiv n t : {t : BGW.PlaneTree // t.size = n}) : BGW.PlaneTree) =
      jsCollapseEven t.1.tree := by
  rfl

/-- The even singleton is fixed by the JS collapse. -/
@[simp] theorem jsCollapseEven_leaf :
    jsCollapseEven BGW.PlaneTree.leaf = BGW.PlaneTree.leaf := by
  simp [BGW.PlaneTree.leaf, jsChain]

/-- The even root with two odd leaves collapses to the path of length two, with the old even root
as the terminal leaf. -/
theorem jsCollapseEven_twoOddLeaves :
    jsCollapseEven (BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]) =
      BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]] := by
  simp [BGW.PlaneTree.leaf, jsChain, appendLastChild]

end BGW.Multitype.TwoType
