/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.GraphMetric
import Mathlib.Data.List.Indexes
import Mathlib.Tactic.Linarith

/-!
# Weighted edge lengths and integral subdivision

Incoming lengths give weighted path sums on address lists. Integral subdivision replaces an edge
of length `n` by a chain of `n` unit edges, inserting `n - 1` unary vertices.
-/

@[expose] public section

open scoped NNReal

namespace BGW

namespace PlaneTree

/-- Positive incoming lengths on the nonroot vertices of a finite plane tree. Lengths at the root
and at absent addresses do not affect the realization. Source: [CurienKortchemskiMarzouk2021] lines
339-341. -/
structure WeightedEdgeLengths (t : PlaneTree) where
  /-- The incoming length assigned to an address. -/
  length : List ℕ → ℝ≥0
  /-- Every present nonroot address has strictly positive incoming length. -/
  length_pos : ∀ u, t.IsVertex u → u ≠ [] → 0 < length u

namespace WeightedEdgeLengths

variable {t : PlaneTree}

/-- All incoming edge lengths are one, including the irrelevant root and absent addresses. Source:
[CurienKortchemskiMarzouk2021] lines 339-341 with every $n_e=1$. -/
def unit (t : PlaneTree) : WeightedEdgeLengths t where
  length := fun _ => 1
  length_pos := fun _ _ _ => zero_lt_one

/-- The weighted depth is the sum of incoming lengths at all nonempty prefixes of an address.
The empty prefix contributes zero. Queries at absent addresses depend on their assigned junk
values; at a present vertex only present prefixes occur. Source: [CurienKortchemskiMarzouk2021]
lines 339-341. -/
def depth (W : WeightedEdgeLengths t) (u : List ℕ) : ℝ :=
  (u.inits.tail.map fun v => (W.length v : ℝ)).sum

/-- The weighted LCA path sum between two addresses. At present vertices this sums the lengths on
the two paths after their longest common prefix; absent-address queries use the depth junk values.
Source: [CurienKortchemskiMarzouk2021] lines 339-341. -/
def pathDist (W : WeightedEdgeLengths t) (u v : List ℕ) : ℝ :=
  W.depth u + W.depth v - 2 * W.depth (lca u v)

end WeightedEdgeLengths

namespace WeightedEdgeSubdivision

open WeightedEdgeLengths

variable {t : PlaneTree}

/-- At unit lengths the weighted address path sum is the graph distance. Source:
[CurienKortchemskiMarzouk2021] line 341 with
every $n_e=1$. -/
theorem weightedPathDist_unitEdgeLengths (t : PlaneTree) (u v : List ℕ) :
    (WeightedEdgeLengths.unit t).pathDist u v = (graphDist u v : ℝ) := by
  have hsum (xs : List (List ℕ)) :
      (xs.map fun v => (((WeightedEdgeLengths.unit t).length v : ℝ≥0) : ℝ)).sum =
        (xs.length : ℝ) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [WeightedEdgeLengths.unit, add_comm]
  have hdepth (w : List ℕ) : (WeightedEdgeLengths.unit t).depth w = (w.length : ℝ) := by
    rw [WeightedEdgeLengths.depth, hsum]
    simp
  simp only [WeightedEdgeLengths.pathDist, hdepth, graphDist]
  have hle : 2 * (lca u v).length ≤ u.length + v.length := by
    have hu := (lca_prefix_left u v).length_le
    have hv := (lca_prefix_right u v).length_le
    omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Put `n` unary nodes above a tree; in particular `chainAbove 0 t = t`. This private helper is
used below with `n - 1`. Source: [CurienKortchemskiMarzouk2021] line 341. -/
private def chainAbove : ℕ → PlaneTree → PlaneTree
  | 0, t => t
  | n + 1, t => node [chainAbove n t]

/-- Replace an edge of positive integral length `n` by a chain of `n` unit edges, recursively in
address order. The fold reads lengths only at present nonroot addresses, never at the root or at
absent addresses. At a present zero, truncated subtraction makes the edge behave like one. -/
@[no_expose] def integralSubdivide (length : List ℕ → ℕ) (t : PlaneTree) : PlaneTree :=
  PlaneTree.fold
    (fun cs u => node (cs.mapIdx fun i f =>
      chainAbove (length (u ++ [i]) - 1) (f (u ++ [i])))) t []

/-- The address of an original vertex in its subdivision: after each child index `i`, append
`length (u ++ [i]) - 1` zeros for the inserted unary vertices. The fold is total on arbitrary
addresses: absent-address queries use the supplied junk length, and a zero length appends no zeros
because subtraction is truncated, matching the one-edge convention of `integralSubdivide`.
Source: [CurienKortchemskiMarzouk2021] line 341. -/
def integralSubdivideOriginalAddress (length : List ℕ → ℕ) (u : List ℕ) : List ℕ :=
  (u.foldl (fun (a : List ℕ × List ℕ) i =>
    (a.1 ++ [i], a.2 ++ [i] ++ List.replicate (length (a.1 ++ [i]) - 1) 0)) ([], [])).2

private theorem size_chainAbove (n : ℕ) (t : PlaneTree) :
    (chainAbove n t).size = n + t.size := by
  induction n with
  | zero => simp [chainAbove]
  | succ n ih => simp [chainAbove, ih, Nat.succ_add]

private theorem fold_integralSubdivide_unit (t : PlaneTree) (u : List ℕ) :
    PlaneTree.fold
      (fun cs u => node (cs.mapIdx fun i f =>
        chainAbove ((fun _ => 1) (u ++ [i]) - 1) (f (u ++ [i])))) t u = t := by
  induction t generalizing u with
  | node ts ih =>
    rw [fold_node]
    apply node_inj.mpr
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hit : i < ts.length := by simpa using hi'
    simp only [List.getElem_mapIdx, List.getElem_map]
    simpa [chainAbove] using ih ts[i] (List.getElem_mem hit) (u ++ [i])


/-- Unit integral lengths leave the original plane tree unchanged. Source:
[CurienKortchemskiMarzouk2021] line 341 with
$n_e=1$. -/
@[simp] theorem integralSubdivide_one (t : PlaneTree) :
    integralSubdivide (fun _ => 1) t = t := by
  exact fold_integralSubdivide_unit t []

private theorem isVertex_cons_of_getElem {ts : List PlaneTree} {i : ℕ} (hi : i < ts.length)
    {u : List ℕ} (hu : ts[i].IsVertex u) : (node ts).IsVertex (i :: u) := by
  obtain ⟨s, hs⟩ := hu
  exact ⟨s, by simp [hi, hs]⟩

private theorem vertices_eq_root_cons_tail (t : PlaneTree) :
    t.vertices = [] :: t.vertices.tail := by
  cases t with
  | node ts => simp

private theorem size_fold_integralSubdivide (length : List ℕ → ℕ) (t : PlaneTree)
    (base : List ℕ)
    (hpos : ∀ u, t.IsVertex u → u ≠ [] → 0 < length (base ++ u)) :
    (PlaneTree.fold
      (fun cs u => node (cs.mapIdx fun i f =>
        chainAbove (length (u ++ [i]) - 1) (f (u ++ [i])))) t base).size =
      1 + (t.vertices.tail.map fun u => length (base ++ u)).sum := by
  induction t generalizing base with
  | node ts ih =>
    rw [fold_node, size_node, vertices_node]
    simp only [List.tail_cons, List.map_flatten, List.sum_flatten]
    apply congrArg (1 + ·)
    apply congrArg List.sum
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hit : i < ts.length := by simpa using hi'
    have hroot : 0 < length (base ++ [i]) := by
      apply hpos [i] (isVertex_cons_of_getElem hit ⟨ts[i], rfl⟩) (by simp)
    have hchild : ∀ u, ts[i].IsVertex u → u ≠ [] →
        0 < length ((base ++ [i]) ++ u) := by
      intro u hu hu0
      simpa only [List.append_assoc, List.singleton_append] using
        hpos (i :: u) (isVertex_cons_of_getElem hit hu) (by simp)
    simp only [List.getElem_map, List.getElem_mapIdx]
    rw [size_chainAbove, ih ts[i] (List.getElem_mem hit) (base ++ [i]) hchild,
      vertices_eq_root_cons_tail]
    simp only [List.tail_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    change length (base ++ [i]) - 1 +
      (1 + (ts[i].vertices.tail.map fun u => length ((base ++ [i]) ++ u)).sum) = _
    simp only [List.append_assoc, List.singleton_append]
    omega


/-- Subdivision adds exactly `n - 1` vertices per original edge. The formula counts all edges
after subdivision: their number is the sum of the integral incoming lengths. This is the tree
analogue of the $\sum_e n_e=c$ rule in [CurienKortchemskiMarzouk2021], lines 339-341. The tail drops
the unique root entry of
`vertices`. -/
theorem size_integralSubdivide (length : List ℕ → ℕ) (t : PlaneTree)
    (hpos : ∀ u, t.IsVertex u → u ≠ [] → 0 < length u) :
    (integralSubdivide length t).size = 1 + (t.vertices.tail.map length).sum := by
  unfold integralSubdivide
  simpa only [List.nil_append] using
    size_fold_integralSubdivide length t [] (by simpa only [List.nil_append] using hpos)

/-! ### Original addresses and the recursive shape of a subdivision -/

private def addrStep (length : List ℕ → ℕ) (a : List ℕ × List ℕ) (i : ℕ) :
    List ℕ × List ℕ :=
  (a.1 ++ [i], a.2 ++ [i] ++ List.replicate (length (a.1 ++ [i]) - 1) 0)

private theorem foldl_addrStep (length : List ℕ → ℕ) (u b acc : List ℕ) :
    u.foldl (addrStep length) (b, acc) =
      (b ++ u, acc ++ (u.foldl (addrStep length) (b, [])).2) := by
  induction u generalizing b acc with
  | nil => simp
  | cons i u ih =>
    simp only [List.foldl_cons, addrStep]
    rw [ih (b ++ [i]) (acc ++ [i] ++ _), ih (b ++ [i]) ([] ++ [i] ++ _)]
    simp

/-- Original addresses below a base address, reading lengths at the base-prefixed addresses. -/
private def origAddrFrom (length : List ℕ → ℕ) (b u : List ℕ) : List ℕ :=
  (u.foldl (addrStep length) (b, [])).2

private theorem origAddrFrom_nil (length : List ℕ → ℕ) (b : List ℕ) :
    origAddrFrom length b [] = [] := rfl

private theorem origAddrFrom_cons (length : List ℕ → ℕ) (b : List ℕ) (i : ℕ) (u : List ℕ) :
    origAddrFrom length b (i :: u) =
      (i :: List.replicate (length (b ++ [i]) - 1) 0) ++ origAddrFrom length (b ++ [i]) u := by
  unfold origAddrFrom
  simp only [List.foldl_cons, addrStep]
  rw [foldl_addrStep length u (b ++ [i]) ([] ++ [i] ++ _)]
  simp

private theorem inits_eq_nil_cons_tail (u : List ℕ) : u.inits = [] :: u.inits.tail := by
  cases u <;> simp [List.inits]

private theorem length_origAddrFrom (length : List ℕ → ℕ) (u b : List ℕ)
    (hpos : ∀ v, v <+: u → v ≠ [] → 0 < length (b ++ v)) :
    (origAddrFrom length b u).length = (u.inits.tail.map fun v => length (b ++ v)).sum := by
  induction u generalizing b with
  | nil => rfl
  | cons i u ih =>
    have hi : 0 < length (b ++ [i]) := hpos [i] (by simp) (by simp)
    have hrest : ∀ v, v <+: u → v ≠ [] → 0 < length ((b ++ [i]) ++ v) := by
      intro v hv hv0
      simpa only [List.append_assoc, List.singleton_append] using
        hpos (i :: v) (List.cons_prefix_cons.mpr ⟨rfl, hv⟩) (by simp)
    rw [origAddrFrom_cons, List.length_append, List.length_cons, List.length_replicate,
      ih (b ++ [i]) hrest, List.inits_cons, List.tail_cons, inits_eq_nil_cons_tail u]
    simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      List.append_assoc, List.singleton_append, List.tail_cons]
    omega

/-- With positive lengths on the nonempty prefixes, the depth of an original address in the
subdivision is the integral path sum of the address. -/
theorem length_integralSubdivideOriginalAddress (length : List ℕ → ℕ) (u : List ℕ)
    (hpos : ∀ v, v <+: u → v ≠ [] → 0 < length v) :
    (integralSubdivideOriginalAddress length u).length = (u.inits.tail.map length).sum := by
  have h := length_origAddrFrom length u [] (by simpa only [List.nil_append] using hpos)
  simp only [List.nil_append] at h
  exact h

private theorem origAddrFrom_base (length : List ℕ → ℕ) (b u : List ℕ) :
    origAddrFrom length b u = origAddrFrom (fun v => length (b ++ v)) [] u := by
  induction u generalizing length b with
  | nil => rfl
  | cons i u ih =>
    rw [origAddrFrom_cons length b, origAddrFrom_cons (fun v => length (b ++ v)) [],
      ih length (b ++ [i]), ih (fun v => length (b ++ v)) ([] ++ [i])]
    simp only [List.nil_append, List.append_assoc]

/-- The original address of the root is the root. -/
theorem integralSubdivideOriginalAddress_nil (length : List ℕ → ℕ) :
    integralSubdivideOriginalAddress length [] = [] := rfl

/-- Below a child `i`, the original address lists `i`, the `length [i] - 1` inserted unary
vertices, and the original address in the child subtree with shifted lengths. -/
theorem integralSubdivideOriginalAddress_cons (length : List ℕ → ℕ) (i : ℕ) (u : List ℕ) :
    integralSubdivideOriginalAddress length (i :: u) =
      (i :: List.replicate (length [i] - 1) 0) ++
        integralSubdivideOriginalAddress (fun v => length (i :: v)) u := by
  change origAddrFrom length [] (i :: u) = _ ++ origAddrFrom (fun v => length (i :: v)) [] u
  rw [origAddrFrom_cons, origAddrFrom_base]
  rfl

/-- One step of the subdivision fold. -/
private def subdivStep (length : List ℕ → ℕ) (cs : List (List ℕ → PlaneTree)) (u : List ℕ) :
    PlaneTree :=
  node (cs.mapIdx fun i f => chainAbove (length (u ++ [i]) - 1) (f (u ++ [i])))

private theorem fold_subdivStep_base (t : PlaneTree) : ∀ (length : List ℕ → ℕ) (b : List ℕ),
    PlaneTree.fold (subdivStep length) t b =
      PlaneTree.fold (subdivStep fun v => length (b ++ v)) t [] := by
  induction t with
  | node ts ih =>
    intro length b
    simp only [fold_node, subdivStep]
    apply node_inj.mpr
    apply List.ext_getElem (by simp)
    intro k h1 h2
    have hk : k < ts.length := by simpa using h1
    simp only [List.getElem_mapIdx, List.getElem_map]
    rw [ih ts[k] (List.getElem_mem hk) length (b ++ [k]),
      ih ts[k] (List.getElem_mem hk) (fun v => length (b ++ v)) ([] ++ [k])]
    simp only [List.nil_append, List.append_assoc]

private theorem chainAbove_eq_iterate (n : ℕ) (s : PlaneTree) :
    chainAbove n s = (fun s => node [s])^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- One level of the subdivision: each child subtree is subdivided with shifted lengths and then
raised by `length [i] - 1` unary vertices. -/
theorem integralSubdivide_node (length : List ℕ → ℕ) (ts : List PlaneTree) :
    integralSubdivide length (node ts) = node (ts.mapIdx fun i s =>
      (fun s => node [s])^[length [i] - 1] (integralSubdivide (fun v => length (i :: v)) s)) := by
  change PlaneTree.fold (subdivStep length) (node ts) [] = _
  rw [fold_node, subdivStep]
  apply node_inj.mpr
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < ts.length := by simpa using h1
  simp only [List.getElem_mapIdx, List.getElem_map, List.nil_append]
  rw [chainAbove_eq_iterate, fold_subdivStep_base ts[k] length [k]]
  rfl

end WeightedEdgeSubdivision

end PlaneTree

end BGW
