/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.BreadthFirst.Basic
public import BGW.Tree.Excursion

/-!
# Decoding breadth-first degree words

The decoder reads a degree word from right to left. Each degree selects the last trees in the
already decoded suffix queue as its ordered children. Successful tree words are exactly the BFS
codes of finite plane trees, and integer decoding accepts precisely skip-free tree excursions.

Provenance: statements and proofs adapted from the critical-trees project (arXiv:2311.06163) at
revision `96b7595`, `CriticalTrees/Tree/BreadthFirstDecode.lean`, retargeted to BGW's `PlaneTree`.
-/

@[expose] public section

namespace BGW.PlaneForest

/-- The first BFS outdegree is the head root's outdegree, followed by the updated queue's
degrees. -/
@[simp] theorem breadthFirstDegrees_cons (t : PlaneTree) (ts : PlaneForest) :
    breadthFirstDegrees (t :: ts) = t.rootDegree :: breadthFirstDegrees (ts ++ t.children) := by
  simp [breadthFirstDegrees]

/-- Decode a FIFO degree word from right to left, rejecting a request for more children than the
decoded suffix queue contains; the last `d` suffix trees become the new root's ordered children. -/
def ofBreadthFirstDegrees? : List ℕ → Option PlaneForest
  | [] => some []
  | d :: ds => (ofBreadthFirstDegrees? ds).bind fun ts =>
      if d ≤ ts.length then
        some (PlaneTree.node (ts.drop (ts.length - d)) :: ts.take (ts.length - d))
      else none

/-- The empty degree word decodes to the empty forest. -/
@[simp] theorem ofBreadthFirstDegrees?_nil : ofBreadthFirstDegrees? [] = some [] := rfl

/-- The nonempty decoder equation exposes the suffix parse and the queue-length guard. -/
theorem ofBreadthFirstDegrees?_cons (d : ℕ) (ds : List ℕ) :
    ofBreadthFirstDegrees? (d :: ds) = (ofBreadthFirstDegrees? ds).bind (fun ts =>
      if d ≤ ts.length then
        some (PlaneTree.node (ts.drop (ts.length - d)) :: ts.take (ts.length - d))
      else none) := rfl

/-- Parsing the actual BFS degree word reconstructs the original ordered queue. -/
@[simp] theorem ofBreadthFirstDegrees?_breadthFirstDegrees (ts : PlaneForest) :
    ofBreadthFirstDegrees? (breadthFirstDegrees ts) = some ts := by
  induction ts using breadthFirst.induct with
  | case1 => simp [breadthFirstDegrees]
  | case2 t ts ih =>
    rw [queueStep_cons] at ih
    rw [breadthFirstDegrees_cons, ofBreadthFirstDegrees?_cons, ih, Option.bind_some]
    have hd : t.rootDegree ≤ (ts ++ t.children).length := by
      simp [PlaneTree.rootDegree]
    rw [ite_eq_left hd]
    congr 1
    have hlen : (ts ++ t.children).length - t.rootDegree = ts.length := by
      simp [PlaneTree.rootDegree]
    rw [hlen, List.drop_append_of_le_length (Nat.le_refl _), List.take_append_of_le_length
      (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _), List.take_of_length_le
      (Nat.le_refl _), List.nil_append, PlaneTree.node_children]

/-- A successful reverse parse reproduces exactly the input FIFO degree word. -/
theorem breadthFirstDegrees_of_ofBreadthFirstDegrees?_eq_some
    {ds : List ℕ} {ts : PlaneForest} (h : ofBreadthFirstDegrees? ds = some ts) :
    breadthFirstDegrees ts = ds := by
  induction ds generalizing ts with
  | nil =>
    have ht : ts = [] := by simpa using h.symm
    simp [ht, breadthFirstDegrees]
  | cons d ds ih =>
    rw [ofBreadthFirstDegrees?_cons, Option.bind_eq_some_iff] at h
    obtain ⟨ss, hs, h⟩ := h
    split at h
    next hd =>
      have ht : PlaneTree.node (ss.drop (ss.length - d)) :: ss.take (ss.length - d) = ts := by
        simpa using h
      rw [← ht, breadthFirstDegrees_cons, PlaneTree.children_node, PlaneTree.rootDegree_node,
        List.take_append_drop, ih hs]
      simp only [List.length_drop, List.cons.injEq]
      exact ⟨Nat.sub_sub_self hd, trivial⟩
    next => simp at h

/-- Successful forest decoding is equivalent to being the exact BFS degree word of the decoded
forest. -/
theorem ofBreadthFirstDegrees?_eq_some_iff {ds : List ℕ} {ts : PlaneForest} :
    ofBreadthFirstDegrees? ds = some ts ↔ breadthFirstDegrees ts = ds := by
  constructor
  · exact breadthFirstDegrees_of_ofBreadthFirstDegrees?_eq_some
  · intro h
    rw [← h, ofBreadthFirstDegrees?_breadthFirstDegrees]

/-- BFS degree words determine ordered forests. -/
theorem breadthFirstDegrees_injective : Function.Injective breadthFirstDegrees := by
  intro ts ss h
  have he := congrArg ofBreadthFirstDegrees? h
  rw [ofBreadthFirstDegrees?_breadthFirstDegrees,
    ofBreadthFirstDegrees?_breadthFirstDegrees] at he
  exact Option.some.inj he

-- Keep this helper local so light BFS code does not depend on `WordStatistics.DeleteMaximum`.
private theorem sum_degree_increments (ds : List ℕ) :
    (ds.map (fun (d : ℕ) => (d : ℤ) - 1)).sum = (ds.sum : ℤ) - (ds.length : ℤ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]
    omega

/-- Forest root count is the deficit between BFS word length and total outdegree. -/
theorem length_add_sum_breadthFirstDegrees (ts : PlaneForest) :
    ts.length + (breadthFirstDegrees ts).sum = (breadthFirstDegrees ts).length := by
  have h := sum_breadthFirstIncrements ts
  rw [breadthFirstIncrements, sum_degree_increments] at h
  have hl := length_breadthFirstDegrees ts
  omega

/-- Every successfully decoded word satisfies the same root-count/degree-sum identity. -/
theorem length_add_sum_of_ofBreadthFirstDegrees?_eq_some {ds : List ℕ} {ts : PlaneForest}
    (h : ofBreadthFirstDegrees? ds = some ts) : ts.length + ds.sum = ds.length := by
  rw [← breadthFirstDegrees_of_ofBreadthFirstDegrees?_eq_some h]
  exact length_add_sum_breadthFirstDegrees ts

end BGW.PlaneForest

namespace BGW.PlaneTree

/-- Decode exactly one BFS tree, rejecting valid forest words whose root count is not one. -/
def ofBreadthFirstDegrees? (ds : List ℕ) : Option PlaneTree :=
  match PlaneForest.ofBreadthFirstDegrees? ds with
  | some [t] => some t
  | _ => none

/-- Successful tree decoding is precisely successful forest decoding with singleton output. -/
theorem ofBreadthFirstDegrees?_eq_some_iff_forest {ds : List ℕ} {t : PlaneTree} :
    ofBreadthFirstDegrees? ds = some t ↔
      PlaneForest.ofBreadthFirstDegrees? ds = some [t] := by
  cases h : PlaneForest.ofBreadthFirstDegrees? ds with
  | none => simp [ofBreadthFirstDegrees?, h]
  | some ts =>
    cases ts with
    | nil => simp [ofBreadthFirstDegrees?, h]
    | cons s ts => cases ts <;> simp [ofBreadthFirstDegrees?, h]

/-- Successful tree decoding is equivalent to equality with the tree's singleton-queue BFS degree
word. -/
theorem ofBreadthFirstDegrees?_eq_some_iff {ds : List ℕ} {t : PlaneTree} :
    ofBreadthFirstDegrees? ds = some t ↔ PlaneForest.breadthFirstDegrees [t] = ds := by
  rw [ofBreadthFirstDegrees?_eq_some_iff_forest, PlaneForest.ofBreadthFirstDegrees?_eq_some_iff]

/-- Decoding a tree's BFS degree word recovers that tree. -/
@[simp] theorem ofBreadthFirstDegrees?_breadthFirstDegrees (t : PlaneTree) :
    ofBreadthFirstDegrees? (PlaneForest.breadthFirstDegrees [t]) = some t :=
  ofBreadthFirstDegrees?_eq_some_iff.mpr rfl

/-- Singleton-queue BFS degree words determine plane trees. -/
theorem breadthFirstDegrees_injective :
    Function.Injective (fun t : PlaneTree => PlaneForest.breadthFirstDegrees [t]) := by
  intro s t h
  have he := congrArg ofBreadthFirstDegrees? h
  rw [ofBreadthFirstDegrees?_breadthFirstDegrees,
    ofBreadthFirstDegrees?_breadthFirstDegrees] at he
  exact Option.some.inj he

/-- Decode integer BFS increments only after checking the skip-free lower bound `-1`, converting
`x` to the outdegree `(x+1).toNat`. -/
def ofBreadthFirstIncrements? (xs : List ℤ) : Option PlaneTree :=
  if ∀ x ∈ xs, -1 ≤ x then
    ofBreadthFirstDegrees? (xs.map (fun (x : ℤ) => (x + 1).toNat))
  else none

/-- The actual BFS encoder produces a skip-free tree excursion with total sum `-1` and nonnegative
strict prefixes. -/
theorem isTreeExcursion_breadthFirstIncrements (t : PlaneTree) :
    IsTreeExcursion (PlaneForest.breadthFirstIncrements [t]) := by
  refine ⟨fun _ hx => PlaneForest.neg_one_le_breadthFirstIncrement hx,
    sum_breadthFirstIncrements t, ?_⟩
  intro i hi
  rw [length_breadthFirstIncrements_singleton] at hi
  exact sum_take_breadthFirstIncrements_nonneg t hi

private theorem map_toNat_add_one_increments (t : PlaneTree) :
    (PlaneForest.breadthFirstIncrements [t]).map (fun (x : ℤ) => (x + 1).toNat) =
      PlaneForest.breadthFirstDegrees [t] := by
  simp only [PlaneForest.breadthFirstIncrements, List.map_map, Function.comp_def,
    Int.sub_add_cancel, Int.toNat_natCast]
  exact List.map_id _

private theorem map_degree_increments (xs : List ℤ) (h : ∀ x ∈ xs, -1 ≤ x) :
    (xs.map (fun (x : ℤ) => (x + 1).toNat)).map (fun (d : ℕ) => (d : ℤ) - 1) = xs := by
  rw [List.map_map]
  change xs.map (fun (x : ℤ) => ((x + 1).toNat : ℤ) - 1) = xs
  calc
    _ = xs.map (fun (x : ℤ) => x) := by
      apply List.map_congr_left
      intro x hx
      have hx' : 0 ≤ x + 1 := by have := h x hx; omega
      rw [Int.toNat_of_nonneg hx']
      omega
    _ = xs := List.map_id xs

/-- Decoding a tree's BFS increment word recovers that tree. -/
@[simp] theorem ofBreadthFirstIncrements?_breadthFirstIncrements (t : PlaneTree) :
    ofBreadthFirstIncrements? (PlaneForest.breadthFirstIncrements [t]) = some t := by
  rw [ofBreadthFirstIncrements?, ite_eq_left
    (fun _ hx => PlaneForest.neg_one_le_breadthFirstIncrement hx), map_toNat_add_one_increments,
    ofBreadthFirstDegrees?_breadthFirstDegrees]

/-- A successful integer BFS parse reproduces the entire input increment word. -/
theorem breadthFirstIncrements_of_ofBreadthFirstIncrements?_eq_some
    {xs : List ℤ} {t : PlaneTree} (h : ofBreadthFirstIncrements? xs = some t) :
    PlaneForest.breadthFirstIncrements [t] = xs := by
  by_cases hb : ∀ x ∈ xs, -1 ≤ x
  · rw [ofBreadthFirstIncrements?, ite_eq_left hb] at h
    have hd := ofBreadthFirstDegrees?_eq_some_iff.mp h
    rw [PlaneForest.breadthFirstIncrements, hd]
    exact map_degree_increments xs hb
  · simp [ofBreadthFirstIncrements?, hb] at h

/-- Successful integer decoding is equivalent to being the exact BFS increment word of the decoded
tree. -/
theorem ofBreadthFirstIncrements?_eq_some_iff {xs : List ℤ} {t : PlaneTree} :
    ofBreadthFirstIncrements? xs = some t ↔ PlaneForest.breadthFirstIncrements [t] = xs := by
  constructor
  · exact breadthFirstIncrements_of_ofBreadthFirstIncrements?_eq_some
  · intro h
    rw [← h, ofBreadthFirstIncrements?_breadthFirstIncrements]

/-- BFS increment words determine plane trees. -/
theorem breadthFirstIncrements_injective :
    Function.Injective (fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) := by
  intro s t h
  have he := congrArg ofBreadthFirstIncrements? h
  rw [ofBreadthFirstIncrements?_breadthFirstIncrements,
    ofBreadthFirstIncrements?_breadthFirstIncrements] at he
  exact Option.some.inj he

private def GoodSuffix (ds : List ℕ) : Prop :=
  ∀ i < ds.length, (ds.drop i).sum < (ds.drop i).length

private theorem exists_ofDegrees?_eq_some_of_goodSuffix (ds : List ℕ) :
    GoodSuffix ds → ∃ ts, PlaneForest.ofBreadthFirstDegrees? ds = some ts := by
  induction ds with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons d ds ih =>
    intro h
    have ht : GoodSuffix ds := by
      intro i hi
      simpa only [List.drop_succ_cons] using h (i + 1) (by simpa using Nat.succ_lt_succ hi)
    obtain ⟨ts, hts⟩ := ih ht
    have hcount := PlaneForest.length_add_sum_of_ofBreadthFirstDegrees?_eq_some hts
    have hzero : d + ds.sum < ds.length + 1 := by
      simpa only [List.drop_zero, List.sum_cons, List.length_cons] using h 0 (by simp)
    have hd : d ≤ ts.length := by omega
    refine ⟨node (ts.drop (ts.length - d)) :: ts.take (ts.length - d), ?_⟩
    rw [PlaneForest.ofBreadthFirstDegrees?_cons, hts, Option.bind_some, ite_eq_left hd]

private theorem sum_map_toNat_add_one (xs : List ℤ) :
    (∀ x ∈ xs, -1 ≤ x) →
    ((xs.map (fun (x : ℤ) => (x + 1).toNat)).sum : ℤ) = xs.sum + (xs.length : ℤ) := by
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    have hx : 0 ≤ x + 1 := by have := h x (by simp); omega
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.toNat_of_nonneg hx]
    omega

private theorem goodSuffix_of_isTreeExcursion {xs : List ℤ} (h : IsTreeExcursion xs) :
    GoodSuffix (xs.map (fun (x : ℤ) => (x + 1).toNat)) := by
  intro i hi
  have hi' : i < xs.length := by simpa only [List.length_map] using hi
  have hp := h.2.2 i hi'
  have hsplit := List.sum_take_add_sum_drop xs i
  have htotal := h.2.1
  have hsuffix : (xs.drop i).sum ≤ -1 := by omega
  have hcast := sum_map_toNat_add_one (xs.drop i)
    (fun x hx => h.1 x (List.mem_of_mem_drop hx))
  simp only [← List.map_drop, List.length_map]
  omega

/-- Every existing BGW tree excursion has a successful BFS decoding. -/
theorem exists_ofBreadthFirstIncrements?_eq_some (xs : List ℤ) (h : IsTreeExcursion xs) :
    ∃ t, ofBreadthFirstIncrements? xs = some t := by
  let ds := xs.map (fun (x : ℤ) => (x + 1).toNat)
  obtain ⟨ts, hts⟩ := exists_ofDegrees?_eq_some_of_goodSuffix ds
    (goodSuffix_of_isTreeExcursion h)
  have hcount := PlaneForest.length_add_sum_of_ofBreadthFirstDegrees?_eq_some hts
  have hsum := sum_map_toNat_add_one xs h.1
  change (ds.sum : ℤ) = xs.sum + (xs.length : ℤ) at hsum
  have hlen : ds.length = xs.length := by simp [ds]
  have htotal := h.2.1
  have hsingle : ts.length = 1 := by omega
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hsingle
  refine ⟨t, ?_⟩
  rw [ofBreadthFirstIncrements?, ite_eq_left h.1]
  exact ofBreadthFirstDegrees?_eq_some_iff_forest.mpr hts

/-- BFS coding is an exact unique representation: a word is a tree excursion precisely when it is
the BFS increment word of exactly one plane tree. -/
theorem isTreeExcursion_iff_existsUnique_breadthFirst (xs : List ℤ) :
    IsTreeExcursion xs ↔ ∃! t : PlaneTree, PlaneForest.breadthFirstIncrements [t] = xs := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_ofBreadthFirstIncrements?_eq_some xs h
    have hcode := breadthFirstIncrements_of_ofBreadthFirstIncrements?_eq_some ht
    refine ⟨t, hcode, ?_⟩
    intro s hs
    exact breadthFirstIncrements_injective (hs.trans hcode.symm)
  · rintro ⟨t, ht, _⟩
    rw [← ht]
    exact isTreeExcursion_breadthFirstIncrements t

end BGW.PlaneTree
