/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
import BGW.Tree.FirstPassage
import BGW.Tree.FringeWalk

/-!
Finite-word decoding for the attached-prefix independence proof. `attachedDecodeGood` is only
its terminal-sum criterion; for increments at least `-1`, it guarantees a complete tree prefix.
Below-`-1` increments truncate to degree zero, capacity is clamped, failed parses return the
empty forest, and unavailable slots decode to `none`.
-/

public section

namespace BGW.LocallyFinite.NongenericAttachedIndependence

open scoped Classical BigOperators
open BGW.Probability.WordStatistics

/-- Decode a degree word into its first `k` complete tree components, with `[]` on failure. -/
private noncomputable def forestPrefixDecodeDegrees (ds : List ℕ) (k : ℕ) : PlaneForest :=
  if h : ∃ ts : PlaneForest, ts.length = k ∧ PlaneForest.degrees ts <+: ds then
    Classical.choose h
  else []

/-- Convert an increment word to degrees and parse a prefix; increments below `-1` clamp to `0`. -/
private noncomputable def forestPrefixDecode {m : ℕ} (z : Fin m → ℤ) (k : ℕ) :
    PlaneForest :=
  forestPrefixDecodeDegrees (List.ofFn fun j => (z j + 1).toNat) k

/-- The number of child roots recorded by a deleted increment word, clamped at zero. -/
private noncomputable def residualCapacity {m : ℕ} (z : Fin m → ℤ) : ℕ :=
  (-(List.ofFn z).sum).toNat

/-- Terminal-sum criterion for decoding. For increments at least `-1`, it implies a complete
`k`-tree first-passage prefix. The word `[-1, 1]` has a complete one-tree prefix but fails it. -/
def attachedDecodeGood {m : ℕ} (k : ℕ) (z : Fin m → ℤ) : Prop :=
  (List.ofFn z).sum ≤ -(k : ℤ)

/-- Decode explicit attached-tree slots. The requested count is clamped by residual capacity;
a failed parse returns no trees, and absent or unsearched positions decode to `none`. -/
noncomputable def attachedPrefixDecode {m : ℕ} (k : ℕ) (z : Fin m → ℤ) :
    Fin k → Option PlaneTree :=
  let r := min k (residualCapacity z)
  let ts := forestPrefixDecode z r
  fun j => if hj : j.val < r ∧ j.val < ts.length then some ts[j.val] else none

private theorem degrees_length (ts : PlaneForest) :
    (PlaneForest.degrees ts).length = PlaneForest.size ts := by
  simp only [PlaneForest.degrees, PlaneForest.size, List.length_flatten, List.map_map,
    Function.comp_def, PlaneTree.length_degrees]

private theorem degrees_increments (ts : PlaneForest) :
    (PlaneForest.degrees ts).map (fun d : ℕ => (d : ℤ) - 1) =
      PlaneForest.increments ts := by
  unfold PlaneForest.degrees PlaneForest.increments
  rw [List.map_flatten]
  simp only [List.map_map, Function.comp_def]
  rfl

private theorem forest_wordDegrees_increments (ts : PlaneForest) :
    (PlaneForest.increments ts).map (fun a => (a + 1).toNat) = PlaneForest.degrees ts := by
  rw [← degrees_increments, List.map_map]
  simp only [Function.comp_def, Int.sub_add_cancel, Int.toNat_natCast]
  exact List.map_id _

private theorem forestCode_increments (ts : PlaneForest) :
    IsForestCode ts.length (PlaneForest.increments ts) := by
  by_cases hk : ts.length = 0
  · have ht : ts = [] := List.length_eq_zero_iff.mp hk
    subst ts
    refine ⟨?_, ?_, ?_⟩
    · simp [PlaneForest.increments]
    · simpa using PlaneForest.sum_increments ([] : PlaneForest)
    · simp [PlaneForest.increments]
  · apply (PlaneForest.isForestCode_iff_existsUnique (Nat.pos_of_ne_zero hk)
      (PlaneForest.increments ts)).2
    refine ⟨ts, ⟨rfl, rfl⟩, ?_⟩
    intro ss hss
    exact PlaneForest.increments_injective hss.2

private theorem degrees_prefix_unique {ds : List ℕ} {k : ℕ} {ts ss : PlaneForest}
    (ht : ts.length = k) (hs : ss.length = k) (htd : PlaneForest.degrees ts <+: ds)
    (hsd : PlaneForest.degrees ss <+: ds) : ts = ss := by
  obtain ⟨a, ha⟩ := htd
  obtain ⟨b, hb⟩ := hsd
  let x := ds.map (fun d : ℕ => (d : ℤ) - 1)
  have htq : (PlaneForest.degrees ts).length ≤ x.length := by
    simp [x, ← ha]
  have hsq : (PlaneForest.degrees ss).length ≤ x.length := by
    simp [x, ← hb]
  have httake : x.take (PlaneForest.degrees ts).length = PlaneForest.increments ts := by
    rw [← degrees_increments, show x = ds.map (fun d : ℕ => (d : ℤ) - 1) from rfl,
      ← ha, List.map_append, ← List.length_map (fun d : ℕ => (d : ℤ) - 1),
      List.take_append_length]
  have hstake : x.take (PlaneForest.degrees ss).length = PlaneForest.increments ss := by
    rw [← degrees_increments, show x = ds.map (fun d : ℕ => (d : ℤ) - 1) from rfl,
      ← hb, List.map_append, ← List.length_map (fun d : ℕ => (d : ℤ) - 1),
      List.take_append_length]
  have hlength : (PlaneForest.degrees ts).length = (PlaneForest.degrees ss).length := by
    apply length_eq_of_isForestCode_take (ℓ := k) htq hsq
    · rw [httake, ← ht]
      exact forestCode_increments ts
    · rw [hstake, ← hs]
      exact forestCode_increments ss
  apply PlaneForest.increments_injective
  rw [← httake, ← hstake, hlength]

private theorem forestPrefixDecodeDegrees_spec {ds : List ℕ} {k : ℕ}
    (h : ∃ ts : PlaneForest, ts.length = k ∧ PlaneForest.degrees ts <+: ds) :
    (forestPrefixDecodeDegrees ds k).length = k ∧
      PlaneForest.degrees (forestPrefixDecodeDegrees ds k) <+: ds := by
  unfold forestPrefixDecodeDegrees
  split
  · next h' => exact Classical.choose_spec h'
  · next h' => exact (h' h).elim

private theorem forestPrefixDecodeDegrees_eq_take {ds : List ℕ} {ts : PlaneForest}
    (hd : PlaneForest.degrees ts <+: ds) {r : ℕ} (hr : r ≤ ts.length) :
    forestPrefixDecodeDegrees ds r = ts.take r := by
  have htake : (ts.take r).length = r := List.length_take_of_le hr
  have hpre : PlaneForest.degrees (ts.take r) <+: ds := by
    obtain ⟨a, ha⟩ := hd
    refine ⟨PlaneForest.degrees (ts.drop r) ++ a, ?_⟩
    rw [← List.append_assoc, ← PlaneForest.degrees_append, List.take_append_drop]
    exact ha
  have hex : ∃ us : PlaneForest, us.length = r ∧ PlaneForest.degrees us <+: ds :=
    ⟨ts.take r, htake, hpre⟩
  apply degrees_prefix_unique (forestPrefixDecodeDegrees_spec hex).1 htake
    (forestPrefixDecodeDegrees_spec hex).2 hpre

private theorem forestPrefixDecode_eq_take {m : ℕ} {z : Fin m → ℤ} {ts : PlaneForest}
    (hd : PlaneForest.degrees ts <+: List.ofFn fun j => (z j + 1).toNat)
    {r : ℕ} (hr : r ≤ ts.length) : forestPrefixDecode z r = ts.take r := by
  exact forestPrefixDecodeDegrees_eq_take hd hr

private theorem attachedPrefixDecode_eq_take {m : ℕ} {z : Fin m → ℤ} {ts : PlaneForest}
    (hd : PlaneForest.degrees ts <+: List.ofFn fun j => (z j + 1).toNat)
    (hc : residualCapacity z = ts.length) (k : ℕ) :
    attachedPrefixDecode k z = fun j =>
      if hj : j.val < min k ts.length then
        some ((ts.take (min k ts.length)).get ⟨j.val, by simpa using hj⟩)
      else none := by
  have hdecode := forestPrefixDecode_eq_take hd (min_le_right k ts.length)
  funext j
  by_cases hj : j.val < min k ts.length
  · have hjlen : j.val < (ts.take (min k ts.length)).length := by simpa using hj
    simp only [attachedPrefixDecode, hc, hdecode, hj, true_and, dite_true, hjlen,
      List.get_eq_getElem]
  · simp only [attachedPrefixDecode, hc, hdecode, hj, false_and, dite_false]

private theorem exists_treePrefix_of_sum_le {m : ℕ} (z : Fin m → ℤ)
    (hz : ∀ a ∈ List.ofFn z, -1 ≤ a) {k : ℕ} (hk : (List.ofFn z).sum ≤ -(k : ℤ)) :
    ∃ ts : PlaneForest, ts.length = k ∧
      PlaneForest.degrees ts <+: List.ofFn fun j => (z j + 1).toNat := by
  by_cases hk0 : k = 0
  · subst k
    exact ⟨[], rfl, by simp [PlaneForest.degrees]⟩
  · let x := List.ofFn z
    have hx : (x.take m).sum ≤ -(k : ℤ) := by
      simpa only [List.take_of_length_le (by simp [x] : x.length ≤ m), x] using hk
    obtain ⟨q, hq, hsum, hfirst⟩ := exists_first_sum_take_eq hz (v := -(k : ℤ)) (b := m)
      (by simp) hx
    have hcode : IsForestCode k (x.take q) := by
      refine ⟨fun a ha => hz a (List.mem_of_mem_take ha), hsum, ?_⟩
      intro i hi
      have hle := List.length_take_le q x
      have hiq : i < q := by omega
      rw [List.take_take, Nat.min_eq_left hiq.le]
      exact hfirst i hiq
    obtain ⟨ts, hts, -⟩ := (PlaneForest.isForestCode_iff_existsUnique
      (Nat.pos_of_ne_zero hk0) (x.take q)).1 hcode
    refine ⟨ts, hts.1, ?_⟩
    have hlen : (PlaneForest.degrees ts).length = q := by
      rw [degrees_length, ← PlaneForest.length_increments, hts.2, List.length_take]
      simp only [x, List.length_ofFn, Nat.min_eq_left hq]
    have hword : (x.take q).map (fun a => (a + 1).toNat) = PlaneForest.degrees ts := by
      rw [← hts.2]
      exact forest_wordDegrees_increments ts
    have hmap : List.ofFn (fun j => (z j + 1).toNat) =
        x.map (fun a => (a + 1).toNat) := by
      simp only [x, List.map_ofFn, Function.comp_def]
    refine ⟨(List.ofFn fun j => (z j + 1).toNat).drop q, ?_⟩
    calc
      PlaneForest.degrees ts ++ (List.ofFn fun j => (z j + 1).toNat).drop q =
          ((List.ofFn fun j => (z j + 1).toNat).take q) ++
            (List.ofFn fun j => (z j + 1).toNat).drop q := by
            rw [hmap, ← List.map_take, hword]
      _ = _ := List.take_append_drop _ _


private theorem attachedDecodeGood_spec {m : ℕ} {k : ℕ} {z : Fin m → ℤ}
    (hz : ∀ a ∈ List.ofFn z, -1 ≤ a) (hg : attachedDecodeGood k z) :
    (forestPrefixDecode z k).length = k ∧
      PlaneForest.degrees (forestPrefixDecode z k) <+:
        List.ofFn fun j => (z j + 1).toNat := by
  obtain ⟨ts, hlen, hd⟩ := exists_treePrefix_of_sum_le z hz hg
  have hcap : k ≤ residualCapacity z := by
    unfold residualCapacity attachedDecodeGood at *
    omega
  have hk : min k (residualCapacity z) = k := min_eq_left hcap
  have hdecode : forestPrefixDecode z k = ts := by
    rw [forestPrefixDecode_eq_take hd (Nat.le_of_eq hlen.symm), List.take_of_length_le hlen.le]
  rw [hdecode]
  exact ⟨hlen, hd⟩

private theorem attachedPrefixDecode_good {m : ℕ} {k : ℕ} {z : Fin m → ℤ}
    (hz : ∀ a ∈ List.ofFn z, -1 ≤ a) (hg : attachedDecodeGood k z) :
    ∃ x : Fin k → PlaneTree, attachedPrefixDecode k z = fun j => some (x j) := by
  let ts := forestPrefixDecode z k
  obtain ⟨hlen, hd⟩ := attachedDecodeGood_spec hz hg
  change ts.length = k at hlen
  have hcap : k ≤ residualCapacity z := by
    unfold residualCapacity attachedDecodeGood at *
    omega
  let x : Fin k → PlaneTree := fun j => ts.get (Fin.cast hlen.symm j)
  refine ⟨x, ?_⟩
  funext j
  have hj : j.val < ts.length := by omega
  dsimp only [x]
  simp only [attachedPrefixDecode, min_eq_left hcap]
  change (if _ : j.val < k ∧ j.val < ts.length then some ts[j.val] else none) =
    some (ts.get (Fin.cast hlen.symm j))
  split
  · rfl
  · rename_i h
    exact (h ⟨j.isLt, hj⟩).elim

private theorem degrees_prefix_of_attachedPrefixDecode_good {m : ℕ} {k : ℕ}
    {z : Fin m → ℤ} {x : Fin k → PlaneTree} (hz : ∀ a ∈ List.ofFn z, -1 ≤ a)
    (hg : attachedDecodeGood k z) (hd : attachedPrefixDecode k z = fun j => some (x j)) :
    PlaneForest.degrees (List.ofFn x) <+: List.ofFn fun j => (z j + 1).toNat := by
  obtain ⟨hlen, hpre⟩ := attachedDecodeGood_spec hz hg
  have hcap : k ≤ residualCapacity z := by
    unfold residualCapacity attachedDecodeGood at *
    omega
  have hts : List.ofFn x = forestPrefixDecode z k := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlen]
    · intro j hj₁ hj₂
      have hj : j < k := by simpa only [List.length_ofFn] using hj₁
      have hjts : j < (forestPrefixDecode z k).length := by omega
      have he : some ((forestPrefixDecode z k)[j]'hjts) = some (x ⟨j, hj⟩) := by
        simpa only [attachedPrefixDecode, min_eq_left hcap, hj, hjts, true_and,
          dite_true] using congrFun hd ⟨j, hj⟩
      rw [List.getElem_ofFn]
      change x ⟨j, hj⟩ = (forestPrefixDecode z k)[j]
      exact (Option.some.inj he).symm
  rw [hts]
  exact hpre

/-- The counts in the order encountered after the first maximum, wrapping at the end. -/
@[expose] def alignedCounts (ds : List ℕ) : List ℕ :=
  (ds.rotate (firstMaxIndex ds)).tail

/-- The decoder written on a residual count list instead of a fixed-length increment vector. -/
noncomputable def decodeResidualCounts (k : ℕ) (ds : List ℕ) : Fin k → Option PlaneTree :=
  let r := min k (-(ds.map (fun d : ℕ => (d : ℤ) - 1)).sum).toNat
  fun j => (forestPrefixDecodeDegrees ds r)[j.val]?

/-- A residual count list and its increment vector yield the same decoded slots. -/
theorem attachedPrefixDecode_eq_decodeResidualCounts {m k : ℕ} {z : Fin m → ℤ}
    {ds : List ℕ} (hz : List.ofFn z = ds.map (fun d : ℕ => (d : ℤ) - 1)) :
    attachedPrefixDecode k z = decodeResidualCounts k ds := by
  have hd : List.ofFn (fun j => (z j + 1).toNat) = ds := by
    have hmap : (List.ofFn z).map (fun d => (d + 1).toNat) =
        List.ofFn (fun j => (z j + 1).toNat) := List.map_ofFn
    rw [← hmap, hz, List.map_map]
    simp [Function.comp_def]
  funext j
  simp only [attachedPrefixDecode, residualCapacity, forestPrefixDecode, hz, hd,
    decodeResidualCounts]
  by_cases h : j.val < (forestPrefixDecodeDegrees ds
      (min k (-(ds.map fun d : ℕ => (d : ℤ) - 1).sum).toNat)).length
  · rw [List.getElem?_eq_getElem h]
    have hbound : j.val < min k (-(ds.map fun d : ℕ => (d : ℤ) - 1).sum).toNat := by
      unfold forestPrefixDecodeDegrees at h
      split at h
      · next he => rwa [(Classical.choose_spec he).1] at h
      · simp at h
    simp only [hbound, h, and_self, dite_true]
  · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)]
    simp only [h, and_false, dite_false]

private theorem firstMaxIndex_append_max {ds pre post : List ℕ}
    (hw : ds = pre ++ listMaxDegree ds :: post) (hpre : listMaxDegree ds ∉ pre) :
    firstMaxIndex ds = pre.length := by
  have he := congrArg (List.idxOf (listMaxDegree ds)) hw
  simpa [firstMaxIndex, List.idxOf_append_of_notMem hpre] using he

/-- Cutting immediately after the first maximum puts the original suffix before the prefix. -/
theorem alignedCounts_append_max {ds pre post : List ℕ}
    (hw : ds = pre ++ listMaxDegree ds :: post) (hpre : listMaxDegree ds ∉ pre) :
    alignedCounts ds = post ++ pre := by
  rw [alignedCounts, firstMaxIndex_append_max hw hpre,
    List.rotate_eq_drop_append_take (by rw [hw]; simp), hw]
  simp

/-- The cyclic residual of a tree's DFS word decodes to its ordered attached child slots. -/
theorem decodeResidualCounts_aligned_tree (t : PlaneTree) (k : ℕ) :
    decodeResidualCounts k (alignedCounts t.degrees) =
      fun j => t.attachedChild (j.val + 1) := by
  obtain ⟨pre, post, hpre, hw, hdel⟩ :=
    deleteMaxCounts_first (ds := t.degrees) (by
      cases t with | node ts => simp [PlaneTree.degrees_node])
  have hcap : (-((alignedCounts t.degrees).map
      (fun d : ℕ => (d : ℤ) - 1)).sum).toNat = t.attachedForest.length := by
    have hbridge : t.degrees.sum + 1 = t.degrees.length := by
      have hsum := t.sum_increments
      rw [PlaneTree.increments, sum_count_increments] at hsum
      omega
    have hsum := maxDegree_eq_neg_deleted_sum hbridge
    have hp : (alignedCounts t.degrees).Perm (deleteMaxCounts t.degrees) := by
      rw [alignedCounts_append_max hw hpre, hdel]
      exact List.perm_append_comm
    rw [(hp.map (fun d : ℕ => (d : ℤ) - 1)).sum_eq, ← deletedMaximumWord, ← hsum,
      Int.toNat_natCast, PlaneTree.length_attachedForest]
    rfl
  have hi := firstMaxIndex_append_max hw hpre
  have hf := t.increments_fringe_prefix t.maxDegreeVertex_eq_getElem?_firstMaxIndex
    t.fringe_maxDegreeVertex
  have hdegrees (s : PlaneTree) : s.increments.map (fun d => (d + 1).toNat) = s.degrees := by
    simp [PlaneTree.increments, List.map_map, Function.comp_def]
  obtain ⟨rest, hrest⟩ := hf
  have hblock : (t.maxDegreeFringe).degrees <+: t.degrees.drop pre.length := by
    refine ⟨rest.map (fun d => (d + 1).toNat), ?_⟩
    have he := congrArg (List.map (fun d : ℤ => (d + 1).toNat)) hrest
    simpa only [List.map_append, List.map_drop, hdegrees, hi] using he
  have hforest : PlaneForest.degrees t.attachedForest <+: post := by
    rw [hw, List.drop_left] at hblock
    cases hfr : t.maxDegreeFringe with
    | node ts =>
      have hts : t.attachedForest = ts := by simp [PlaneTree.attachedForest, hfr]
      rw [hts]
      rw [hfr, PlaneTree.degrees_node] at hblock
      obtain ⟨rest, he⟩ := hblock
      exact ⟨rest, (List.cons.inj he).2⟩
  have hprefix := hforest.trans (List.prefix_append post pre)
  funext j
  unfold decodeResidualCounts
  rw [hcap, alignedCounts_append_max hw hpre,
    forestPrefixDecodeDegrees_eq_take hprefix (min_le_right k _)]
  simp only [PlaneTree.attachedChild, Nat.add_sub_cancel]
  by_cases hj : j.val < t.attachedForest.length
  · have hlt : j.val < min k t.attachedForest.length := lt_min j.isLt hj
    have htake : j.val < (t.attachedForest.take (min k t.attachedForest.length)).length := by
      rw [List.length_take_of_le (min_le_right _ _)]
      exact hlt
    rw [List.getElem?_eq_getElem htake, List.getElem_take, List.getElem?_eq_getElem hj]
  · have hle : t.attachedForest.length ≤ j.val := Nat.le_of_not_gt hj
    rw [List.getElem?_eq_none_iff.mpr hle, List.getElem?_eq_none_iff.mpr]
    exact (List.length_take_le' _ _).trans hle

end BGW.LocallyFinite.NongenericAttachedIndependence
