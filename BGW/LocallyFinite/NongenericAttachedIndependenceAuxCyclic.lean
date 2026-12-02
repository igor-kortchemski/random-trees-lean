/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxDecode
import BGW.LocallyFinite.BridgeStatistics
import BGW.LocallyFinite.DeletedMaximumDensity
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic residuals at the strict maximum

On each strict-maximum fibre, ordered deletion and fibre reindexing move the maximum to the
last position; rotation-invariant event transfer uses `conditioned_bridge_rotation_invariant_event`.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedIndependence

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal
open BGW.Probability.WordStatistics

noncomputable section

/-- The largest count occurs exactly once. -/
def uniqueDegree (ds : List ℕ) : Prop :=
  ds.countP (fun d => d = listMaxDegree ds) = 1

/-- Permuting a degree list preserves uniqueness of its maximum. -/
theorem uniqueDegree_perm {ds es : List ℕ} (h : ds.Perm es) :
    uniqueDegree ds ↔ uniqueDegree es := by
  simp only [uniqueDegree, listMaxDegree_perm h, h.countP_eq]

/-- Uniqueness in the DFS word is equivalent to having a single maximizer in the tree. -/
theorem uniqueDegree_tree (t : PlaneTree) :
    uniqueDegree t.degrees ↔ t.maximalVertices.card = 1 := by
  rw [PlaneTree.maximalVertices, t.nodup_vertices.card_eq_countP]
  let r := t.maxDegree
  change t.degrees.countP (fun d => d = r) = 1 ↔
    t.vertices.countP (fun u => t.degreeAt u = r) = 1
  rw [← t.map_degreeAt_vertices, List.countP_map]
  rfl

private theorem max_not_mem_after {ds pre post : List ℕ}
    (hw : ds = pre ++ listMaxDegree ds :: post) (hu : uniqueDegree ds) :
    listMaxDegree ds ∉ post := by
  let r := listMaxDegree ds
  change ds.countP (fun d => decide (d = r)) = 1 at hu
  rw [hw, List.countP_append] at hu
  simp only [List.countP_cons, show listMaxDegree ds = r from rfl, decide_true, ite_true] at hu
  have hp : post.countP (fun d => decide (d = r)) = 0 := by omega
  intro h
  exact (List.countP_eq_zero.mp hp r h) (by simp)

private theorem rotate_firstMaxIndex {ds : List ℕ} (hne : ds ≠ []) :
    ds.rotate (firstMaxIndex ds) = listMaxDegree ds :: alignedCounts ds := by
  have hmem := listMaxDegree_mem hne
  have hi := List.idxOf_lt_length_of_mem hmem
  have hh := (List.head?_rotate hi).trans (List.getElem?_idxOf hmem)
  change (ds.rotate (firstMaxIndex ds)).head? = _ at hh
  cases he : ds.rotate (firstMaxIndex ds) with
  | nil => simp [he] at hh
  | cons a tail =>
    simp only [he, List.head?_cons, Option.some.injEq] at hh
    simp [alignedCounts, he, hh]

private theorem alignedCounts_rotate_cons {r : ℕ} {xs : List ℕ}
    (hr : listMaxDegree (r :: xs) = r) (hx : r ∉ xs) (i : ℕ) :
    alignedCounts ((r :: xs).rotate i) = xs := by
  let j := i % (r :: xs).length
  have hj : j < (r :: xs).length := Nat.mod_lt _ (by simp)
  rw [← List.rotate_mod]
  change alignedCounts ((r :: xs).rotate j) = xs
  have hm := (listMaxDegree_perm (List.rotate_perm (r :: xs) j)).trans hr
  cases hj' : j with
  | zero => simp [alignedCounts, firstMaxIndex, hr]
  | succ a =>
    have ha : a ≤ xs.length := by simp [hj'] at hj; omega
    have hw : (r :: xs).rotate j = xs.drop a ++ r :: xs.take a := by
      rw [List.rotate_eq_drop_append_take hj.le, hj']
      simp
    have hm' : listMaxDegree ((r :: xs).rotate (a + 1)) = r := hj' ▸ hm
    have hw' : (r :: xs).rotate (a + 1) =
        xs.drop a ++ listMaxDegree ((r :: xs).rotate (a + 1)) :: xs.take a := by
      rw [hm']
      exact hj' ▸ hw
    rw [alignedCounts_append_max hw' (by
      rw [hm']
      exact fun h => hx (List.mem_of_mem_drop h)), List.take_append_drop]

/-- On the unique-maximum event the cyclic cut is invariant under rotations of the input. -/
theorem alignedCounts_rotate {ds : List ℕ} (hu : uniqueDegree ds) (i : ℕ) :
    alignedCounts (ds.rotate i) = alignedCounts ds := by
  have hne : ds ≠ [] := by intro h; simp [uniqueDegree, h] at hu
  have hr := rotate_firstMaxIndex hne
  have hmax : listMaxDegree (listMaxDegree ds :: alignedCounts ds) = listMaxDegree ds := by
    rw [← hr]
    exact listMaxDegree_perm (List.rotate_perm _ _)
  have hx : listMaxDegree ds ∉ alignedCounts ds := by
    obtain ⟨pre, post, hpre, hw, _⟩ := deleteMaxCounts_first hne
    rw [alignedCounts_append_max hw hpre, List.mem_append]
    exact fun h => h.elim (max_not_mem_after hw hu) hpre
  have hs : List.IsRotated ds (listMaxDegree ds :: alignedCounts ds) := ⟨_, hr⟩
  obtain ⟨j, hj⟩ := hs.symm.trans (show List.IsRotated ds (ds.rotate i) from ⟨i, rfl⟩)
  rw [← hj]
  exact alignedCounts_rotate_cons hmax hx j

private def strictAt {n : ℕ} (i : Fin n) (ω : Fin n → ℕ) : Prop :=
  ∀ j, j ≠ i → ω j < ω i

private theorem strictAt_maxIndex {m : ℕ} {ω : Fin (m + 1) → ℕ} {i : Fin (m + 1)}
    (hi : strictAt i ω) : firstMaxIndex (List.ofFn ω) = i := by
  have hinsert := Fin.insertNth_self_removeNth i ω
  have hlt (j : Fin m) : Fin.removeNth i ω j < ω i := hi _ (Fin.succAbove_ne _ _)
  simpa only [hinsert] using firstMaxIndex_insertNth i (ω i) (Fin.removeNth i ω) hlt

private theorem uniqueDegree_iff_exists_strict {m : ℕ} (ω : Fin (m + 1) → ℕ) :
    uniqueDegree (List.ofFn ω) ↔ ∃ i, strictAt i ω := by
  let ds := List.ofFn ω
  let r := listMaxDegree ds
  have hmem : r ∈ ds := listMaxDegree_mem (by simp [ds])
  have hle (j : Fin (m + 1)) : ω j ≤ r :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have hcount (i : Fin (m + 1)) (hi : ω i = r) :
      uniqueDegree ds ↔ strictAt i ω := by
    let z : Fin m → ℕ := Fin.removeNth i ω
    have hword : List.ofFn ω = (List.ofFn z).insertIdx i (ω i) := by
      rw [← ofFn_insertNth, Fin.insertNth_self_removeNth]
    have hperm : (List.ofFn ω).Perm (r :: List.ofFn z) := by
      rw [hword, hi]
      exact List.perm_insertIdx r (List.ofFn z)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.isLt)
    change ds.countP (fun d => decide (d = r)) = 1 ↔ strictAt i ω
    rw [show ds = List.ofFn ω from rfl, hperm.countP_eq, List.countP_cons_of_pos (by simp)]
    constructor
    · intro h j hj
      have hz : (List.ofFn z).countP (fun d => d = r) = 0 := by omega
      refine Fin.succAboveCases i (fun hne => (hne rfl).elim) (fun k _ => ?_) j hj
      rw [hi]
      apply lt_of_le_of_ne (hle _)
      intro hk
      have hmemk : z k ∈ List.ofFn z := List.mem_ofFn.mpr ⟨k, rfl⟩
      have hnot := List.countP_eq_zero.mp hz (z k) hmemk
      simp [show z k = r from hk] at hnot
    · intro hs
      have hz : (List.ofFn z).countP (fun d => d = r) = 0 := by
        apply List.countP_eq_zero.mpr
        intro d hd
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
        simp [z, Fin.removeNth, ← hi, (hs (i.succAbove k) (Fin.succAbove_ne _ _)).ne]
      omega
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
    exact ⟨i, (hcount i hi).mp hu⟩
  · rintro ⟨i, hi⟩
    have hei : ω i = r := by
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
      by_cases hji : j = i
      · simpa [hji] using hj
      · exact le_antisymm (hle i) (hj ▸ (hi j hji).le)
    exact (hcount i hei).mpr hi

private theorem strictAt_reindex {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n)
    (ω : Fin n → ℕ) : strictAt i (ω ∘ e) ↔ strictAt (e i) ω := by
  constructor
  · intro h j hj
    have he : e.symm j ≠ i := fun he => hj (by simpa using congrArg e he)
    simpa using h (e.symm j) he
  · intro h j hj
    exact h (e j) (fun he => hj (e.injective he))

private theorem bridge_reindex_event (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (A : Set (Fin n → ℕ)) :
    bridgeCountsLaw μ n {ω | ω ∘ e ∈ A} = bridgeCountsLaw μ n A := by
  let f : (Fin n → ℕ) ≃ (Fin n → ℕ) :=
    { toFun := fun ω => ω ∘ e
      invFun := fun ω => ω ∘ e.symm
      left_inv := by intro ω; funext j; simp
      right_inv := by intro ω; funext j; simp }
  have hmap : (bridgeCountsLaw μ n).map f = bridgeCountsLaw μ n := by
    apply map_equiv_eq_of_atoms
    intro ω
    have hsum : (∑ j, f ω j) = ∑ j, ω j := Equiv.sum_comp e ω
    have hprod : (∏ j, μ {f ω j}) = ∏ j, μ {ω j} :=
      Equiv.prod_comp e (fun j => μ {ω j})
    have hmem : f ω ∈ countBridges n ↔ ω ∈ countBridges n := by
      simp only [countBridges, Set.mem_ofPred_eq, hsum]
    simp only [bridgeCountsLaw, cond_pi_countBridges_singleton]
    by_cases hω : ω ∈ countBridges n
    · rw [Set.indicator_of_mem (hmem.mpr hω), Set.indicator_of_mem hω, hprod]
    · rw [Set.indicator_of_notMem (mt hmem.mp hω), Set.indicator_of_notMem hω]
  change bridgeCountsLaw μ n (f ⁻¹' A) = _
  rw [← Measure.map_apply (f := f) (measurable_of_countable _) (Set.to_countable A).measurableSet,
    hmap]

private theorem bridge_strict_union (μ : Measure ℕ) {m : ℕ}
    (Q : (Fin (m + 1) → ℕ) → Prop) :
    bridgeCountsLaw μ (m + 1) {ω | uniqueDegree (List.ofFn ω) ∧ Q ω} =
      ∑ i, bridgeCountsLaw μ (m + 1) {ω | strictAt i ω ∧ Q ω} := by
  let A (i : Fin (m + 1)) : Set (Fin (m + 1) → ℕ) := {ω | strictAt i ω ∧ Q ω}
  have hset : {ω | uniqueDegree (List.ofFn ω) ∧ Q ω} = ⋃ i, A i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, uniqueDegree_iff_exists_strict]
    exact exists_and_right.symm
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact (lt_asymm (hi.1 j hij.symm)) (hj.1 i hij)
  rw [hset, measure_iUnion hdis (fun i => (Set.to_countable (A i)).measurableSet), tsum_fintype]

private theorem aligned_last {m : ℕ} {ω : Fin (m + 1) → ℕ} (h : strictAt (Fin.last m) ω) :
    alignedCounts (List.ofFn ω) = List.ofFn (fun j : Fin m => ω j.castSucc) := by
  rw [alignedCounts, strictAt_maxIndex h, Fin.val_last, List.ofFn_succ_last]
  have hlen : (List.ofFn (fun j : Fin m => ω j.castSucc)).length = m := List.length_ofFn
  simpa only [hlen, List.singleton_append, List.tail_cons] using congrArg List.tail
    (List.rotate_append_length_eq (List.ofFn fun j : Fin m => ω j.castSucc) [ω (Fin.last m)])

private theorem bridge_cyclic_strict (μ : Measure ℕ) [IsProbabilityMeasure μ] {m : ℕ}
    (Q : List ℕ → Prop) (i : Fin (m + 1)) :
    bridgeCountsLaw μ (m + 1) {ω | strictAt i ω ∧ Q (alignedCounts (List.ofFn ω))} =
      bridgeCountsLaw μ (m + 1) {ω | strictAt (Fin.last m) ω ∧
        Q (List.ofFn fun j : Fin m => ω j.castSucc)} := by
  let e := finCycle (i + 1)
  have he : e (Fin.last m) = i := by
    change Fin.last m + (i + 1) = i
    rw [show Fin.last m + (i + 1) = Fin.last m + 1 + i by ac_rfl,
      Fin.last_add_one, zero_add]
  have hw (ω : Fin (m + 1) → ℕ) :
      List.ofFn (ω ∘ e) = (List.ofFn ω).rotate ((i + 1 : Fin (m + 1)) : ℕ) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [List.getElem_rotate]
    simp only [List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
    rfl
  rw [← bridge_reindex_event μ e
    {ω | strictAt (Fin.last m) ω ∧ Q (List.ofFn fun j : Fin m => ω j.castSucc)}]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hs := strictAt_reindex e (Fin.last m) ω
  rw [he] at hs
  constructor
  · rintro ⟨hi, hQ⟩
    have h := hs.mpr hi
    refine ⟨h, ?_⟩
    rwa [← aligned_last h, hw,
      alignedCounts_rotate ((uniqueDegree_iff_exists_strict ω).mpr ⟨i, hi⟩)]
  · rintro ⟨h, hQ⟩
    have hi := hs.mp h
    refine ⟨hi, ?_⟩
    rwa [← aligned_last h, hw,
      alignedCounts_rotate ((uniqueDegree_iff_exists_strict ω).mpr ⟨i, hi⟩)] at hQ

private theorem bridge_ordered_strict (μ : Measure ℕ) [IsProbabilityMeasure μ] {m : ℕ}
    (Q : List ℕ → Prop) (i : Fin (m + 1)) :
    bridgeCountsLaw μ (m + 1) {ω | strictAt i ω ∧ Q (deleteMaxCounts (List.ofFn ω))} =
      bridgeCountsLaw μ (m + 1) {ω | strictAt (Fin.last m) ω ∧
        Q (List.ofFn fun j : Fin m => ω j.castSucc)} := by
  let e := (finSuccEquiv' (Fin.last m)).trans (finSuccEquiv' i).symm
  have hel : e (Fin.last m) = i := by simp [e]
  have hec (j : Fin m) : e j.castSucc = i.succAbove j := by
    change (finSuccEquiv' i).symm (finSuccEquiv' (Fin.last m) j.castSucc) = _
    rw [← Fin.succAbove_last, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
  rw [← bridge_reindex_event μ e
    {ω | strictAt (Fin.last m) ω ∧ Q (List.ofFn fun j : Fin m => ω j.castSucc)}]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, strictAt_reindex, hel]
  refine and_congr_right fun hi => ?_
  let z := Fin.removeNth i ω
  have hlt (j : Fin m) : z j < ω i := hi _ (Fin.succAbove_ne _ _)
  have hd := deleteMaxCounts_insertNth i (ω i) z hlt
  rw [Fin.insertNth_self_removeNth] at hd
  rw [hd]
  simp only [Function.comp_apply, hec]
  rfl

/-- On the unique-maximum event, the cyclic and ordered deletions give the same bridge mass. -/
theorem bridge_alignedCounts_event (μ : Measure ℕ) [IsProbabilityMeasure μ] {m : ℕ}
    (Q : List ℕ → Prop) :
    bridgeCountsLaw μ (m + 1) {ω | uniqueDegree (List.ofFn ω) ∧
        Q (alignedCounts (List.ofFn ω))} =
      bridgeCountsLaw μ (m + 1) {ω | uniqueDegree (List.ofFn ω) ∧
        Q (deleteMaxCounts (List.ofFn ω))} := by
  rw [bridge_strict_union, bridge_strict_union]
  exact Finset.sum_congr rfl fun i _ =>
    (bridge_cyclic_strict μ Q i).trans (bridge_ordered_strict μ Q i).symm

/-- The ordered deleted vector lists exactly the increments left after erasing the first maximum. -/
theorem ofFn_deletedIncrements {n : ℕ} (ω : Fin n → ℕ) :
    List.ofFn (deletedIncrements n ω) = deletedMaximumWord (List.ofFn ω) := by
  cases n with
  | zero => simp [deletedMaximumWord, deleteMaxCounts]
  | succ m =>
    have hlen : (deletedMaximumWord (List.ofFn ω)).length = m := by
      rw [length_deletedMaximumWord (by simp), List.length_ofFn, Nat.add_sub_cancel]
    apply List.ext_getElem (by simp only [List.length_ofFn, hlen, Nat.add_sub_cancel])
    intro j hj hj'
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj'

/-- Degree-list predicates invariant under circular shifts transfer to the conditioned tree. -/
theorem bridge_degree_rotation_event (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (Q : List ℕ → Prop)
    (hrot : ∀ ds i, Q (ds.rotate i) ↔ Q ds) :
    bridgeCountsLaw μ n {ω | Q (List.ofFn ω)} =
      (bienaymeLaw μ)[|sizeEvent n] (finiteDegreeEvent Q) := by
  have hr (x : List ℤ) (i : ℕ) : Q (wordDegrees (x.rotate i)) ↔ Q (wordDegrees x) := by
    rw [wordDegrees, List.map_rotate]
    exact hrot _ _
  have hw (ω : Fin n → ℕ) : wordDegrees (stepWord ω) = List.ofFn ω := by
    simp [wordDegrees, stepWord, List.map_ofFn, Function.comp_def]
  rw [finiteDegreeEvent_eq_finiteIncrementEvent]
  simpa only [bridgeCountsLaw, hw] using
    conditioned_bridge_rotation_invariant_event μ (n := n) (fun x => Q (wordDegrees x)) hr

end

end BGW.LocallyFinite.NongenericAttachedIndependence
