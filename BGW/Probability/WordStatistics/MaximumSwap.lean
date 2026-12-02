/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WordStatistics.DeleteMaximum
public import Mathlib.Data.List.Rotate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Ordered deletion through a maximum swap

A data-dependent rotation of the suffix after the first maximum turns swapping that maximum
with the last entry into ordered first-maximum deletion. The file also contains the elementary
increment law and two finite-product measure formulas; it has no tree or locally finite import.

Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/MaximumSwapBridge.lean`.
`SubcriticalCauchy/DeletedIncrements.lean`.
`SubcriticalCauchy/MaximumSwapLaw.lean`.
`SubcriticalCauchy/DeletedMaximumDensity.lean`.
-/

@[expose] public section

namespace BGW.Probability.WordStatistics

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

section Generic

variable {α : Type*} [DecidableEq α]

/-- Keep the first matching entry fixed and change only its strict suffix. -/
def mapAfterFirst (a : α) (f : List α → List α) : List α → List α
  | [] => []
  | x :: xs => if x = a then x :: f xs else x :: mapAfterFirst a f xs

/-- `mapAfterFirst` acts on the suffix in a first-occurrence decomposition. -/
theorem mapAfterFirst_append {a : α} {pre : List α} (f : List α → List α)
    (post : List α) (hpre : a ∉ pre) :
    mapAfterFirst a f (pre ++ a :: post) = pre ++ a :: f post := by
  induction pre with
  | nil => simp [mapAfterFirst]
  | cons x pre ih =>
    have hxa : x ≠ a := by intro h; subst x; exact hpre (by simp)
    have hp : a ∉ pre := fun h => hpre (by simp [h])
    simp only [List.cons_append, mapAfterFirst, ite_eq_right hxa]
    exact congrArg (List.cons x) (ih hp)

/-- Applying inverse suffix equivalences after the first match returns the original list. -/
theorem mapAfterFirst_left_inv (a : α) (e : List α ≃ List α) (xs : List α) :
    mapAfterFirst a e.symm (mapAfterFirst a e xs) = xs := by
  induction xs with
  | nil => simp [mapAfterFirst]
  | cons x xs ih =>
    by_cases hxa : x = a
    · simp [mapAfterFirst, hxa]
    · simp [mapAfterFirst, hxa, ih]

/-- A suffix permutation applied after the first match preserves the whole multiset. -/
theorem mapAfterFirst_perm (a : α) (f : List α → List α)
    (hf : ∀ xs, (f xs).Perm xs) (xs : List α) : (mapAfterFirst a f xs).Perm xs := by
  induction xs with
  | nil => simp [mapAfterFirst]
  | cons x xs ih =>
    by_cases hxa : x = a
    · simpa only [mapAfterFirst, ite_eq_left hxa] using (hf xs).cons x
    · simpa only [mapAfterFirst, ite_eq_right hxa] using ih.cons x

/-- A suffix transformation after the first match does not change that match's index. -/
theorem mapAfterFirst_idxOf (a : α) (f : List α → List α) (xs : List α) :
    (mapAfterFirst a f xs).idxOf a = xs.idxOf a := by
  induction xs with
  | nil => simp [mapAfterFirst]
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst x
      simp [mapAfterFirst]
    · simp only [mapAfterFirst, ite_eq_right hxa, List.idxOf_cons_ne _ hxa, ih]

/-- Left rotation by one, with inverse right rotation by one. -/
def rotateOneEquiv : List α ≃ List α where
  toFun xs := xs.rotate 1
  invFun xs := xs.rotate (xs.length - 1)
  left_inv xs := by
    by_cases hx : xs = []
    · subst xs; simp
    · have hn : 1 + (xs.length - 1) = xs.length := by
        have hp := List.length_pos_iff.mpr hx
        omega
      simp only [List.length_rotate, List.rotate_rotate, hn, List.rotate_length]
  right_inv xs := by
    by_cases hx : xs = []
    · subst xs; simp
    · have hn : xs.length - 1 + 1 = xs.length := by
        have hp := List.length_pos_iff.mpr hx
        omega
      simp only [List.rotate_rotate, hn, List.rotate_length]

/-- Swap a head entry with the final entry of its suffix; a singleton is fixed. -/
def swapHeadLast (a : α) (post : List α) : List α :=
  match post.reverse with
  | [] => [a]
  | z :: zs => z :: (zs.reverse ++ [a])

omit [DecidableEq α] in
/-- Swapping the head with an explicitly appended final entry exchanges those entries. -/
theorem swapHeadLast_append (a z : α) (mid : List α) :
    swapHeadLast a (mid ++ [z]) = z :: (mid ++ [a]) := by
  simp [swapHeadLast]

omit [DecidableEq α] in
/-- After a one-step suffix rotation, head/last swapping appends the head after the suffix. -/
theorem swapHeadLast_rotate (a : α) (post : List α) :
    swapHeadLast a (post.rotate 1) = post ++ [a] := by
  cases post with
  | nil => simp [swapHeadLast]
  | cons z zs => simp [swapHeadLast]

/-- Find the first matching entry and swap it with the last list entry. -/
def swapFirstLast (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then swapHeadLast x xs else x :: swapFirstLast a xs

/-- First-match swapping acts only on the suffix in a first-occurrence decomposition. -/
theorem swapFirstLast_append {a : α} {pre : List α} (post : List α)
    (hpre : a ∉ pre) :
    swapFirstLast a (pre ++ a :: post) = pre ++ swapHeadLast a post := by
  induction pre with
  | nil => simp [swapFirstLast]
  | cons x pre ih =>
    have hxa : x ≠ a := by intro h; subst x; exact hpre (by simp)
    have hp : a ∉ pre := fun h => hpre (by simp [h])
    simp only [List.cons_append, swapFirstLast, ite_eq_right hxa]
    exact congrArg (List.cons x) (ih hp)

end Generic

/-- Rotate precisely the suffix strictly after the first maximum. -/
def rotateAfterFirstMax (ds : List ℕ) : List ℕ :=
  mapAfterFirst (listMaxDegree ds) rotateOneEquiv ds

/-- Undo the suffix rotation strictly after the first maximum. -/
def unrotateAfterFirstMax (ds : List ℕ) : List ℕ :=
  mapAfterFirst (listMaxDegree ds) rotateOneEquiv.symm ds

/-- Suffix rotation after the first maximum preserves the multiset. -/
theorem rotateAfterFirstMax_perm (ds : List ℕ) : (rotateAfterFirstMax ds).Perm ds :=
  mapAfterFirst_perm _ _ (fun xs => List.rotate_perm xs 1) ds

/-- Inverse suffix rotation after the first maximum preserves the multiset. -/
theorem unrotateAfterFirstMax_perm (ds : List ℕ) : (unrotateAfterFirstMax ds).Perm ds :=
  mapAfterFirst_perm _ _ (fun xs => List.rotate_perm xs (xs.length - 1)) ds

/-- Suffix rotation after the first maximum preserves the maximum. -/
theorem rotateAfterFirstMax_max (ds : List ℕ) :
    listMaxDegree (rotateAfterFirstMax ds) = listMaxDegree ds :=
  listMaxDegree_perm (rotateAfterFirstMax_perm ds)

/-- Inverse suffix rotation after the first maximum preserves the maximum. -/
theorem unrotateAfterFirstMax_max (ds : List ℕ) :
    listMaxDegree (unrotateAfterFirstMax ds) = listMaxDegree ds :=
  listMaxDegree_perm (unrotateAfterFirstMax_perm ds)

/-- Suffix rotation after the first maximum preserves length. -/
theorem rotateAfterFirstMax_length (ds : List ℕ) :
    (rotateAfterFirstMax ds).length = ds.length :=
  (rotateAfterFirstMax_perm ds).length_eq

/-- Suffix rotation after the first maximum preserves the first maximum index. -/
theorem rotateAfterFirstMax_idxOf (ds : List ℕ) :
    (rotateAfterFirstMax ds).idxOf (listMaxDegree (rotateAfterFirstMax ds)) =
      ds.idxOf (listMaxDegree ds) := by
  rw [rotateAfterFirstMax_max]
  exact mapAfterFirst_idxOf _ _ ds

/-- Inverse suffix rotation cancels suffix rotation. -/
theorem unrotate_rotateAfterFirstMax (ds : List ℕ) :
    unrotateAfterFirstMax (rotateAfterFirstMax ds) = ds := by
  unfold unrotateAfterFirstMax
  rw [rotateAfterFirstMax_max]
  exact mapAfterFirst_left_inv _ rotateOneEquiv ds

/-- Suffix rotation cancels inverse suffix rotation. -/
theorem rotate_unrotateAfterFirstMax (ds : List ℕ) :
    rotateAfterFirstMax (unrotateAfterFirstMax ds) = ds := by
  unfold rotateAfterFirstMax
  rw [unrotateAfterFirstMax_max]
  exact mapAfterFirst_left_inv _ rotateOneEquiv.symm ds

/-- Swap the first maximum with the final list entry. -/
def swapFirstMaxToLast (ds : List ℕ) : List ℕ := swapFirstLast (listMaxDegree ds) ds

/-- Swapping after suffix rotation is ordered deletion followed by the deleted maximum. -/
theorem swap_rotate_eq_delete_append {ds : List ℕ} (hne : ds ≠ []) :
    swapFirstMaxToLast (rotateAfterFirstMax ds) = deleteMaxCounts ds ++ [listMaxDegree ds] := by
  obtain ⟨pre, post, hpre, hds, hdel⟩ := deleteMaxCounts_first hne
  let m := listMaxDegree ds
  change m ∉ pre at hpre
  change ds = pre ++ m :: post at hds
  have hrot : rotateAfterFirstMax ds = pre ++ m :: post.rotate 1 := by
    change mapAfterFirst m (fun xs => xs.rotate 1) ds = _
    rw [hds, mapAfterFirst_append _ _ hpre]
  calc
    swapFirstMaxToLast (rotateAfterFirstMax ds) =
        swapFirstLast m (rotateAfterFirstMax ds) := by
      rw [swapFirstMaxToLast, rotateAfterFirstMax_max]
    _ = pre ++ post ++ [m] := by
      rw [hrot, swapFirstLast_append _ hpre, swapHeadLast_rotate]
      simp only [List.append_assoc]
    _ = deleteMaxCounts ds ++ [listMaxDegree ds] := by rw [hdel]

/-- Dropping the swapped last entry after suffix rotation gives ordered first-max deletion. -/
theorem take_swap_rotate_eq_delete {ds : List ℕ} (hne : ds ≠ []) :
    (swapFirstMaxToLast (rotateAfterFirstMax ds)).take (ds.length - 1) = deleteMaxCounts ds := by
  rw [swap_rotate_eq_delete_append hne, ← length_deleteMaxCounts hne]
  exact List.take_left

/-- The law of one increment `X = ξ - 1`. -/
def incrementLaw (μ : Measure ℕ) : Measure ℤ := μ.map (fun k : ℕ => (k : ℤ) - 1)

/-- On a countable measurable space, an atom-preserving bijection preserves the whole measure. -/
theorem map_equiv_eq_of_atoms {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (e : α ≃ α) (ν : Measure α)
    (hmass : ∀ a, ν {e a} = ν {a}) : ν.map e = ν := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a)]
  have hpre : e ⁻¹' {a} = {e.symm a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      apply e.injective
      simpa only [e.apply_symm_apply] using h
    · intro h
      rw [h]
      exact e.apply_symm_apply a
  rw [hpre]
  simpa only [e.apply_symm_apply] using (hmass (e.symm a)).symm

/-- Atoms of the finite iid increment law are products of the corresponding count atoms. -/
theorem pi_incrementLaw_atom (μ : Measure ℕ) [IsProbabilityMeasure μ] {k : ℕ}
    (z : Fin k → ℕ) :
    (Measure.pi fun _ : Fin k => incrementLaw μ) {fun i => (z i : ℤ) - 1} =
      ∏ i, μ {z i} := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hatom (a : ℕ) : incrementLaw μ {(a : ℤ) - 1} = μ {a} := by
    rw [incrementLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro i _
  exact hatom (z i)

end

end BGW.Probability.WordStatistics
