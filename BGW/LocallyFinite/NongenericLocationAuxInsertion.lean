/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.LocallyFinite.NongenericLocationAuxWalkBase

/-!
# Excursion decomposition at an inserted vertex

On a bridge, a degree word split around one distinguished entry is a tree excursion exactly when
its first block has nonnegative prefixes and its second block has negative reversed prefixes.
-/

@[expose] public section

namespace BGW.LocallyFinite

open BGW (IsTreeExcursion)
open scoped BigOperators

private def degreeSteps (ds : List ℕ) : List ℤ := ds.map fun d : ℕ => (d : ℤ) - 1

private theorem sum_degreeSteps (ds : List ℕ) :
    (degreeSteps ds).sum = (ds.sum : ℤ) - ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change ((d : ℤ) - 1) + (degreeSteps ds).sum =
      ((d + ds.sum : ℕ) : ℤ) - (ds.length + 1)
    rw [ih]
    push_cast
    ring

private def nonnegativePrefix (ds : List ℕ) : Prop :=
  ∀ k ≤ ds.length, 0 ≤ ((degreeSteps ds).take k).sum

private def negativeReversed (ds : List ℕ) : Prop :=
  ∀ k < ds.length, (((ds.reverse.map fun d : ℕ => (d : ℤ) - 1)).take (k + 1)).sum < 0

private theorem treeExcursion_insert_of_bridge (pre post : List ℕ) (r : ℕ)
    (hbridge : (pre ++ [r] ++ post).sum + 1 = (pre ++ [r] ++ post).length) :
    IsTreeExcursion (degreeSteps (pre ++ [r] ++ post)) ↔
      nonnegativePrefix pre ∧ negativeReversed post := by
  let ds := pre ++ [r] ++ post
  let xs := degreeSteps ds
  have hlen : xs.length = pre.length + 1 + post.length := by
    simp only [xs, ds, degreeSteps, List.length_map, List.length_append, List.length_cons,
      List.length_nil]
  have hxs : xs.sum = -1 := by
    change (degreeSteps ds).sum = -1
    rw [sum_degreeSteps]
    have hb : (ds.sum : ℤ) + 1 = (ds.length : ℤ) := by exact_mod_cast hbridge
    omega
  have hge : ∀ a ∈ xs, -1 ≤ a := by
    intro a ha
    simp only [xs, ds, degreeSteps, List.mem_map] at ha
    obtain ⟨d, hd, rfl⟩ := ha
    omega
  have hrev (k : ℕ) :
      (((ds.reverse.map fun d : ℕ => (d : ℤ) - 1)).take k).sum =
        xs.sum - (xs.take (xs.length - k)).sum := by
    dsimp only [xs]
    simpa only [degreeSteps, List.length_map] using step_take_reverse ds k
  have htake_pre (k : ℕ) (hk : k ≤ pre.length) : xs.take k = (degreeSteps pre).take k := by
    simp only [xs, ds, degreeSteps, List.map_append]
    rw [List.append_assoc]
    exact List.take_append_of_le_length (by simpa only [List.length_map] using hk)
  have htake_post (k : ℕ) (hk : k + 1 ≤ post.length) :
      ((ds.reverse.map fun d : ℕ => (d : ℤ) - 1)).take (k + 1) =
        ((post.reverse.map fun d : ℕ => (d : ℤ) - 1)).take (k + 1) := by
    simp only [ds, List.reverse_append, List.map_append]
    apply List.take_append_of_le_length
    simpa only [List.length_map, List.length_reverse] using hk
  constructor
  · intro htree
    change IsTreeExcursion xs at htree
    have hpre := htree.2.2
    constructor
    · intro k hk
      have hkt : k < xs.length := by simp only [hlen]; omega
      have h := hpre k hkt
      rwa [htake_pre k hk] at h
    · intro k hk
      have hk' : xs.length - (k + 1) < xs.length := by simp only [hlen]; omega
      have h := hpre (xs.length - (k + 1)) hk'
      have hkpost : k + 1 ≤ post.length := by omega
      have hres := hrev (k + 1)
      rw [htake_post k hkpost] at hres
      rw [hres, hxs]
      omega
  · rintro ⟨hpre, hpost⟩
    change IsTreeExcursion xs
    refine ⟨hge, hxs, ?_⟩
    intro k hk
    by_cases hkpre : k ≤ pre.length
    · rw [htake_pre k hkpre]
      exact hpre k hkpre
    · have hkpos : pre.length + 1 ≤ k := by omega
      have hj : xs.length - k - 1 < post.length := by simp only [hlen] at hk ⊢; omega
      have h := hpost (xs.length - k - 1) hj
      have htake : xs.length - (xs.length - k) = k := by omega
      have hk' : xs.length - k - 1 + 1 = xs.length - k := by omega
      have hkpost : xs.length - k ≤ post.length := by simp only [hlen] at hk ⊢; omega
      have hpostTake := htake_post (xs.length - k - 1) (by omega)
      rw [hk'] at hpostTake
      rw [hk'] at h
      rw [← hpostTake, hrev, htake, hxs] at h
      omega

end BGW.LocallyFinite
