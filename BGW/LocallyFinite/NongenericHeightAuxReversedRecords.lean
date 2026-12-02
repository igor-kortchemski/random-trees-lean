/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxRenewal
public import BGW.Probability.RandomWalk.LastLadder

/-! Reversal converts backward height counts into positive weak ascending records. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open BGW.Probability.RandomWalk

/-- Read a finite word as a walk, continuing with zero increments after the word ends. -/
def wordWalk (ds : List ℤ) (i : ℕ) : ℤ := (ds[i]?).getD 0

private lemma walkPath_wordWalk (ds : List ℤ) {i : ℕ} (hi : i ≤ ds.length) :
    walkPath (wordWalk ds) i = wordSum ds i := by
  have he : List.ofFn (fun j : Fin i => wordWalk ds j) = ds.take i := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hi])
    intro j hj₁ hj₂
    have hj : j < ds.length := (by simpa using hj₁ : j < i).trans_le hi
    simp only [List.getElem_ofFn, List.getElem_take, wordWalk, List.getElem?_eq_getElem hj,
      Option.getD_some]
  rw [walkPath, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn, he]
  rfl

lemma wordHeight_eq_reversed_recordCount (ds : List ℤ) {i : ℕ} (hi : i ≤ ds.length) :
    wordHeight ds i = recordCount (wordWalk (ds.take i).reverse) i := by
  classical
  let zs := ds.take i
  have hlen : zs.length = i := List.length_take_of_le hi
  let A := (Finset.range i).filter fun j =>
    ∀ k, j ≤ k → k ≤ i → wordSum ds j ≤ wordSum ds k
  let B := (Finset.range i).filter fun j => weakRecord (wordWalk zs.reverse) (j + 1)
  have hsum (j : ℕ) (hj : j ≤ i) :
      walkPath (wordWalk zs.reverse) j = wordSum zs i - wordSum ds (i - j) := by
    rw [walkPath_wordWalk _ (by simpa only [List.length_reverse, hlen] using hj),
      wordSum_reverse zs _ (hlen.symm ▸ hj), hlen]
    simp [zs, wordSum, List.take_take]
  have hmem (j : ℕ) (hj : j < i) : j ∈ A ↔ i - j - 1 ∈ B := by
    constructor
    · intro hA
      have h := (Finset.mem_filter.mp hA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro k hk
      rw [hsum k (by omega), hsum _ (by omega)]
      have hh := h (i - k) (by omega) (Nat.sub_le _ _)
      rw [show i - (i - j - 1 + 1) = j by omega]
      omega
    · intro hB
      have h := (Finset.mem_filter.mp hB).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩
      intro k hjk hki
      have hh := h (i - k) (by omega)
      rw [hsum _ (by omega), hsum _ (by omega),
        show i - (i - k) = k by omega, show i - (i - j - 1 + 1) = j by omega] at hh
      omega
  change A.card = B.card
  apply Finset.card_bij (fun j _ => i - j - 1)
  · intro j hj
    exact (hmem j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).mp hj
  · intro a ha b hb he
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hlt : i - j - 1 < i := by omega
    have he : i - (i - j - 1) - 1 = j := by omega
    exact ⟨i - j - 1, (hmem _ hlt).mpr (he.symm ▸ hj), he⟩

lemma terminalShift_eq_lastWeakLadder (ds : List ℤ) :
    terminalShift ds = lastWeakLadder ds.length (wordWalk ds.reverse) := by
  let h := ds.length
  let s := lastWeakLadder h (wordWalk ds.reverse)
  let b := h - s
  have ⟨hs, _, hweak, hafter⟩ := lastWeakLadder_mem h (wordWalk ds.reverse)
  change s ≤ h at hs
  change ∀ k ≤ s, walkPath (wordWalk ds.reverse) k ≤ walkPath (wordWalk ds.reverse) s at hweak
  change ∀ k ≤ h, s < k → walkPath (wordWalk ds.reverse) k <
    walkPath (wordWalk ds.reverse) s at hafter
  have hpath (j : ℕ) (hj : j ≤ h) :
      walkPath (wordWalk ds.reverse) j = wordSum ds h - wordSum ds (h - j) := by
    rw [walkPath_wordWalk _ (by simpa only [List.length_reverse] using hj)]
    exact wordSum_reverse ds j hj
  let S := {j | j ≤ h ∧ ∀ k ≤ h, wordSum ds j ≤ wordSum ds k}
  have hb : b ∈ S := by
    refine ⟨Nat.sub_le _ _, fun k hk => ?_⟩
    by_cases hk' : k < b
    · have hh := hafter (h - k) (Nat.sub_le _ _) (by dsimp [b] at hk'; omega)
      rw [hpath _ (Nat.sub_le _ _), hpath _ hs, show h - (h - k) = k by omega] at hh
      exact (by dsimp [b]; omega : wordSum ds b < wordSum ds k).le
    · have hh := hweak (h - k) (by dsimp [b] at hk'; omega)
      rw [hpath _ (Nat.sub_le _ _), hpath _ hs, show h - (h - k) = k by omega] at hh
      dsimp [b]
      omega
  have hmin : sInf S = b := by
    refine (Nat.sInf_le hb).antisymm (le_of_not_gt fun hlt => ?_)
    have hi : sInf S ∈ S := Nat.sInf_mem ⟨b, hb⟩
    have hh := hafter (h - sInf S) (Nat.sub_le _ _) (by dsimp [b] at hlt; omega)
    rw [hpath _ (Nat.sub_le _ _), hpath _ hs, show h - (h - sInf S) = sInf S by omega] at hh
    have hle := hi.2 b hb.1
    dsimp [b] at hle
    omega
  change h - sInf S = s
  rw [hmin]
  dsimp [b]
  omega

end BGW.LocallyFinite.NongenericHeight
