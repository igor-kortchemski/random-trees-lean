/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fintype

/-!
# Maximal inequality for centered shuffled partial sums

A first crossing fixes an ordered prefix. Swapping any two surviving positions preserves
its class, giving the class mean of the terminal prefix. Cauchy–Schwarz and the exact
second moment give the first-half bound. Reversal extends it to the full row.
-/

public section

open scoped BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

/-- The sum of the first m coordinates in the displayed permutation. -/
@[expose] def shuffledPrefix {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), a (π i)

private theorem shuffledPrefix_rev {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (π : Equiv.Perm (Fin n)) {j : ℕ} (hj : j ≤ n) :
    shuffledPrefix a (Fin.revPerm.trans π) (n - j) = -shuffledPrefix a π j := by
  have he (i : Fin n) : i.rev.val < n - j ↔ ¬ i.val < j := by
    rw [Fin.val_rev]
    omega
  have hz : ∑ i, a (π i) = 0 := (Equiv.sum_comp π a).trans ha
  classical
  unfold shuffledPrefix
  rw [Finset.sum_filter]
  have hcomp := Equiv.sum_comp Fin.revPerm
    (fun i : Fin n => if i.val < n - j then a ((Fin.revPerm.trans π) i) else 0)
  simp only [Fin.revPerm_apply, Equiv.trans_apply, Fin.rev_rev, he] at hcomp
  change (∑ i : Fin n, if i.val < n - j then a (π i.rev) else 0) = _
  rw [← hcomp, ← Finset.sum_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => i.val < j) (fun i => a (π i))
  rw [hz] at hsplit
  linarith only [hsplit]

/-- Permutations for which some partial sum at or before the given inclusive cutoff reaches the
threshold. -/
@[expose] noncomputable def badPrefixes {n : ℕ} (a : Fin n → ℝ) (r : ℝ) (cutoff : ℕ) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun π =>
    ∃ j : Fin (n + 1), j.val ≤ cutoff ∧ r ≤ |shuffledPrefix a π j.val|

/-- A first-half maximal bound for a zero-sum row gives the full-horizon bound with a
factor of two. -/
theorem badPrefixes_card_le_twice_half {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (r : ℝ) : (badPrefixes a r n).card ≤ 2 * (badPrefixes a r (n / 2)).card := by
  classical
  let H := badPrefixes a r (n / 2)
  let R (π : Equiv.Perm (Fin n)) := Fin.revPerm.trans π
  let P := Finset.univ.filter fun π => R π ∈ H
  have hR (π : Equiv.Perm (Fin n)) : R (R π) = π := by
    ext i
    simp [R]
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := ⟨R, R, hR, hR⟩
  have hP : P.card = H.card := by
    apply Finset.card_bijective e e.bijective
    intro π
    simp [P, e]
  have hsub : badPrefixes a r n ⊆ H ∪ P := by
    intro π hπ
    obtain ⟨j, hj, hr⟩ := (Finset.mem_filter.mp hπ).2
    by_cases h : j.val ≤ n / 2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, j, h, hr⟩))
    · have hj' : n - j.val ≤ n / 2 := by omega
      have hu : n - j.val < n + 1 := by omega
      have hv : r ≤ |shuffledPrefix a (R π) (n - j.val)| := by
        rw [shuffledPrefix_rev a ha π hj, abs_neg]
        exact hr
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨n - j.val, hu⟩, hj', hv⟩⟩))
  apply (Finset.card_le_card hsub).trans
  simpa only [hP, two_mul] using Finset.card_union_le H P

private abbrev positions {n : ℕ} (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < j

private theorem card_positions {n j : ℕ} (hj : j < n) :
    (positions (n := n) j).card = j := by
  rw [show positions j = Finset.Iio (⟨j, hj⟩ : Fin n) by ext i; simp [positions]; rfl]
  exact Fin.card_Iio _

private abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)

private def swapPositions {n : ℕ} (i l : Fin n) : Equiv.Perm (Shuffle n) where
  toFun π := (Equiv.swap i l).trans π
  invFun π := (Equiv.swap i l).trans π
  left_inv π := by ext u; simp
  right_inv π := by ext u; simp

private theorem sum_ratio {α : Type*} (s t : Finset α) (ht : t ⊆ s) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ l ∈ s, f i = f l) :
    (s.card : ℝ) * ∑ i ∈ t, f i = (t.card : ℝ) * ∑ i ∈ s, f i := by
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu⟩ := hs
    rw [Finset.sum_congr rfl (fun i hi => hf i (ht hi) u hu),
      Finset.sum_congr rfl (fun i hi => hf i hi u hu)]
    simp [mul_left_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at ht ⊢
    simp [Finset.subset_empty.mp ht]

private theorem sum_class_prefix {n j m : ℕ} (hj : j ≤ m) (hm : m < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (C : Finset (Shuffle n))
    (hC : ∀ i l : Fin n, j ≤ i.val → j ≤ l.val →
      ∀ π, π ∈ C ↔ swapPositions i l π ∈ C) :
    ((n : ℝ) - j) * ∑ π ∈ C, shuffledPrefix a π m =
      ((n : ℝ) - m) * ∑ π ∈ C, shuffledPrefix a π j := by
  classical
  let f (i : Fin n) := ∑ π ∈ C, a (π i)
  have heq (i l : Fin n) (hi : j ≤ i.val) (hl : j ≤ l.val) : f i = f l := by
    apply Finset.sum_bijective _ (swapPositions i l).bijective (hC i l hi hl)
    intro π _
    simp [swapPositions]
  have hsum (k : ℕ) : ∑ i ∈ (positions k)ᶜ, f i = -∑ π ∈ C, shuffledPrefix a π k := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro π _
    have hz := (Equiv.sum_comp π a).trans ha
    have h := Finset.sum_add_sum_compl (positions k) (fun i => a (π i))
    change _ = -(∑ i ∈ positions k, a (π i))
    linarith only [h, hz]
  have hc (k : ℕ) (hk : k < n) :
      (((positions (n := n) k)ᶜ.card : ℕ) : ℝ) = n - (k : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, card_positions hk, Nat.cast_sub hk.le]
  have h := sum_ratio (positions (n := n) j)ᶜ (positions m)ᶜ (by
    intro i hi
    simp [positions] at hi ⊢
    omega) f (by simpa [positions] using fun i hi l hl => heq i l hi hl)
  rw [hc j (hj.trans_lt hm), hc m hm, hsum, hsum] at h
  linarith only [h]

private theorem terminal_second_moment {n m : ℕ} (hm : m < n) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) :
    (n : ℝ) * (n - 1 : ℝ) * ∑ π : Shuffle n, shuffledPrefix a π m ^ 2 =
      (m : ℝ) * (n - m : ℝ) * (Fintype.card (Shuffle n) : ℝ) * ∑ i, a i ^ 2 := by
  classical
  let A := positions (n := n) m
  let d (i : Fin n) := ∑ π : Shuffle n, a (π i) ^ 2
  let c (i l : Fin n) := ∑ π : Shuffle n, a (π i) * a (π l)
  have dconst (i l : Fin n) : d i = d l := by
    apply Fintype.sum_equiv (swapPositions i l)
    intro π
    simp [swapPositions]
  have diag (i : Fin n) :
      (n : ℝ) * d i = (Fintype.card (Shuffle n) : ℝ) * ∑ u, a u ^ 2 := by
    calc
      _ = ∑ u : Fin n, d u := by simp [fun u => dconst u i]
      _ = _ := by
        dsimp only [d]
        rw [Finset.sum_comm]
        simp [Equiv.sum_comp _ (fun u => a u ^ 2)]
  have row (i : Fin n) (hi : i ∈ A) :
      ((n : ℝ) - 1) * ∑ l ∈ A, c i l = ((n : ℝ) - m) * d i := by
    let U := (Finset.univ : Finset (Fin n)).erase i
    have hconst (l : Fin n) (hl : l ∈ U) (u : Fin n) (hu : u ∈ U) : c i l = c i u := by
      have hli := (Finset.mem_erase.mp hl).1
      have hui := (Finset.mem_erase.mp hu).1
      apply Fintype.sum_equiv (swapPositions l u)
      intro π
      simp [swapPositions, Equiv.swap_apply_of_ne_of_ne hli.symm hui.symm]
    have hsub : A.erase i ⊆ U := Finset.erase_subset_erase _ (Finset.subset_univ _)
    have h := sum_ratio U (A.erase i) hsub (c i) hconst
    have htotal : ∑ l, c i l = 0 := by
      dsimp only [c]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Equiv.sum_comp, ha, mul_zero, Finset.sum_const_zero]
    have hdiag : c i i = d i := by simp [c, d, pow_two]
    have hU := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
      (f := c i) (Finset.mem_univ i)
    have hA := Finset.sum_erase_add (s := A) (f := c i) hi
    rw [htotal, hdiag] at hU
    rw [hdiag] at hA
    have hc : A.card = m := card_positions hm
    have hmpos := Finset.card_pos.mpr ⟨i, hi⟩
    simp only [U, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem hi, hc] at h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ m)] at h
    change (∑ l ∈ U, c i l) + d i = 0 at hU
    simp only [Nat.cast_one] at h
    rw [show ∑ l ∈ U, c i l = -d i by linarith only [hU],
      show ∑ l ∈ A.erase i, c i l = (∑ l ∈ A, c i l) - d i by linarith only [hA]] at h
    linarith only [h]
  have hexpand : (∑ π : Shuffle n, shuffledPrefix a π m ^ 2) =
      ∑ i ∈ A, ∑ l ∈ A, c i l := by
    change (∑ π : Shuffle n, (∑ i ∈ A, a (π i)) ^ 2) = _
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [c, mul_comm]
  rw [hexpand, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl row, Finset.mul_sum]
  calc
    _ = ∑ _i ∈ A, ((n : ℝ) - m) * ((Fintype.card (Shuffle n) : ℝ) * ∑ u, a u ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm, diag]
    _ = _ := by simp [A, card_positions hm]; ring

private theorem prefix_eq_of_agree {n j : ℕ} {a : Fin n → ℝ} {π τ : Shuffle n}
    (h : ∀ i : Fin n, i.val < j → π i = τ i) {k : ℕ} (hk : k ≤ j) :
    shuffledPrefix a π k = shuffledPrefix a τ k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk)]

private theorem first_crossing_energy {n m : ℕ} (hm : m < n) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) {r : ℝ} (hr : 0 < r) :
    (((n : ℝ) - m) * r) ^ 2 * ((badPrefixes a r m).card : ℝ) ≤
      (n : ℝ) ^ 2 * ∑ π : Shuffle n, shuffledPrefix a π m ^ 2 := by
  classical
  let B := badPrefixes a r m
  let hit (π : Shuffle n) (j : ℕ) := r ≤ |shuffledPrefix a π j| ∨ j = m + 1
  have hex (π : Shuffle n) : ∃ j, hit π j := ⟨m + 1, Or.inr rfl⟩
  let first (π : Shuffle n) := Nat.find (hex π)
  let word (π : Shuffle n) (j : ℕ) (i : Fin n) := if i.val < j then some (π i) else none
  let key (π : Shuffle n) := (first π, word π (first π))
  let C (v : ℕ × (Fin n → Option (Fin n))) := B.filter fun π => key π = v
  have crossing (π : Shuffle n) (hπ : π ∈ B) :
      first π ≤ m ∧ r ≤ |shuffledPrefix a π (first π)| := by
    obtain ⟨u, hu, hv⟩ := (Finset.mem_filter.mp hπ).2
    have hle : first π ≤ u.val := Nat.find_min' _ (Or.inl hv : hit π u.val)
    refine ⟨hle.trans hu, ?_⟩
    exact (Nat.find_spec (hex π)).resolve_right (by dsimp only [first] at *; omega)
  have agree (π τ : Shuffle n) (hk : key τ = key π) :
      ∀ i : Fin n, i.val < first π → τ i = π i := by
    intro i hi
    have ht : first τ = first π := congrArg Prod.fst hk
    have hw := congrFun (congrArg Prod.snd hk) i
    simpa [key, word, ht, hi] using hw
  have stable (π τ : Shuffle n) (hπ : π ∈ B)
      (h : ∀ i : Fin n, i.val < first π → π i = τ i) :
      τ ∈ B ∧ key τ = key π := by
    obtain ⟨hm', hc⟩ := crossing π hπ
    have hhit (j : ℕ) (hj : j ≤ first π) : hit π j ↔ hit τ j := by
      simp only [hit, prefix_eq_of_agree (a := a) h hj]
    have ht : first τ ≤ first π :=
      Nat.find_min' _ ((hhit _ le_rfl).mp (Nat.find_spec _))
    have he : first τ = first π := le_antisymm ht
      (Nat.find_min' _ ((hhit _ ht).mpr (Nat.find_spec _)))
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨first π, by omega⟩, hm', ?_⟩, ?_⟩
    · simpa only [← prefix_eq_of_agree (a := a) h le_rfl] using hc
    · apply Prod.ext he
      funext i
      by_cases hi : i.val < first π <;> simp [key, word, he, hi, h]
  let W := (((n : ℝ) - m) * r) ^ 2
  have hclass (π : Shuffle n) (hπ : π ∈ B) :
      W * ((C (key π)).card : ℝ) ≤
        (n : ℝ) ^ 2 * ∑ τ ∈ C (key π), shuffledPrefix a τ m ^ 2 := by
    let j := first π
    let F := C (key π)
    obtain ⟨hj, hhit⟩ := crossing π hπ
    have hmem : π ∈ F := Finset.mem_filter.mpr ⟨hπ, rfl⟩
    have hswap (i l : Fin n) (hi : j ≤ i.val) (hl : j ≤ l.val) (τ : Shuffle n) :
        τ ∈ F → swapPositions i l τ ∈ F := by
      intro ht
      obtain ⟨hB, hk⟩ := Finset.mem_filter.mp ht
      have hfirst : first τ = j := congrArg Prod.fst hk
      have hs := stable τ (swapPositions i l τ) hB (by
        intro u hu
        rw [hfirst] at hu
        have hui : u ≠ i := fun e => (Nat.not_lt_of_ge hi) (e ▸ hu)
        have hul : u ≠ l := fun e => (Nat.not_lt_of_ge hl) (e ▸ hu)
        simp [swapPositions, Equiv.swap_apply_of_ne_of_ne hui hul])
      exact Finset.mem_filter.mpr ⟨hs.1, hs.2.trans hk⟩
    have hmean := sum_class_prefix hj hm a ha F (fun i l hi hl τ =>
      ⟨hswap i l hi hl τ, fun ht => by
        have h' := hswap i l hi hl _ ht
        exact (swapPositions i l).left_inv τ ▸ h'⟩)
    have hval (τ : Shuffle n) (hτ : τ ∈ F) :
        shuffledPrefix a τ j = shuffledPrefix a π j :=
      prefix_eq_of_agree (agree π τ (Finset.mem_filter.mp hτ).2) le_rfl
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul] at hmean
    let avg := ((n : ℝ) - m) * shuffledPrefix a π j / ((n : ℝ) - j)
    have hm' : (m : ℝ) < n := by exact_mod_cast hm
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hden : 0 < (n : ℝ) - j := by linarith
    have havg : (∑ τ ∈ F, shuffledPrefix a τ m) = (F.card : ℝ) * avg := by
      dsimp only [avg]
      rw [← mul_div_assoc, eq_div_iff hden.ne']
      linarith only [hmean]
    have hlow : ((n : ℝ) - m) * r ≤ n * |avg| := by
      have hpos := sub_nonneg.mpr hm'.le
      dsimp only [avg]
      rw [abs_div, abs_mul, abs_of_nonneg hpos, abs_of_pos hden, ← mul_div_assoc,
        le_div_iff₀ hden]
      have h₁ := mul_le_mul_of_nonneg_left hhit hpos
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h₃ := mul_nonneg (mul_nonneg hpos hr.le) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith only [h₂, h₃]
    have hsquare := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hm'.le) hr.le) hlow 2
    rw [mul_pow (n : ℝ), sq_abs] at hsquare
    have hCS := sq_sum_le_card_mul_sum_sq (s := F) (f := fun τ => shuffledPrefix a τ m)
    rw [havg, mul_pow] at hCS
    have hcount : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨π, hmem⟩)
    have hjensen : (F.card : ℝ) * avg ^ 2 ≤ ∑ τ ∈ F, shuffledPrefix a τ m ^ 2 := by
      apply (mul_le_mul_iff_right₀ hcount).mp
      linarith only [hCS]
    calc
      _ ≤ ((n : ℝ) ^ 2 * avg ^ 2) * F.card := mul_le_mul_of_nonneg_right hsquare hcount.le
      _ = (n : ℝ) ^ 2 * (F.card * avg ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hjensen (sq_nonneg _)
  have hmaps (π : Shuffle n) (hπ : π ∈ B) : key π ∈ B.image key :=
    Finset.mem_image_of_mem key hπ
  have hc := Finset.card_eq_sum_card_fiberwise hmaps
  have hs := Finset.sum_fiberwise_of_maps_to hmaps (fun π => shuffledPrefix a π m ^ 2)
  change W * (B.card : ℝ) ≤ _
  calc
    _ = ∑ v ∈ B.image key, W * ((C v).card : ℝ) := by
      rw [← Finset.mul_sum, hc]
      push_cast
      rfl
    _ ≤ ∑ v ∈ B.image key, (n : ℝ) ^ 2 * ∑ τ ∈ C v, shuffledPrefix a τ m ^ 2 := by
      apply Finset.sum_le_sum
      rintro v hv
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hv
      exact hclass π hπ
    _ = (n : ℝ) ^ 2 * ∑ π ∈ B, shuffledPrefix a π m ^ 2 := by
      rw [← Finset.mul_sum, ← hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun π _ _ => sq_nonneg _)) (sq_nonneg _)

/-- The first-half crossing count for a centered row sampled without replacement. -/
theorem shuffledPrefix_firstHalf_bound {n : ℕ} (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ((badPrefixes a r (n / 2)).card : ℝ) ≤
      2 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 := by
  classical
  by_cases hn : n < 2
  · have hm : n / 2 = 0 := by omega
    have he : badPrefixes a r 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro π hπ
      obtain ⟨j, hj, hc⟩ := (Finset.mem_filter.mp hπ).2
      simp [Nat.eq_zero_of_le_zero hj, shuffledPrefix, hr.not_ge] at hc
    rw [hm, he]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  let m := n / 2
  have hm : m < n := by dsimp [m]; omega
  have E := first_crossing_energy hm a ha hr
  have V := terminal_second_moment hm a ha
  let Q := (Fintype.card (Shuffle n) : ℝ) * ∑ i, a i ^ 2
  let R := r ^ 2 * ((badPrefixes a r m).card : ℝ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hm' : (m : ℝ) ≤ (n : ℝ) - m := by
    have h : m + m ≤ n := by dsimp [m]; omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast h)
  have hpos : 0 < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hm)
  have h : ((n : ℝ) - m) * ((n - 1 : ℝ) * R) ≤ n * m * Q := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    have hE := mul_le_mul_of_nonneg_left E (show 0 ≤ (n : ℝ) - 1 by linarith)
    dsimp only [R, Q]
    linear_combination (norm := (ring_nf; norm_num)) hE + (n : ℝ) * V
  change R ≤ _
  apply (mul_le_mul_iff_right₀ (mul_pos hpos (show 0 < (n : ℝ) - 1 by linarith))).mp
  have hmQ := mul_le_mul_of_nonneg_right hm' (mul_nonneg (Nat.cast_nonneg n) hQ)
  have hnQ := mul_nonneg (sub_nonneg.mpr hn') (mul_nonneg hpos.le hQ)
  dsimp only [Q] at *
  linarith only [h, hmQ, hnQ]

end BGW.Skorokhod.ExchangeableBlockBridge
