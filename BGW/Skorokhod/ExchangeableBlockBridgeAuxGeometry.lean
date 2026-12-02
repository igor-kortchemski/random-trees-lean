/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.ExchangeableBlockBridgeAuxCoupling
public import BGW.Skorokhod.ExchangeableBlockBridgeAuxGrid
import BGW.Skorokhod.VervaatWindow
import BGW.Skorokhod.Continuous

/-!
# Reconstructing the bridge from its marked grid row

After survivor centering, the grid values differ from a multiple of a one-jump bridge
by exactly the residual prefixes. The window identifies the multiplier on a quarter
containing neither the mark nor the exceptional window.
-/

@[expose] public section

noncomputable section

open Set

namespace BGW.Skorokhod.ExchangeableBlockBridge

private theorem prefix_succ {n k : ℕ} (hk : k < n) (a : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    shuffledPrefix a π (k + 1) = shuffledPrefix a π k + a (π ⟨k, hk⟩) := by
  let A := Finset.univ.filter fun i : Fin n => i.val < k
  have h : (Finset.univ.filter fun i : Fin n => i.val < k + 1) = insert ⟨k, hk⟩ A := by
    ext i
    simp [A, Fin.ext_iff]
    omega
  unfold shuffledPrefix
  rw [h, Finset.sum_insert (by simp [A]), add_comm]

/-- The error of the affine one-jump representation at every grid point is the
corresponding prefix of the centered surviving row. -/
theorem exists_grid_height {n : ℕ} (hn : 2 ≤ n) (v : ℕ → ℝ) (v0 : v 0 = 0)
    (vn : v n = 0) (x : Fin n → ℝ) (I : Fin n) (π : Equiv.Perm (Fin n))
    (h : ∀ i : Fin n, x (π i) = v (i.val + 1) - v i.val + 1 / n) :
    ∃ H : ℝ, ∀ j ≤ n, v j - H * ((if (π.symm I).val < j then 1 else 0) - (j : ℝ) / n) =
      shuffledPrefix (survivorRow x I) π j := by
  classical
  let a := survivorRow x I
  let c := (∑ i ∈ Finset.univ.erase I, x i) / (n - 1 : ℕ)
  let H := x I - c
  let J := π.symm I
  have hpos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have step (k : ℕ) (hk : k ≤ n) : v k = shuffledPrefix a π k +
      (k : ℝ) * (c - 1 / n) + (if J.val < k then H else 0) := by
    induction k with
    | zero => simp [v0, shuffledPrefix]
    | succ k ih =>
      have hk' : k < n := hk
      let i : Fin n := ⟨k, hk'⟩
      have he := h i
      change x (π i) = v (k + 1) - v k + 1 / n at he
      rw [prefix_succ hk', Nat.cast_succ]
      rw [ih hk'.le] at he
      by_cases eq : i = J
      · have hh : π i = I := eq ▸ π.apply_symm_apply I
        have hval : J.val = k := (congrArg Fin.val eq).symm
        rw [hh, hval, ite_eq_right (lt_irrefl k)] at he
        simp only [a, survivorRow, show π ⟨k, hk'⟩ = I from hh, hval, Nat.lt_succ_self,
          H, ↓reduceIte]
        change x I = v (k + 1) - (shuffledPrefix (survivorRow x I) π k + _ + 0) + _ at he
        linarith only [he]
      · have hh : π i ≠ I := fun e => eq (π.eq_symm_apply.mpr e)
        have hval : J.val ≠ k := fun e => eq (Fin.ext e.symm)
        have heq : J.val < k + 1 ↔ J.val < k := by omega
        simp only [heq, survivorRow, a, ite_eq_right (show π ⟨k, hk'⟩ ≠ I from hh)]
        change _ = _ + (x (π i) - c) + _ + _
        linarith only [he]
  have hc : (n : ℝ) * c + H = 1 := by
    have hc : ((n : ℝ) - 1) * c = ∑ i ∈ Finset.univ.erase I, x i := by
      have hh : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      dsimp only [c]
      rw [← hh, ← mul_div_assoc, mul_div_cancel_left₀ _
        (by exact_mod_cast (by omega : n - 1 ≠ 0))]
    have hz : ∑ i, a i = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ I)]
      have hs (i : Fin n) (hi : i ∈ Finset.univ.erase I) : a i = x i - c :=
        ite_eq_right (Finset.mem_erase.mp hi).1
      rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp [a, survivorRow, Nat.cast_sub (by omega : 1 ≤ n), ← hc]
    have hp := step n le_rfl
    have hm : shuffledPrefix a π n = 0 := by
      simpa [shuffledPrefix] using (Equiv.sum_comp π a).trans hz
    rw [vn, hm, ite_eq_left J.isLt, zero_add] at hp
    field_simp [hpos] at hp
    linarith only [hp]
  refine ⟨H, fun j hj => ?_⟩
  rw [step j hj]
  by_cases his : J.val < j
  all_goals
    change _ - H * ((if J.val < j then 1 else 0) - _) = _
    simp only [his, reduceIte]
    field_simp [hpos]
    linear_combination (j : ℝ) * hc

private theorem height_from_quarters (f : ℝ → ℝ) (u g H e r : ℝ)
    (he : e ≤ 1 / 4)
    (ha : ∀ j : Fin 5, let t := (j : ℝ) / 4
      |f t - H * ((if g ≤ t then 1 else 0) - t)| ≤ r)
    (hleft : ∀ j : Fin 5, let t := (j : ℝ) / 4; t ≤ u → |f t + t| ≤ e)
    (hright : ∀ j : Fin 5, let t := (j : ℝ) / 4; u + e ≤ t → |f t - (1 - t)| ≤ e) :
    |H - 1| ≤ 8 * (r + e) := by
  have pair (i : Fin 4) (l t : ℝ) (hl : (i.castSucc : ℝ) / 4 = l)
      (ht : (i.succ : ℝ) / 4 = t) (hd : t - l = 1 / 4)
      (hw : t ≤ u ∨ u + e ≤ l) (hg : g ≤ l ∨ t < g) : |H - 1| ≤ 8 * (r + e) := by
    have h₁ := ha i.castSucc
    have h₂ := ha i.succ
    dsimp only at h₁ h₂
    rw [hl] at h₁
    rw [ht] at h₂
    have hlt : l ≤ t := by linarith
    have hh : ∃ K : ℝ, |f l - (K - l)| ≤ e ∧ |f t - (K - t)| ≤ e := by
      rcases hw with h | h
      · have hL := hleft i.castSucc
        have hR := hleft i.succ
        dsimp only at hL hR
        rw [hl] at hL
        rw [ht] at hR
        exact ⟨0, by simpa using hL (hlt.trans h), by simpa using hR h⟩
      · have hL := hright i.castSucc
        have hR := hright i.succ
        dsimp only at hL hR
        rw [hl] at hL
        rw [ht] at hR
        exact ⟨1, hL h, hR (h.trans hlt)⟩
    obtain ⟨K, h₃, h₄⟩ := hh
    have heq : (if g ≤ t then (1 : ℝ) else 0) = (if g ≤ l then 1 else 0) := by
      rcases hg with h | h
      · simp [h, h.trans hlt]
      · simp [h.not_ge, (hlt.trans_lt h).not_ge]
    rw [heq] at h₂
    have hx := congrArg (H * ·) hd
    rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [hx, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, hd]
  have h₀ := pair 0 0 (1/4) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := pair 1 (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := pair 2 (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := pair 3 (3/4) 1 (by norm_num) (by norm_num) (by norm_num)
  by_cases hu : 1 / 2 ≤ u
  · by_cases hg : g ≤ 1 / 4
    · exact h₁ (Or.inl hu) (Or.inl hg)
    · exact h₀ (Or.inl (by linarith)) (Or.inr (lt_of_not_ge hg))
  by_cases hu' : u + e ≤ 1 / 2
  · by_cases hg : g ≤ 3 / 4
    · exact h₃ (Or.inr (by linarith)) (Or.inl hg)
    · exact h₂ (Or.inr hu') (Or.inr (lt_of_not_ge hg))
  by_cases hg : g ≤ 3 / 4
  · exact h₃ (Or.inr (by linarith)) (Or.inl hg)
  · exact h₀ (Or.inl (by linarith)) (Or.inr (by linarith))

/-- On a regular quarter grid, the source window identifies the marked height and
a time change moves the marked grid endpoint to its sampled time. -/
theorem projected_dist_le {q : ℕ} (hq : 0 < q) (b B : D 1 ℝ) (s u : unitInterval)
    (J : Fin (4 * q)) (hs : gridIndex (4 * q) (by omega) s = J)
    {e r H : ℝ} (he : e ≤ 1 / 4)
    (hl : ∀ t : unitInterval, (t : ℝ) ≤ u → |b t + (t : ℝ)| ≤ e)
    (hr : ∀ t : unitInterval, (u : ℝ) + e ≤ t → |b t - (1 - (t : ℝ))| ≤ e)
    (hB : ∀ t : unitInterval, B t = (if s ≤ t then 1 else 0) - (t : ℝ))
    (hgrid : ∀ j ≤ 4 * q, |b (gridPoint (4 * q) j) -
      H * ((if J.val < j then 1 else 0) - (j : ℝ) / (4 * q : ℕ))| ≤ r)
    (hs0 : 2 / (4 * q : ℕ) < (s : ℝ)) (hs1 : (s : ℝ) + 2 / (4 * q : ℕ) < 1) :
    dist (gridProjection (4 * q) b) B ≤ r + 8 * (r + e) + 2 / (4 * q : ℕ) := by
  let n := 4 * q
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let g := gridPoint n (J.val + 1)
  have hg : (g : ℝ) = ((J.val : ℝ) + 1) / n := by
    dsimp only [g]
    rw [coe_gridPoint J.isLt, Nat.cast_succ]
  have threshold (t : unitInterval) : g ≤ t ↔ J.val < ⌊(n : ℝ) * t⌋₊ := by
    change (g : ℝ) ≤ t ↔ _
    rw [hg, div_le_iff₀ hn', mul_comm (t : ℝ)]
    simpa only [Nat.cast_succ, Nat.succ_le_iff] using
      (Nat.le_floor_iff (n := J.val + 1) (mul_nonneg hn'.le t.2.1)).symm
  have idx : ⌊(n : ℝ) * s⌋₊ = J.val :=
    (gridIndex_val hn (by linarith [show 0 < 2 / (n : ℝ) by positivity] : (s : ℝ) < 1)).symm.trans
      (congrArg Fin.val hs)
  have hnear : |(g : ℝ) - s| ≤ 1 / n := by
    have h₁ := Nat.floor_le (mul_nonneg hn'.le s.2.1)
    have h₂ := Nat.lt_floor_add_one ((n : ℝ) * s)
    rw [idx] at h₁ h₂
    rw [hg, show ((J.val : ℝ) + 1) / n - s = ((J.val : ℝ) + 1 - n * s) / n by
      field_simp, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]
  let f (z : ℝ) := b (Set.projIcc 0 1 zero_le_one z)
  have htime (j : Fin 5) : (gridPoint n (j.val * q) : ℝ) = (j : ℝ) / 4 := by
    rw [coe_gridPoint (Nat.mul_le_mul_right q (by omega : j.val ≤ 4))]
    push_cast
    field_simp
  have hf (j : Fin 5) : f ((j : ℝ) / 4) = b (gridPoint n (j.val * q)) := by
    apply congrArg b
    rw [← htime]
    exact Set.projIcc_val _ _
  have height : |H - 1| ≤ 8 * (r + e) := by
    apply height_from_quarters f u g H e r he
    · intro j
      dsimp only
      rw [hf]
      have hj := Nat.mul_le_mul_right q (by omega : j.val ≤ 4)
      have ht := htime j
      rw [coe_gridPoint hj] at ht
      have hcomp : (g : ℝ) ≤ (j : ℝ) / 4 ↔ J.val < j.val * q := by
        rw [← ht, hg, div_le_div_iff_of_pos_right hn']
        exact_mod_cast (Iff.rfl : J.val + 1 ≤ j.val * q ↔ _)
      simp only [hcomp]
      rw [← ht]
      exact hgrid _ hj
    · intro j
      dsimp only
      intro hj
      rw [hf, ← htime]
      exact hl _ (by rwa [htime])
    · intro j
      dsimp only
      intro hj
      rw [hf, ← htime]
      exact hr _ (by rwa [htime])
  have her := (abs_nonneg _).trans (hgrid 0 (Nat.zero_le _))
  have he' := (abs_nonneg _).trans (hl 0 u.2.1)
  have hm : 0 < 1 / (n : ℝ) := by positivity
  have hsmall : 1 / (n : ℝ) < 2 / n := div_lt_div_of_pos_right (by norm_num) hn'
  obtain ⟨σ, hσ, -, hmove⟩ := exists_local_timeChange s g (η := 2 / n)
    (hm.trans hsmall) hs0.le hs1.le (hnear.trans_lt hsmall)
  rw [dist_comm, dist_eq_j1Dist]
  apply (j1Dist_le_timeChange_cost zero_le_one B _ σ).trans
  apply max_le
  · apply ciSup_le
    intro t
    exact ((hmove t).trans hnear).trans (by linarith)
  · apply ciSup_le
    intro t
    let j := ⌊(n : ℝ) * (σ t : ℝ)⌋₊
    have hj : j ≤ n := floor_le_grid n (σ t)
    let y := (j : ℝ) / n
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hj)
    have hc : J.val < j ↔ s ≤ t := (threshold _).symm.trans (hσ ▸ σ.le_iff_le)
    have hb := hgrid j hj
    change |b (gridPoint n j) - H * ((if J.val < j then 1 else 0) - y)| ≤ r at hb
    simp only [hc] at hb
    let z : ℝ := if s ≤ t then 1 else 0
    have hz : |z - y| ≤ 1 := by dsimp [z]; split <;> rw [abs_le] <;> constructor <;> linarith
    have hheight := abs_mul (H - 1) (z - y)
    have hprod := mul_le_mul height hz (abs_nonneg _) (by linarith : 0 ≤ 8 * (r + e))
    rw [← hheight, mul_one] at hprod
    have h₁ := Nat.floor_le (mul_nonneg hn'.le (σ t).2.1)
    have h₂ := Nat.lt_floor_add_one ((n : ℝ) * (σ t : ℝ))
    have hfloor : y ≤ (σ t : ℝ) ∧ (σ t : ℝ) ≤ y + 1 / n := by
      constructor
      · exact (div_le_iff₀ hn').mpr (by simpa [j, mul_comm] using h₁)
      · dsimp only [y]
        rw [← add_div, le_div_iff₀ hn']
        simpa only [mul_comm, j] using h₂.le
    have hdisp := abs_le.mp ((hmove t).trans hnear)
    rw [Real.dist_eq, hB]
    change |(z - (t : ℝ)) - b (gridPoint n j)| ≤ r + 8 * (r + e) + 2 / (n : ℝ)
    rw [show 2 / (n : ℝ) = 1 / n + 1 / n by ring]
    change |b (gridPoint n j) - H * (z - y)| ≤ r at hb
    rw [abs_le] at hprod hb ⊢
    constructor <;> linarith only [hb.1, hb.2, hprod.1, hprod.2,
      hfloor.1, hfloor.2, hdisp.1, hdisp.2]

end BGW.Skorokhod.ExchangeableBlockBridge
