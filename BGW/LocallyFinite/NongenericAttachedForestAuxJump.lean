/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Skorokhod.Jump
public import BGW.Skorokhod.Postcomp

/-! Private path-jump calculations for `NongenericAttachedForest`. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Classical
open BGW.Skorokhod (D maxJump realStepPath)
open BGW.Probability.BridgeConvergence (driftPath)

noncomputable section

lemma maxJump_le_iff {T u : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) (f : D T ℝ) :
    maxJump f ≤ u ↔ ∀ t : Set.Icc (0 : ℝ) T, f t - Function.leftLim f t ≤ u := by
  let : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  exact ⟨fun h t => (le_max_left _ _).trans
    ((le_ciSup (BGW.Skorokhod.bddAbove_maxJump f) t).trans h),
    fun h => ciSup_le fun t => max_le (h t) hu⟩
lemma leftLim_driftPath (c : ℝ) (f : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    Function.leftLim (driftPath c f) t = Function.leftLim f t - c * (t : ℝ) := by
  by_cases ht : t = 0
  · subst t
    simp only [leftLim_eq_of_isBot (a := (0 : Set.Icc (0 : ℝ) 1)) isBot_bot]
    change f 0 - c * (0 : ℝ) = f 0 - c * (0 : ℝ)
    rfl
  · have ht0 : (0 : Set.Icc (0 : ℝ) 1) < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (nhdsWithin t (Set.Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hlin : Tendsto (fun s : Set.Icc (0 : ℝ) 1 => c * (s : ℝ))
        (𝓝[<] t) (𝓝 (c * (t : ℝ))) :=
      (continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    apply leftLim_eq_of_tendsto
    exact (BGW.Skorokhod.isCadlag f).tendsto_nhdsLT_leftLim t |>.sub hlin
lemma maxJump_driftPath (c : ℝ) (f : D 1 ℝ) :
    maxJump (driftPath c f) = maxJump f := by
  unfold maxJump
  apply iSup_congr
  intro t
  rw [leftLim_driftPath]
  change max (f t - c * (t : ℝ) - (Function.leftLim f t - c * (t : ℝ))) 0 = _
  apply congrArg (fun x => max x 0)
  ring
lemma realStepPath_jump_le_iff {T u B : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hB : 0 < B) {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ) :
    maxJump (realStepPath T n B ω) ≤ u ↔
      ∀ j < ⌊(n : ℝ) * T⌋₊, ω j ≤ u * B := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [maxJump_le_iff hT hu]
  let f := realStepPath T n B ω
  have hi (t : Set.Icc (0 : ℝ) T) (ht : 0 < (t : ℝ)) :
      Function.leftLim f t =
        BGW.Probability.RealWalk.partialSum ω ⌈(n : ℝ) * (t : ℝ) - 1⌉₊ / B := by
    let k := ⌈(n : ℝ) * (t : ℝ) - 1⌉₊
    have hk : (k : ℝ) < (n : ℝ) * (t : ℝ) := by
      rcases le_or_gt ((n : ℝ) * (t : ℝ)) 1 with h | h
      · have hz : k = 0 := Nat.ceil_eq_zero.mpr (sub_nonpos.mpr h)
        simpa [hz] using mul_pos hnR ht
      · have hh := Nat.ceil_lt_add_one (sub_nonneg.mpr h.le)
        change (k : ℝ) < (n : ℝ) * (t : ℝ) - 1 + 1 at hh
        linarith
    have hk' : (n : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1 := by
      linarith [Nat.le_ceil ((n : ℝ) * (t : ℝ) - 1)]
    let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt
      ⟨⟨0, le_rfl, hT⟩, ht⟩
    apply leftLim_eq_of_tendsto
    have hleft : ∀ᶠ s : Set.Icc (0 : ℝ) T in 𝓝[<] t, (k : ℝ) < (n : ℝ) * (s : ℝ) :=
      ((show Continuous (fun s : Set.Icc (0 : ℝ) T => (n : ℝ) * (s : ℝ)) by
        fun_prop).tendsto t
        |>.eventually (lt_mem_nhds hk)).filter_mono nhdsWithin_le_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [hleft, self_mem_nhdsWithin] with s hks hst
    have hfloor : ⌊(n : ℝ) * (s : ℝ)⌋₊ = k :=
      Nat.floor_eq_on_Ico k _ ⟨hks.le, (mul_lt_mul_of_pos_left hst hnR).trans_le hk'⟩
    change BGW.Probability.RealWalk.partialSum ω k / B =
      BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (s : ℝ)⌋₊ / B
    rw [hfloor]
  constructor
  · intro h j hj
    have hjt : ((j : ℝ) + 1) / n ≤ T := (div_le_iff₀ hnR).2 (by
      have hh := Nat.floor_le (mul_nonneg hnR.le hT)
      have hj' : (j : ℝ) + 1 ≤ (⌊(n : ℝ) * T⌋₊ : ℝ) := by exact_mod_cast hj
      simpa only [mul_comm, Function.comp_def] using hj'.trans hh)
    let t : Set.Icc (0 : ℝ) T := ⟨((j : ℝ) + 1) / n, by positivity, hjt⟩
    have ht : 0 < (t : ℝ) := by dsimp [t]; positivity
    have hnt : (n : ℝ) * (t : ℝ) = (j : ℝ) + 1 := by dsimp [t]; field_simp
    have ht' := h t
    change f t - Function.leftLim f t ≤ u at ht'
    rw [hi t ht] at ht'
    change BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / B -
      BGW.Probability.RealWalk.partialSum ω ⌈(n : ℝ) * (t : ℝ) - 1⌉₊ / B ≤ u at ht'
    rw [hnt, add_sub_cancel_right, Nat.ceil_natCast, ← Nat.cast_succ, Nat.floor_natCast,
      ← sub_div, BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ,
      ← BGW.Probability.RealWalk.partialSum] at ht'
    rw [add_sub_cancel_left] at ht'
    exact (div_le_iff₀ hB).mp ht'
  · intro h t
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have hbot : IsBot t := fun s => by
        change (t : ℝ) ≤ (s : ℝ)
        rw [← ht]
        exact s.2.1
      simpa only [leftLim_eq_of_isBot hbot, sub_self] using hu
    change f t - Function.leftLim f t ≤ u
    rw [hi t ht]
    let k := ⌈(n : ℝ) * (t : ℝ) - 1⌉₊
    let j := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hj : (j : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hnR.le ht.le)
    have hj' : (n : ℝ) * (t : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkj : k ≤ j := Nat.ceil_le.mpr (by linarith)
    have hjk : j ≤ k + 1 := by
      have hh := Nat.le_ceil ((n : ℝ) * (t : ℝ) - 1)
      exact_mod_cast (show (j : ℝ) ≤ (k : ℝ) + 1 by linarith)
    change BGW.Probability.RealWalk.partialSum ω j / B -
      BGW.Probability.RealWalk.partialSum ω k / B ≤ u
    rcases Nat.eq_or_lt_of_le hkj with he | he
    · rwa [he, sub_self]
    have hkn : k < ⌊(n : ℝ) * T⌋₊ :=
      he.trans_le (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hnR.le))
    have hsucc : j = k + 1 := by omega
    rw [hsucc, ← sub_div, BGW.Probability.RealWalk.partialSum,
      Finset.sum_range_succ, ← BGW.Probability.RealWalk.partialSum, add_sub_cancel_left]
    apply (div_le_iff₀ hB).2
    exact h k hkn

lemma leftLim_postcomp_div (c : ℝ) (f : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    Function.leftLim (D.postcomp ⟨fun x : ℝ => x / c, by fun_prop⟩ f) t =
      Function.leftLim f t / c := by
  by_cases ht : t = 0
  · subst t
    simp [leftLim_eq_of_isBot (a := (0 : Set.Icc (0 : ℝ) 1)) isBot_bot]
  · have ht0 : (0 : Set.Icc (0 : ℝ) 1) < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (nhdsWithin t (Set.Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    apply leftLim_eq_of_tendsto
    exact ((BGW.Skorokhod.isCadlag f).tendsto_nhdsLT_leftLim t).div_const c

lemma maxJump_postcomp_div {c : ℝ} (hc : 0 < c) (f : D 1 ℝ) :
    maxJump (D.postcomp ⟨fun x : ℝ => x / c, by fun_prop⟩ f) = maxJump f / c := by
  unfold maxJump
  simp_rw [leftLim_postcomp_div, D.postcomp_apply]
  change (⨆ t, max (f t / c - Function.leftLim f t / c) 0) =
    (⨆ t, max (f t - Function.leftLim f t) 0) / c
  rw [div_eq_mul_inv, mul_comm, Real.mul_iSup_of_nonneg (inv_nonneg.mpr hc.le)]
  apply iSup_congr
  intro t
  rw [show f t / c - Function.leftLim f t / c =
      c⁻¹ * (f t - Function.leftLim f t) by field_simp]
  rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hc.le), mul_zero]

lemma list_foldr_max_cast_le_iff (xs : List ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ((xs.foldr max 0 : ℕ) : ℝ) ≤ q ↔
      ∀ j < xs.length, (((xs[j]?.getD 0 : ℕ) : ℝ)) ≤ q := by
  induction xs with
  | nil => simp [hq]
  | cons a xs ih =>
      rw [List.foldr_cons, Nat.cast_max, max_le_iff]
      constructor
      · rintro ⟨ha, htail⟩ j hj
        cases j with
        | zero => simpa using ha
        | succ j =>
            apply ih.mp htail j
            simp only [List.length_cons] at hj
            omega
      · intro h
        constructor
        · simpa using h 0 (by simp)
        · apply ih.mpr
          intro j hj
          simpa using h (j + 1) (by simp; omega)

end

end BGW.LocallyFinite.NongenericAttachedForest
