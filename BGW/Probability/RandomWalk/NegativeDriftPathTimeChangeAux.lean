/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.Basic
public import BGW.Probability.RandomWalk.NegativeDriftPathAux

/-!
# Aligning the jump and controlling the rescaled suffix
-/

public section

open Filter MeasureTheory Set BGW.Skorokhod
open scoped Topology

namespace BGW.Skorokhod

/-- A two-piece affine time change sends time one to the comparison jump time. -/
theorem exists_align_timeChange {T r : ℝ} (hT : 1 < T) (hr : 0 < r) (hrT : r < T) :
    ∃ σ : TimeChange T,
      (∀ t : Icc (0 : ℝ) T, 1 ≤ (t : ℝ) ↔ r ≤ (σ t : ℝ)) ∧
      ∀ t : Icc (0 : ℝ) T, |(σ t : ℝ) - t| ≤ |r - 1| := by
  let c := (T - r) / (T - 1)
  let F (t : ℝ) := if t ≤ 1 then r * t else r + c * (t - 1)
  have hc : 0 < c := div_pos (sub_pos.mpr hrT) (sub_pos.mpr hT)
  have hF (t : ℝ) (ht : 1 ≤ t) : F t = r + c * (t - 1) := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [F]
    · simp [F, ht.not_ge]
  have h0 : F 0 = 0 := by norm_num [F]
  have h1 : F 1 = r := by simp [F]
  have htop : F T = T := by
    rw [hF T hT.le]
    have he : c * (T - 1) = T - r := div_mul_cancel₀ _ (sub_ne_zero.mpr hT.ne')
    linarith
  have hmono : StrictMono F := by
    intro s t hst
    by_cases hs : s ≤ 1
    · by_cases ht : t ≤ 1
      · simpa [F, hs, ht] using mul_lt_mul_of_pos_left hst hr
      · rw [show F s = r * s from ite_eq_left hs, hF t (lt_of_not_ge ht).le]
        have h₁ := mul_le_mul_of_nonneg_left hs hr.le
        have h₂ := mul_pos hc (sub_pos.mpr (lt_of_not_ge ht))
        linarith
    · rw [hF s (lt_of_not_ge hs).le, hF t ((lt_of_not_ge hs).trans hst).le]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hst 1) hc) r
  have hcont : Continuous F := by
    unfold F
    apply Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_id continuous_const
    intro x hx
    simp_all
  let f (t : Icc (0 : ℝ) T) : Icc (0 : ℝ) T :=
    ⟨F t, ⟨by simpa only [h0] using hmono.monotone t.2.1,
      by simpa only [htop] using hmono.monotone t.2.2⟩⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy : (y : ℝ) ∈ Icc (F 0) (F T) := by rw [h0, htop]; exact y.2
    obtain ⟨x, hx, hxy⟩ :=
      intermediate_value_Icc (show 0 ≤ T by linarith) hcont.continuousOn hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let σ := StrictMono.orderIsoOfSurjective f (fun _ _ h => hmono h) hsurj
  refine ⟨σ, ?_, ?_⟩
  · intro t
    change 1 ≤ (t : ℝ) ↔ r ≤ F t
    rw [← h1, hmono.le_iff_le]
  · intro t
    change |F t - (t : ℝ)| ≤ |r - 1|
    by_cases ht : (t : ℝ) ≤ 1
    · rw [show F t = r * t from ite_eq_left ht,
        show r * (t : ℝ) - t = (r - 1) * t by ring,
        abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht
    · have he : F t - (t : ℝ) = (r - 1) * ((T - t) / (T - 1)) := by
        rw [hF t (lt_of_not_ge ht).le]
        dsimp [c]
        field_simp
        ring
      rw [he, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hT.le))]
      exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (sub_pos.mpr hT)).mpr
        (by linarith))

end BGW.Skorokhod

namespace BGW.Probability.RandomWalk

/-- The strong-law error is uniformly sublinear on each linearly growing index range. -/
theorem eventually_walk_error_on_compact {b : ℕ → ℤ} {γ : ℝ}
    (hb : Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ)))
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, (i : ℝ) ≤ M * n →
      |(walkPath b i : ℝ) + γ * i| ≤ ε * n := by
  let δ := ε / (2 * (max M 0 + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδM : δ * M ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (max M 0 + 1))]
    have hm := mul_le_mul_of_nonneg_left (le_max_left M 0) hε.le
    linarith
  obtain ⟨C, _, hC⟩ := walk_error_bound hδ hb
  have hgrow := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)
  filter_upwards [hgrow.eventually_ge_atTop C]
    with n hn i hi
  have h1 := mul_le_mul_of_nonneg_left hi hδ.le
  have h2 := mul_le_mul_of_nonneg_right hδM (Nat.cast_nonneg n)
  grind [hC i, mul_assoc]

end BGW.Probability.RandomWalk
