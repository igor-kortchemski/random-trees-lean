/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Cadlag

/-!
# Shared càdlàg chord-coding fixture

A piecewise affine excursion with two upward jumps supplies first-return and window certificates
for the coding and approximation consumers.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- The concrete piecewise test path, before bundling its càdlàg proof. Its upward jumps at
`1/5` and `7/10` exercise both orientations of the window hypotheses. -/
noncomputable def acceptancePath (t : unitInterval) : ℝ :=
  if (t : ℝ) < 1 / 5 then (5 / 2) * (t : ℝ)
  else if (t : ℝ) ≤ 1 / 2 then 2 - (10 / 3) * ((t : ℝ) - 1 / 5)
  else if (t : ℝ) < 7 / 10 then 1 + (5 / 2) * ((t : ℝ) - 1 / 2)
  else (25 / 3) * (1 - (t : ℝ))

private theorem real_Iio_mem_nhds {t : unitInterval} {c : ℝ} (h : (t : ℝ) < c) :
    {x : unitInterval | (x : ℝ) < c} ∈ 𝓝 t :=
  (isOpen_lt continuous_subtype_val continuous_const).mem_nhds h

private theorem real_Ioi_mem_nhds {t : unitInterval} {c : ℝ} (h : c < (t : ℝ)) :
    {x : unitInterval | c < (x : ℝ)} ∈ 𝓝 t :=
  (isOpen_lt continuous_const continuous_subtype_val).mem_nhds h

local macro "path_eq" : tactic =>
  `(tactic|
    simp only [acceptancePath] at * <;>
      (try split_ifs at *) <;> norm_num <;> first | (exfalso; order) | linarith)

/-- The concrete piecewise path is càdlàg on `unitInterval`. -/
theorem isCadlag_acceptancePath : IsCadlag acceptancePath := by
  constructor
  · intro t
    by_cases h₁ : (t : ℝ) < 1 / 5
    · have hc : ContinuousWithinAt (fun x : unitInterval => (5 / 2) * (x : ℝ)) (Ioi t) t := by
        fun_prop
      apply hc.congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Iio_mem_nhds h₁)] with x hx
        path_eq
      · path_eq
    · by_cases h₂ : (t : ℝ) < 1 / 2
      · have hc : ContinuousWithinAt
          (fun x : unitInterval => 2 - (10 / 3) * ((x : ℝ) - 1 / 5)) (Ioi t) t := by
          fun_prop
        apply hc.congr_of_eventuallyEq
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Iio_mem_nhds h₂),
            self_mem_nhdsWithin] with x hx hxt
          have hxtR : (t : ℝ) < x := hxt
          path_eq
        · path_eq
      · by_cases h₃ : (t : ℝ) < 7 / 10
        · have hc : ContinuousWithinAt
            (fun x : unitInterval => 1 + (5 / 2) * ((x : ℝ) - 1 / 2)) (Ioi t) t := by
            fun_prop
          apply hc.congr_of_eventuallyEq
          · filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Iio_mem_nhds h₃),
              self_mem_nhdsWithin] with x hx hxt
            have hxtR : (t : ℝ) < x := hxt
            path_eq
          · path_eq
        · have hc : ContinuousWithinAt
            (fun x : unitInterval => (25 / 3) * (1 - (x : ℝ))) (Ioi t) t := by
            fun_prop
          apply hc.congr_of_eventuallyEq
          · filter_upwards [self_mem_nhdsWithin] with x hx
            have hxtR : (t : ℝ) < x := hx
            path_eq
          · path_eq
  · intro t
    by_cases ht : t = 0
    · subst t
      refine ⟨0, ?_⟩
      rw [nhdsLT_eq_bot_iff.mpr (Or.inl (show IsBot (0 : unitInterval) from fun _ => bot_le))]
      simp
    · by_cases h₁ : (t : ℝ) ≤ 1 / 5
      · refine ⟨(5 / 2) * (t : ℝ), ?_⟩
        have hc : ContinuousWithinAt (fun x : unitInterval => (5 / 2) * (x : ℝ)) (Iio t) t := by
          fun_prop
        apply hc.tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hxtR : (x : ℝ) < t := hx
        path_eq
      · by_cases h₂ : (t : ℝ) ≤ 1 / 2
        · refine ⟨2 - (10 / 3) * ((t : ℝ) - 1 / 5), ?_⟩
          have hc : ContinuousWithinAt
            (fun x : unitInterval => 2 - (10 / 3) * ((x : ℝ) - 1 / 5)) (Iio t) t := by
            fun_prop
          apply hc.tendsto.congr'
          filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Ioi_mem_nhds (lt_of_not_ge h₁)),
            self_mem_nhdsWithin] with x hx hxt
          have hxtR : (x : ℝ) < t := hxt
          path_eq
        · by_cases h₃ : (t : ℝ) ≤ 7 / 10
          · refine ⟨1 + (5 / 2) * ((t : ℝ) - 1 / 2), ?_⟩
            have hc : ContinuousWithinAt
              (fun x : unitInterval => 1 + (5 / 2) * ((x : ℝ) - 1 / 2)) (Iio t) t := by
              fun_prop
            apply hc.tendsto.congr'
            filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Ioi_mem_nhds (lt_of_not_ge h₂)),
              self_mem_nhdsWithin] with x hx hxt
            have hxtR : (x : ℝ) < t := hxt
            path_eq
          · refine ⟨(25 / 3) * (1 - (t : ℝ)), ?_⟩
            have hc : ContinuousWithinAt
              (fun x : unitInterval => (25 / 3) * (1 - (x : ℝ))) (Iio t) t := by
              fun_prop
            apply hc.tendsto.congr'
            filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Ioi_mem_nhds (lt_of_not_ge h₃)),
              self_mem_nhdsWithin] with x hx hxt
            have hxtR : (x : ℝ) < t := hxt
            path_eq

/-- The concrete test path as an element of `D 1 ℝ`. -/
noncomputable def acceptanceCadlag : D 1 ℝ :=
  ⟨acceptancePath, isCadlag_acceptancePath⟩

/-- The test times are specified by their real coordinates. -/
noncomputable def acceptanceTime (x : ℝ) (hx : x ∈ Set.Icc 0 1) : unitInterval :=
  ⟨x, hx⟩

/-- The jump time `1/5`. -/
noncomputable def acceptanceOneFifth : unitInterval :=
  acceptanceTime (1 / 5) (by norm_num)

/-- The interior local-minimum time `1/2`. -/
noncomputable def acceptanceOneHalf : unitInterval :=
  acceptanceTime (1 / 2) (by norm_num)

/-- The second jump time `7/10`. -/
noncomputable def acceptanceSevenTenths : unitInterval :=
  acceptanceTime (7 / 10) (by norm_num)

/-- The strictly decreasing-branch time `4/5`. -/
private noncomputable def acceptanceFourFifths : unitInterval :=
  acceptanceTime (4 / 5) (by norm_num)

/-- The first return time `41/50` associated with `7/10`. -/
noncomputable def acceptanceFortyOneFiftieths : unitInterval :=
  acceptanceTime (41 / 50) (by norm_num)

/-- The first return time `47/50` associated with `1/5`. -/
noncomputable def acceptanceFortySevenFiftieths : unitInterval :=
  acceptanceTime (47 / 50) (by norm_num)

local macro "path_num" : tactic =>
  `(tactic| simp only [acceptanceCadlag, coe_mk, acceptancePath, acceptanceOneFifth,
    acceptanceSevenTenths, acceptanceOneHalf, acceptanceFourFifths, acceptanceTime,
    Subtype.ext_iff] at * <;>
    (try split_ifs at *) <;> norm_num <;> first | (exfalso; order) | linarith)

theorem acceptancePath_leftLim (t : unitInterval) :
    Function.leftLim acceptanceCadlag t =
      if t = 0 then acceptanceCadlag t
      else if (t : ℝ) ≤ 1 / 5 then (5 / 2) * (t : ℝ)
      else if (t : ℝ) ≤ 1 / 2 then 2 - (10 / 3) * ((t : ℝ) - 1 / 5)
      else if (t : ℝ) ≤ 7 / 10 then 1 + (5 / 2) * ((t : ℝ) - 1 / 2)
      else (25 / 3) * (1 - (t : ℝ)) := by
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := acceptanceCadlag) (a := (0 : unitInterval)) isBot_bot]
    simp
  · simp only [ht, ↓reduceIte]
    let _ := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht⟩
    by_cases h₁ : (t : ℝ) ≤ 1 / 5
    · simp only [h₁, ↓reduceIte]
      apply leftLim_eq_of_tendsto
      have hc : ContinuousWithinAt (fun x : unitInterval => (5 / 2) * (x : ℝ)) (Iio t) t := by
        fun_prop
      apply hc.tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxtR : (x : ℝ) < t := hx
      path_num
    · simp only [h₁, ↓reduceIte]
      by_cases h₂ : (t : ℝ) ≤ 1 / 2
      · simp only [h₂, ↓reduceIte]
        apply leftLim_eq_of_tendsto
        have hc : ContinuousWithinAt
          (fun x : unitInterval => 2 - (10 / 3) * ((x : ℝ) - 1 / 5)) (Iio t) t := by
          fun_prop
        apply hc.tendsto.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Ioi_mem_nhds (lt_of_not_ge h₁)),
          self_mem_nhdsWithin] with x hx hxt
        have hxtR : (x : ℝ) < t := hxt
        path_num
      · simp only [h₂, ↓reduceIte]
        by_cases h₃ : (t : ℝ) ≤ 7 / 10
        · simp only [h₃, ↓reduceIte]
          apply leftLim_eq_of_tendsto
          have hc : ContinuousWithinAt
            (fun x : unitInterval => 1 + (5 / 2) * ((x : ℝ) - 1 / 2)) (Iio t) t := by
            fun_prop
          apply hc.tendsto.congr'
          filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Ioi_mem_nhds (lt_of_not_ge h₂)),
            self_mem_nhdsWithin] with x hx hxt
          have hxtR : (x : ℝ) < t := hxt
          path_num
        · simp only [h₃, ↓reduceIte]
          apply leftLim_eq_of_tendsto
          have hc : ContinuousWithinAt
            (fun x : unitInterval => (25 / 3) * (1 - (x : ℝ))) (Iio t) t := by
            fun_prop
          apply hc.tendsto.congr'
          filter_upwards [mem_nhdsWithin_of_mem_nhds (real_Ioi_mem_nhds (lt_of_not_ge h₃)),
            self_mem_nhdsWithin] with x hx hxt
          have hxtR : (x : ℝ) < t := hxt
          path_num

/-- The test path vanishes at time zero. -/
theorem acceptanceCadlag_zero : acceptanceCadlag 0 = 0 := by
  norm_num [acceptanceCadlag, acceptancePath]

/-- The test path vanishes at time one. -/
theorem acceptanceCadlag_one : acceptanceCadlag 1 = 0 := by
  norm_num [acceptanceCadlag, acceptancePath]

/-- The test path is strictly positive at every interior time. -/
theorem acceptanceCadlag_pos :
    ∀ t, 0 < t → t < 1 → 0 < acceptanceCadlag t := by
  intro t ht ht1
  have ht0 : 0 < (t : ℝ) := ht
  have ht1' : (t : ℝ) < 1 := ht1
  by_cases h₁ : (t : ℝ) < 1 / 5
  · simp only [acceptanceCadlag, coe_mk, acceptancePath, h₁, ↓reduceIte]
    linarith
  · by_cases h₂ : (t : ℝ) ≤ 1 / 2
    · simp only [acceptanceCadlag, coe_mk, acceptancePath, h₁, h₂, ↓reduceIte]
      norm_num at h₁ h₂ ⊢
      linarith
    · by_cases h₃ : (t : ℝ) < 7 / 10
      · simp only [acceptanceCadlag, coe_mk, acceptancePath, h₁, h₂, h₃, ↓reduceIte]
        norm_num at h₁ h₂ ⊢
        linarith
      · simp only [acceptanceCadlag, coe_mk, acceptancePath, h₁, h₂, h₃, ↓reduceIte]
        linarith

/-- Every jump of the test path is nonnegative. -/
theorem leftLim_le_acceptanceCadlag :
    ∀ t, Function.leftLim acceptanceCadlag t ≤ acceptanceCadlag t := by
  intro t
  rw [acceptancePath_leftLim]
  by_cases ht : t = 0
  · simp [ht]
  · by_cases h₁ : (t : ℝ) ≤ 1 / 5
    · by_cases ht' : t = acceptanceOneFifth
      · subst t
        split_ifs at * <;> norm_num [acceptanceOneFifth, acceptanceTime, acceptanceCadlag,
          coe_mk, acceptancePath, Subtype.ext_iff] at *
      · have ht'' : (t : ℝ) < 1 / 5 := by
          rcases lt_or_eq_of_le h₁ with h | h
          · exact h
          · exfalso
            apply ht'
            exact Subtype.ext h
        path_num
    · by_cases h₂ : (t : ℝ) ≤ 1 / 2
      · path_num
      · by_cases h₃ : (t : ℝ) ≤ 7 / 10
        · by_cases ht' : t = acceptanceSevenTenths
          · subst t
            split_ifs at * <;> norm_num [acceptanceSevenTenths, acceptanceTime,
              acceptanceCadlag, coe_mk, acceptancePath, Subtype.ext_iff] at *
          · have ht'' : (t : ℝ) < 7 / 10 := by
              rcases lt_or_eq_of_le h₃ with h | h
              · exact h
              · exfalso
                apply ht'
                exact Subtype.ext h
            path_num
        · path_num

private theorem eq_jump_of_positive_jump {t : unitInterval}
    (h : 0 < acceptanceCadlag t - Function.leftLim acceptanceCadlag t) :
    t = acceptanceOneFifth ∨ t = acceptanceSevenTenths := by
  rw [acceptancePath_leftLim] at h
  by_cases ht : t = 0
  · simp [ht] at h
  · by_cases h₁ : (t : ℝ) ≤ 1 / 5
    · by_cases ht' : t = acceptanceOneFifth
      · exact Or.inl ht'
      · have ht'' : (t : ℝ) < 1 / 5 := by
          rcases lt_or_eq_of_le h₁ with hle | heq
          · exact hle
          · exact (ht' (Subtype.ext heq)).elim
        path_num
    · by_cases h₂ : (t : ℝ) ≤ 1 / 2
      · path_num
      · by_cases h₃ : (t : ℝ) ≤ 7 / 10
        · by_cases ht' : t = acceptanceSevenTenths
          · exact Or.inr ht'
          · have ht'' : (t : ℝ) < 7 / 10 := by
              rcases lt_or_eq_of_le h₃ with hle | heq
              · exact hle
              · exact (ht' (Subtype.ext heq)).elim
            path_num
        · path_num

private theorem localMin_eq_oneHalf {t : unitInterval} (ht : 0 < t) (ht1 : t < 1)
    (hmin : IsLocalMin acceptanceCadlag t) : t = acceptanceOneHalf := by
  by_contra hne
  by_cases h₁ : (t : ℝ) < 1 / 5
  · obtain ⟨a, b, hab, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht⟩ ⟨1, ht1⟩).mp hmin
    obtain ⟨x, hx⟩ := exists_between (max_lt hab.1 ht)
    have hx' : x ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2.trans hab.2⟩
    have hle := hsub hx'
    change acceptanceCadlag t ≤ acceptanceCadlag x at hle
    have hxt : (x : ℝ) < t := hx.2
    have hxp : (x : ℝ) < 1 / 5 := hxt.trans h₁
    simp [acceptanceCadlag, coe_mk, acceptancePath] at hle
    norm_num at h₁ hxp hle
    simp only [h₁, hxp, ↓reduceIte] at hle
    nlinarith
  · by_cases h₂ : (t : ℝ) < 1 / 2
    · obtain ⟨a, b, hab, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht⟩ ⟨1, ht1⟩).mp hmin
      obtain ⟨x, hx⟩ := exists_between (lt_min hab.2 (show t < acceptanceOneHalf from h₂))
      have hx' : x ∈ Set.Ioo a b := ⟨hab.1.trans hx.1, hx.2.trans_le (min_le_left _ _)⟩
      have hle := hsub hx'
      change acceptanceCadlag t ≤ acceptanceCadlag x at hle
      have hxt : (t : ℝ) < x := hx.1
      have hxp : (x : ℝ) < 1 / 2 := hx.2.trans_le (min_le_right _ _)
      simp [acceptanceCadlag, coe_mk, acceptancePath] at hle
      norm_num at h₁ h₂ hxp hle
      split_ifs at hle <;> norm_num at hle ⊢ <;> nlinarith
    · by_cases h₃ : (t : ℝ) < 7 / 10
      · have ht5 : acceptanceOneHalf < t := by
          apply lt_of_le_of_ne (show acceptanceOneHalf ≤ t from le_of_not_gt h₂)
          exact fun h => hne h.symm
        obtain ⟨a, b, hab, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht⟩ ⟨1, ht1⟩).mp hmin
        obtain ⟨x, hx⟩ := exists_between (max_lt hab.1 ht5)
        have hx' : x ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2.trans hab.2⟩
        have hle := hsub hx'
        change acceptanceCadlag t ≤ acceptanceCadlag x at hle
        have hxt : (x : ℝ) < t := hx.2
        have hx5 : (1 : ℝ) / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        have hxp : (x : ℝ) < 7 / 10 := hxt.trans h₃
        simp [acceptanceCadlag, coe_mk, acceptancePath] at hle
        norm_num at h₁ h₂ h₃ hx5 hxp hle
        have ht15 : ¬(t : ℝ) < 1 / 5 := not_lt_of_ge h₁
        have ht12 : ¬(t : ℝ) ≤ 1 / 2 := not_le_of_gt ht5
        have hx15 : ¬(x : ℝ) < 1 / 5 := by linarith [hx5]
        have hx12 : ¬(x : ℝ) ≤ 1 / 2 := by linarith [hx5]
        simp only [ht15, ht12, h₃, hx15, hx12, hxp, ↓reduceIte] at hle
        nlinarith
      · obtain ⟨a, b, hab, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht⟩ ⟨1, ht1⟩).mp hmin
        obtain ⟨x, hx⟩ := exists_between (lt_min hab.2 ht1)
        have hx' : x ∈ Set.Ioo a b := ⟨hab.1.trans hx.1, hx.2.trans_le (min_le_left _ _)⟩
        have hle := hsub hx'
        change acceptanceCadlag t ≤ acceptanceCadlag x at hle
        have hxt : (t : ℝ) < x := hx.1
        have hx7 : ¬(x : ℝ) < 7 / 10 := by
          have h7 : (7 : ℝ) / 10 ≤ t := le_of_not_gt h₃
          linarith
        simp [acceptanceCadlag, coe_mk, acceptancePath] at hle
        norm_num at h₁ h₂ h₃ hx7 hle
        split_ifs at hle <;> norm_num at hle ⊢ <;> nlinarith

private theorem localMin_of_window {s t r : unitInterval} (hr : r ∈ Set.Ioo s t)
    (hZr : acceptanceCadlag r = cadlagWindowInf acceptanceCadlag s t) :
    IsLocalMin acceptanceCadlag r := by
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  have hle := cadlagWindowInf_le acceptanceCadlag (a := (s : ℝ)) (b := (t : ℝ))
    (t := x) ⟨hx.1.le, hx.2.le⟩
  rwa [← hZr] at hle

/-- The test path satisfies H1. -/
theorem distinctIntervalMinima_acceptanceCadlag :
    DistinctIntervalMinima acceptanceCadlag := by
  intro s t _ r₁ r₂ hr₁ hZ₁ hr₂ hZ₂
  have h₁ := localMin_eq_oneHalf (bot_le.trans_lt hr₁.1)
    (hr₁.2.trans_le le_top) (localMin_of_window hr₁ hZ₁)
  have h₂ := localMin_eq_oneHalf (bot_le.trans_lt hr₂.1)
    (hr₂.2.trans_le le_top) (localMin_of_window hr₂ hZ₂)
  exact h₁.trans h₂.symm

private theorem drop_after_oneFifth (ε : ℝ) (hε : 0 < ε) :
    cadlagWindowInf acceptanceCadlag (1 / 5) (1 / 5 + ε) < 2 := by
  let r : unitInterval := ⟨1 / 5 + min ε (1 / 10), by
    have h0 : 0 ≤ min ε (1 / 10) := le_min hε.le (by norm_num)
    have hc : min ε (1 / 10) ≤ 1 / 10 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩⟩
  have hr : (r : ℝ) ∈ Set.Icc (1 / 5) (1 / 5 + ε) := by
    have h0 : 0 ≤ min ε (1 / 10) := le_min hε.le (by norm_num)
    have he : min ε (1 / 10) ≤ ε := min_le_left _ _
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hle := cadlagWindowInf_le acceptanceCadlag hr
  have hval : acceptanceCadlag r < 2 := by
    change acceptancePath r < 2
    simp only [acceptancePath]
    dsimp [r]
    split_ifs <;> norm_num at * <;> first | (exfalso; order) |
      linarith [lt_min hε (show (0 : ℝ) < 1 / 10 by norm_num), min_le_right ε (1 / 10)]
  exact hle.trans_lt hval
private theorem drop_after_sevenTenths (ε : ℝ) (hε : 0 < ε) :
    cadlagWindowInf acceptanceCadlag (7 / 10) (7 / 10 + ε) < 25 / 10 := by
  let r : unitInterval := ⟨7 / 10 + min ε (1 / 20), by
    have h0 : 0 ≤ min ε (1 / 20) := le_min hε.le (by norm_num)
    have hc : min ε (1 / 20) ≤ 1 / 20 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩⟩
  have hr : (r : ℝ) ∈ Set.Icc (7 / 10) (7 / 10 + ε) := by
    have h0 : 0 ≤ min ε (1 / 20) := le_min hε.le (by norm_num)
    have he : min ε (1 / 20) ≤ ε := min_le_left _ _
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hle := cadlagWindowInf_le acceptanceCadlag hr
  have hval : acceptanceCadlag r < 25 / 10 := by
    change acceptancePath r < 25 / 10
    simp only [acceptancePath]
    dsimp [r]
    split_ifs <;> norm_num at * <;> first | (exfalso; order) |
      linarith [lt_min hε (show (0 : ℝ) < 1 / 20 by norm_num), min_le_right ε (1 / 20)]
  exact hle.trans_lt hval
/-- The test path satisfies H2. -/
theorem dropsAfterPositiveJump_acceptanceCadlag :
    DropsAfterPositiveJump acceptanceCadlag := by
  intro t _ _ hjump ε hε _
  rcases eq_jump_of_positive_jump hjump with rfl | rfl
  · have hv : acceptanceCadlag acceptanceOneFifth = 2 := by
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, acceptanceTime]
    rw [hv]
    simpa only [acceptanceOneFifth, acceptanceTime] using drop_after_oneFifth ε hε
  · have hv : acceptanceCadlag acceptanceSevenTenths = 25 / 10 := by
      norm_num [acceptanceCadlag, acceptancePath, acceptanceSevenTenths, acceptanceTime]
    rw [hv]
    simpa only [acceptanceSevenTenths, acceptanceTime] using drop_after_sevenTenths ε hε

private theorem drop_before_oneFifth (ε : ℝ) (hε : 0 < ε) :
    cadlagWindowInf acceptanceCadlag (1 / 5 - ε) (1 / 5) < 1 / 2 := by
  let r : unitInterval := ⟨1 / 5 - min ε (1 / 10), by
    have h0 : 0 ≤ min ε (1 / 10) := le_min hε.le (by norm_num)
    have hc : min ε (1 / 10) ≤ 1 / 10 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩⟩
  have hr : (r : ℝ) ∈ Set.Icc (1 / 5 - ε) (1 / 5) := by
    have h0 : 0 ≤ min ε (1 / 10) := le_min hε.le (by norm_num)
    have he : min ε (1 / 10) ≤ ε := min_le_left _ _
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hle := cadlagWindowInf_le acceptanceCadlag hr
  have hval : acceptanceCadlag r < 1 / 2 := by
    change acceptancePath r < 1 / 2
    simp only [acceptancePath]
    dsimp [r]
    split_ifs <;> norm_num at * <;> first | (exfalso; order) |
      linarith [lt_min hε (show (0 : ℝ) < 1 / 10 by norm_num), min_le_right ε (1 / 10)]
  exact hle.trans_lt hval
private theorem drop_before_sevenTenths (ε : ℝ) (hε : 0 < ε) :
    cadlagWindowInf acceptanceCadlag (7 / 10 - ε) (7 / 10) < 3 / 2 := by
  let r : unitInterval := ⟨7 / 10 - min ε (1 / 10), by
    have h0 : 0 ≤ min ε (1 / 10) := le_min hε.le (by norm_num)
    have hc : min ε (1 / 10) ≤ 1 / 10 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩⟩
  have hr : (r : ℝ) ∈ Set.Icc (7 / 10 - ε) (7 / 10) := by
    have h0 : 0 ≤ min ε (1 / 10) := le_min hε.le (by norm_num)
    have he : min ε (1 / 10) ≤ ε := min_le_left _ _
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hle := cadlagWindowInf_le acceptanceCadlag hr
  have hval : acceptanceCadlag r < 3 / 2 := by
    change acceptancePath r < 3 / 2
    simp only [acceptancePath]
    dsimp [r]
    split_ifs <;> norm_num at * <;> first | (exfalso; order) |
      linarith [lt_min hε (show (0 : ℝ) < 1 / 10 by norm_num), min_le_right ε (1 / 10)]
  exact hle.trans_lt hval
theorem leftLim_acceptanceCadlag_oneFifth :
    Function.leftLim acceptanceCadlag acceptanceOneFifth = 1 / 2 := by
  rw [acceptancePath_leftLim]
  split_ifs at * <;> norm_num [acceptanceOneFifth, acceptanceTime, acceptanceCadlag, coe_mk,
    acceptancePath, Subtype.ext_iff] at *

theorem leftLim_acceptanceCadlag_sevenTenths :
    Function.leftLim acceptanceCadlag acceptanceSevenTenths = 3 / 2 := by
  rw [acceptancePath_leftLim]
  split_ifs at * <;> norm_num [acceptanceSevenTenths, acceptanceTime, acceptanceCadlag, coe_mk,
    acceptancePath, Subtype.ext_iff] at *

/-- The test path satisfies H3. -/
theorem dropsBeforePositiveJump_acceptanceCadlag :
    DropsBeforePositiveJump acceptanceCadlag := by
  intro t _ _ hjump ε hε _
  rcases eq_jump_of_positive_jump hjump with rfl | rfl
  · rw [leftLim_acceptanceCadlag_oneFifth]
    simpa only [acceptanceOneFifth, acceptanceTime] using drop_before_oneFifth ε hε
  · rw [leftLim_acceptanceCadlag_sevenTenths]
    simpa only [acceptanceSevenTenths, acceptanceTime] using drop_before_sevenTenths ε hε

/-- The time `1/2` is genuinely an interior local minimum of the test path. -/
private theorem isLocalMin_acceptanceCadlag_oneHalf :
    IsLocalMin acceptanceCadlag acceptanceOneHalf := by
  filter_upwards [Ioo_mem_nhds (a := acceptanceTime (1 / 4) (by norm_num))
    (b := acceptanceTime (3 / 4) (by norm_num)) (by norm_num [acceptanceOneHalf, acceptanceTime])
    (by norm_num [acceptanceOneHalf, acceptanceTime])] with x hx
  have hx1 : (1 : ℝ) / 4 < x := hx.1
  have hx2 : (x : ℝ) < 3 / 4 := hx.2
  by_cases h₂ : (x : ℝ) ≤ 1 / 2
  · path_num
  · by_cases h₃ : (x : ℝ) < 7 / 10
    · path_num
    · path_num

/-- The previous-lower supremum for the local minimum at `1/2` is exactly `1/5`. -/
private theorem sSup_previousLower_acceptanceCadlag_oneHalf :
    sSup {r : unitInterval | r ≤ acceptanceOneHalf ∧
      acceptanceCadlag r < acceptanceCadlag acceptanceOneHalf} = acceptanceOneFifth := by
  have hval : acceptanceCadlag acceptanceOneHalf = 1 := by
    norm_num [acceptanceCadlag, acceptancePath, acceptanceOneHalf, acceptanceTime]
  have hupper : ∀ r ∈ {r : unitInterval | r ≤ acceptanceOneHalf ∧
      acceptanceCadlag r < acceptanceCadlag acceptanceOneHalf}, r ≤ acceptanceOneFifth := by
    intro r hr
    by_contra h
    have hr5 : acceptanceOneFifth < r := lt_of_not_ge h
    have hr12 : (r : ℝ) ≤ 1 / 2 := hr.1
    have hr15 : (1 : ℝ) / 5 < r := hr5
    rw [hval] at hr
    have hrZ : acceptanceCadlag r < 1 := hr.2
    simp only [acceptanceCadlag, coe_mk, acceptancePath] at hrZ
    split_ifs at hrZ <;> norm_num at hrZ ⊢
    all_goals nlinarith [hr15, hr12]
  apply le_antisymm
  · apply csSup_le _ hupper
    refine ⟨0, by norm_num [acceptanceOneFifth, acceptanceOneHalf, acceptanceTime], ?_⟩
    rw [hval, acceptanceCadlag_zero]
    norm_num
  · by_contra h
    obtain ⟨r, hr, hr5⟩ := exists_between (lt_of_not_ge h :
      sSup {r : unitInterval | r ≤ acceptanceOneHalf ∧
        acceptanceCadlag r < acceptanceCadlag acceptanceOneHalf} < acceptanceOneFifth)
    have hrle := le_csSup ⟨acceptanceOneFifth, hupper⟩
      (show r ∈ {r : unitInterval | r ≤ acceptanceOneHalf ∧
        acceptanceCadlag r < acceptanceCadlag acceptanceOneHalf} from ⟨hr5.le.trans (by
          norm_num [acceptanceOneFifth, acceptanceOneHalf, acceptanceTime]), by
          rw [hval]
          have hr' : (r : ℝ) < 1 / 5 := hr5
          path_num⟩)
    exact (not_le_of_gt hr) hrle

/-- The test path satisfies H4. -/
theorem jumpsBeforeLocalMinimum_acceptanceCadlag :
    JumpsBeforeLocalMinimum acceptanceCadlag := by
  intro t ht ht1 hmin
  have ht' := localMin_eq_oneHalf ht ht1 hmin
  subst t
  dsimp only
  rw [sSup_previousLower_acceptanceCadlag_oneHalf, leftLim_acceptanceCadlag_oneFifth]
  constructor <;> norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth,
    acceptanceTime, acceptanceOneHalf]

/-- The first upward jump has size exactly `3/2`. -/
theorem jump_acceptanceCadlag_oneFifth :
    acceptanceCadlag acceptanceOneFifth -
      Function.leftLim acceptanceCadlag acceptanceOneFifth = 3 / 2 := by
  rw [leftLim_acceptanceCadlag_oneFifth]
  norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, acceptanceTime]

/-- The fixture's positive jumps are exactly at `1/5` and `7/10`. -/
theorem positiveJump_acceptanceCadlag_iff (t : unitInterval) :
    0 < acceptanceCadlag t - Function.leftLim acceptanceCadlag t ↔
      t = acceptanceOneFifth ∨ t = acceptanceSevenTenths := by
  constructor
  · exact eq_jump_of_positive_jump
  · rintro (rfl | rfl)
    · rw [jump_acceptanceCadlag_oneFifth]
      norm_num
    · rw [leftLim_acceptanceCadlag_sevenTenths]
      norm_num [acceptanceCadlag, acceptancePath, acceptanceSevenTenths, acceptanceTime]

/-- The value at the interior local minimum is exactly `1`. -/
theorem acceptanceCadlag_oneHalf : acceptanceCadlag acceptanceOneHalf = 1 := by
  norm_num [acceptanceCadlag, acceptancePath, acceptanceOneHalf, acceptanceTime]

/-- The endpoints form a first return `(0,1)`. -/
theorem isFirstReturn_acceptanceCadlag_zero_one :
    IsFirstReturn acceptanceCadlag 0 1 := by
  apply (isFirstReturn_iff acceptanceCadlag leftLim_le_acceptanceCadlag).mpr
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [leftLim_eq_of_isBot (f := acceptanceCadlag) (a := (0 : unitInterval)) isBot_bot,
      acceptanceCadlag_zero, acceptanceCadlag_one]
  · intro r hr
    rw [leftLim_eq_of_isBot (f := acceptanceCadlag) (a := (0 : unitInterval)) isBot_bot,
      acceptanceCadlag_zero]
    exact acceptanceCadlag_pos r hr.1 hr.2

/-- The jump at `1/5` has its first return at `47/50`. -/
theorem isFirstReturn_acceptanceCadlag_oneFifth :
    IsFirstReturn acceptanceCadlag acceptanceOneFifth acceptanceFortySevenFiftieths := by
  apply (isFirstReturn_iff acceptanceCadlag leftLim_le_acceptanceCadlag).mpr
  rw [leftLim_acceptanceCadlag_oneFifth]
  refine ⟨by norm_num [acceptanceOneFifth, acceptanceTime, acceptanceFortySevenFiftieths], ?_, ?_⟩
  · norm_num [acceptanceCadlag, acceptancePath, acceptanceFortySevenFiftieths, acceptanceTime]
  · intro r hr
    have hr1 : (1 : ℝ) / 5 < r := hr.1
    have hr2 : (r : ℝ) < 47 / 50 := hr.2
    by_cases h₂ : (r : ℝ) ≤ 1 / 2
    · path_num
    · by_cases h₃ : (r : ℝ) < 7 / 10
      · path_num
      · path_num

/-- The jump at `7/10` has its first return at `41/50`. -/
theorem isFirstReturn_acceptanceCadlag_sevenTenths :
    IsFirstReturn acceptanceCadlag acceptanceSevenTenths acceptanceFortyOneFiftieths := by
  apply (isFirstReturn_iff acceptanceCadlag leftLim_le_acceptanceCadlag).mpr
  rw [leftLim_acceptanceCadlag_sevenTenths]
  refine ⟨by norm_num [acceptanceSevenTenths, acceptanceTime, acceptanceFortyOneFiftieths], ?_, ?_⟩
  · norm_num [acceptanceCadlag, acceptancePath, acceptanceFortyOneFiftieths, acceptanceTime]
  · intro r hr
    have hr1 : (7 : ℝ) / 10 < r := hr.1
    have hr2 : (r : ℝ) < 41 / 50 := hr.2
    path_num

/-- No forward off-diagonal chord starts at `4/5`: on the final strictly decreasing branch, the
hitting infimum is the start time rather than any later time. -/
private theorem not_mem_cadlagChordRelation_acceptanceCadlag_fourFifths
    (t : unitInterval) (ht : acceptanceFourFifths < t) :
    (acceptanceFourFifths, t) ∉ cadlagChordRelation acceptanceCadlag := by
  rintro (heq | hfr | hfr)
  · exact ht.ne heq
  · have hfr' := (isFirstReturn_iff acceptanceCadlag leftLim_le_acceptanceCadlag).mp hfr
    have ht' : (4 : ℝ) / 5 < t := ht
    have hleft : Function.leftLim acceptanceCadlag acceptanceFourFifths = 5 / 3 := by
      rw [acceptancePath_leftLim]
      path_num
    rw [hleft] at hfr'
    have hval : acceptanceCadlag acceptanceFourFifths = 5 / 3 := by
      norm_num [acceptanceCadlag, acceptancePath, acceptanceFourFifths, acceptanceTime]
    have htlt : acceptanceCadlag t < 5 / 3 := by
      path_num
    exact (ne_of_lt htlt) hfr'.2.1
  · exact (not_lt_of_ge ht.le hfr.1)

end

end BGW.Laminations
