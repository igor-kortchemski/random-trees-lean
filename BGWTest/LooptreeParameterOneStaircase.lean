/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.ParameterOne
import BGW.Looptrees.ParameterOneAux
import BGW.Looptrees.ParameterOneAuxBridge
import BGW.Skorokhod.ExchangeableBlockBridge

/-! # Staircase regression checks for the parameter-one looptree interface -/
open Filter MeasureTheory Set Topology
open BGW.Skorokhod BGW.StableTrees
open BGW.Looptrees
open GromovHausdorff

namespace BGWTest.LooptreeParameterOneStaircase

noncomputable section

section Staircase
open scoped BigOperators
private noncomputable def acceptanceStairA (m : ℕ) : ℝ := 1 / (m + 3 : ℝ)
private noncomputable def acceptanceStairC (m : ℕ) : ℝ :=
  (1 - acceptanceStairA m) / (m + 1 : ℝ)
private noncomputable def acceptanceStairTimeReal (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  acceptanceStairA m * ((i : ℕ) + 1) / (m + 2 : ℝ)
private theorem acceptanceStairA_pos (m : ℕ) : 0 < acceptanceStairA m := by
  change 0 < 1 / (m + 3 : ℝ)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  exact div_pos one_pos (by linarith)
private theorem acceptanceStairA_lt_one (m : ℕ) : acceptanceStairA m < 1 := by
  rw [acceptanceStairA, div_lt_one (by positivity)]
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith
private theorem acceptanceStairC_pos (m : ℕ) : 0 < acceptanceStairC m :=
  div_pos (sub_pos.mpr (acceptanceStairA_lt_one m)) (by positivity)
private theorem acceptanceStair_total (m : ℕ) :
    (m + 1 : ℝ) * acceptanceStairC m = 1 - acceptanceStairA m := by
  unfold acceptanceStairC
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp
private theorem acceptanceStairTimeReal_pos (m : ℕ) (i : Fin (m + 1)) :
    0 < acceptanceStairTimeReal m i := by
  unfold acceptanceStairTimeReal
  have hi : 0 < ((i : ℕ) : ℝ) + 1 := by positivity
  exact div_pos (mul_pos (acceptanceStairA_pos m) hi) (by positivity)
private theorem acceptanceStairTimeReal_lt_a (m : ℕ) (i : Fin (m + 1)) :
    acceptanceStairTimeReal m i < acceptanceStairA m := by
  have hi : ((i : ℕ) : ℝ) + 1 < (m + 2 : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right i.isLt 1
  calc
    acceptanceStairTimeReal m i = acceptanceStairA m *
        (((i : ℕ) : ℝ) + 1) / (m + 2 : ℝ) := rfl
    _ < acceptanceStairA m * 1 := by
      convert mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hi)
        (acceptanceStairA_pos m) using 1
      ring
    _ = acceptanceStairA m := mul_one _
private noncomputable def acceptanceStairTime (m : ℕ) (i : Fin (m + 1)) : unitInterval :=
  ⟨acceptanceStairTimeReal m i, (acceptanceStairTimeReal_pos m i).le,
    ((acceptanceStairTimeReal_lt_a m i).trans (acceptanceStairA_lt_one m)).le⟩
private theorem acceptanceStairTime_strictMono (m : ℕ) :
    StrictMono (acceptanceStairTime m) := by
  intro i j hij
  change acceptanceStairTimeReal m i < acceptanceStairTimeReal m j
  unfold acceptanceStairTimeReal
  have hij' : ((i : ℕ) : ℝ) + 1 < ((j : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.add_lt_add_right hij 1
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hij' (acceptanceStairA_pos m)) (by positivity)
private def acceptanceStairLevel (m : ℕ) (t : unitInterval) : ℝ :=
  ∑ i : Fin (m + 1), if acceptanceStairTime m i ≤ t then acceptanceStairC m else 0
private theorem acceptanceStairLevel_eq_card (m : ℕ) (t : unitInterval) :
    acceptanceStairLevel m t = acceptanceStairC m *
      (Finset.univ.filter fun i : Fin (m + 1) => acceptanceStairTime m i ≤ t).card := by
  classical
  rw [acceptanceStairLevel, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  ring
private theorem acceptanceStairLevel_mono (m : ℕ) {s t : unitInterval} (hst : s ≤ t) :
    acceptanceStairLevel m s ≤ acceptanceStairLevel m t := by
  unfold acceptanceStairLevel
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : acceptanceStairTime m i ≤ s
  · rw [ite_eq_left hi, ite_eq_left (hi.trans hst)]
  · by_cases hj : acceptanceStairTime m i ≤ t
    · rw [ite_eq_right hi, ite_eq_left hj]
      exact (acceptanceStairC_pos m).le
    · rw [ite_eq_right hi, ite_eq_right hj]
private theorem acceptanceStairLevel_le_total (m : ℕ) (t : unitInterval) :
    acceptanceStairLevel m t ≤ 1 - acceptanceStairA m := by
  rw [acceptanceStairLevel_eq_card, ← acceptanceStair_total m]
  have hc : 0 ≤ acceptanceStairC m := (acceptanceStairC_pos m).le
  have hcard : (((Finset.univ.filter fun i : Fin (m + 1) =>
    acceptanceStairTime m i ≤ t).card : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by
    have hnat : (Finset.univ.filter fun i : Fin (m + 1) =>
      acceptanceStairTime m i ≤ t).card ≤ m + 1 := by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) _)
    exact_mod_cast hnat
  nlinarith
private theorem acceptanceStairLevel_after (m : ℕ) {t : unitInterval}
    (ht : acceptanceStairA m ≤ (t : ℝ)) :
    acceptanceStairLevel m t = 1 - acceptanceStairA m := by
  classical
  rw [acceptanceStairLevel, ← acceptanceStair_total m]
  simp only [show ∀ i : Fin (m + 1), acceptanceStairTime m i ≤ t from fun i =>
    (acceptanceStairTimeReal_lt_a m i).le.trans ht, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl
private theorem acceptanceStairLevel_isCadlag (m : ℕ) :
    IsCadlag (acceptanceStairLevel m) := by
  have hstep (s : unitInterval) :
      IsCadlag (fun t : unitInterval => if s ≤ t then acceptanceStairC m else 0) := by
    have hadd := (isCadlag (singleJumpBridge s)).add continuous_subtype_val.isCadlag
    have h := hadd.continuous_comp (continuous_const_smul (acceptanceStairC m))
    have heq : (fun t : unitInterval => acceptanceStairC m •
        (singleJumpBridge s t + (t : ℝ))) =
        (fun t : unitInterval => if s ≤ t then acceptanceStairC m else 0) := by
      funext t
      simp [singleJumpBridge_apply]
    rw [← heq]
    exact h
  unfold acceptanceStairLevel
  let P : Fin (m + 1) → unitInterval → ℝ := fun i t =>
    if acceptanceStairTime m i ≤ t then acceptanceStairC m else 0
  change IsCadlag (fun t => ∑ i, P i t)
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hstep _).add ih
private noncomputable def acceptanceStairPath (m : ℕ) : D 1 ℝ :=
  ⟨fun t => acceptanceStairLevel m t - max ((t : ℝ) - acceptanceStairA m) 0,
    (acceptanceStairLevel_isCadlag m).sub (by fun_prop : Continuous (fun t : unitInterval =>
      max ((t : ℝ) - acceptanceStairA m) 0)).isCadlag⟩
private theorem acceptanceStairPath_before (m : ℕ) {t : unitInterval}
    (ht : (t : ℝ) ≤ acceptanceStairA m) :
    acceptanceStairPath m t = acceptanceStairLevel m t := by
  rw [acceptanceStairPath, coe_mk, max_eq_right (sub_nonpos.mpr ht), sub_zero]
private theorem acceptanceStairPath_after (m : ℕ) {t : unitInterval}
    (ht : acceptanceStairA m ≤ (t : ℝ)) : acceptanceStairPath m t = 1 - (t : ℝ) := by
  rw [acceptanceStairPath, coe_mk, acceptanceStairLevel_after m ht,
    max_eq_left (sub_nonneg.mpr ht)]
  ring
private theorem acceptanceStairPath_nonneg (m : ℕ) (t : unitInterval) :
    0 ≤ acceptanceStairPath m t := by
  by_cases ht : acceptanceStairA m ≤ (t : ℝ)
  · rw [acceptanceStairPath_after m ht]
    exact sub_nonneg.mpr t.2.2
  · rw [acceptanceStairPath_before m (le_of_not_ge ht)]
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : acceptanceStairTime m i ≤ t
    · simp [hi, (acceptanceStairC_pos m).le]
    · simp [hi]
private theorem acceptanceStairPath_le_total (m : ℕ) (t : unitInterval) :
    acceptanceStairPath m t ≤ 1 - acceptanceStairA m := by
  by_cases ht : acceptanceStairA m ≤ (t : ℝ)
  · rw [acceptanceStairPath_after m ht, ← acceptanceStair_total m]
    have ha0 := (acceptanceStairA_pos m).le
    have ht1 := t.2.2
    have htot := acceptanceStair_total m
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m + 1 by positivity) ha0]
  · rw [acceptanceStairPath_before m (le_of_not_ge ht)]
    exact acceptanceStairLevel_le_total m t
private theorem acceptanceStairTime_card_le (m : ℕ) (i : Fin (m + 1)) :
    (Finset.univ.filter fun j : Fin (m + 1) =>
      acceptanceStairTime m j ≤ acceptanceStairTime m i).card = i + 1 := by
  classical
  have heq : (Finset.univ.filter fun j : Fin (m + 1) =>
      acceptanceStairTime m j ≤ acceptanceStairTime m i) =
      Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < (i : ℕ) + 1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(acceptanceStairTime_strictMono m).le_iff_le]
    omega
  rw [heq, Fin.card_filter_val_lt]
  have hi : (i : ℕ) + 1 ≤ m + 1 := by omega
  simp only [min_eq_right hi]
private theorem acceptanceStairTime_card_lt (m : ℕ) (i : Fin (m + 1)) :
    (Finset.univ.filter fun j : Fin (m + 1) =>
      acceptanceStairTime m j < acceptanceStairTime m i).card = i := by
  classical
  have heq : (Finset.univ.filter fun j : Fin (m + 1) =>
      acceptanceStairTime m j < acceptanceStairTime m i) =
      Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < (i : ℕ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(acceptanceStairTime_strictMono m).lt_iff_lt]
    rfl
  rw [heq, Fin.card_filter_val_lt]
  exact min_eq_right i.isLt.le
private theorem acceptanceStairLevel_at (m : ℕ) (i : Fin (m + 1)) :
    acceptanceStairLevel m (acceptanceStairTime m i) = ((i : ℕ) + 1) * acceptanceStairC m := by
  rw [acceptanceStairLevel_eq_card, acceptanceStairTime_card_le]
  push_cast
  ring
private theorem acceptanceStairLevel_left (m : ℕ) {x : unitInterval} (hx : 0 < x) :
    Function.leftLim (acceptanceStairLevel m) x =
      ∑ i : Fin (m + 1), if acceptanceStairTime m i < x then acceptanceStairC m else 0 := by
  let _ : NeBot (𝓝[<] x) := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
  apply leftLim_eq_of_tendsto
  apply tendsto_finsetSum Finset.univ
  intro i _
  by_cases hi : acceptanceStairTime m i < x
  · rw [ite_eq_left hi]
    apply (tendsto_congr' ?_).2 (tendsto_const_nhds :
      Tendsto (fun _ : unitInterval => acceptanceStairC m) (𝓝[<] x) (𝓝 (acceptanceStairC m)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show acceptanceStairTime m i < x from hi))] with t ht
    simp [(show acceptanceStairTime m i < t from ht).le]
  · rw [ite_eq_right hi]
    apply (tendsto_congr' ?_).2 (tendsto_const_nhds :
      Tendsto (fun _ : unitInterval => (0 : ℝ)) (𝓝[<] x) (𝓝 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hti : ¬ acceptanceStairTime m i ≤ t :=
      not_le_of_gt ((show t < x from ht).trans_le (le_of_not_gt hi))
    simp [hti]
private theorem acceptanceStairPath_left (m : ℕ) {x : unitInterval} (hx : 0 < x) :
    Function.leftLim (acceptanceStairPath m) x =
      (∑ i : Fin (m + 1), if acceptanceStairTime m i < x then acceptanceStairC m else 0) -
        max ((x : ℝ) - acceptanceStairA m) 0 := by
  let _ : NeBot (𝓝[<] x) := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
  apply leftLim_eq_of_tendsto
  have hl := (acceptanceStairLevel_isCadlag m).tendsto_nhdsLT_leftLim x
  rw [acceptanceStairLevel_left m hx] at hl
  have hm := (by fun_prop : ContinuousAt (fun t : unitInterval =>
    max ((t : ℝ) - acceptanceStairA m) 0) x).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio x))
  exact hl.sub hm
private theorem acceptanceStairPath_valid (m : ℕ) :
    IsLoopExcursion (acceptanceStairPath m) := by
  have hf0 : acceptanceStairPath m 0 = 0 := by
    rw [acceptanceStairPath_before m (acceptanceStairA_pos m).le]
    classical
    unfold acceptanceStairLevel
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (not_le_of_gt (acceptanceStairTimeReal_pos m i))
  refine ⟨hf0, ?_, acceptanceStairPath_nonneg m, ?_⟩
  · rw [acceptanceStairPath_after m (acceptanceStairA_lt_one m).le]
    norm_num
  · intro x
    by_cases hx0 : x = 0
    · subst x
      rw [leftLim_eq_of_isBot (fun t => t.2.1), hf0]
    have hx : 0 < x := bot_lt_iff_ne_bot.mpr hx0
    rw [acceptanceStairPath_left m hx]
    change _ ≤ acceptanceStairLevel m x - max ((x : ℝ) - acceptanceStairA m) 0
    apply sub_le_sub_right _ _
    unfold acceptanceStairLevel
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : acceptanceStairTime m i < x
    · rw [ite_eq_left hi, ite_eq_left hi.le]
    · rw [ite_eq_right hi]
      by_cases hjx : acceptanceStairTime m i ≤ x
      · simp [hjx, (acceptanceStairC_pos m).le]
      · simp [hjx]
private theorem acceptanceStairJump_at (m : ℕ) (i : Fin (m + 1)) :
    excursionJump (acceptanceStairPath m) (acceptanceStairTime m i) = acceptanceStairC m := by
  have hleft := acceptanceStairPath_left m (show 0 < acceptanceStairTime m i from
    acceptanceStairTimeReal_pos m i)
  have hstrict : (∑ j : Fin (m + 1),
      if acceptanceStairTime m j < acceptanceStairTime m i then acceptanceStairC m else 0) =
      (i : ℕ) * acceptanceStairC m := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      acceptanceStairTime_card_lt]
  rw [excursionJump, hleft, hstrict,
    show max ((acceptanceStairTime m i : ℝ) - acceptanceStairA m) 0 = 0 from
      max_eq_right (sub_nonpos.mpr (acceptanceStairTimeReal_lt_a m i).le),
    acceptanceStairPath_before m (acceptanceStairTimeReal_lt_a m i).le,
    acceptanceStairLevel_at]
  ring
private theorem acceptanceStairJump_other (m : ℕ) {r : unitInterval}
    (hr : ∀ i : Fin (m + 1), acceptanceStairTime m i ≠ r) :
    excursionJump (acceptanceStairPath m) r = 0 := by
  by_cases hr0 : r = 0
  · subst r
    have hf := acceptanceStairPath_valid m
    exact (excursionJump_nonneg _ hf).2.1
  have hx : 0 < r := bot_lt_iff_ne_bot.mpr hr0
  have heq : (∑ i : Fin (m + 1),
      if acceptanceStairTime m i < r then acceptanceStairC m else 0) =
      acceptanceStairLevel m r := by
    unfold acceptanceStairLevel
    apply Finset.sum_congr rfl
    intro i _
    have hne := hr i
    by_cases hi : acceptanceStairTime m i < r
    · simp [hi, hi.le]
    · have hle : ¬ acceptanceStairTime m i ≤ r := fun h => hi (lt_of_le_of_ne h hne)
      simp [hi, hle]
  rw [excursionJump, acceptanceStairPath_left m hx, heq]
  change acceptanceStairLevel m r - _ - (_ - _) = 0
  ring
private theorem acceptanceStairJump_all (m : ℕ) (r : unitInterval) :
    excursionJump (acceptanceStairPath m) r = 0 ∨
      ∃ i : Fin (m + 1), r = acceptanceStairTime m i := by
  by_cases hr : ∃ i : Fin (m + 1), acceptanceStairTime m i = r
  · obtain ⟨i, rfl⟩ := hr
    exact Or.inr ⟨i, rfl⟩
  · exact Or.inl (acceptanceStairJump_other m (fun i hi => hr ⟨i, hi⟩))
private theorem acceptanceStairLeftSum_at (m : ℕ) (i : Fin (m + 1)) :
    (∑ j : Fin (m + 1), if acceptanceStairTime m j < acceptanceStairTime m i then
      acceptanceStairC m else 0) = (i : ℕ) * acceptanceStairC m := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    acceptanceStairTime_card_lt]
private theorem acceptanceStairPath_left_at (m : ℕ) (i : Fin (m + 1)) :
    Function.leftLim (acceptanceStairPath m) (acceptanceStairTime m i) =
      (i : ℕ) * acceptanceStairC m := by
  rw [acceptanceStairPath_left m (acceptanceStairTimeReal_pos m i),
    acceptanceStairLeftSum_at]
  have hz : max ((acceptanceStairTime m i : ℝ) - acceptanceStairA m) 0 = 0 := by
    change max (acceptanceStairTimeReal m i - acceptanceStairA m) 0 = 0
    exact max_eq_right (sub_nonpos.mpr (acceptanceStairTimeReal_lt_a m i).le)
  rw [hz, sub_zero]
private noncomputable def acceptanceStairClamp (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  max (min ((k + 1 : ℝ) * c) x - (k : ℝ) * c) 0
private theorem acceptanceStairClamp_succ (c : ℝ) (k : ℕ) (x : ℝ) :
    acceptanceStairClamp c (k + 1) x = acceptanceStairClamp c k (x - c) := by
  unfold acceptanceStairClamp
  have hmin : min (((k + 1 : ℕ) + 1 : ℝ) * c) x =
      min ((k + 1 : ℝ) * c) (x - c) + c := by
    rw [← min_add_add_right]
    simp only [Nat.cast_add, Nat.cast_one]
    congr 1 <;> ring
  rw [hmin]
  push_cast
  ring_nf
private theorem acceptanceStairClamp_sum (n : ℕ) (c x : ℝ) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx : x ≤ (n + 1 : ℝ) * c) :
    (∑ i : Fin (n + 1), acceptanceStairClamp c (i : ℕ) x) = x := by
  induction n generalizing x with
  | zero =>
      simp [acceptanceStairClamp, min_eq_right (by simpa using hx), max_eq_left hx0]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      change acceptanceStairClamp c 0 x + (∑ i : Fin (n + 1),
        acceptanceStairClamp c ((i : ℕ) + 1) x) = x
      by_cases hxc : x ≤ c
      · have hhead : acceptanceStairClamp c 0 x = x := by
          simp [acceptanceStairClamp, min_eq_right hxc, max_eq_left hx0]
        have htail : (∑ i : Fin (n + 1),
            acceptanceStairClamp c ((i : ℕ) + 1) x) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [acceptanceStairClamp_succ]
          unfold acceptanceStairClamp
          have hi : c ≤ ((i : ℕ) + 1) * c := by
            have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
            nlinarith
          have hi'' : x - c ≤ ((i : ℕ) + 1 : ℝ) * c := by nlinarith
          rw [min_eq_right hi'', max_eq_right (by linarith)]
        rw [hhead, htail, add_zero]
      · have hcx : c ≤ x := (lt_of_not_ge hxc).le
        have hhead : acceptanceStairClamp c 0 x = c := by
          simp [acceptanceStairClamp, min_eq_left hcx, max_eq_left hc]
        have htail : (∑ i : Fin (n + 1),
            acceptanceStairClamp c ((i : ℕ) + 1) x) = x - c := by
          simp_rw [acceptanceStairClamp_succ]
          exact ih (x - c) (sub_nonneg.mpr hcx) (by
            convert sub_le_sub_right hx c using 1
            push_cast
            ring)
        rw [hhead, htail]
        ring
private theorem acceptanceStairCoord_other (m : ℕ) {r t : unitInterval}
    (hr : ∀ i : Fin (m + 1), acceptanceStairTime m i ≠ r) :
    excursionTotalCoord (acceptanceStairPath m) r t = 0 := by
  let f := acceptanceStairPath m
  have hf := acceptanceStairPath_valid m
  have hl : Function.leftLim f r = f r := by
    have hj := acceptanceStairJump_other m hr
    unfold excursionJump at hj
    linarith
  by_cases hrt : r ≤ t
  · have hle : excursionInf f r t ≤ Function.leftLim f r := by
      rw [hl]
      exact excursionInf_le_aux f hf ⟨le_rfl, hrt⟩
    have hraw : excursionAncestorCoord f r t ≤ 0 := sub_nonpos.mpr hle
    rw [excursionTotalCoord, ite_eq_left hrt, max_eq_right hraw]
  · rw [excursionTotalCoord, ite_eq_right hrt]
private theorem acceptanceStairCoord_at (m : ℕ) (i : Fin (m + 1)) (t : unitInterval) :
    excursionTotalCoord (acceptanceStairPath m) (acceptanceStairTime m i) t =
      acceptanceStairClamp (acceptanceStairC m) (i : ℕ) (acceptanceStairPath m t) := by
  let f := acceptanceStairPath m
  have hf := acceptanceStairPath_valid m
  by_cases hit : acceptanceStairTime m i ≤ t
  · have hvalley (u : unitInterval) (hu : u ∈ Icc (acceptanceStairTime m i) t) :
        min (f (acceptanceStairTime m i)) (f t) ≤ f u := by
      by_cases hua : (u : ℝ) < acceptanceStairA m
      · rw [acceptanceStairPath_before m (acceptanceStairTimeReal_lt_a m i).le,
          acceptanceStairPath_before m hua.le]
        exact (min_le_left _ _).trans (acceptanceStairLevel_mono m hu.1)
      · by_cases hta : acceptanceStairA m ≤ (t : ℝ)
        · rw [acceptanceStairPath_after m (le_of_not_gt hua), acceptanceStairPath_after m hta]
          have hut' : (u : ℝ) ≤ (t : ℝ) := hu.2
          exact (min_le_right _ _).trans (by linarith)
        · have haut : (u : ℝ) ≤ (t : ℝ) := hu.2
          have htu : (t : ℝ) < acceptanceStairA m := lt_of_not_ge hta
          have hua' : acceptanceStairA m ≤ (u : ℝ) := le_of_not_gt hua
          linarith
    have hinf : excursionInf f (acceptanceStairTime m i) t =
        min (f (acceptanceStairTime m i)) (f t) := by
      apply le_antisymm
      · exact le_min (excursionInf_le_aux f hf ⟨le_rfl, hit⟩)
          (excursionInf_le_aux f hf ⟨hit, le_rfl⟩)
      · apply le_excursionInf_aux f hit
        exact hvalley
    rw [excursionTotalCoord, ite_eq_left hit, excursionAncestorCoord, hinf,
      acceptanceStairPath_left_at, acceptanceStairPath_before m
        (acceptanceStairTimeReal_lt_a m i).le, acceptanceStairLevel_at]
    rfl
  · have ht : t < acceptanceStairTime m i := lt_of_not_ge hit
    have htA : (t : ℝ) ≤ acceptanceStairA m :=
      (show (t : ℝ) < acceptanceStairTimeReal m i from ht).le.trans
        (acceptanceStairTimeReal_lt_a m i).le
    have hle : acceptanceStairPath m t ≤ (i : ℕ) * acceptanceStairC m := by
      rw [acceptanceStairPath_before m htA, ← acceptanceStairLeftSum_at]
      unfold acceptanceStairLevel
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : acceptanceStairTime m j ≤ t
      · rw [ite_eq_left hj, ite_eq_left (hj.trans_lt ht)]
      · rw [ite_eq_right hj]
        by_cases hji : acceptanceStairTime m j < acceptanceStairTime m i
        · rw [ite_eq_left hji]
          exact (acceptanceStairC_pos m).le
        · rw [ite_eq_right hji]
    rw [excursionTotalCoord, ite_eq_right hit]
    symm
    unfold acceptanceStairClamp
    have hle' : acceptanceStairPath m t ≤ ((i : ℕ) + 1) * acceptanceStairC m := by
      have hc := (acceptanceStairC_pos m).le
      nlinarith
    rw [min_eq_right hle', max_eq_right (sub_nonpos.mpr hle)]
private theorem acceptanceStairCoord_cases (m : ℕ) (i : Fin (m + 1)) (t : unitInterval) :
    excursionTotalCoord (acceptanceStairPath m) (acceptanceStairTime m i) t = 0 ∨
      excursionTotalCoord (acceptanceStairPath m) (acceptanceStairTime m i) t =
        acceptanceStairC m ∨
      ((i : ℕ) * acceptanceStairC m < acceptanceStairPath m t ∧
        acceptanceStairPath m t < ((i : ℕ) + 1) * acceptanceStairC m ∧
        excursionTotalCoord (acceptanceStairPath m) (acceptanceStairTime m i) t =
          acceptanceStairPath m t - (i : ℕ) * acceptanceStairC m) := by
  rw [acceptanceStairCoord_at]
  unfold acceptanceStairClamp
  by_cases hlo : acceptanceStairPath m t ≤ (i : ℕ) * acceptanceStairC m
  · left
    rw [min_eq_right (hlo.trans (by
      have hc := (acceptanceStairC_pos m).le
      nlinarith)), max_eq_right (sub_nonpos.mpr hlo)]
  · right
    by_cases hhi : ((i : ℕ) + 1) * acceptanceStairC m ≤ acceptanceStairPath m t
    · left
      rw [min_eq_left hhi, max_eq_left (by
        have hc := (acceptanceStairC_pos m).le
        nlinarith)]
      ring
    · right
      rw [min_eq_right (le_of_not_ge hhi), max_eq_left (sub_nonneg.mpr (le_of_not_ge hlo))]
      exact ⟨lt_of_not_ge hlo, lt_of_not_ge hhi, rfl⟩
private theorem acceptanceStairExhaustion (m : ℕ) :
    ExcursionExhaustion (acceptanceStairPath m) := by
  classical
  intro t
  let S := Finset.univ.image (acceptanceStairTime m)
  have hsum : (∑ r ∈ S, excursionTotalCoord (acceptanceStairPath m) r t) =
      acceptanceStairPath m t := by
    rw [show S = Finset.univ.image (acceptanceStairTime m) from rfl, Finset.sum_image
      (fun i _ j _ h => (acceptanceStairTime_strictMono m).injective h)]
    simp_rw [acceptanceStairCoord_at]
    exact acceptanceStairClamp_sum m (acceptanceStairC m) (acceptanceStairPath m t)
      (acceptanceStairC_pos m).le (acceptanceStairPath_nonneg m t) (by
        rw [acceptanceStair_total]
        exact acceptanceStairPath_le_total m t)
  rw [← hsum]
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  apply acceptanceStairCoord_other
  intro i hi
  apply hr
  rw [show S = Finset.univ.image (acceptanceStairTime m) from rfl, Finset.mem_image]
  exact ⟨i, Finset.mem_univ _, hi⟩
private theorem acceptanceStairCoord_zero (m : ℕ) (r : unitInterval) :
    excursionTotalCoord (acceptanceStairPath m) r 0 = 0 := by
  by_cases hr : ∃ i : Fin (m + 1), acceptanceStairTime m i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [acceptanceStairCoord_at]
    unfold acceptanceStairClamp
    have hz : acceptanceStairPath m 0 = 0 := (acceptanceStairPath_valid m).1
    rw [hz, min_eq_right (by
      have hc := (acceptanceStairC_pos m).le
      positivity : 0 ≤ ((i : ℕ) + 1) * acceptanceStairC m)]
    have hc := (acceptanceStairC_pos m).le
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [max_eq_right (by nlinarith)]
  · exact acceptanceStairCoord_other m (fun i hi => hr ⟨i, hi⟩)

private theorem acceptanceStairCenterTerm_zero_other (m : ℕ) {r t : unitInterval}
    (hr : ∀ i : Fin (m + 1), acceptanceStairTime m i ≠ r) :
    excursionLoopTerm (acceptanceStairPath m) 0 t r = 0 := by
  have hf := acceptanceStairPath_valid m
  have hj := acceptanceStairJump_other m hr
  simp [excursionLoopTerm, acceptanceStairCoord_other m hr, hj, loopCircleDist]

private theorem acceptanceStairCenterTerm_zero_at (m : ℕ) (i : Fin (m + 1))
    (t : unitInterval) (hi : ¬ ((i : ℕ) * acceptanceStairC m < acceptanceStairPath m t ∧
      acceptanceStairPath m t < ((i : ℕ) + 1) * acceptanceStairC m)) :
    excursionLoopTerm (acceptanceStairPath m) 0 t (acceptanceStairTime m i) = 0 := by
  obtain hz | hz | hz := acceptanceStairCoord_cases m i t
  · rw [excursionLoopTerm, acceptanceStairCoord_zero, hz]
    let J := excursionJump (acceptanceStairPath m) (acceptanceStairTime m i)
    have hJ : 0 ≤ J := (excursionJump_nonneg _ (acceptanceStairPath_valid m)).1 _
    change loopCircleDist J 0 0 = 0
    exact (loopCircleDist_laws J hJ 0 0 0 ⟨le_rfl, hJ⟩ ⟨le_rfl, hJ⟩ ⟨le_rfl, hJ⟩).2.1
  · rw [excursionLoopTerm, acceptanceStairCoord_zero, hz, acceptanceStairJump_at]
    exact (loopCircleDist_endpoints _ (acceptanceStairC_pos m).le 0 (acceptanceStairC m)
      ⟨le_rfl, (acceptanceStairC_pos m).le⟩
      ⟨(acceptanceStairC_pos m).le, le_rfl⟩).1
  · exact (hi ⟨hz.1, hz.2.1⟩).elim

private theorem acceptanceStairCenterTerm_le (m : ℕ) (i : Fin (m + 1)) (t : unitInterval) :
    excursionLoopTerm (acceptanceStairPath m) 0 t (acceptanceStairTime m i) ≤
      acceptanceStairC m / 2 := by
  let f := acceptanceStairPath m
  have hf := acceptanceStairPath_valid m
  have hc := acceptanceStairC_pos m
  have hx := (excursionTotalCoord_spec f hf (acceptanceStairTime m i) t).1
  rw [acceptanceStairJump_at] at hx
  rw [excursionLoopTerm, acceptanceStairCoord_zero, acceptanceStairJump_at, loopCircleDist,
    zero_sub, abs_neg, abs_of_nonneg hx.1]
  by_cases hm : excursionTotalCoord f (acceptanceStairTime m i) t ≤ acceptanceStairC m / 2
  · exact (min_le_left _ _).trans hm
  · exact (min_le_right _ _).trans (by linarith [lt_of_not_ge hm, hx.2])

private theorem acceptanceStairLoopDist_zero_le (m : ℕ) (t : unitInterval) :
    excursionLoopDist (acceptanceStairPath m) 0 t ≤ acceptanceStairC m / 2 := by
  classical
  rw [excursionLoopDist]
  by_cases hact : ∃ i : Fin (m + 1), (i : ℕ) * acceptanceStairC m < acceptanceStairPath m t ∧
      acceptanceStairPath m t < ((i : ℕ) + 1) * acceptanceStairC m
  · obtain ⟨i, hi⟩ := hact
    rw [tsum_eq_single (acceptanceStairTime m i)]
    · exact acceptanceStairCenterTerm_le m i t
    · intro r hr
      by_cases his : ∃ j : Fin (m + 1), acceptanceStairTime m j = r
      · obtain ⟨j, rfl⟩ := his
        apply acceptanceStairCenterTerm_zero_at
        intro hj
        have hji : j ≠ i := by
          intro h
          subst j
          exact hr rfl
        rcases lt_trichotomy j i with hlt | heq | hlt
        · have hle : ((j : ℕ) + 1) * acceptanceStairC m ≤ (i : ℕ) * acceptanceStairC m := by
            have hn : (j : ℕ) + 1 ≤ (i : ℕ) := by omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (acceptanceStairC_pos m).le
          exact (not_lt_of_ge hle) (hi.1.trans hj.2)
        · exact (hji heq).elim
        · have hle : ((i : ℕ) + 1) * acceptanceStairC m ≤ (j : ℕ) * acceptanceStairC m := by
            have hn : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (acceptanceStairC_pos m).le
          exact (not_lt_of_ge hle) (hj.1.trans hi.2)
      · exact acceptanceStairCenterTerm_zero_other m (fun j hj => his ⟨j, hj⟩)
  · have hz : ∀ r : unitInterval, excursionLoopTerm (acceptanceStairPath m) 0 t r = 0 := by
      intro r
      by_cases his : ∃ i : Fin (m + 1), acceptanceStairTime m i = r
      · obtain ⟨i, rfl⟩ := his
        exact acceptanceStairCenterTerm_zero_at m i t (fun hi => hact ⟨i, hi⟩)
      · exact acceptanceStairCenterTerm_zero_other m (fun i hi => his ⟨i, hi⟩)
    simp_rw [hz]
    simpa using (half_pos (acceptanceStairC_pos m)).le

private theorem acceptanceStairDiameter_le (m : ℕ)
    (hf : IsLoopExcursion (acceptanceStairPath m)) :
    let e : LoopExcursion := ⟨acceptanceStairPath m, hf⟩
    Metric.diam (univ : Set (CodedLooptree e)) ≤ acceptanceStairC m := by
  dsimp only
  apply Metric.diam_le_of_forall_dist_le (acceptanceStairC_pos m).le
  intro x _ y _
  let e : LoopExcursion := ⟨acceptanceStairPath m, hf⟩
  obtain ⟨s, rfl⟩ := looptreeProjection_surjective e x
  obtain ⟨t, rfl⟩ := looptreeProjection_surjective e y
  calc
    dist (looptreeProjection e s) (looptreeProjection e t) ≤
        dist (looptreeProjection e s) (looptreeProjection e 0) +
          dist (looptreeProjection e 0) (looptreeProjection e t) := dist_triangle _ _ _
    _ = excursionLoopDist (acceptanceStairPath m) s 0 +
        excursionLoopDist (acceptanceStairPath m) 0 t := by
      rw [dist_looptreeProjection, dist_looptreeProjection]
    _ ≤ acceptanceStairC m / 2 + acceptanceStairC m / 2 := by
      apply add_le_add
      · rw [excursionLoopDist_comm _ hf]
        exact acceptanceStairLoopDist_zero_le m s
      · exact acceptanceStairLoopDist_zero_le m t
    _ = acceptanceStairC m := by ring



open scoped BigOperators

private theorem acceptanceStairA_tendsto : Tendsto acceptanceStairA atTop (𝓝 0) := by
  unfold acceptanceStairA
  have h := (tendsto_add_atTop_iff_nat 2).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq : (fun m : ℕ => 1 / (m + 3 : ℝ)) =
      (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) + 1)) := by
    funext m
    have hcast : (((m + 2 : ℕ) : ℝ)) = (m : ℝ) + 2 := by norm_num
    rw [hcast]
    congr 1
    ring
  rw [heq]
  exact h

private theorem acceptanceStairC_tendsto : Tendsto acceptanceStairC atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun m => (acceptanceStairC_pos m).le) _
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply Eventually.of_forall
  intro m
  exact div_le_div_of_nonneg_right (by linarith [(acceptanceStairA_pos m).le]) (by positivity)

private theorem acceptanceStairDiameters_tendsto
    (hf : ∀ m, IsLoopExcursion (acceptanceStairPath m)) :
    Tendsto (fun m => Metric.diam (univ : Set
      (CodedLooptree ⟨acceptanceStairPath m, hf m⟩))) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun m => Metric.diam_nonneg) _ acceptanceStairC_tendsto
  exact Eventually.of_forall fun m => acceptanceStairDiameter_le m (hf m)

private theorem acceptanceStairSelectedJumps_tendsto (s : ℕ → unitInterval) :
    Tendsto (fun m => excursionJump (acceptanceStairPath m) (s m)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun m =>
    (excursionJump_nonneg _ (acceptanceStairPath_valid m)).1 (s m)) _ acceptanceStairC_tendsto
  apply Eventually.of_forall
  intro m
  obtain hj | ⟨i, hi⟩ := acceptanceStairJump_all m (s m)
  · rw [hj]
    exact (acceptanceStairC_pos m).le
  · rw [hi, acceptanceStairJump_at]

private theorem acceptanceStairCutoff_eventually_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, parameterOneUniformError (acceptanceStairPath m) ε = 0 := by
  filter_upwards [acceptanceStairA_tendsto.eventually (Iio_mem_nhds hε)] with m hm
  unfold parameterOneUniformError
  apply le_antisymm
  · apply ciSup_le
    intro t
    by_cases ht : ε ≤ (t : ℝ)
    · rw [ite_eq_left ht, acceptanceStairPath_after m (hm.le.trans ht)]
      simp
    · simp [ht]
  · apply Real.iSup_nonneg
    intro t
    split_ifs <;> positivity

private theorem acceptanceStairResidual_lower (m : ℕ) (r : unitInterval) :
    1 - acceptanceStairA m - acceptanceStairC m ≤
      parameterOneResidual (acceptanceStairPath m) r := by
  let t : unitInterval := ⟨acceptanceStairA m, (acceptanceStairA_pos m).le,
    (acceptanceStairA_lt_one m).le⟩
  have hpoint : 1 - acceptanceStairA m - acceptanceStairC m ≤
      acceptanceStairPath m t - excursionTotalCoord (acceptanceStairPath m) r t := by
    have ht : acceptanceStairPath m t = 1 - acceptanceStairA m := acceptanceStairPath_after m le_rfl
    have hcoord := (excursionTotalCoord_spec _ (acceptanceStairPath_valid m) r t).1.2
    obtain hj | ⟨i, hi⟩ := acceptanceStairJump_all m r
    · rw [hj] at hcoord
      have hc := (acceptanceStairC_pos m).le
      rw [ht]
      linarith
    · rw [hi] at hcoord ⊢
      rw [acceptanceStairJump_at] at hcoord
      rw [ht]
      linarith
  apply hpoint.trans
  obtain ⟨C, hC⟩ := (isBounded_range (acceptanceStairPath m)).bddAbove
  apply le_ciSup
    (f := fun u => acceptanceStairPath m u - excursionTotalCoord (acceptanceStairPath m) r u) _ t
  refine ⟨C, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hn : 0 ≤ excursionTotalCoord (acceptanceStairPath m) r u := by
    simp only [excursionTotalCoord]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  exact (sub_le_self _ hn).trans (hC ⟨u, rfl⟩)

private theorem acceptance_staircase_valid_exhausted :
    (∀ m, IsLoopExcursion (acceptanceStairPath m)) ∧
      (∀ m, ExcursionExhaustion (acceptanceStairPath m)) :=
  ⟨acceptanceStairPath_valid, acceptanceStairExhaustion⟩

private theorem acceptance_staircase_diameters :
    let hf : ∀ m, IsLoopExcursion (acceptanceStairPath m) := acceptanceStairPath_valid
    Tendsto (fun m => Metric.diam (univ : Set
      (CodedLooptree ⟨acceptanceStairPath m, hf m⟩))) atTop (𝓝 0) := by
  exact acceptanceStairDiameters_tendsto acceptanceStairPath_valid

private theorem acceptance_staircase_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, parameterOneUniformError (acceptanceStairPath m) ε = 0 :=
  acceptanceStairCutoff_eventually_zero hε

private theorem acceptance_staircase_residual_macroscopic (s : ℕ → unitInterval) :
    ¬ Tendsto (fun m => excursionJump (acceptanceStairPath m) (s m)) atTop (𝓝 1) ∧
      ∀ m, 1 - acceptanceStairA m - acceptanceStairC m ≤
        parameterOneResidual (acceptanceStairPath m) (s m) := by
  constructor
  · intro hone
    have hzero := acceptanceStairSelectedJumps_tendsto s
    have heq : (1 : ℝ) = 0 := tendsto_nhds_unique hone hzero
    norm_num at heq
  · exact fun m => acceptanceStairResidual_lower m (s m)

end Staircase

end

end BGWTest.LooptreeParameterOneStaircase
