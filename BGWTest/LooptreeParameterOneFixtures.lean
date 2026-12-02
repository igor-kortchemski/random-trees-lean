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

/-! # Concrete test fixtures for the parameter-one looptree interface -/
open Filter MeasureTheory Set Topology
open BGW.Skorokhod BGW.StableTrees
open BGW.Looptrees
open GromovHausdorff

namespace BGWTest.LooptreeParameterOneNarrow

noncomputable section

/-- A single-jump affine path; `_hs` excludes a zero denominator at the jump time. -/
@[nolint unusedArguments]
private def acceptanceUnitJumpPath (s : unitInterval) (_hs : (s : ℝ) < 1) : D 1 ℝ :=
  ⟨fun t => if s ≤ t then (1 - (t : ℝ)) / (1 - (s : ℝ)) else 0, by
    have hcont {x : unitInterval} (hx : s < x) : ContinuousAt
        (fun t : unitInterval => if s ≤ t then (1 - (t : ℝ)) / (1 - (s : ℝ)) else 0) x := by
      apply ContinuousAt.congr_of_eventuallyEq
        (by fun_prop : ContinuousAt (fun t : unitInterval =>
          (1 - (t : ℝ)) / (1 - (s : ℝ))) x)
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ite_eq_left ht.le
    constructor
    · intro x
      by_cases hx : s ≤ x
      · apply ContinuousWithinAt.congr_of_eventuallyEq
          (by fun_prop : ContinuousWithinAt (fun t : unitInterval =>
            (1 - (t : ℝ)) / (1 - (s : ℝ))) (Ioi x) x) _ (by simp [hx])
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [hx.trans ht.le]
      · apply ContinuousWithinAt.congr_of_eventuallyEq
          (f := fun _ : unitInterval => (0 : ℝ)) continuousWithinAt_const _ (by simp [hx])
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (lt_of_not_ge hx))] with t ht
        exact ite_eq_right (not_le_of_gt ht)
    · intro x
      by_cases hx : s < x
      · exact ⟨_, (hcont hx).continuousWithinAt⟩
      · by_cases hx0 : x = 0
        · subst x
          refine ⟨if s ≤ (0 : unitInterval) then
            (1 - (0 : ℝ)) / (1 - (s : ℝ)) else 0, ?_⟩
          have hempty : Iio (0 : unitInterval) = ∅ := by
            ext t
            simp only [mem_Iio, mem_empty_iff_false, iff_false]
            exact not_lt_of_ge t.2.1
          rw [hempty, nhdsWithin_empty]
          exact tendsto_bot
        · have hxpos : 0 < x := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
          let _ : NeBot (𝓝[Iio x] x) := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
              (Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, hxpos⟩))]
            exact mem_Iic.mpr le_rfl
          refine ⟨0, ?_⟩
          apply (tendsto_congr' ?_).2 (tendsto_const_nhds :
            Tendsto (fun _ : unitInterval => (0 : ℝ)) (𝓝[<] x) (𝓝 0))
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact ite_eq_right (not_le_of_gt (ht.trans_le (le_of_not_gt hx)))⟩
private theorem acceptanceUnitJumpPath_cont {s x : unitInterval} (hs : (s : ℝ) < 1)
    (hx : s < x) : ContinuousAt (acceptanceUnitJumpPath s hs) x := by
  apply ContinuousAt.congr_of_eventuallyEq
    (by fun_prop : ContinuousAt (fun t : unitInterval =>
      (1 - (t : ℝ)) / (1 - (s : ℝ))) x)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ite_eq_left ht.le
private theorem acceptanceUnitJumpPath_leftLim_zero {s x : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) (hx : x ≤ s) :
    Function.leftLim (acceptanceUnitJumpPath s hs1) x = 0 := by
  by_cases hx0 : x = 0
  · subst x
    rw [leftLim_eq_of_isBot (fun t => t.2.1)]
    exact ite_eq_right (fun hsx => (not_le_of_gt hs0) hsx)
  have hxpos : 0 < x := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
  let _ : NeBot (𝓝[Iio x] x) := nhdsLT_neBot_of_exists_lt ⟨0, hxpos⟩
  apply leftLim_eq_of_tendsto
  apply (tendsto_congr' ?_).2 (tendsto_const_nhds :
    Tendsto (fun _ : unitInterval => (0 : ℝ)) (𝓝[<] x) (𝓝 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ite_eq_right (not_le_of_gt (ht.trans_le hx))
private theorem acceptanceUnitJumpPath_valid {s : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    IsLoopExcursion (acceptanceUnitJumpPath s hs1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ite_eq_right (fun hs => (not_le_of_gt hs0) hs)
  · rw [show acceptanceUnitJumpPath s hs1 1 = (1 - (1 : ℝ)) / (1 - (s : ℝ)) from
      ite_eq_left s.2.2]
    norm_num
  · intro t
    by_cases ht : s ≤ t
    · rw [show acceptanceUnitJumpPath s hs1 t = (1 - (t : ℝ)) / (1 - (s : ℝ)) from
        ite_eq_left ht]
      exact div_nonneg (sub_nonneg.mpr t.2.2) (sub_pos.mpr hs1).le
    · rw [show acceptanceUnitJumpPath s hs1 t = 0 from ite_eq_right ht]
  · intro t
    by_cases ht : s < t
    · rw [(acceptanceUnitJumpPath_cont hs1 ht).continuousWithinAt.leftLim_eq]
    · rw [acceptanceUnitJumpPath_leftLim_zero hs0 hs1 (le_of_not_gt ht)]
      by_cases hst : s ≤ t
      · rw [show acceptanceUnitJumpPath s hs1 t = (1 - (t : ℝ)) / (1 - (s : ℝ)) from
          ite_eq_left hst]
        exact div_nonneg (sub_nonneg.mpr t.2.2) (sub_pos.mpr hs1).le
      · rw [show acceptanceUnitJumpPath s hs1 t = 0 from ite_eq_right hst]
private theorem acceptanceUnitJumpPath_jump {s : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) (r : unitInterval) :
    excursionJump (acceptanceUnitJumpPath s hs1) r = if r = s then 1 else 0 := by
  have hsval : acceptanceUnitJumpPath s hs1 s = 1 := by
    rw [show acceptanceUnitJumpPath s hs1 s = (1 - (s : ℝ)) / (1 - (s : ℝ)) from
      ite_eq_left le_rfl]
    exact div_self (sub_pos.mpr hs1).ne'
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · have hl := acceptanceUnitJumpPath_leftLim_zero hs0 hs1 hrs.le
    have hr : acceptanceUnitJumpPath s hs1 r = 0 := ite_eq_right (not_le_of_gt hrs)
    simp [excursionJump, hl, hr, hrs.ne]
  · have hl := acceptanceUnitJumpPath_leftLim_zero hs0 hs1 le_rfl
    simp [excursionJump, hl, hsval]
  · have hl := (acceptanceUnitJumpPath_cont hs1 hsr).continuousWithinAt.leftLim_eq
    simp [excursionJump, hl, hsr.ne']
private theorem acceptanceUnitJumpPath_maxJump {s : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    maxJump (acceptanceUnitJumpPath s hs1) = 1 := by
  apply le_antisymm
  · unfold maxJump
    apply ciSup_le
    intro r
    change max (excursionJump (acceptanceUnitJumpPath s hs1) r) 0 ≤ 1
    rw [acceptanceUnitJumpPath_jump hs0 hs1 r]
    split_ifs <;> norm_num
  · have h := le_ciSup (bddAbove_maxJump (acceptanceUnitJumpPath s hs1)) s
    change max (excursionJump (acceptanceUnitJumpPath s hs1) s) 0 ≤
      maxJump (acceptanceUnitJumpPath s hs1) at h
    rw [acceptanceUnitJumpPath_jump hs0 hs1, ite_eq_left rfl,
      max_eq_left zero_le_one] at h
    exact h
private theorem acceptanceUnitJumpPath_coord {s : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) (t : unitInterval) :
    excursionTotalCoord (acceptanceUnitJumpPath s hs1) s t =
      acceptanceUnitJumpPath s hs1 t := by
  let f := acceptanceUnitJumpPath s hs1
  have hf := acceptanceUnitJumpPath_valid hs0 hs1
  by_cases hst : s ≤ t
  · have hinf : excursionInf f s t = f t := by
      apply le_antisymm
      · exact excursionInf_le_aux f hf ⟨hst, le_rfl⟩
      · apply le_excursionInf_aux f hst
        intro u hu
        have hsu : s ≤ u := hu.1
        have hut : u ≤ t := hu.2
        change f t ≤ f u
        simp only [f, acceptanceUnitJumpPath, coe_mk, ite_eq_left hst, ite_eq_left hsu]
        have hut' : (u : ℝ) ≤ (t : ℝ) := hu.2
        exact div_le_div_of_nonneg_right (sub_le_sub_left hut' 1) (sub_pos.mpr hs1).le
    rw [excursionTotalCoord, ite_eq_left hst, excursionAncestorCoord, hinf,
      acceptanceUnitJumpPath_leftLim_zero hs0 hs1 le_rfl, sub_zero, max_eq_left (hf.2.2.1 t)]
  · rw [excursionTotalCoord, ite_eq_right hst]
    exact (ite_eq_right hst).symm
private theorem acceptanceUnitJumpPath_other_coord {s r t : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) (hrs : r ≠ s) :
    excursionTotalCoord (acceptanceUnitJumpPath s hs1) r t = 0 := by
  let f := acceptanceUnitJumpPath s hs1
  have hf := acceptanceUnitJumpPath_valid hs0 hs1
  rcases lt_or_gt_of_ne hrs with hrs | hsr
  · by_cases hrt : r ≤ t
    · have hinf : excursionInf f r t = 0 := by
        apply le_antisymm
        · rw [← show f r = 0 from ite_eq_right (not_le_of_gt hrs)]
          exact excursionInf_le_aux f hf ⟨le_rfl, hrt⟩
        · apply le_excursionInf_aux f hrt
          intro u _
          exact hf.2.2.1 u
      rw [excursionTotalCoord, ite_eq_left hrt, excursionAncestorCoord, hinf,
        acceptanceUnitJumpPath_leftLim_zero hs0 hs1 hrs.le, sub_zero, max_self]
    · rw [excursionTotalCoord, ite_eq_right hrt]
  · have hleft : Function.leftLim f r = f r :=
      (acceptanceUnitJumpPath_cont hs1 hsr).continuousWithinAt.leftLim_eq
    have hle : excursionInf f r t ≤ Function.leftLim f r := by
      by_cases hrt : r ≤ t
      · rw [hleft]
        exact excursionInf_le_aux f hf ⟨le_rfl, hrt⟩
      · simp [excursionInf, Set.Icc_eq_empty hrt, hleft]
        exact hf.2.2.1 r
    have hraw : excursionAncestorCoord f r t ≤ 0 := sub_nonpos.mpr hle
    by_cases hrt : r ≤ t
    · rw [excursionTotalCoord, ite_eq_left hrt, max_eq_right hraw]
    · rw [excursionTotalCoord, ite_eq_right hrt]
private theorem acceptanceUnitJumpPath_exhaustion {s : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    ExcursionExhaustion (acceptanceUnitJumpPath s hs1) := by
  intro t
  convert hasSum_ite_eq s (acceptanceUnitJumpPath s hs1 t) using 1
  ext r
  by_cases hrs : r = s
  · subst r
    simp [acceptanceUnitJumpPath_coord hs0 hs1]
  · simp [hrs, acceptanceUnitJumpPath_other_coord hs0 hs1 hrs]
private def acceptanceUnitTime : unitInterval := ⟨1 / 2, by norm_num⟩
private theorem acceptanceUnitTime_pos : 0 < (acceptanceUnitTime : ℝ) := by
  norm_num [acceptanceUnitTime]
private theorem acceptanceUnitTime_lt_one : (acceptanceUnitTime : ℝ) < 1 := by
  norm_num [acceptanceUnitTime]
private def acceptanceSequenceTime (n : ℕ) : unitInterval :=
  ⟨1 / (n + 2 : ℝ), by positivity, by
    rw [div_le_one (by positivity)]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith⟩
private theorem acceptanceSequenceTime_pos (n : ℕ) : 0 < (acceptanceSequenceTime n : ℝ) := by
  change 0 < 1 / (n + 2 : ℝ)
  positivity
private theorem acceptanceSequenceTime_lt_one (n : ℕ) : (acceptanceSequenceTime n : ℝ) < 1 := by
  change 1 / (n + 2 : ℝ) < 1
  rw [div_lt_one (by positivity)]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The interior-time proof fixes the nondegenerate denominator. -/
private theorem acceptanceUnitJumpPath_residual {s : unitInterval}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    parameterOneResidual (acceptanceUnitJumpPath s hs1) s = 0 := by
  simp [parameterOneResidual, acceptanceUnitJumpPath_coord hs0 hs1]
private theorem acceptance_singleUnitJump :
    maxJump (acceptanceUnitJumpPath acceptanceUnitTime acceptanceUnitTime_lt_one) = 1 ∧
      (∀ r, r ≠ acceptanceUnitTime →
        excursionJump
          (acceptanceUnitJumpPath acceptanceUnitTime acceptanceUnitTime_lt_one) r = 0) ∧
      IsLoopExcursion (acceptanceUnitJumpPath acceptanceUnitTime acceptanceUnitTime_lt_one) ∧
      ExcursionExhaustion (acceptanceUnitJumpPath acceptanceUnitTime acceptanceUnitTime_lt_one) ∧
      parameterOneResidual (acceptanceUnitJumpPath acceptanceUnitTime acceptanceUnitTime_lt_one)
        acceptanceUnitTime = 0 ∧
      looptreeGH (acceptanceUnitJumpPath acceptanceUnitTime acceptanceUnitTime_lt_one) =
        toGHSpace (AddCircle (1 : ℝ)) := by
  refine ⟨acceptanceUnitJumpPath_maxJump acceptanceUnitTime_pos acceptanceUnitTime_lt_one,
    ?_, acceptanceUnitJumpPath_valid acceptanceUnitTime_pos acceptanceUnitTime_lt_one,
    acceptanceUnitJumpPath_exhaustion acceptanceUnitTime_pos acceptanceUnitTime_lt_one,
    acceptanceUnitJumpPath_residual acceptanceUnitTime_pos acceptanceUnitTime_lt_one, ?_⟩
  · intro r hr
    rw [acceptanceUnitJumpPath_jump acceptanceUnitTime_pos acceptanceUnitTime_lt_one r,
      ite_eq_right hr]
  · apply codedLoopGH_of_single_unit_jump _
      (acceptanceUnitJumpPath_valid acceptanceUnitTime_pos acceptanceUnitTime_lt_one)
    refine ⟨acceptanceUnitTime, ?_, ?_⟩
    · simpa using acceptanceUnitJumpPath_jump acceptanceUnitTime_pos acceptanceUnitTime_lt_one
        acceptanceUnitTime
    · intro r hr
      rw [acceptanceUnitJumpPath_jump acceptanceUnitTime_pos acceptanceUnitTime_lt_one r,
      ite_eq_right hr]

private theorem acceptance_singleJumpSequence :
    Tendsto (fun n => looptreeGH (acceptanceUnitJumpPath (acceptanceSequenceTime n)
      (acceptanceSequenceTime_lt_one n))) atTop (𝓝 (toGHSpace (AddCircle (1 : ℝ)))) := by
  refine codedLoopGH_at_one
    (fun n => acceptanceUnitJumpPath (acceptanceSequenceTime n)
      (acceptanceSequenceTime_lt_one n)) ?_ (fun n => acceptanceSequenceTime n) ?_ ?_
  · intro n
    exact ⟨acceptanceUnitJumpPath_valid (acceptanceSequenceTime_pos n)
      (acceptanceSequenceTime_lt_one n),
      acceptanceUnitJumpPath_exhaustion (acceptanceSequenceTime_pos n)
        (acceptanceSequenceTime_lt_one n)⟩
  · have h : ∀ n, excursionJump (acceptanceUnitJumpPath (acceptanceSequenceTime n)
        (acceptanceSequenceTime_lt_one n)) (acceptanceSequenceTime n) = 1 := by
      intro n
      simpa using acceptanceUnitJumpPath_jump (acceptanceSequenceTime_pos n)
        (acceptanceSequenceTime_lt_one n) (acceptanceSequenceTime n)
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · have h : ∀ n, parameterOneResidual (acceptanceUnitJumpPath (acceptanceSequenceTime n)
        (acceptanceSequenceTime_lt_one n)) (acceptanceSequenceTime n) = 0 :=
      fun n => acceptanceUnitJumpPath_residual (acceptanceSequenceTime_pos n)
        (acceptanceSequenceTime_lt_one n)
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
private theorem acceptance_unitJumpSequence_selector (n : ℕ) :
    parameterOneDominantJumpTime (acceptanceUnitJumpPath (acceptanceSequenceTime n)
      (acceptanceSequenceTime_lt_one n)) = acceptanceSequenceTime n := by
  let f := acceptanceUnitJumpPath (acceptanceSequenceTime n) (acceptanceSequenceTime_lt_one n)
  have hmax : maxJump f = 1 :=
    acceptanceUnitJumpPath_maxJump (acceptanceSequenceTime_pos n) (acceptanceSequenceTime_lt_one n)
  have hsel := parameterOneDominantJumpTime_spec f (by rw [hmax]; norm_num)
  by_contra hn
  have hzero : excursionJump f (parameterOneDominantJumpTime f) = 0 := by
    dsimp only [f]
    rw [acceptanceUnitJumpPath_jump (acceptanceSequenceTime_pos n)
      (acceptanceSequenceTime_lt_one n), ite_eq_right hn]
  rw [hzero, hmax] at hsel
  norm_num at hsel

private theorem acceptance_singleJumpSequence_namedSelector :
    Tendsto (fun n => looptreeGH (acceptanceUnitJumpPath (acceptanceSequenceTime n)
      (acceptanceSequenceTime_lt_one n))) atTop (𝓝 (toGHSpace (AddCircle (1 : ℝ)))) := by
  refine codedLoopGH_at_one _ ?_ (fun n => parameterOneDominantJumpTime
    (acceptanceUnitJumpPath (acceptanceSequenceTime n) (acceptanceSequenceTime_lt_one n))) ?_ ?_
  · intro n
    exact ⟨acceptanceUnitJumpPath_valid (acceptanceSequenceTime_pos n)
      (acceptanceSequenceTime_lt_one n), acceptanceUnitJumpPath_exhaustion
      (acceptanceSequenceTime_pos n) (acceptanceSequenceTime_lt_one n)⟩
  · simp_rw [acceptance_unitJumpSequence_selector]
    have h : ∀ n, excursionJump (acceptanceUnitJumpPath (acceptanceSequenceTime n)
        (acceptanceSequenceTime_lt_one n)) (acceptanceSequenceTime n) = 1 := by
      intro n
      simpa using acceptanceUnitJumpPath_jump (acceptanceSequenceTime_pos n)
        (acceptanceSequenceTime_lt_one n) (acceptanceSequenceTime n)
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · simp_rw [acceptance_unitJumpSequence_selector]
    have h : ∀ n, parameterOneResidual (acceptanceUnitJumpPath (acceptanceSequenceTime n)
        (acceptanceSequenceTime_lt_one n)) (acceptanceSequenceTime n) = 0 :=
      fun n => acceptanceUnitJumpPath_residual (acceptanceSequenceTime_pos n)
        (acceptanceSequenceTime_lt_one n)
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem acceptance_singleJumpSequence_fixedCutoff :
    Tendsto (fun n => parameterOneUniformError (acceptanceUnitJumpPath (acceptanceSequenceTime n)
      (acceptanceSequenceTime_lt_one n)) (1 / 4)) atTop (𝓝 0) := by
  let s (n : ℕ) : ℝ := acceptanceSequenceTime n
  have hs0 (n : ℕ) : 0 < s n := acceptanceSequenceTime_pos n
  have hs1 (n : ℕ) : s n < 1 := acceptanceSequenceTime_lt_one n
  have hsq {n : ℕ} (hn : 2 ≤ n) : s n ≤ 1 / 4 := by
    change 1 / (n + 2 : ℝ) ≤ 1 / 4
    rw [div_le_iff₀ (by positivity)]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num
    linarith
  have hbound {n : ℕ} (hn : 2 ≤ n) :
      parameterOneUniformError (acceptanceUnitJumpPath (acceptanceSequenceTime n)
        (acceptanceSequenceTime_lt_one n)) (1 / 4) ≤ 2 * s n := by
    unfold parameterOneUniformError
    apply ciSup_le
    intro t
    by_cases ht : (1 / 4 : ℝ) ≤ (t : ℝ)
    · rw [ite_eq_left ht]
      have hst : acceptanceSequenceTime n ≤ t := by
        exact_mod_cast (hsq hn).trans ht
      have hden : 0 < 1 - s n := sub_pos.mpr (hs1 n)
      have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      have hcoef : 1 ≤ 2 * (1 - s n) := by linarith [hsq hn]
      have hmul : (1 - (t : ℝ)) * s n ≤ 2 * s n * (1 - s n) := by
        calc
          (1 - (t : ℝ)) * s n ≤ 1 * s n :=
            mul_le_mul_of_nonneg_right (sub_le_self _ t.2.1) (hs0 n).le
          _ ≤ 2 * s n * (1 - s n) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              mul_le_mul_of_nonneg_left hcoef (hs0 n).le
      change |(if acceptanceSequenceTime n ≤ t then
        (1 - (t : ℝ)) / (1 - s n) else 0) - (1 - (t : ℝ))| ≤ 2 * s n
      rw [ite_eq_left hst, show (1 - (t : ℝ)) / (1 - s n) - (1 - (t : ℝ)) =
        (1 - (t : ℝ)) * s n / (1 - s n) by field_simp; ring]
      rw [abs_of_nonneg (div_nonneg (mul_nonneg ht0 (hs0 n).le) hden.le)]
      calc
        (1 - (t : ℝ)) * s n / (1 - s n) ≤ 2 * s n * (1 - s n) / (1 - s n) :=
          div_le_div_of_nonneg_right hmul hden.le
        _ = 2 * s n := by field_simp
    · exact (ite_eq_right ht).trans_le (mul_nonneg (by norm_num) (hs0 n).le)
  have hs : Tendsto s atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) atTop (𝓝 0)
    have h := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have heq : (fun m : ℕ => 1 / (m + 2 : ℝ)) =
        (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      funext m
      have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by norm_num
      rw [hcast]
      congr 1
      ring
    rw [heq]
    exact h
  apply squeeze_zero' (g := fun n => 2 * s n) (Eventually.of_forall fun n =>
    Real.iSup_nonneg fun t => by split_ifs <;> positivity) _ (by simpa using hs.const_mul 2)
  filter_upwards [eventually_atTop.2 ⟨2, fun n hn => hbound hn⟩] with n hn
  exact hn


end

end BGWTest.LooptreeParameterOneNarrow
