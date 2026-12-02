/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryReversePathLimit
import Mathlib.MeasureTheory.Integral.Prod
import Lean.Util.CollectAxioms

/-! # Ordinary-import test for the critical binary reverse-path limit -/

noncomputable section

open BGW.BranchingRandomWalk BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private def clip (s : ℝ) : ℝ := min 1 (max 0 s)

private theorem continuous_clip : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem clip_nonneg (s : ℝ) : 0 ≤ clip s :=
  le_min zero_le_one (le_max_left _ _)

private theorem clip_le_one (s : ℝ) : clip s ≤ 1 := min_le_left _ _

private def overshootTest (K : ℕ) (p : ℝ × (Fin K → ℝ)) : ℝ := clip p.1

private def windowTest (p : ℝ × (Fin 1 → ℝ)) : ℝ := clip p.1 * clip (p.2 0)

private def halfLineTest (p : ℝ × (Fin 1 → ℝ)) : ℝ := if p.1 ≤ 1 / 2 then 1 else 0

private def FixtureConditions (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ p, |F p| ≤ C) ∧
    ∀ z : Fin K → ℝ, (∀ j, 0 ≤ z j) →
      {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun t => F (t, z)) t}.Countable

private theorem overshoot_conditions (K : ℕ) : FixtureConditions K (overshootTest K) := by
  refine ⟨continuous_clip.measurable.comp measurable_fst, ⟨1, ?_⟩, ?_⟩
  · intro p
    exact (abs_of_nonneg (clip_nonneg p.1)).trans_le (clip_le_one p.1)
  · intro _ _
    simp [overshootTest, continuous_clip.continuousAt]

private theorem window_conditions : FixtureConditions 1 windowTest := by
  refine ⟨(continuous_clip.measurable.comp measurable_fst).mul
    (continuous_clip.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)),
    ⟨1, ?_⟩, ?_⟩
  · intro p
    change |clip p.1 * clip (p.2 0)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (clip_nonneg _) (clip_nonneg _))]
    calc
      clip p.1 * clip (p.2 0) ≤ 1 * clip (p.2 0) :=
        mul_le_mul_of_nonneg_right (clip_le_one _) (clip_nonneg _)
      _ ≤ 1 := by
        rw [one_mul]
        exact clip_le_one _
  · intro z _
    change {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun s => clip s * clip (z 0)) t}.Countable
    have h : Continuous (fun t => clip t * clip (z 0)) :=
      continuous_clip.mul continuous_const
    simp [h.continuousAt]

private theorem halfLine_conditions : FixtureConditions 1 halfLineTest := by
  refine ⟨measurable_const.piecewise (measurableSet_le measurable_fst measurable_const)
    measurable_const, ⟨1, ?_⟩, ?_⟩
  · intro p
    unfold halfLineTest
    split <;> norm_num
  · intro z _
    apply (Set.countable_singleton (1 / 2 : ℝ)).mono
    intro t ht
    by_contra hne
    change t ≠ (1 / 2 : ℝ) at hne
    apply ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply Filter.EventuallyEq.continuousAt (y := 1)
      filter_upwards [gt_mem_nhds hlt] with s hs
      exact ite_eq_left hs.le
    · apply Filter.EventuallyEq.continuousAt (y := 0)
      filter_upwards [lt_mem_nhds hgt] with s hs
      exact ite_eq_right (not_le_of_gt hs)

private theorem firstStrictAbove_natPath_acceptance :
    firstStrictAbove 0 (fun n : ℕ => (n : ℝ)) = (1 : ℕ∞) := by
  have hhit : MeasureTheory.hittingAfter (fun (n : ℕ) (_ : Unit) => (n : ℝ))
      (Set.Ioi 0) 0 () = (1 : ℕ∞) := by
    apply le_antisymm
    · apply MeasureTheory.hittingAfter_le_of_mem (i := 1) (by norm_num)
      norm_num
    · by_contra h
      have hlt : MeasureTheory.hittingAfter (fun (n : ℕ) (_ : Unit) => (n : ℝ))
          (Set.Ioi 0) 0 () < (1 : ℕ∞) := lt_of_not_ge h
      obtain ⟨j, hj, hjmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
      have hj0 : j = 0 := by
        norm_num at hj
        omega
      subst j
      norm_num at hjmem
  rw [firstStrictAbove_eq_hittingAfter]
  exact hhit

private theorem firstStrictAbove_root_acceptance (ξ : ℕ → ℝ) :
    firstStrictAbove (-1) (walkPositions 0 ξ) = 0 ∧
      MeasureTheory.hittingAfter (fun n (_ : Unit) => walkPositions 0 ξ n)
        (Set.Ioi (-1)) 0 () = 0 ∧
      firstStrictAbove (-1) (walkPositions 0 ξ) =
        MeasureTheory.hittingAfter (fun n (_ : Unit) => walkPositions 0 ξ n)
          (Set.Ioi (-1)) 0 () := by
  have hleft : firstStrictAbove (-1) (walkPositions 0 ξ) = 0 :=
    firstStrictAbove_of_root (by norm_num) ξ
  have hright : MeasureTheory.hittingAfter (fun n (_ : Unit) => walkPositions 0 ξ n)
      (Set.Ioi (-1)) 0 () = 0 := by
    apply le_antisymm
    · apply MeasureTheory.hittingAfter_le_of_mem (i := 0) (by norm_num)
      simp only [walkPositions_zero, Set.mem_Ioi]
      norm_num
    · exact bot_le
  exact ⟨hleft, hright, firstStrictAbove_eq_hittingAfter (-1) (walkPositions 0 ξ)⟩

private theorem strictAboveHistoryEvent_zero_acceptance (ξ : ℕ → ℝ) :
    ξ ∈ strictAboveHistoryEvent (-1) 0 0 ↔ False := by
  rw [strictAboveHistoryEvent_zero_eq]
  change (0 : ℕ∞) < firstStrictAbove (-1) (walkPositions 0 ξ) ↔ False
  rw [firstStrictAbove_of_root (by norm_num) ξ]
  norm_num

private theorem strictAboveReverseExit_zero_acceptance :
    (strictAboveReverseExit (1 / 2) 0 1 (fun _ : ℕ => (1 : ℝ)) =
        (1 / 2, fun _ => (1 : ℝ)) ∧
      ((fun _ : ℕ => (1 : ℝ)) ∈ strictAboveHistoryEvent (1 / 2) 0 0 ↔ True) ∧
      ((fun _ : ℕ => (1 : ℝ)) ∈ strictAboveHistoryEvent (1 / 2) 0 1 ↔ False)) ∧
    strictAboveReverseExit (3 / 2) 0 1 (fun _ : ℕ => (1 : ℝ)) =
      (1 / 2, fun _ => (1 : ℝ)) := by
  have hwalk (n : ℕ) : walkPositions 0 (fun _ : ℕ => (1 : ℝ)) n = n := by
    induction n with
    | zero => simp [walkPositions_zero]
    | succ n ih => simp [walkPositions_succ, ih]
  have hτhalf : firstStrictAbove (1 / 2)
      (walkPositions 0 (fun _ : ℕ => (1 : ℝ))) = (1 : ℕ∞) := by
    rw [firstStrictAbove_eq_hittingAfter]
    apply le_antisymm
    · apply MeasureTheory.hittingAfter_le_of_mem (i := 1) (by norm_num)
      simpa [hwalk] using (show (1 / 2 : ℝ) < 1 by norm_num)
    · by_contra h
      have hlt : MeasureTheory.hittingAfter
          (fun n (_ : Unit) => walkPositions 0 (fun _ : ℕ => (1 : ℝ)) n)
          (Set.Ioi (1 / 2)) 0 () < (1 : ℕ∞) := lt_of_not_ge h
      obtain ⟨j, hj, hjmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
      have hj0 : j = 0 := by
        norm_num at hj
        omega
      subst j
      norm_num [hwalk] at hjmem
  have hτthree : firstStrictAbove (3 / 2)
      (walkPositions 0 (fun _ : ℕ => (1 : ℝ))) = (2 : ℕ∞) := by
    rw [firstStrictAbove_eq_hittingAfter]
    apply le_antisymm
    · apply MeasureTheory.hittingAfter_le_of_mem (i := 2) (by norm_num)
      norm_num [hwalk]
    · by_contra h
      have hlt : MeasureTheory.hittingAfter
          (fun n (_ : Unit) => walkPositions 0 (fun _ : ℕ => (1 : ℝ)) n)
          (Set.Ioi (3 / 2)) 0 () < (2 : ℕ∞) := lt_of_not_ge h
      obtain ⟨j, hj, hjmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
      have hjnat : j < 2 := by exact_mod_cast hj.2
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> norm_num [hwalk] at hjmem
  have hobsHalf : strictAboveReverseExit (1 / 2) 0 1 (fun _ : ℕ => (1 : ℝ)) =
      (1 / 2, fun _ => (1 : ℝ)) := by
    rw [strictAboveReverseExit_zero_eq_of_hit (1 / 2) 1 1
      (fun _ : ℕ => (1 : ℝ)) hτhalf (le_refl 1)]
    apply Prod.ext
    · norm_num [hwalk]
    · funext j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      norm_num [hwalk]
  have hobsThree : strictAboveReverseExit (3 / 2) 0 1 (fun _ : ℕ => (1 : ℝ)) =
      (1 / 2, fun _ => (1 : ℝ)) := by
    rw [strictAboveReverseExit_zero_eq_of_hit (3 / 2) 1 2
      (fun _ : ℕ => (1 : ℝ)) hτthree (by norm_num)]
    apply Prod.ext
    · norm_num [hwalk]
    · funext j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      norm_num [hwalk]
  have hevent0 : (fun _ : ℕ => (1 : ℝ)) ∈
      strictAboveHistoryEvent (1 / 2) 0 0 ↔ True := by
    rw [strictAboveHistoryEvent_zero_eq]
    change (0 : ℕ∞) < firstStrictAbove (1 / 2)
      (walkPositions 0 (fun _ : ℕ => (1 : ℝ))) ↔ True
    rw [hτhalf]
    norm_num
  have hevent1 : (fun _ : ℕ => (1 : ℝ)) ∈
      strictAboveHistoryEvent (1 / 2) 0 1 ↔ False := by
    rw [strictAboveHistoryEvent_zero_eq]
    change (1 : ℕ∞) < firstStrictAbove (1 / 2)
      (walkPositions 0 (fun _ : ℕ => (1 : ℝ))) ↔ False
    rw [hτhalf]
    norm_num
  exact ⟨⟨hobsHalf, hevent0, hevent1⟩, hobsThree⟩

/-- The arbitrary-start reverse-exit equation, with its exact type. -/
private theorem strictAboveReverseExit_eq_of_hit_type_acceptance (L x : ℝ) (K n : ℕ)
    (ξ : ℕ → ℝ) (hτ : firstStrictAbove L (walkPositions x ξ) = (n : ℕ∞)) (hK : K ≤ n) :
    strictAboveReverseExit L x K ξ =
      (walkPositions x ξ n - L,
       fun j : Fin K => walkPositions x ξ n - walkPositions x ξ (n - (j.val + 1))) :=
  strictAboveReverseExit_eq_of_hit L x K n ξ hτ hK

/-- The arbitrary-start history-event equation, with its exact type. -/
private theorem strictAboveHistoryEvent_eq_type_acceptance (L x : ℝ) (K : ℕ) :
    strictAboveHistoryEvent L x K =
      {ξ | (K : ℕ∞) < firstStrictAbove L (walkPositions x ξ)} :=
  strictAboveHistoryEvent_eq L x K

/-- From the nonzero start `1` with unit steps, the level `3/2` is first exceeded at
`n = K = 1`; the pair equation applies there and history membership is false at `K = 1` and true
at `K = 0`. -/
private theorem strictAboveReverseExit_nonzeroStart_acceptance :
    strictAboveReverseExit (3 / 2) 1 1 (fun _ : ℕ => (1 : ℝ)) = (1 / 2, fun _ => (1 : ℝ)) ∧
      ((fun _ : ℕ => (1 : ℝ)) ∈ strictAboveHistoryEvent (3 / 2) 1 1 ↔ False) ∧
      ((fun _ : ℕ => (1 : ℝ)) ∈ strictAboveHistoryEvent (3 / 2) 1 0 ↔ True) := by
  have hwalk (n : ℕ) : walkPositions 1 (fun _ : ℕ => (1 : ℝ)) n = 1 + n := by
    induction n with
    | zero => simp [walkPositions_zero]
    | succ n ih => rw [walkPositions_succ, ih]; push_cast; ring
  have hτ : firstStrictAbove (3 / 2)
      (walkPositions 1 (fun _ : ℕ => (1 : ℝ))) = (1 : ℕ∞) := by
    rw [firstStrictAbove_eq_hittingAfter]
    apply le_antisymm
    · apply MeasureTheory.hittingAfter_le_of_mem (i := 1) (by norm_num)
      norm_num [hwalk]
    · by_contra h
      have hlt : MeasureTheory.hittingAfter
          (fun n (_ : Unit) => walkPositions 1 (fun _ : ℕ => (1 : ℝ)) n)
          (Set.Ioi (3 / 2)) 0 () < (1 : ℕ∞) := lt_of_not_ge h
      obtain ⟨j, hj, hjmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
      have hj0 : j = 0 := by
        norm_num at hj
        omega
      subst j
      norm_num [hwalk] at hjmem
  refine ⟨?_, ?_, ?_⟩
  · rw [strictAboveReverseExit_eq_of_hit (3 / 2) 1 1 1 (fun _ : ℕ => (1 : ℝ)) hτ (le_refl 1)]
    apply Prod.ext
    · norm_num [hwalk]
    · funext j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      norm_num [hwalk]
  · rw [strictAboveHistoryEvent_eq]
    change (1 : ℕ∞) < firstStrictAbove (3 / 2)
      (walkPositions 1 (fun _ : ℕ => (1 : ℝ))) ↔ False
    rw [hτ]
    norm_num
  · rw [strictAboveHistoryEvent_eq]
    change (0 : ℕ∞) < firstStrictAbove (3 / 2)
      (walkPositions 1 (fun _ : ℕ => (1 : ℝ))) ↔ True
    rw [hτ]
    norm_num

/-- A path that never exceeds the level (`τ = ⊤`) lies in every history event. -/
private theorem strictAboveHistoryEvent_neverHit_acceptance (K : ℕ) :
    (fun _ : ℕ => (0 : ℝ)) ∈ strictAboveHistoryEvent 1 0 K ↔ True := by
  have hwalk (n : ℕ) : walkPositions 0 (fun _ : ℕ => (0 : ℝ)) n = 0 := by
    induction n with
    | zero => simp [walkPositions_zero]
    | succ n ih => rw [walkPositions_succ, ih]; norm_num
  have hτ : firstStrictAbove 1 (walkPositions 0 (fun _ : ℕ => (0 : ℝ))) = ⊤ := by
    rw [firstStrictAbove_eq_hittingAfter]
    change MeasureTheory.hittingAfter
      (fun n (_ : Unit) => walkPositions 0 (fun _ : ℕ => (0 : ℝ)) n) (Set.Ioi 1) 0 () =
        (⊤ : WithTop ℕ)
    rw [MeasureTheory.hittingAfter_eq_top_iff]
    intro j _
    simp [hwalk]
  rw [strictAboveHistoryEvent_eq]
  change (K : ℕ∞) < firstStrictAbove 1 (walkPositions 0 (fun _ : ℕ => (0 : ℝ))) ↔ True
  rw [hτ]
  simp

private theorem reverseExitLimitObservation_eq_height_acceptance :
    reverseExitLimitObservation 2 (2, fun n : ℕ => (n : ℝ)) =
      (2 * criticalLastNewMinimumHeight (fun n : ℕ => (n : ℝ)),
        fun j : Fin 2 => ((j.val + 1 : ℕ) : ℝ)) := by
  rw [reverseExitLimitObservation_eq_height]

private theorem criticalLastNewMinimumHeight_eq_of_last_minimum_type_acceptance
    (S : ℕ → ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hmin : ∀ j, 1 ≤ j → S i ≤ S j) (hstrict : ∀ j, i < j → S i < S j) :
    criticalLastNewMinimumHeight S = S i :=
  criticalLastNewMinimumHeight_eq_of_last_minimum S i hi hmin hstrict

private theorem criticalLastNewMinimumHeight_earlierTie_acceptance :
    criticalLastNewMinimumHeight
      (fun n : ℕ => if n = 0 then 5 else if n ≤ 2 then 1 else (n : ℝ) - 1) = 1 := by
  apply criticalLastNewMinimumHeight_eq_of_last_minimum _ 2 (by norm_num)
  · intro j hj
    by_cases hj0 : j = 0
    · subst j
      norm_num
    by_cases hj2 : j ≤ 2
    · simp [hj0, hj2]
    · have hj' : (2 : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (show 2 ≤ j by omega)
      norm_num [hj0, hj2]
      linarith
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    have hj2 : ¬j ≤ 2 := by omega
    have hj' : (2 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    norm_num [hj0, hj2]
    linarith

private theorem criticalLastNewMinimumHeight_zeroBelow_acceptance :
    criticalLastNewMinimumHeight
      (fun n : ℕ => if n = 0 then 0 else if n = 1 then 3 else
        if n ≤ 2 then 1 else (n : ℝ) - 1) = 1 := by
  apply criticalLastNewMinimumHeight_eq_of_last_minimum _ 2 (by norm_num)
  · intro j hj
    by_cases hj0 : j = 0
    · subst j
      norm_num at hj
    by_cases hj1 : j = 1
    · subst j
      norm_num
    by_cases hj2 : j ≤ 2
    · have hj' : j = 2 := by omega
      subst j
      norm_num
    · have hj' : (2 : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (show 2 ≤ j by omega)
      norm_num [hj0, hj1, hj2]
      linarith
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj2 : ¬j ≤ 2 := by omega
    have hj' : (2 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    norm_num [hj0, hj1, hj2]
    linarith

private theorem reverseExitTest_halfLine_acceptance :
    ReverseExitTest 1 halfLineTest ∧
      (Measurable halfLineTest ∧ (∃ C : ℝ, ∀ z, |halfLineTest z| ≤ C) ∧
        ∀ z : Fin 1 → ℝ, (∀ j, 0 ≤ z j) →
          {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun s => halfLineTest (s, z)) t}.Countable) ∧
      {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun s => halfLineTest (s, fun _ => 0)) t} =
        {1 / 2} := by
  have hRT : ReverseExitTest 1 halfLineTest :=
    (reverseExitTest_iff 1 halfLineTest).2 halfLine_conditions
  have hmeas : Measurable halfLineTest := ((reverseExitTest_iff 1 halfLineTest).1 hRT).1
  have hbounded : ∃ C : ℝ, ∀ z, |halfLineTest z| ≤ C :=
    ((reverseExitTest_iff 1 halfLineTest).1 hRT).2.1
  have hcountable : ∀ z : Fin 1 → ℝ, (∀ j, 0 ≤ z j) →
      {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun s => halfLineTest (s, z)) t}.Countable :=
    ((reverseExitTest_iff 1 halfLineTest).1 hRT).2.2
  have hright : Tendsto (fun s : ℝ => halfLineTest (s, fun _ => 0))
      (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    have hs' : (2 : ℝ)⁻¹ < s := by simpa using hs
    simp [halfLineTest, not_le_of_gt hs']
  have hmem : (1 / 2 : ℝ) ∈
      {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun s => halfLineTest (s, fun _ => 0)) t} := by
    refine ⟨by norm_num, ?_⟩
    intro hc
    have hlim : Tendsto (fun s : ℝ => halfLineTest (s, fun _ => 0))
        (𝓝[>] (1 / 2 : ℝ)) (𝓝 1) := by
      simpa [halfLineTest] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have heq := tendsto_nhds_unique hright hlim
    norm_num at heq
  have hset : {t : ℝ | 0 < t ∧
      ¬ContinuousAt (fun s => halfLineTest (s, fun _ => 0)) t} = {1 / 2} := by
    apply Set.Subset.antisymm
    · intro t ht
      by_contra hne
      change t ≠ (1 / 2 : ℝ) at hne
      apply ht.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply Filter.EventuallyEq.continuousAt (y := 1)
        filter_upwards [gt_mem_nhds hlt] with s hs
        exact ite_eq_left hs.le
      · apply Filter.EventuallyEq.continuousAt (y := 0)
        filter_upwards [lt_mem_nhds hgt] with s hs
        exact ite_eq_right (not_le_of_gt hs)
    · simpa only [Set.singleton_subset_iff] using hmem
  exact ⟨hRT, ⟨hmeas, hbounded, hcountable⟩, hset⟩

private def ordinaryLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)

private def limitLaw : Measure (ℝ × (ℕ → ℝ)) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod criticalRenewalBiasedPathLaw

private theorem ordinary_probability : IsProbabilityMeasure ordinaryLaw := by
  let : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  unfold ordinaryLaw
  infer_instance

section FixtureApplications

private theorem makeTest (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ)
    (h : FixtureConditions K F) : ReverseExitTest K F := (reverseExitTest_iff K F).2 h

private theorem ordinary_zero :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      ordinaryLaw L 0 0 (overshootTest 0)) atTop
      (𝓝 (∫ p, overshootTest 0 (reverseExitLimitObservation 0 p) ∂limitLaw)) :=
  tendsto_criticalBinaryReverseExit_ordinary 0 _ (makeTest 0 _ (overshoot_conditions 0))

private theorem ordinary_one :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      ordinaryLaw L 0 1 (overshootTest 1)) atTop
      (𝓝 (∫ p, overshootTest 1 (reverseExitLimitObservation 1 p) ∂limitLaw)) :=
  tendsto_criticalBinaryReverseExit_ordinary 1 _ (makeTest 1 _ (overshoot_conditions 1))

private theorem ordinary_window :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      ordinaryLaw L 0 1 windowTest) atTop
      (𝓝 (∫ p, windowTest (reverseExitLimitObservation 1 p) ∂limitLaw)) :=
  tendsto_criticalBinaryReverseExit_ordinary 1 _ (makeTest 1 _ window_conditions)

private theorem ordinary_halfLine :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      ordinaryLaw L 0 1 halfLineTest) atTop
      (𝓝 (∫ p, halfLineTest (reverseExitLimitObservation 1 p) ∂limitLaw)) :=
  tendsto_criticalBinaryReverseExit_ordinary 1 _ (makeTest 1 _ halfLine_conditions)

private theorem ordinary_zero_by_projection :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      ordinaryLaw L 0 0 (overshootTest 0)) atTop
      (𝓝 (∫ p, overshootTest 0 (reverseExitLimitObservation 0 p) ∂limitLaw)) := by
  exact tendsto_strictAboveReverseExitConditionalExpectation_zero_of_one ordinaryLaw
    ordinary_probability 0 limitLaw
    (tendsto_strictAboveHistoryMass_ordinary (le_refl 0) 0)
    (tendsto_strictAboveHistoryMass_ordinary (le_refl 0) 1)
    (fun F hF => tendsto_criticalBinaryReverseExit_ordinary 1 F hF) _
    (makeTest 0 _ (overshoot_conditions 0))

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for fixture in #[``ordinary_zero, ``ordinary_one, ``ordinary_window,
      ``ordinary_halfLine, ``ordinary_zero_by_projection] do
    let used ← collectAxioms fixture
    unless used.all allowed.contains do
      throwError "Unexpected axioms for {fixture}: {used}"

end FixtureApplications

private theorem unitInterval_probability :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [isProbabilityMeasure_iff, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  simp

private theorem limitLaw_spec :
    IsProbabilityMeasure limitLaw ∧
      limitLaw.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      limitLaw.map Prod.snd = criticalRenewalBiasedPathLaw ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd limitLaw := by
  let _ := unitInterval_probability
  let _ := criticalRenewalBiasedPathLaw_probability
  unfold limitLaw
  refine ⟨inferInstance, ?_, ?_, ProbabilityTheory.indepFun_prod measurable_id measurable_id⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

example : 0 < criticalFirstLadderHeightMean := criticalFirstLadderHeightMean_pos

example :
    ∫ S, criticalLastNewMinimumHeight S ∂criticalZeroStartPositivePathLaw =
      criticalFirstLadderHeightMean :=
  integral_criticalLastNewMinimumHeight

private theorem clip_pos {s : ℝ} (hs : 0 < s) : 0 < clip s :=
  lt_min zero_lt_one (hs.trans_le (le_max_right _ _))

private theorem measurable_lastMinimumHeight : Measurable criticalLastNewMinimumHeight := by
  have hm : Measurable (fun S : ℕ → ℝ => ((1 : ℝ), S)) := measurable_const.prodMk measurable_id
  have h := measurable_fst.comp ((measurable_reverseExitLimitObservation 0).comp hm)
  convert h using 1
  funext S
  simp [Function.comp_apply, reverseExitLimitObservation_eq_height]

private theorem ae_biased_height_pos :
    ∀ᵐ S ∂criticalRenewalBiasedPathLaw, 0 < criticalLastNewMinimumHeight S := by
  let B := {S : ℕ → ℝ | criticalLastNewMinimumHeight S ≤ 0}
  have hB : MeasurableSet B := measurableSet_le measurable_lastMinimumHeight measurable_const
  let f : (ℕ → ℝ) → ℝ := B.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hB
  have hbound : ∀ S, |f S| ≤ 1 := by
    intro S
    by_cases hS : S ∈ B <;> simp [f, hS]
  have hle : (∫ S, criticalLastNewMinimumHeight S * f S ∂criticalZeroStartPositivePathLaw)
      ≤ 0 := by
    apply integral_nonpos
    intro S
    change criticalLastNewMinimumHeight S * f S ≤ (0 : ℝ)
    by_cases hS : S ∈ B
    · have hs : criticalLastNewMinimumHeight S ≤ 0 := hS
      simpa only [f, Set.indicator_of_mem hS, mul_one] using hs
    · simp [f, hS]
  have h := integral_criticalRenewalBiasedPathLaw hf ⟨1, hbound⟩
  dsimp only [f] at h
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] at h
  have hzero : criticalRenewalBiasedPathLaw.real B = 0 :=
    le_antisymm (h.trans_le (div_nonpos_of_nonpos_of_nonneg hle
      criticalFirstLadderHeightMean_pos.le)) ENNReal.toReal_nonneg
  let _ := criticalRenewalBiasedPathLaw_probability
  have hnull := (measureReal_eq_zero_iff (μ := criticalRenewalBiasedPathLaw)).mp hzero
  exact (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun S hS => lt_of_not_ge hS

private theorem ae_limitLaw_height_pos :
    ∀ᵐ p ∂limitLaw, 0 < p.1 * criticalLastNewMinimumHeight p.2 := by
  let _ := unitInterval_probability
  let _ := criticalRenewalBiasedPathLaw_probability
  unfold limitLaw
  have hU : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 < u :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1
  have hfst := Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := criticalRenewalBiasedPathLaw)
  have hsnd := Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := criticalRenewalBiasedPathLaw)
  filter_upwards [hfst.ae hU, hsnd.ae ae_biased_height_pos] with p h₁ h₂
  exact mul_pos h₁ h₂

private theorem clipped_overshoot_target_pos (K : ℕ) :
    0 < ∫ p, overshootTest K (reverseExitLimitObservation K p) ∂limitLaw := by
  let _ := limitLaw_spec.1
  let f := fun p => overshootTest K (reverseExitLimitObservation K p)
  obtain ⟨hm, ⟨C, hC⟩, _⟩ := overshoot_conditions K
  have hi : Integrable f limitLaw := Integrable.of_bound
    (hm.comp (measurable_reverseExitLimitObservation K)).aestronglyMeasurable C
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC _)
  have hpos : ∀ᵐ p ∂limitLaw, 0 < f p := by
    filter_upwards [ae_limitLaw_height_pos] with p hp
    simpa only [f, overshootTest, reverseExitLimitObservation_eq_height] using clip_pos hp
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hp => hp.le) hi).2
  have hs : Function.support f =ᵐ[limitLaw] Set.univ := by
    filter_upwards [hpos] with p hp
    simp [Function.mem_support, hp.ne']
  rw [measure_congr hs, measure_univ]
  exact zero_lt_one

private theorem measurable_zeroMarkedIncrements : Measurable (criticalMarkedIncrements 0) := by
  let : MeasurableSpace Address := ⊤
  have haddr (n : ℕ) : Measurable (fun s : ℕ → ℕ => criticalSpineAddress s n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have h : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      rw [show (fun s : ℕ → ℕ => criticalSpineAddress s (n + 1)) =
          (fun p : Address × ℕ => p.1 ++ [p.2]) ∘ (fun s => (criticalSpineAddress s n, s n)) by
        funext s
        exact criticalSpineAddress_succ s n]
      exact h.comp (ih.prodMk (measurable_pi_apply n))
  have hpos (n : ℕ) : Measurable (fun m : CriticalMarkedField => criticalMarkedPosition 0 m n) := by
    have h : Measurable (fun p : ReproductionField × Address => position 0 p.1 p.2) :=
      measurable_from_prod_countable_left fun u => measurable_position 0 u
    change Measurable ((fun p : ReproductionField × Address => position 0 p.1 p.2) ∘
      (fun m : CriticalMarkedField => (m.1, criticalSpineAddress m.2 n)))
    exact h.comp (measurable_fst.prodMk ((haddr n).comp measurable_snd))
  exact Measurable.of_eval fun n => (hpos (n + 1)).sub (hpos n)

private theorem stepLaw_nullSingleton : NullSingletonClass criticalBinaryStepLaw := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [hmean]
  have hd := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ)) hm
  simp only [hmean] at hd
  unfold criticalBinaryStepLaw sharedShiftCriticalBinaryLaw
  rw [hd]
  infer_instance

private theorem basePath_first_nonpositive_null :
    criticalZeroStartPositivePathLaw {S | S 1 ≤ 0} = 0 := by
  let M := criticalPositiveMarkedFieldLaw 0
  let Q := M.map (criticalMarkedIncrements 0)
  let W := walkPositions (0 : ℝ)
  let A : Set (ℕ → ℝ) := {S | S 1 ≤ 0}
  let B : Set (ℕ → ℝ) := W ⁻¹' A
  let g : (Fin 2 → ℝ) → ℝ := fun z => if z 1 ≤ 0 then 1 else 0
  let a (ξ : ℕ → ℝ) :=
    @ite ℝ (∀ k ≤ 1, 0 ≤ W ξ k) (Nat.decidableBallLE 1 fun k _ => 0 ≤ W ξ k)
      (criticalPositiveWalkWeight (W ξ 1)) 0
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : NullSingletonClass criticalBinaryStepLaw := stepLaw_nullSingleton
  have hQ : IsCriticalPositiveWalkTransform Q 0 :=
    isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments le_rfl
  let _ := hQ.1
  have hW : Measurable W := Measurable.of_eval (measurable_walkPositions 0)
  have hA : MeasurableSet A := measurableSet_le (measurable_pi_apply 1) measurable_const
  have hB := hW hA
  have hMQ : Q.map W = criticalZeroStartPositivePathLaw := by
    rw [← criticalPositiveMarkedFieldLaw_map_markedPath_zero, Measure.map_map hW
      measurable_zeroMarkedIncrements]
    congr 1
    funext m
    exact walkPositions_criticalMarkedIncrements 0 m
  have hprob : ∀ᵐ ξ ∂ordinaryLaw, W ξ 1 ≠ 0 := by
    have hm : ordinaryLaw.map (fun ξ => ξ 0) = criticalBinaryStepLaw :=
      Measure.infinitePi_map_eval _ 0
    have hz : ordinaryLaw ((fun ξ => ξ 0) ⁻¹' {(0 : ℝ)}) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
        hm, measure_singleton]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ξ hξ
    change ξ 0 ≠ 0 at hξ
    simpa only [W, walkPositions_succ, walkPositions_zero, zero_add] using hξ
  have hgm : Measurable g :=
    measurable_const.piecewise (measurableSet_le (measurable_pi_apply 1) measurable_const)
      measurable_const
  have hgC : ∀ z, |g z| ≤ 1 := by
    intro z
    dsimp only [g]
    split <;> norm_num
  have hg := hQ.2 1 g hgm ⟨1, hgC⟩
  have hrhs : (∫ ξ, a ξ * g (fun i : Fin 2 => W ξ i.val) ∂ordinaryLaw) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hprob] with ξ hξ
    by_cases hs : ∀ k ≤ 1, 0 ≤ W ξ k
    · have hpos : 0 < W ξ 1 := lt_of_le_of_ne (hs 1 le_rfl) hξ.symm
      simp [g, not_le_of_gt hpos]
    · simp [a, hs]
  have hfun : (fun ξ => g (fun i : Fin 2 => W ξ i.val)) = B.indicator (fun _ => 1) := by
    funext ξ
    by_cases hξ : ξ ∈ B
    · have hz : W ξ 1 ≤ 0 := hξ
      simp [g, hz, hξ]
    · have hz : ¬W ξ 1 ≤ 0 := hξ
      simp [g, hz, hξ]
  change (∫ ξ, g (fun i : Fin 2 => W ξ i.val) ∂Q) =
    (∫ ξ, a ξ * g (fun i : Fin 2 => W ξ i.val) ∂ordinaryLaw) /
      criticalPositiveWalkWeight 0 at hg
  rw [hrhs, hfun, zero_div, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] at hg
  change criticalZeroStartPositivePathLaw A = 0
  rw [← hMQ, Measure.map_apply hW hA]
  exact (measureReal_eq_zero_iff (μ := Q)).mp hg

private theorem ae_biased_first_pos : ∀ᵐ S ∂criticalRenewalBiasedPathLaw, 0 < S 1 := by
  let B : Set (ℕ → ℝ) := {S | S 1 ≤ 0}
  have hB : MeasurableSet B := measurableSet_le (measurable_pi_apply 1) measurable_const
  let f : (ℕ → ℝ) → ℝ := B.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hB
  have hbound : ∀ S, |f S| ≤ 1 := by
    intro S
    by_cases hS : S ∈ B <;> simp [f, hS]
  have hzero : (∫ S, criticalLastNewMinimumHeight S * f S ∂criticalZeroStartPositivePathLaw) =
      0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp basePath_first_nonpositive_null]
      with S hS
    change S ∉ B at hS
    change criticalLastNewMinimumHeight S * f S = (0 : ℝ)
    simp only [f, Set.indicator_of_notMem hS, mul_zero]
  have h := integral_criticalRenewalBiasedPathLaw hf ⟨1, hbound⟩
  dsimp only [f] at h
  rw [hzero, zero_div, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] at h
  let _ := criticalRenewalBiasedPathLaw_probability
  have hz : criticalRenewalBiasedPathLaw B = 0 :=
    (measureReal_eq_zero_iff (μ := criticalRenewalBiasedPathLaw)).mp h
  exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun S hS => lt_of_not_ge hS

private theorem clipped_window_target_pos :
    0 < ∫ p, windowTest (reverseExitLimitObservation 1 p) ∂limitLaw := by
  let _ := limitLaw_spec.1
  let f := fun p => windowTest (reverseExitLimitObservation 1 p)
  obtain ⟨hm, ⟨C, hC⟩, _⟩ := window_conditions
  have hi : Integrable f limitLaw := Integrable.of_bound
    (hm.comp (measurable_reverseExitLimitObservation 1)).aestronglyMeasurable C
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC _)
  have hfirst : ∀ᵐ p ∂limitLaw, 0 < p.2 1 := by
    let _ := unitInterval_probability
    let _ := criticalRenewalBiasedPathLaw_probability
    have hsnd := Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := criticalRenewalBiasedPathLaw)
    exact hsnd.ae ae_biased_first_pos
  have hpos : ∀ᵐ p ∂limitLaw, 0 < f p := by
    filter_upwards [ae_limitLaw_height_pos, hfirst] with p hp hq
    simpa only [f, windowTest, reverseExitLimitObservation_eq_height, Fin.val_zero, zero_add]
      using mul_pos (clip_pos hp) (clip_pos hq)
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hp => hp.le) hi).2
  have hs : Function.support f =ᵐ[limitLaw] Set.univ := by
    filter_upwards [hpos] with p hp
    simp [Function.mem_support, hp.ne']
  rw [measure_congr hs, measure_univ]
  exact zero_lt_one

private def positiveFixtureLaw (x : ℝ) : Measure (ℕ → ℝ) :=
  (criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)

private theorem positive_fixture_windows (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      (positiveFixtureLaw x) L x 0 (overshootTest 0)) atTop
      (𝓝 (∫ p, overshootTest 0 (reverseExitLimitObservation 0 p) ∂limitLaw)) ∧
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      (positiveFixtureLaw x) L x 1 (overshootTest 1)) atTop
      (𝓝 (∫ p, overshootTest 1 (reverseExitLimitObservation 1 p) ∂limitLaw)) ∧
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      (positiveFixtureLaw x) L x 1 windowTest) atTop
      (𝓝 (∫ p, windowTest (reverseExitLimitObservation 1 p) ∂limitLaw)) :=
  let hQ := criticalPositiveMarkedFieldLaw_walkTransform hx
  ⟨tendsto_criticalBinaryReverseExit_positive hx _ hQ 0 _ (makeTest 0 _ (overshoot_conditions 0)),
    tendsto_criticalBinaryReverseExit_positive hx _ hQ 1 _ (makeTest 1 _ (overshoot_conditions 1)),
    tendsto_criticalBinaryReverseExit_positive hx _ hQ 1 _ (makeTest 1 _ window_conditions)⟩

private theorem positive_one_start_by_projection :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
      (positiveFixtureLaw 1) L 1 0 (overshootTest 0)) atTop
      (𝓝 (∫ p, overshootTest 0 (reverseExitLimitObservation 0 p) ∂limitLaw)) := by
  have hx : (0 : ℝ) ≤ 1 := zero_le_one
  have hQ := criticalPositiveMarkedFieldLaw_walkTransform hx
  exact tendsto_strictAboveReverseExitConditionalExpectation_zero_of_one
    (positiveFixtureLaw 1) hQ.1 1 limitLaw
    (tendsto_strictAboveHistoryMass_positive hx _ hQ 0)
    (tendsto_strictAboveHistoryMass_positive hx _ hQ 1)
    (tendsto_criticalBinaryReverseExit_positive hx _ hQ 1) _
    (makeTest 0 _ (overshoot_conditions 0))

example := positive_fixture_windows 0 le_rfl

example := positive_fixture_windows 1 zero_le_one

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for fixture in #[``positive_fixture_windows, ``positive_one_start_by_projection] do
    let used ← collectAxioms fixture
    unless used.all allowed.contains do
      throwError "Unexpected axioms for {fixture}: {used}"


/-- The marked history-event membership equation, with its exact type. -/
private theorem mem_markedStrictAboveHistoryEvent_type_acceptance (L x : ℝ) (K : ℕ)
    (m : CriticalMarkedField) :
    m ∈ markedStrictAboveHistoryEvent L x K ↔
      (K : ℕ∞) < firstStrictAbove L (criticalMarkedPath x m) :=
  mem_markedStrictAboveHistoryEvent L x K m

/-- The marked reverse observation as an ordinary reverse observation, with its exact type. -/
private theorem markedStrictAboveReverseExit_eq_strictAboveReverseExit_type_acceptance
    (L x : ℝ) (K : ℕ) (m : CriticalMarkedField) :
    markedStrictAboveReverseExit L x K m =
      strictAboveReverseExit L x K (criticalMarkedIncrements x m) :=
  markedStrictAboveReverseExit_eq_strictAboveReverseExit L x K m

/-- The last-new-minimum supremum equation, with its exact type. -/
private theorem lastNewMinimumTime_eq_sSup_type_acceptance (S : ℕ → ℝ) :
    lastNewMinimumTime S =
      sSup {n : ℕ | 1 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i} :=
  lastNewMinimumTime_eq_sSup S

/-- Tied values at times `1` and `2` make the last weak new minimum occur at time `2`. -/
private theorem lastNewMinimumTime_tied_acceptance :
    lastNewMinimumTime (fun n => if n = 0 then 5 else if n ≤ 2 then 1 else n) = 2 := by
  let S : ℕ → ℝ := fun n => if n = 0 then 5 else if n ≤ 2 then 1 else n
  change lastNewMinimumTime S = 2
  have hset : {n : ℕ | 1 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i} =
      {1, 2} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, hmin⟩
      by_cases hn2 : n ≤ 2
      · omega
      · have h := hmin 2 (by omega) (by omega)
        have hn0 : n ≠ 0 := by omega
        simp [S, hn0, hn2] at h
        have hnlarge : (2 : ℝ) < (n : ℝ) := by
          exact_mod_cast (show 2 < n by omega)
        exfalso
        linarith
    · rintro (rfl | rfl)
      · refine ⟨by omega, ?_⟩
        intro i hi hin
        have hi1 : i = 1 := by omega
        subst i
        norm_num [S]
      · refine ⟨by omega, ?_⟩
        intro i hi hin
        have hi12 : i = 1 ∨ i = 2 := by omega
        rcases hi12 with rfl | rfl <;> norm_num [S]
  rw [lastNewMinimumTime_eq_sSup, hset, csSup_pair]
  norm_num

/-- The marked history event is the pullback of the ordinary event under marked increments. -/
private theorem markedStrictAboveHistoryEvent_pullback_acceptance
    (L x : ℝ) (K : ℕ) (m : CriticalMarkedField) :
    m ∈ markedStrictAboveHistoryEvent L x K ↔
      criticalMarkedIncrements x m ∈ strictAboveHistoryEvent L x K := by
  rw [mem_markedStrictAboveHistoryEvent, strictAboveHistoryEvent_eq]
  change (K : ℕ∞) < firstStrictAbove L (criticalMarkedPath x m) ↔
    (K : ℕ∞) < firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m))
  rw [walkPositions_criticalMarkedIncrements]


open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for fixture in #[``mem_markedStrictAboveHistoryEvent, ``lastNewMinimumTime_eq_sSup,
      ``mem_markedStrictAboveHistoryEvent_type_acceptance,
      ``lastNewMinimumTime_eq_sSup_type_acceptance, ``lastNewMinimumTime_tied_acceptance,
      ``markedStrictAboveHistoryEvent_pullback_acceptance] do
    let used ← collectAxioms fixture
    unless used.all allowed.contains do
      throwError "Unexpected axioms for {fixture}: {used}"

private theorem common_limit_fixtures (x : ℝ) (hx : 0 ≤ x) :
    ∃ Λ : Measure (ℝ × (ℕ → ℝ)), IsProbabilityMeasure Λ ∧
      Λ.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      IndepFun Prod.fst Prod.snd Λ ∧ Λ.map Prod.snd = criticalRenewalBiasedPathLaw ∧
      (∀ᵐ p ∂Λ, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 0 = 0 ∧ Tendsto p.2 atTop atTop ∧
        1 ≤ lastNewMinimumTime p.2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime p.2 →
          p.2 (lastNewMinimumTime p.2) ≤ p.2 i) ∧
        (∀ n : ℕ, lastNewMinimumTime p.2 < n →
          p.2 (lastNewMinimumTime p.2) < p.2 n) ∧
        0 < p.2 (lastNewMinimumTime p.2) ∧ ∀ n : ℕ, 0 < p.2 (n + 1)) ∧
      let Matches (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) :=
        let target := 𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
          ordinaryLaw L 0 K F) atTop target ∧
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
          (positiveFixtureLaw x) L x K F) atTop target ∧
        Tendsto (fun L : ℝ => criticalMarkedReverseExitConditionalExpectation L x K F) atTop
          target
      Matches 0 (overshootTest 0) ∧ Matches 1 (overshootTest 1) ∧
        Matches 1 windowTest ∧ Matches 1 halfLineTest := by
  obtain ⟨Λ, hprob, hfst, hindep, hsnd, hrecords, hord, hpos, hmark⟩ :=
    exists_criticalBinaryReverseExitLimitLaw
  have hQ : IsCriticalPositiveWalkTransform (positiveFixtureLaw x) x :=
    criticalPositiveMarkedFieldLaw_walkTransform hx
  have hlimits (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) (hF : ReverseExitTest K F) :=
    And.intro (hord K F hF) (And.intro (hpos x hx _ hQ K F hF) (hmark x hx K F hF))
  exact ⟨Λ, hprob, hfst, hindep, hsnd, hrecords,
    hlimits 0 _ ((reverseExitTest_iff 0 _).2 (overshoot_conditions 0)),
    hlimits 1 _ ((reverseExitTest_iff 1 _).2 (overshoot_conditions 1)),
    hlimits 1 _ ((reverseExitTest_iff 1 _).2 window_conditions),
    hlimits 1 _ ((reverseExitTest_iff 1 _).2 halfLine_conditions)⟩

example := common_limit_fixtures 0 le_rfl

example := common_limit_fixtures 1 zero_le_one
