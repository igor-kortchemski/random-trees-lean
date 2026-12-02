/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.KilledRenewal

/-!
# Narrow consumer for tilted killed-walk renewal

Checks the public interface, concrete roots, deterministic stopping boundaries, and the critical
absolute-value density without importing any other project module.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

#check @weightedIntensity
#check @weightedIntensity_univ
#check @tiltedStepLaw
#check @isProbabilityMeasure_tiltedStepLaw
#check @isProbabilityMeasure_tiltedStepLaw_of_eq_one
#check @lintegral_tiltedStepLaw
#check @tiltedStepLaw_of_exponentialIntensity_eq_one
#check @sharedShiftCriticalRate
#check @sharedShiftCriticalTilt
#check @sharedShiftRhoPlus
#check @sharedShiftCriticalTilt_eq
#check @sharedShiftRhoPlus_criticalRate
#check @sharedShiftCriticalRate_pos
#check @sharedShiftCriticalTilt_pos
#check @sharedShiftCriticalTilt_lt_one
#check @neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt
#check @sharedShiftRhoPlus_pos
#check @sharedShiftRhoPlus_lt_one
#check @neg_lam_lt_sharedShiftRhoPlus
#check @sharedShiftPsi_criticalTilt
#check @sharedShiftPsi_rhoPlus
#check @exponentialIntensity_sharedShiftLaw_criticalTilt
#check @exponentialIntensity_sharedShiftLaw_rhoPlus
#check @walkPositions
#check @walkPositions_eq
#check @walkPositions_zero
#check @walkPositions_succ
#check @measurable_walkPositions
#check @map_walkPositions_one_sub
#check @firstNonnegative
#check @firstNonnegative_eq_top_iff
#check @lt_firstNonnegative_iff
#check @firstNegative
#check @nonnegative_prefix_iff_lt_firstNegative
#check @survivingPath_iff_lt_firstNegative
#check @stoppedRenewal
#check @stoppedRenewal_zero
#check @tiltedStepLaw_sharedShiftLaw_critical

example (L : Measure Reproduction) [IsProbabilityMeasure L] (t : ℝ)
    (hm0 : 0 < exponentialIntensity L t) (hmfin : exponentialIntensity L t ≠ ⊤) :
    tiltedStepLaw L t Set.univ = 1 := by
  let _ : IsProbabilityMeasure (tiltedStepLaw L t) :=
    isProbabilityMeasure_tiltedStepLaw L t hm0 hmfin
  exact measure_univ

example (L : Measure Reproduction) [IsProbabilityMeasure L] (t : ℝ)
    (hm : exponentialIntensity L t = 1) : tiltedStepLaw L t = weightedIntensity L t := by
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one L hm]

private theorem offspringMean_dirac_two :
    offspringMean (Measure.dirac 2 : Measure ℕ) = 2 := by
  simp [offspringMean]

private theorem mean_dirac_two_gt :
    1 < (offspringMean (Measure.dirac 2 : Measure ℕ)).toReal := by
  rw [offspringMean_dirac_two]
  norm_num

private theorem criticalRate_dirac_two :
    sharedShiftCriticalRate (offspringMean (Measure.dirac 2 : Measure ℕ)) =
      3 - 2 * Real.sqrt 2 := by
  rw [offspringMean_dirac_two]
  norm_num [sharedShiftCriticalRate]

private theorem criticalTilt_dirac_two :
    sharedShiftCriticalTilt (offspringMean (Measure.dirac 2 : Measure ℕ)) =
      Real.sqrt 2 - 1 := by
  rw [offspringMean_dirac_two]
  norm_num [sharedShiftCriticalTilt]
  ring

private theorem rhoPlus_dirac_two_tenth :
    sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10) =
      (9 / 10 + Real.sqrt (41 / 100)) / 2 := by
  rw [offspringMean_dirac_two]
  norm_num [sharedShiftRhoPlus]

private theorem one_tenth_le_criticalRate :
    (1 / 10 : ℝ) ≤ sharedShiftCriticalRate (offspringMean (Measure.dirac 2 : Measure ℕ)) := by
  rw [criticalRate_dirac_two]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

example : 0 < sharedShiftCriticalRate (offspringMean (Measure.dirac 2 : Measure ℕ)) :=
  sharedShiftCriticalRate_pos mean_dirac_two_gt

example : sharedShiftCriticalTilt (offspringMean (Measure.dirac 2 : Measure ℕ)) < 1 :=
  sharedShiftCriticalTilt_lt_one mean_dirac_two_gt

private theorem criticalRate_dirac_two_pos : 0 < 3 - 2 * Real.sqrt 2 := by
  rw [← criticalRate_dirac_two]
  exact sharedShiftCriticalRate_pos mean_dirac_two_gt

example : 3 - 2 * Real.sqrt 2 < 1 := by
  have ht := sharedShiftCriticalTilt_pos mean_dirac_two_gt
  rw [sharedShiftCriticalTilt_eq, criticalRate_dirac_two] at ht
  linarith

example : 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 := by
  rw [← criticalTilt_dirac_two]
  exact ⟨sharedShiftCriticalTilt_pos mean_dirac_two_gt,
    sharedShiftCriticalTilt_lt_one mean_dirac_two_gt⟩

example : -(3 - 2 * Real.sqrt 2) < Real.sqrt 2 - 1 := by
  rw [← criticalRate_dirac_two, ← criticalTilt_dirac_two]
  exact neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt mean_dirac_two_gt

example : sharedShiftPsi (offspringMean (Measure.dirac 2 : Measure ℕ))
    (sharedShiftCriticalRate (offspringMean (Measure.dirac 2 : Measure ℕ)))
    (sharedShiftCriticalTilt (offspringMean (Measure.dirac 2 : Measure ℕ))) = 0 :=
  sharedShiftPsi_criticalTilt mean_dirac_two_gt

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (hm : 1 < (offspringMean μ).toReal) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    IsProbabilityMeasure (tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))) := by
  exact isProbabilityMeasure_tiltedStepLaw_of_eq_one _
    (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)

example : 0 < sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10) :=
  sharedShiftRhoPlus_pos mean_dirac_two_gt (by norm_num) one_tenth_le_criticalRate

example : sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10) < 1 :=
  sharedShiftRhoPlus_lt_one mean_dirac_two_gt (by norm_num) one_tenth_le_criticalRate

example : -(1 / 10 : ℝ) <
    sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10) :=
  neg_lam_lt_sharedShiftRhoPlus mean_dirac_two_gt (by norm_num) one_tenth_le_criticalRate

example : sharedShiftPsi (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10)
    (sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10)) = 0 :=
  sharedShiftPsi_rhoPlus mean_dirac_two_gt (by norm_num) one_tenth_le_criticalRate

example (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    (Measure.infinitePi fun _ : ℕ => ν).map
      (fun ξ => walkPositions x ξ 1 - walkPositions x ξ 0) = ν :=
  map_walkPositions_one_sub ν x

example (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let μ : Measure ℕ := Measure.dirac 2
    let lam := sharedShiftCriticalRate (offspringMean μ)
    let t := sharedShiftCriticalTilt (offspringMean μ)
    letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
    letI := isProbabilityMeasure_expMeasure (r := lam)
      (sharedShiftCriticalRate_pos mean_dirac_two_gt)
    let L := sharedShiftLaw μ (expMeasure 1) (expMeasure lam)
    let ν := tiltedStepLaw L t
    (∫⁻ ξ, g (walkPositions 1 ξ 1 - walkPositions 1 ξ 0)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      ∫⁻ r, ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (t * r.2 i)) * g (r.2 i) ∂L := by
  intro μ lam t L ν
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos mean_dirac_two_gt)
  have hm : exponentialIntensity L t = 1 :=
    exponentialIntensity_sharedShiftLaw_criticalTilt μ mean_dirac_two_gt
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one L hm
  have hinc : Measurable (fun ξ : ℕ → ℝ => walkPositions 1 ξ 1 - walkPositions 1 ξ 0) :=
    (measurable_walkPositions 1 1).sub (measurable_walkPositions 1 0)
  rw [← lintegral_map hg hinc, map_walkPositions_one_sub ν 1,
    lintegral_tiltedStepLaw L t hg, hm, inv_one, one_mul]

private theorem walkPositions_const (c : ℝ) (n : ℕ) :
    walkPositions 0 (fun _ => c) n = (n : ℝ) * c := by
  simp [walkPositions, BGW.Probability.RealWalk.partialSum]

private theorem firstNonnegative_neg_one :
    firstNonnegative (walkPositions 0 (fun _ => (-1 : ℝ))) = ⊤ := by
  rw [firstNonnegative_eq_top_iff]
  intro n hn
  rw [walkPositions_const]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private theorem firstNonnegative_one :
    firstNonnegative (walkPositions 0 (fun _ => (1 : ℝ))) = 1 := by
  apply le_antisymm
  · apply MeasureTheory.hittingAfter_le_of_mem (i := 1) le_rfl
    rw [walkPositions_const]
    norm_num
  · exact MeasureTheory.le_hittingAfter ()

private theorem firstNegative_neg_one :
    firstNegative (walkPositions 0 (fun _ => (-1 : ℝ))) = 1 := by
  apply le_antisymm
  · apply MeasureTheory.hittingAfter_le_of_mem (i := 1) (Nat.zero_le 1)
    rw [walkPositions_const]
    norm_num
  · apply Order.one_le_iff_pos.mpr
    apply (nonnegative_prefix_iff_lt_firstNegative _ 0).mp
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst k
    simp

private theorem firstNegative_one :
    firstNegative (walkPositions 0 (fun _ => (1 : ℝ))) = ⊤ := by
  change MeasureTheory.hittingAfter
    (fun n (_ : Unit) => walkPositions 0 (fun _ => (1 : ℝ)) n) (Set.Iio 0) 0 () = ⊤
  rw [MeasureTheory.hittingAfter_eq_top_iff]
  intro n _
  rw [walkPositions_const]
  simp only [Set.mem_Iio]
  exact not_lt_of_ge (by positivity)

example : (3 : ℕ∞) < firstNonnegative (walkPositions 0 (fun _ => (-1 : ℝ))) := by
  apply (lt_firstNonnegative_iff _ 3).mpr
  intro k hk _
  rw [walkPositions_const]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

example : ¬(1 : ℕ∞) < firstNonnegative (walkPositions 0 (fun _ => (1 : ℝ))) := by
  intro h
  have h₁ := (lt_firstNonnegative_iff _ 1).mp h 1 le_rfl le_rfl
  norm_num [walkPositions_const] at h₁

example (x : ℝ) (hx : x < 0) (ξ : ℕ → ℝ) :
    ¬(0 : ℕ∞) < firstNegative (walkPositions x ξ) := by
  intro h
  have hs := (survivingPath_iff_lt_firstNegative x ξ 0).mpr h
  exact (not_le_of_gt hx) ((survivingPath_empty_iff x _).mp hs)

example : (0 : ℕ∞) < firstNegative (walkPositions 0 (fun _ => (-1 : ℝ))) := by
  apply (survivingPath_iff_lt_firstNegative 0 _ 0).mp
  simp

example (ν : Measure ℝ) [IsProbabilityMeasure ν] : stoppedRenewal ν 0 = 1 :=
  stoppedRenewal_zero ν

example : stoppedRenewal (Measure.dirac (-1 : ℝ)) 0 = 1 :=
  stoppedRenewal_zero (Measure.dirac (-1 : ℝ))

example : stoppedRenewal (Measure.dirac (1 : ℝ)) 0 = 1 :=
  stoppedRenewal_zero (Measure.dirac (1 : ℝ))

private theorem stoppedRenewal_one (x : ℝ) (hx : 0 ≤ x) :
    stoppedRenewal (Measure.dirac (1 : ℝ)) x = 1 := by
  rw [stoppedRenewal]
  simp only [Measure.infinitePi_dirac, lintegral_dirac]
  rw [tsum_eq_single 0]
  · simp [hx, firstNonnegative_one]
  · intro j hj
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hnot : ¬(j : ℕ∞) < firstNonnegative (walkPositions 0 (fun _ => (1 : ℝ))) := by
      rw [firstNonnegative_one]
      exact not_lt_of_ge (by exact_mod_cast hj1)
    simp [hnot]

example : stoppedRenewal (Measure.dirac (1 : ℝ)) 1 = 1 := stoppedRenewal_one 1 (by norm_num)
example : stoppedRenewal (Measure.dirac (1 : ℝ)) 5 = 1 := stoppedRenewal_one 5 (by norm_num)

private theorem stoppedRenewal_neg_one_one :
    stoppedRenewal (Measure.dirac (-1 : ℝ)) 1 = 2 := by
  rw [stoppedRenewal]
  simp only [Measure.infinitePi_dirac, lintegral_dirac]
  have hterm (j : ℕ) :
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 (fun _ => (-1 : ℝ))) then
        Set.indicator (Set.Ici (-(1 : ℝ))) (fun _ => (1 : ℝ≥0∞))
          (walkPositions 0 (fun _ => (-1 : ℝ)) j)
      else 0) = if j < 2 then 1 else 0 := by
    rw [firstNonnegative_neg_one]
    by_cases hj : j < 2
    · have hj' : j ≤ 1 := by omega
      simp [walkPositions_const, Set.indicator, hj, hj']
    · have hj' : 1 < j := by omega
      simp [walkPositions_const, Set.indicator, hj, hj']
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [not_lt.mpr hj]

private theorem stoppedRenewal_neg_one_two :
    stoppedRenewal (Measure.dirac (-1 : ℝ)) 2 = 3 := by
  rw [stoppedRenewal]
  simp only [Measure.infinitePi_dirac, lintegral_dirac]
  have hterm (j : ℕ) :
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 (fun _ => (-1 : ℝ))) then
        Set.indicator (Set.Ici (-(2 : ℝ))) (fun _ => (1 : ℝ≥0∞))
          (walkPositions 0 (fun _ => (-1 : ℝ)) j)
      else 0) = if j < 3 then 1 else 0 := by
    rw [firstNonnegative_neg_one]
    by_cases hj : j < 3
    · have hj' : j ≤ 2 := by omega
      simp [walkPositions_const, Set.indicator, hj, hj']
    · have hj' : 2 < j := by omega
      simp [walkPositions_const, Set.indicator, hj, hj']
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [not_lt.mpr hj]

example : stoppedRenewal (Measure.dirac (-1 : ℝ)) 1 = 2 := stoppedRenewal_neg_one_one
example : stoppedRenewal (Measure.dirac (-1 : ℝ)) 2 = 3 := stoppedRenewal_neg_one_two

example : stoppedRenewal (Measure.dirac (-1 : ℝ)) (-1) = 0 := by
  rw [stoppedRenewal]
  simp only [Measure.infinitePi_dirac, lintegral_dirac]
  have hterm (j : ℕ) :
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 (fun _ => (-1 : ℝ))) then
        Set.indicator (Set.Ici (-(-1 : ℝ))) (fun _ => (1 : ℝ≥0∞))
          (walkPositions 0 (fun _ => (-1 : ℝ)) j)
      else 0) = 0 := by
    rw [firstNonnegative_neg_one]
    have hj : (0 : ℝ) ≤ j := by positivity
    simp [walkPositions_const, Set.indicator]
    nlinarith
  simp_rw [hterm]
  simp

example (L : Measure Reproduction) [IsProbabilityMeasure L] :
    weightedIntensity L 0 = intensity L := by
  simp [weightedIntensity]

example :
    let μ : Measure ℕ := Measure.dirac 2
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos mean_dirac_two_gt)
    exponentialIntensity
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
        (sharedShiftCriticalTilt (offspringMean μ)) = 1 :=
  exponentialIntensity_sharedShiftLaw_criticalTilt _ mean_dirac_two_gt

example :
    let μ : Measure ℕ := Measure.dirac 2
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure (1 / 10 : ℝ)) :=
      isProbabilityMeasure_expMeasure (by norm_num)
    exponentialIntensity (sharedShiftLaw μ (expMeasure 1) (expMeasure (1 / 10 : ℝ)))
      (sharedShiftRhoPlus (offspringMean μ) (1 / 10)) = 1 :=
  exponentialIntensity_sharedShiftLaw_rhoPlus _ mean_dirac_two_gt (by norm_num)
    one_tenth_le_criticalRate

example : sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ))
    (sharedShiftCriticalRate (offspringMean (Measure.dirac 2 : Measure ℕ))) =
      sharedShiftCriticalTilt (offspringMean (Measure.dirac 2 : Measure ℕ)) :=
  sharedShiftRhoPlus_criticalRate mean_dirac_two_gt

private theorem tenth_mass_aux (K : ℝ) :
    K / (1 - sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10)) +
      K / (1 / 10 + sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ))
        (1 / 10)) = K * (11 / 2) := by
  let r := sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10)
  have hr : r = (9 / 10 + Real.sqrt (41 / 100)) / 2 := rhoPlus_dirac_two_tenth
  have hs : 0 < Real.sqrt (41 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41 / 100)
  have hprod : (1 - r) * (1 / 10 + r) = 1 / 5 := by
    rw [hr]
    nlinarith [hsq]
  have hsum : (1 - r) + (1 / 10 + r) = 11 / 10 := by rw [hr]; ring
  have hlt : r < 1 := sharedShiftRhoPlus_lt_one mean_dirac_two_gt (by norm_num)
    one_tenth_le_criticalRate
  have hgt : -(1 / 10 : ℝ) < r := neg_lam_lt_sharedShiftRhoPlus mean_dirac_two_gt
    (by norm_num) one_tenth_le_criticalRate
  have hA : 1 - r ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hB : (1 / 10 : ℝ) + r ≠ 0 := by linarith
  change K / (1 - r) + K / (1 / 10 + r) = K * (11 / 2)
  calc
    _ = K * (((1 - r) + (1 / 10 + r)) / ((1 - r) * (1 / 10 + r))) := by
      rw [div_add_div _ _ hA hB]
      ring
    _ = _ := by rw [hprod, hsum]; norm_num

example :
    let r := sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10)
    let C := (1 / 10 : ℝ) * 2 / (2 + 1)
    C / (1 - r) + C / (1 / 10 + r) = 11 / 30 := by
  dsimp
  rw [tenth_mass_aux]
  norm_num

example :
    let r := sharedShiftRhoPlus (offspringMean (Measure.dirac 2 : Measure ℕ)) (1 / 10)
    let C := (1 / 10 : ℝ) * 2 / (1 + 1 / 10)
    C / (1 - r) + C / (1 / 10 + r) = 1 := by
  dsimp
  rw [tenth_mass_aux]
  norm_num

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (hm : 1 < (offspringMean μ).toReal) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
        (sharedShiftCriticalTilt (offspringMean μ)) =
        volume.withDensity (fun u => ENNReal.ofReal
          ((sharedShiftCriticalRate (offspringMean μ)) * (offspringMean μ).toReal /
            (1 + sharedShiftCriticalRate (offspringMean μ)) *
            Real.exp (-(1 + sharedShiftCriticalRate (offspringMean μ)) * |u| / 2))) :=
  tiltedStepLaw_sharedShiftLaw_critical μ hm

example :
    let μ : Measure ℕ := Measure.dirac 2
    let lam := 3 - 2 * Real.sqrt 2
    let t := Real.sqrt 2 - 1
    letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
    letI := isProbabilityMeasure_expMeasure (r := lam) criticalRate_dirac_two_pos
    tiltedStepLaw (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) t =
      volume.withDensity (fun u => ENNReal.ofReal
        (lam * 2 / (1 + lam) * Real.exp (-(1 + lam) * |u| / 2))) := by
  simpa only [↓criticalRate_dirac_two, ↓criticalTilt_dirac_two, offspringMean_dirac_two,
    ENNReal.toReal_ofNat] using
    (tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac 2) mean_dirac_two_gt)

example (d : ℝ≥0∞) (u : ℝ) (hu : 0 ≤ u) :
    -(1 + sharedShiftCriticalRate d) * |u| / 2 = -(1 - sharedShiftCriticalTilt d) * u := by
  rw [abs_of_nonneg hu, sharedShiftCriticalTilt_eq]
  ring

example (d : ℝ≥0∞) (u : ℝ) (hu : u ≤ 0) :
    -(1 + sharedShiftCriticalRate d) * |u| / 2 =
      (sharedShiftCriticalRate d + sharedShiftCriticalTilt d) * u := by
  rw [abs_of_nonpos hu, sharedShiftCriticalTilt_eq]
  ring

end BGW.BranchingRandomWalk
