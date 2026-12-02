/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.Probability.ExponentialRace
import BGW.Probability.ExponentialSums

/-! Narrow consumer of the strict-undershoot and descending-record renewal interfaces. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

#check @firstNegativeUndershoot
#check @firstNegativeUndershoot_of_ne_top
#check @firstNegativeUndershoot_eq_zero_of_eq_top
#check @measurable_firstNegativeUndershoot_walkPositions
#check @critical_firstNegative_ne_top_ae
#check @stoppedRenewal_eq_tsum_descendingRecord
#check @stoppedRenewal_sharedShiftCritical_eq
#check @map_firstNegativeUndershoot_sharedShiftCritical
#check @lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot

/-- The no-entrance branch evaluates the constant-zero sequence to zero. -/
example : firstNegativeUndershoot (fun _ : ℕ => (0 : ℝ)) = 0 := by
  apply firstNegativeUndershoot_eq_zero_of_eq_top
  change MeasureTheory.hittingAfter (fun _ (_ : Unit) => (0 : ℝ)) (Set.Iio 0) 0 () =
    (⊤ : WithTop ℕ)
  rw [MeasureTheory.hittingAfter_eq_top_iff]
  simp

/-- The finite-entrance equation composes with the zero barrier renewal value. -/
example : stoppedRenewal (Measure.dirac (0 : ℝ)) 0 = 1 := by
  exact stoppedRenewal_zero _

private theorem firstNegative_eq_time (S : ℕ → ℝ) (n : ℕ)
    (hn : S n < 0) (hprior : ∀ k < n, 0 ≤ S k) :
    firstNegative S = (n : ℕ∞) := by
  change hittingAfter (fun k (_ : Unit) => S k) (Set.Iio 0) 0 () = _
  apply le_antisymm
  · exact hittingAfter_le_of_mem (Nat.zero_le n) hn
  · apply le_of_not_gt
    rintro h
    obtain ⟨k, ⟨_, hk⟩, hkneg⟩ := hittingAfter_lt_iff.mp h
    exact (not_lt_of_ge (hprior k (by exact_mod_cast hk))) hkneg

private theorem undershoot_eq_at (S : ℕ → ℝ) (n : ℕ)
    (hn : S n < 0) (hprior : ∀ k < n, 0 ≤ S k) :
    firstNegativeUndershoot S = -S n := by
  have h := firstNegative_eq_time S n hn hprior
  have hfin : firstNegative S ≠ ⊤ := by
    rw [h]
    exact ENat.natCast_ne_top n
  rw [firstNegativeUndershoot_of_ne_top hfin, h, ENat.toNat_natCast]

example : firstNegativeUndershoot (fun _ : ℕ => (-1 : ℝ)) = 1 := by
  simpa using undershoot_eq_at (fun _ => (-1 : ℝ)) 0 (by norm_num) (by simp)

example : firstNegativeUndershoot (walkPositions 0 (fun _ => -1)) = 1 := by
  rw [undershoot_eq_at _ 1]
  · norm_num [walkPositions_succ]
  · norm_num [walkPositions_succ]
  · intro k hk
    have : k = 0 := by omega
    simp [this]

example : firstNegativeUndershoot (fun k => if k < 2 then 0 else (-3 : ℝ)) = 3 := by
  simpa using undershoot_eq_at (fun k => if k < 2 then 0 else (-3 : ℝ)) 2
    (by norm_num) (fun k hk => by simp [hk])

private theorem walkPositions_const_mul (c : ℝ) (j : ℕ) :
    walkPositions 0 (fun _ => c) j = j * c := by
  simp [walkPositions, BGW.Probability.RealWalk.partialSum]

private theorem stoppedRenewal_dirac_neg_one (N : ℕ) :
    stoppedRenewal (Measure.dirac (-1 : ℝ)) (N : ℝ) = (N : ℝ≥0∞) + 1 := by
  rw [stoppedRenewal_eq_tsum_descendingRecord]
  simp only [Measure.infinitePi_dirac, Measure.dirac_apply, Set.indicator_apply,
    Set.mem_ofPred_eq, Pi.one_apply, walkPositions_const_mul, mul_neg, mul_one, neg_le_neg_iff,
    neg_lt_neg_iff, Nat.cast_le, Nat.cast_lt]
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · calc
      _ = ∑ j ∈ Finset.range (N + 1), (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
      _ = _ := by simp [Finset.sum_const, Nat.cast_succ]
  · intro j hj
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
    simp [hj]

example : stoppedRenewal (Measure.dirac (-1 : ℝ)) 1 = 2 := by
  have h := stoppedRenewal_dirac_neg_one 1
  norm_num at h
  exact h

example : stoppedRenewal (Measure.dirac (-1 : ℝ)) 2 = 3 := by
  have h := stoppedRenewal_dirac_neg_one 2
  norm_num at h
  exact h

private theorem stoppedRenewal_dirac_nonneg {c x : ℝ} (hc : 0 ≤ c) :
    stoppedRenewal (Measure.dirac c) x = if 0 ≤ x then 1 else 0 := by
  rw [stoppedRenewal_eq_tsum_descendingRecord]
  simp only [Measure.infinitePi_dirac, Measure.dirac_apply, Set.indicator_apply,
    Set.mem_ofPred_eq, Pi.one_apply, walkPositions_const_mul]
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    have hrec : ¬ ∀ i < j, (j : ℝ) * c < (i : ℝ) * c := by
      intro h
      have hn := h 0 (Nat.pos_of_ne_zero hj)
      simp only [Nat.cast_zero, zero_mul] at hn
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg _) hc)) hn
    simp [hrec]

example : stoppedRenewal (Measure.dirac (1 : ℝ)) 1 = 1 := by
  rw [stoppedRenewal_dirac_nonneg zero_le_one, ite_eq_left zero_le_one]

example : stoppedRenewal (Measure.dirac (0 : ℝ)) 0 = 1 := by
  rw [stoppedRenewal_dirac_nonneg le_rfl, ite_eq_left le_rfl]

example : stoppedRenewal (Measure.dirac (0 : ℝ)) (-1) = 0 := by
  rw [stoppedRenewal_dirac_nonneg le_rfl, ite_eq_right (by norm_num)]

section DiracTwo

local notation "μ₂" => (Measure.dirac (2 : ℕ))
local notation "λ₂" => sharedShiftCriticalRate (offspringMean μ₂)
local notation "t₂" => sharedShiftCriticalTilt (offspringMean μ₂)

private theorem offspringMean_dirac_two : offspringMean μ₂ = 2 := by
  simp [offspringMean]

private theorem mean_dirac_two_gt : 1 < (offspringMean μ₂).toReal := by
  rw [offspringMean_dirac_two]
  norm_num

private theorem criticalRate_dirac_two : λ₂ = 3 - 2 * Real.sqrt 2 := by
  rw [offspringMean_dirac_two]
  norm_num [sharedShiftCriticalRate]

private theorem criticalTilt_dirac_two : t₂ = Real.sqrt 2 - 1 := by
  rw [sharedShiftCriticalTilt_eq, criticalRate_dirac_two]
  ring

private theorem rate_dirac_two : (1 + λ₂) / 2 = 2 - Real.sqrt 2 := by
  rw [criticalRate_dirac_two]
  ring

private theorem halfRate_dirac_two_pos : 0 < (1 + λ₂) / 2 := by
  linarith [sharedShiftCriticalRate_pos mean_dirac_two_gt]

local instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

local instance : IsProbabilityMeasure (expMeasure λ₂) :=
  isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos mean_dirac_two_gt)

local notation "ν₂" =>
  tiltedStepLaw (sharedShiftLaw μ₂ (expMeasure 1) (expMeasure λ₂)) t₂
local notation "P₂" => Measure.infinitePi (fun _ : ℕ => ν₂)

local instance : IsProbabilityMeasure ν₂ :=
  isProbabilityMeasure_tiltedStepLaw_of_eq_one _
    (exponentialIntensity_sharedShiftLaw_criticalTilt μ₂ mean_dirac_two_gt)

private theorem undershoot_dirac_two_tail {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ᵐ ξ ∂P₂, firstNegative (walkPositions x ξ) ≠ ⊤) ∧
      (Measure.map (fun ξ => firstNegativeUndershoot (walkPositions x ξ)) P₂) (Set.Ioi y) =
        ENNReal.ofReal (Real.exp (-((2 - Real.sqrt 2) * y))) := by
  refine ⟨critical_firstNegative_ne_top_ae μ₂ mean_dirac_two_gt hx, ?_⟩
  rw [map_firstNegativeUndershoot_sharedShiftCritical μ₂ mean_dirac_two_gt hx,
    BGW.Probability.expMeasure_Ioi_of_nonneg halfRate_dirac_two_pos hy, rate_dirac_two]

example {y : ℝ} (hy : 0 ≤ y) :
    (∀ᵐ ξ ∂P₂, firstNegative (walkPositions 0 ξ) ≠ ⊤) ∧
      (Measure.map (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) P₂) (Set.Ioi y) =
        ENNReal.ofReal (Real.exp (-((2 - Real.sqrt 2) * y))) :=
  undershoot_dirac_two_tail le_rfl hy

example {y : ℝ} (hy : 0 ≤ y) :
    (∀ᵐ ξ ∂P₂, firstNegative (walkPositions 1 ξ) ≠ ⊤) ∧
      (Measure.map (fun ξ => firstNegativeUndershoot (walkPositions 1 ξ)) P₂) (Set.Ioi y) =
        ENNReal.ofReal (Real.exp (-((2 - Real.sqrt 2) * y))) :=
  undershoot_dirac_two_tail zero_le_one hy

example {x : ℝ} (hx : x < 0) :
    Measure.map (fun ξ => firstNegativeUndershoot (walkPositions x ξ)) P₂ =
      Measure.dirac (-x) := by
  have h (ξ : ℕ → ℝ) : firstNegativeUndershoot (walkPositions x ξ) = -x := by
    rw [undershoot_eq_at _ 0 (by simpa using hx) (by simp), walkPositions_zero]
  simp_rw [h]
  simp

/-- The time-indexed record sum and stopped renewal both give the value at barrier one. -/
example : (∑' j : ℕ, P₂ {ξ | -(1 : ℝ) ≤ walkPositions 0 ξ j ∧
        ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i}) =
      ENNReal.ofReal (3 - Real.sqrt 2) := by
  rw [← stoppedRenewal_eq_tsum_descendingRecord,
    stoppedRenewal_sharedShiftCritical_eq μ₂ mean_dirac_two_gt zero_le_one,
    criticalRate_dirac_two]
  congr 1
  ring

example : stoppedRenewal ν₂ 0 = 1 := by
  rw [stoppedRenewal_sharedShiftCritical_eq μ₂ mean_dirac_two_gt le_rfl]
  simp

private theorem transform_dirac_two_constant :
    (1 + λ₂) / (2 * λ₂) = 2 + Real.sqrt 2 := by
  have hlam := sharedShiftCriticalRate_pos mean_dirac_two_gt
  field_simp [hlam.ne']
  rw [criticalRate_dirac_two]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

example : (∫⁻ ξ, ENNReal.ofReal
      (Real.exp (t₂ * firstNegativeUndershoot (walkPositions 0 ξ))) ∂P₂) =
      ENNReal.ofReal (2 + Real.sqrt 2) := by
  rw [lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot μ₂ mean_dirac_two_gt,
    transform_dirac_two_constant]

example : (∫⁻ ξ, ENNReal.ofReal
      (Real.exp (t₂ * firstNegativeUndershoot (walkPositions 0 ξ))) ∂P₂) =
      ENNReal.ofReal (2 + Real.sqrt 2) := by
  let a := (1 + λ₂) / 2
  have hlam := sharedShiftCriticalRate_pos mean_dirac_two_gt
  have hrate : a - t₂ = λ₂ := by rw [sharedShiftCriticalTilt_eq]; dsimp [a]; ring
  have ha : 0 < a := halfRate_dirac_two_pos
  have ht : t₂ < a := sub_pos.mp (by rw [hrate]; exact hlam)
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (t₂ * y))) := by fun_prop
  rw [← lintegral_map (μ := P₂) hg (measurable_firstNegativeUndershoot_walkPositions 0),
    map_firstNegativeUndershoot_sharedShiftCritical μ₂ mean_dirac_two_gt le_rfl,
    BGW.Probability.lintegral_exp_mul_expMeasure ha ht]
  change ENNReal.ofReal (a / (a - t₂)) = _
  rw [hrate, ← transform_dirac_two_constant]
  congr 1
  dsimp [a]
  ring

end DiracTwo

end BGW.BranchingRandomWalk
