/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ExponentialMoments

/-!
# Narrow consumer for exponential moments

These examples check the shared-shift exponential intensity from outside its home module. They
cover zero tilt, both displacement signs, iteration, subcritical and supercritical means, both
endpoints, zero mean, and an explicit infinite-mean count law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators Topology

namespace BGWTest.ExponentialMomentsNarrow

open BGW.LocallyFinite BGW.BranchingRandomWalk

local instance expOneProbability : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

local instance expTwoProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_two

private lemma offspringMean_dirac (k : ℕ) : offspringMean (Measure.dirac k) = (k : ℝ≥0∞) := by
  simp [offspringMean]

example (L : Measure Reproduction) [IsProbabilityMeasure L] :
    exponentialIntensity L 0 = intensity L Set.univ := exponentialIntensity_zero L

private lemma intensity_dirac_one_zero :
    exponentialIntensity
      (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 1)) 0 = 1 := by
  rw [exponentialIntensity_sharedShiftLaw_exp (Measure.dirac 1) zero_lt_one
    (t := 0) ⟨by norm_num, by norm_num⟩]
  norm_num [offspringMean_dirac]

example : sharedShiftPsi (1 : ℝ≥0∞) 1 0 = 0 := by
  have h := sharedShiftPsi_zero (lam := 1) (d := 1) zero_lt_one (by norm_num) (by simp)
  simpa using h

example :
    (∫⁻ ω, (generation (tree ω) 0).attach.sum (fun u =>
      ENNReal.ofReal (Real.exp (0 * position 0 ω u.val)))
      ∂fieldLaw (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 1))) = 1 := by
  have h := lintegral_sum_generation_exp_sharedShiftLaw (Measure.dirac 1) zero_lt_one
    (by norm_num [offspringMean_dirac]) (by simp [offspringMean_dirac])
    (t := 0) ⟨by norm_num, by norm_num⟩ 0
  simpa [sharedShiftPsi] using h

private lemma intensity_dirac_one_pos :
    exponentialIntensity (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2))
      (1 / 2) = ENNReal.ofReal (8 / 5) := by
  rw [exponentialIntensity_sharedShiftLaw_exp (Measure.dirac 1) zero_lt_two
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩]
  norm_num [offspringMean_dirac]

private lemma psi_dirac_one_pos :
    sharedShiftPsi (offspringMean (Measure.dirac 1)) 2 (1 / 2) = Real.log (8 / 5) := by
  norm_num [offspringMean_dirac, sharedShiftPsi]

example : exponentialIntensity (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2))
    (1 / 2) = ENNReal.ofReal (8 / 5) := intensity_dirac_one_pos

example : sharedShiftPsi (offspringMean (Measure.dirac 1)) 2 (1 / 2) = Real.log (8 / 5) :=
  psi_dirac_one_pos

example :
    exponentialIntensity (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2))
      (-1 / 2) = ENNReal.ofReal (8 / 9) := by
  rw [exponentialIntensity_sharedShiftLaw_exp (Measure.dirac 1) zero_lt_two
    (t := -1 / 2) ⟨by norm_num, by norm_num⟩]
  norm_num [offspringMean_dirac]

example : sharedShiftPsi (offspringMean (Measure.dirac 1)) 2 (-1 / 2) = Real.log (8 / 9) := by
  norm_num [offspringMean_dirac, sharedShiftPsi]

example :
    exponentialIntensity (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2))
      (1 / 2) = ENNReal.ofReal (Real.exp
        (sharedShiftPsi (offspringMean (Measure.dirac 1)) 2 (1 / 2))) := by
  exact exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi (Measure.dirac 1) zero_lt_two
    (by norm_num [offspringMean_dirac]) (by simp [offspringMean_dirac])
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩

example :
    sharedShiftPsi (offspringMean (Measure.dirac 1)) 2 (1 / 2) =
      Real.log (exponentialIntensity
        (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2)) (1 / 2)).toReal := by
  exact sharedShiftPsi_eq_log_exponentialIntensity (Measure.dirac 1) zero_lt_two
    (by norm_num [offspringMean_dirac]) (by simp [offspringMean_dirac])
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩

example :
    (∫⁻ ω, (generation (tree ω) 1).attach.sum (fun u =>
      ENNReal.ofReal (Real.exp ((1 / 2) * position 0 ω u.val)))
      ∂fieldLaw (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2))) =
        ENNReal.ofReal (8 / 5) := by
  have h := lintegral_sum_generation_exp_sharedShiftLaw (Measure.dirac 1) zero_lt_two
    (by norm_num [offspringMean_dirac]) (by simp [offspringMean_dirac])
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩ 1
  rw [psi_dirac_one_pos] at h
  simpa [Real.exp_log (by norm_num : (0 : ℝ) < 8 / 5)] using h

example :
    (∫⁻ ω, (generation (tree ω) 2).attach.sum (fun u =>
      ENNReal.ofReal (Real.exp ((1 / 2) * position 0 ω u.val)))
      ∂fieldLaw (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2))) =
        ENNReal.ofReal (64 / 25) := by
  have h := lintegral_sum_generation_exp_sharedShiftLaw (Measure.dirac 1) zero_lt_two
    (by norm_num [offspringMean_dirac]) (by simp [offspringMean_dirac])
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩ 2
  rw [psi_dirac_one_pos] at h
  have ha : (0 : ℝ) < 8 / 5 := by norm_num
  rw [show ((2 : ℕ) : ℝ) * Real.log (8 / 5) = Real.log (8 / 5) + Real.log (8 / 5) by ring,
    Real.exp_add, Real.exp_log ha] at h
  norm_num at h
  exact h

example :
    exponentialIntensity (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 2))
      (1 / 2) = ENNReal.ofReal (16 / 5) := by
  rw [exponentialIntensity_sharedShiftLaw_exp (Measure.dirac 2) zero_lt_two
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩]
  norm_num [offspringMean_dirac]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma psi_dirac_two_pos :
    sharedShiftPsi (offspringMean (Measure.dirac 2)) 2 (1 / 2) = Real.log (16 / 5) := by
  norm_num [offspringMean_dirac, sharedShiftPsi]
  rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (8 / 5 : ℝ) ≠ 0)]
  norm_num

example : sharedShiftPsi (offspringMean (Measure.dirac 2)) 2 (1 / 2) = Real.log (16 / 5) :=
  psi_dirac_two_pos

example :
    (∫⁻ ω, (generation (tree ω) 2).attach.sum (fun u =>
      ENNReal.ofReal (Real.exp ((1 / 2) * position 0 ω u.val)))
      ∂fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure 2))) =
        ENNReal.ofReal (256 / 25) := by
  have h := lintegral_sum_generation_exp_sharedShiftLaw (Measure.dirac 2) zero_lt_two
    (by norm_num [offspringMean_dirac]) (by simp [offspringMean_dirac])
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩ 2
  rw [psi_dirac_two_pos] at h
  have ha : (0 : ℝ) < 16 / 5 := by norm_num
  rw [show ((2 : ℕ) : ℝ) * Real.log (16 / 5) = Real.log (16 / 5) + Real.log (16 / 5) by ring,
    Real.exp_add, Real.exp_log ha] at h
  norm_num at h
  exact h

/-- The count law assigning mass one half to both zero and one. -/
private def halfZeroOneLaw : Measure ℕ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

private local instance halfZeroOneLawProbability : IsProbabilityMeasure halfZeroOneLaw := by
  refine ⟨?_⟩
  simpa [halfZeroOneLaw] using ENNReal.inv_two_add_inv_two

private lemma offspringMean_halfZeroOneLaw : offspringMean halfZeroOneLaw = (2 : ℝ≥0∞)⁻¹ := by
  simp [offspringMean, halfZeroOneLaw, lintegral_add_measure, lintegral_smul_measure]

example : exponentialIntensity (sharedShiftLaw halfZeroOneLaw (expMeasure 1) (expMeasure 2))
    (1 / 2) = ENNReal.ofReal (4 / 5) := by
  rw [exponentialIntensity_sharedShiftLaw_exp halfZeroOneLaw zero_lt_two
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩]
  rw [offspringMean_halfZeroOneLaw]
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

example : sharedShiftPsi (offspringMean halfZeroOneLaw) 2 (1 / 2) = Real.log (4 / 5) := by
  rw [offspringMean_halfZeroOneLaw]
  norm_num [sharedShiftPsi, ENNReal.toReal_inv]
  rw [← Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (8 / 5 : ℝ) ≠ 0)]
  norm_num

example : Tendsto
    (fun t : ℝ => exponentialIntensity
      (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2)) t)
    (𝓝[<] 1) (𝓝 (⊤ : ℝ≥0∞)) :=
  tendsto_exponentialIntensity_sharedShiftLaw_exp_one_left (Measure.dirac 1) zero_lt_two
    (by norm_num [offspringMean_dirac])

example : Tendsto (sharedShiftPsi (1 : ℝ≥0∞) 2) (𝓝[<] 1) atTop :=
  tendsto_sharedShiftPsi_one_left (d := 1) (by norm_num) (by simp) zero_lt_two

example : Tendsto
    (fun t : ℝ => exponentialIntensity
      (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2)) t)
    (𝓝[>] (-2)) (𝓝 (⊤ : ℝ≥0∞)) :=
  tendsto_exponentialIntensity_sharedShiftLaw_exp_neg_lambda_right (Measure.dirac 1) zero_lt_two
    (by norm_num [offspringMean_dirac])

example : Tendsto (sharedShiftPsi (1 : ℝ≥0∞) 2) (𝓝[>] (-2)) atTop := by
  simpa using (tendsto_sharedShiftPsi_neg_lambda_right (d := 1) (lam := 2)
    (by norm_num) (by simp) zero_lt_two)

example : ∀ᶠ t : ℝ in 𝓝[<] 1, exponentialIntensity
    (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2)) t < ⊤ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (show (-2 : ℝ) < 1 by norm_num))] with t ht htl
  rw [exponentialIntensity_sharedShiftLaw_exp (Measure.dirac 1) zero_lt_two ⟨htl, ht⟩]
  simp [offspringMean_dirac]

example : ∀ᶠ t : ℝ in 𝓝[>] (-2), exponentialIntensity
    (sharedShiftLaw (Measure.dirac 1) (expMeasure 1) (expMeasure 2)) t < ⊤ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (-2 : ℝ) < 0 by norm_num))] with t ht htu
  rw [exponentialIntensity_sharedShiftLaw_exp (Measure.dirac 1) zero_lt_two
    ⟨ht, htu.trans zero_lt_one⟩]
  simp [offspringMean_dirac]

example : exponentialIntensity (sharedShiftLaw (Measure.dirac 0) (expMeasure 1) (expMeasure 1))
    (1 / 2) = 0 := by
  rw [exponentialIntensity_sharedShiftLaw_exp (Measure.dirac 0) zero_lt_one
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩]
  simp [offspringMean_dirac]

/-- Positive real point masses with sum one and infinite first moment. -/
private def telescopeMass (k : ℕ) : ℝ := 1 / ((k + 1 : ℕ) * (k + 2 : ℕ))

private lemma telescopeMass_nonneg (k : ℕ) : 0 ≤ telescopeMass k := by
  unfold telescopeMass
  positivity

private lemma hasSum_telescopeMass : HasSum telescopeMass 1 := by
  have hpart (n : ℕ) : ∑ k ∈ Finset.range n, telescopeMass k = 1 - 1 / (n + 1 : ℕ) := by
    induction n with
    | zero => norm_num [telescopeMass]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold telescopeMass
      push_cast
      field_simp
      ring
  apply (hasSum_iff_tendsto_nat_of_nonneg telescopeMass_nonneg 1).mpr
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  simpa only [hpart, Nat.cast_add, Nat.cast_one, sub_zero] using ht

private lemma tsum_ofReal_telescopeMass : (∑' k : ℕ, ENNReal.ofReal (telescopeMass k)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg telescopeMass_nonneg hasSum_telescopeMass.summable,
    hasSum_telescopeMass.tsum_eq, ENNReal.ofReal_one]

private lemma harmonic_not_summable : ¬ Summable (fun k : ℕ => 1 / (k + 2 : ℝ)) := by
  let a : ℕ → ℝ := fun k => 1 / (k + 2 : ℝ)
  have hblock (N : ℕ) : (1 : ℝ) / 4 ≤ ∑ k ∈ Finset.range (2 ^ N), a (2 ^ N + k) := by
    have hterm (k : ℕ) (hknat : k < 2 ^ N) : 1 / (4 * (2 ^ N : ℝ)) ≤ a (2 ^ N + k) := by
      have hk : (k : ℝ) < 2 ^ N := by exact_mod_cast hknat
      have hp : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      have hden : ((2 ^ N + k : ℕ) : ℝ) + 2 ≤ 4 * 2 ^ N := by
        push_cast
        nlinarith [hk.le]
      exact one_div_le_one_div_of_le (by positivity) hden
    calc
      (1 : ℝ) / 4 = (2 ^ N : ℝ) * (1 / (4 * (2 ^ N : ℝ))) := by field_simp
      _ = ∑ _k ∈ Finset.range (2 ^ N), 1 / (4 * (2 ^ N : ℝ)) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => hterm k (Finset.mem_range.mp hk)
  have hpartial (N : ℕ) : (N : ℝ) / 4 ≤ ∑ k ∈ Finset.range (2 ^ N), a k := by
    induction N with
    | zero => norm_num [a]
    | succ N ih =>
      rw [show 2 ^ (N + 1) = 2 ^ N + 2 ^ N by rw [pow_succ]; omega, Finset.sum_range_add]
      calc
        ((N + 1 : ℕ) : ℝ) / 4 = (N : ℝ) / 4 + 1 / 4 := by push_cast; ring
        _ ≤ _ := add_le_add ih (hblock N)
  intro hs
  let S : ℝ := ∑' k, a k
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * S)
  have hfin : ∑ k ∈ Finset.range (2 ^ N), a k ≤ S :=
    hs.sum_le_tsum _ (fun _ _ => by positivity)
  have hle : (N : ℝ) / 4 ≤ S := (hpartial N).trans hfin
  exact (not_le_of_gt hN) (by linarith [hle])

private lemma weighted_telescope_not_summable :
    ¬ Summable (fun k : ℕ => (k : ℝ) * telescopeMass k) := by
  intro hw
  have hws : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * telescopeMass (k + 1)) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * telescopeMass k) 1).mpr hw
  have hg : Summable (fun k : ℕ => 1 / (2 * ((k : ℝ) + 3))) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hws
    norm_num only [telescopeMass, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    nlinarith
  have hg2 := hg.mul_left 2
  have hg' : Summable (fun k : ℕ => 1 / ((k : ℝ) + 3)) := hg2.congr fun k => by
    field_simp
  have hgshift : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) + 2 : ℝ)) := by
    apply hg'.congr
    intro k
    congr 1
    push_cast
    ring
  exact harmonic_not_summable ((summable_nat_add_iff
    (f := fun k : ℕ => 1 / (k + 2 : ℝ)) 1).mp hgshift)

/-- The explicit probability point-mass law with infinite offspring mean. -/
private def infiniteCountLaw : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (telescopeMass k) • Measure.dirac k

private local instance infiniteCountLawInst : IsProbabilityMeasure infiniteCountLaw := by
  refine ⟨?_⟩
  simpa [infiniteCountLaw] using tsum_ofReal_telescopeMass

private lemma infiniteCountLaw_singleton (k : ℕ) :
    infiniteCountLaw {k} = ENNReal.ofReal (telescopeMass k) := by
  classical
  simp only [infiniteCountLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (telescopeMass i) * if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (telescopeMass k)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by simp [f]

private lemma offspringMean_infiniteCountLaw : offspringMean infiniteCountLaw = ⊤ := by
  rw [offspringMean, lintegral_countable']
  simp_rw [infiniteCountLaw_singleton]
  have hterm (k : ℕ) : (k : ℝ≥0∞) * ENNReal.ofReal (telescopeMass k) =
      ENNReal.ofReal ((k : ℝ) * telescopeMass k) := by
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  simp_rw [hterm]
  by_contra hfin
  have hsnn : Summable (fun k : ℕ => ((k : ℝ) * telescopeMass k).toNNReal) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    exact hfin
  have hs : Summable (fun k : ℕ => (k : ℝ) * telescopeMass k) := by
    have hc := NNReal.summable_coe.mpr hsnn
    have hcoe (k : ℕ) : (((k : ℝ) * telescopeMass k).toNNReal : ℝ) =
        (k : ℝ) * telescopeMass k :=
      (Real.coe_toNNReal' _).trans (max_eq_left
        (mul_nonneg (Nat.cast_nonneg _) (telescopeMass_nonneg _)))
    simpa only [hcoe] using hc
  exact weighted_telescope_not_summable hs

example : exponentialIntensity (sharedShiftLaw infiniteCountLaw (expMeasure 1) (expMeasure 2))
    (1 / 2) = ⊤ := by
  rw [exponentialIntensity_sharedShiftLaw_exp infiniteCountLaw zero_lt_two
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩]
  norm_num [offspringMean_infiniteCountLaw]

end BGWTest.ExponentialMomentsNarrow
