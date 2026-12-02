/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.ForestBridgeBounds
public import BGW.StableTrees.Scalar.FiniteVariance
public import BGW.StableTrees.DiscreteBridgePrefix
public import Mathlib.Probability.Distributions.Geometric

/-!
# Local instance checks for forest bridge bounds

A one-coordinate prefix compares the scalar and discrete bridge decompositions. The geometric law
with parameter `1/2` supplies the finite-variance stable domain, aperiodicity, and both half-block
ratio applications with the explicit normalization `a n = √n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGWTest.ForestBridgeBoundsInstances

open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Scalar
open BGW.StableTrees.DiscreteBridge BGW.StableTrees.DiscreteForest

private def prefix1 (k : ℕ) : Fin 1 → ℕ := fun _ => k

private theorem prefix_comparison (μ : PMF ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < walkProb μ n (-1)) (k : ℕ) :
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countForestBridges 1 n]).real
        {ω | (fun i : Fin 1 => ω (Fin.castLE hn i)) ∈ ({prefix1 k} : Set (Fin 1 → ℕ))} =
          (μ k).toReal * walkProb μ ((n - 1 : ℕ) : ℤ) (-(k : ℤ)) /
            walkProb μ (n : ℤ) (-1) ∧
      ((offspringVec μ n)[|countBridges n]).real {ω | (List.ofFn ω).take 1 = [k]} =
          (μ k).toReal * walkProb μ ((n - 1 : ℕ) : ℤ) (-(k : ℤ)) /
            walkProb μ (n : ℤ) (-1) := by
  constructor
  · have h := cond_countForestBridges_prefix_eq_tsum μ (j := 1) (m := 1) (n := n)
      hn hpos ({prefix1 k} : Set (Fin 1 → ℕ))
    simpa [Set.indicator_apply, prefix1, Fin.sum_univ_one, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] using h
  · have h := bridgeVecPrefix_cond_mass μ (a := [k]) (by simp) hn hpos
    simp [offspringVec, degreeWeight, prefixWalk, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] at h
    change ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).real
      {ω | (List.ofFn ω).take 1 = [k]} = _
    convert h using 1; ring

private noncomputable def geometricHalfPMF : PMF ℕ :=
  (geometricMeasure ⟨1 / 2, by norm_num⟩).toPMF

private theorem geometricHalf_parameter_ne_zero :
    (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num at hv

private theorem geometricHalf_apply (k : ℕ) :
    geometricHalfPMF k = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  change geometricMeasure ⟨1 / 2, by norm_num⟩ {k} = _
  rw [geometricMeasure_singleton geometricHalf_parameter_ne_zero]
  congr 1
  norm_num [pow_succ]

private theorem geometricHalf_toReal (k : ℕ) :
    (geometricHalfPMF k).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [geometricHalf_apply]
  exact ENNReal.toReal_ofReal (by positivity)

private theorem geometricHalf_critical : IsCritical geometricHalfPMF := by
  change ∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j = 1
  have hreal : (∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j).toReal = 1 := by
    rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (by finiteness)
      (geometricHalfPMF.apply_ne_top j))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, geometricHalf_toReal]
    calc
      _ = (1 / 2 : ℝ) * ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        norm_num [pow_succ]
        ring
      _ = 1 := by
        rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
        norm_num
  have htop : (∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j) ≠ ⊤ := by
    intro h
    rw [h] at hreal
    norm_num at hreal
  exact (ENNReal.toReal_eq_toReal_iff' htop ENNReal.one_ne_top).mp hreal

private theorem geometricHalf_nondegenerate : geometricHalfPMF 1 ≠ 1 := by
  rw [geometricHalf_apply]
  norm_num

private theorem geometricHalf_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 geometricHalfPMF.toMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    geometricHalfPMF, Measure.toPMF_toMeasure]
  apply (integrable_geometricMeasure_iff geometricHalf_parameter_ne_zero).2
  convert (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2 : ℝ) using 1
  ext k
  norm_num [Real.norm_eq_abs, abs_of_nonneg, pow_succ]
  ring

private theorem geometricHalf_mass_ne_zero (k : ℕ) : geometricHalfPMF k ≠ 0 := by
  rw [geometricHalf_apply]
  positivity

private theorem geometricHalf_latticeSpan : latticeSpan geometricHalfPMF = 1 := by
  have hd := latticeSpan_dvd geometricHalfPMF
    (geometricHalf_mass_ne_zero 0) (geometricHalf_mass_ne_zero 1)
  have hd1 : (latticeSpan geometricHalfPMF : ℤ) ∣ 1 := by simpa using hd
  have hpos : 0 < (latticeSpan geometricHalfPMF : ℤ) := by
    exact_mod_cast latticeSpan_pos geometricHalf_critical geometricHalf_nondegenerate
  exact_mod_cast Int.eq_one_of_dvd_one hpos.le hd1

private theorem geometricHalf_secondMoment :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw geometricHalfPMF = 2 := by
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [geometricHalfPMF, Measure.toPMF_toMeasure,
    integral_geometricMeasure geometricHalf_parameter_ne_zero]
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_norm_lt_one hr using 1; norm_num
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one hr using 1; norm_num
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) 6 := by
    convert hasSum_pow_mul_geometric_of_norm_lt_one 2 hr using 1
    norm_num [Finset.sum_range_succ, show Nat.stirlingSecond 2 0 = 0 by decide,
      show Nat.stirlingSecond 2 1 = 1 by decide, show Nat.stirlingSecond 2 2 = 1 by decide]
  have hsum := ((h2.sub (h1.mul_left 2)).add h0).mul_left (1 / 2 : ℝ)
  calc
    _ = ∑' n : ℕ, (1 / 2 : ℝ) *
        ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n - 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
          (1 / 2 : ℝ) ^ n) := by
      apply tsum_congr
      intro n
      simp only [smul_eq_mul]
      ring
    _ = (1 / 2 : ℝ) * (6 - 2 * 2 + 2) := hsum.tsum_eq
    _ = 2 := by norm_num

private theorem geometricHalf_stableDomain :
    StableDomain geometricHalfPMF 2 (fun n : ℕ => Real.sqrt n) := by
  have h := stableDomain_of_finiteVariance geometricHalf_critical
    geometricHalf_nondegenerate geometricHalf_finiteVariance
  rw [geometricHalf_secondMoment] at h
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  simpa [hs] using h

private theorem geometricHalf_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c / Real.sqrt n ≤ walkProb geometricHalfPMF n (-1) ∧
      (0 < walkProb geometricHalfPMF n (-1) ∧
        walkProb geometricHalfPMF ((n - n / 2 : ℕ) : ℤ) (-1) /
          walkProb geometricHalfPMF (n : ℤ) (-1) ≤ C) ∧
      (0 < walkProb geometricHalfPMF n (-1) ∧
        walkProb geometricHalfPMF ((n - (n / 2 + 1) : ℕ) : ℤ) (-1) /
          walkProb geometricHalfPMF (n : ℤ) (-1) ≤ C) := by
  obtain ⟨c, hc, Nc, hlower⟩ := exists_walkProb_neg_lower geometricHalf_stableDomain
    geometricHalf_latticeSpan (M := 1) (by norm_num)
  obtain ⟨C, hC, Nr, hratio⟩ := exists_comparableBlock_walkProb_div_le
    geometricHalf_stableDomain geometricHalf_latticeSpan (M := 1) (by norm_num)
  refine ⟨c, C, hc, hC, max Nc (max Nr 4), fun n hn => ?_⟩
  have hnc : Nc ≤ n := (le_max_left _ _).trans hn
  have hnr : Nr ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : 4 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  have hsqrt : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn1
  have hfrontier : ((1 : ℕ) : ℝ) ≤ (1 : ℝ) * Real.sqrt n := by simpa using hsqrt
  refine ⟨hlower n 1 hnc (by omega) (by simpa using hfrontier), ?_, ?_⟩
  · simpa using hratio n (n - n / 2) 1 hnr (by omega) (by omega) (by omega)
      (by simpa using hfrontier) 0
  · simpa using hratio n (n - (n / 2 + 1)) 1 hnr (by omega) (by omega) (by omega)
      (by simpa using hfrontier) 0

end BGWTest.ForestBridgeBoundsInstances
