/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.BridgeConvergence.LargeEndpointLLT
import all BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
import all BGW.ContinuumTrees.BridgeConvergence.TriangularTightnessBase
import all BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import all BGW.ContinuumTrees.BridgeConvergence.TriangularAssembly
import all BGW.Probability.BridgeConvergence.LargeEndpointLLTAuxFourier
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Topology.Algebra.Order.Field

/-!
# Centering, norming and walk estimates for large endpoints

The centered increments are rescaled to variance tending to one. A finite modification gives
the uniform moment bounds required by triangular Donsker and the initial-window estimate.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Skorokhod BGW.Probability.RealWalk BGW.ContinuumTrees.BrownianD
open BGW.StableTrees

private theorem largeScale_top {α : ℝ} (hα : 0 < α) {x : ℕ → ℕ}
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    Tendsto (largeEndpointNorm α x) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / Real.sqrt α) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.sqrt_pos.mpr hα)
  refine (hx.atTop_mul_atTop₀ hs).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 := Real.sqrt_pos.mpr hn0
  have hsa := Real.sqrt_pos.mpr hα
  simp only [largeEndpointNorm, Real.sqrt_mul hα.le]
  field_simp [hs0.ne', hsa.ne', hn0.ne']
  rw [Real.sq_sqrt hn0.le]

private theorem largeScale_drift {α : ℝ} (hα : 0 < α) {x : ℕ → ℕ} :
    Tendsto (fun n : ℕ => (x n : ℝ) / (n * largeEndpointNorm α x n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt α / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (Real.sqrt α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by
      dsimp [largeEndpointNorm]
      positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_cases hx : x n = 0
  · simpa only [hx, Nat.cast_zero, zero_div] using
      div_nonneg (Real.sqrt_nonneg α) (Real.sqrt_nonneg (n : ℝ))
  · have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have ha : Real.sqrt α ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hx0 : (x n : ℝ) ≠ 0 := by exact_mod_cast hx
    apply le_of_eq
    rw [largeEndpointNorm, Real.sqrt_mul hα.le]
    field_simp [hs, ha, hn0, hx0]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem largeScale_mean {ν : ℕ → PMF ℕ} {α : ℝ} (hα : 0 < α) {x : ℕ → ℕ}
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto (fun n => stepMean (ν n) / largeEndpointNorm α x n) atTop (𝓝 0) := by
  refine (largeScale_drift (x := x) hα).congr' ?_
  filter_upwards [hmatch] with n hm
  rw [hm, div_div]

private theorem large_endpoint_center {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    Tendsto (fun n => ((x n : ℝ) - (n : ℝ) * stepMean (ν n)) / largeEndpointNorm α x n)
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmatch, eventually_ge_atTop 1] with n hmn hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [hmn, mul_div_cancel₀ _ hn0, sub_self, zero_div]

private noncomputable def largeRowFactor (α : ℝ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) / largeEndpointNorm α x n

private theorem exists_large_scaled_rows {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hratio : Tendsto (fun n => largeRowFactor α x n * Real.sqrt (stepVariance (ν n)))
      atTop (𝓝 1))
    {L : ℝ} (hL : 0 < L)
    (hmom : ∀ᶠ n in atTop, (Summable fun k : ℕ => (k : ℝ) ^ 3 * (ν n k).toReal) ∧
      stepThirdCentralMoment (ν n) ≤ L * Real.sqrt (stepVariance (ν n)) ^ 3) :
    ∃ (P : ℕ → ProbabilityMeasure ℝ) (M : ℝ), TriangularThirdMomentBound P M ∧
      TriangularSecondMomentBound P 4 ∧
      Tendsto (fun n => ∫ y, y ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, P n =
        (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and (hmom.and
    (hratio.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))))
  let P : ℕ → ProbabilityMeasure ℝ := fun n => if N ≤ n then
    (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y)
    else ⟨Measure.dirac 0, inferInstance⟩
  have hPeq : ∀ᶠ n in atTop, P n =
      (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y) :=
    (eventually_ge_atTop N).mono fun n hn => ite_eq_left hn
  have hrow (n : ℕ) (hn : N ≤ n) :
      MemLp id 3 (P n : Measure ℝ) ∧ (∫ y, y ∂(P n : Measure ℝ)) = 0 ∧
      (∫ y, y ^ 2 ∂(P n : Measure ℝ)) =
        (largeRowFactor α x n * Real.sqrt (stepVariance (ν n))) ^ 2 ∧
      (∫ y, |y| ^ 3 ∂(P n : Measure ℝ)) ≤ 8 * L := by
    obtain ⟨hBn, ⟨h3, hcentral⟩, hratioN⟩ := hN n hn
    let f := largeRowFactor α x n
    let σ := Real.sqrt (stepVariance (ν n))
    have hf : 0 ≤ f := div_nonneg (Real.sqrt_nonneg _) hBn.le
    have hσ : 0 < σ := pos_of_mul_pos_right hratioN.1 hf
    have hv : stepVariance (ν n) = σ ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.mp hσ).le).symm
    have hF : Measurable (fun y : ℝ => f * y) := by fun_prop
    have hP : P n = (centeredRealLaw (ν n)).map (fun y => f * y) := ite_eq_left hn
    rw [hP, ProbabilityMeasure.toMeasure_map]
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hF.aemeasurable).mpr
      ((memLp_centeredRealLaw _ h3).const_mul f), ?_, ?_, ?_⟩
    · rw [integral_map hF.aemeasurable (f := fun y : ℝ => y) (by fun_prop),
        integral_const_mul, integral_centeredRealLaw_id _ h3, mul_zero]
    · rw [integral_map hF.aemeasurable (by fun_prop)]
      simp only [mul_pow, integral_const_mul, integral_centeredRealLaw_sq _ h3]
      change f ^ 2 * stepVariance (ν n) = f ^ 2 * σ ^ 2
      rw [hv]
    · have hthird : (∫ y, |y| ^ 3 ∂(centeredRealLaw (ν n) : Measure ℝ)) =
          stepThirdCentralMoment (ν n) := by
        unfold stepThirdCentralMoment stepRealMeasure
        change (∫ y, |y| ^ 3 ∂((ν n).toMeasure.map
          (fun j : ℕ => (j : ℝ) - stepMean (ν n)))) = _
        rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
          integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
      rw [integral_map hF.aemeasurable (by fun_prop)]
      simp only [abs_mul, abs_of_nonneg hf, mul_pow, integral_const_mul, hthird]
      calc
        _ ≤ f ^ 3 * (L * σ ^ 3) := mul_le_mul_of_nonneg_left hcentral (by positivity)
        _ = (f * σ) ^ 3 * L := by ring
        _ ≤ 8 * L := by
          have hh := pow_le_pow_left₀ hratioN.1.le hratioN.2.le 3
          norm_num at hh
          exact mul_le_mul_of_nonneg_right hh hL.le
  have hdirac (n : ℕ) (hn : ¬N ≤ n) : (P n : Measure ℝ) = Measure.dirac 0 := by
    simp [P, hn]
  refine ⟨P, 8 * L, ?_, ?_, ?_, hPeq⟩
  · intro n
    by_cases hn : N ≤ n
    · exact ⟨(hrow n hn).1, (hrow n hn).2.1, (hrow n hn).2.2.2⟩
    · rw [hdirac n hn]
      exact ⟨memLp_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞), by simp, by simp [hL.le]⟩
  · intro n
    by_cases hn : N ≤ n
    · obtain ⟨hm, hmean, hv, _⟩ := hrow n hn
      refine ⟨hm.mono_exponent (by norm_num), hmean, ?_⟩
      rw [hv]
      have hh := pow_le_pow_left₀ (hN n hn).2.2.1.le (hN n hn).2.2.2.le 2
      norm_num at hh
      exact hh
    · rw [hdirac n hn]
      exact ⟨memLp_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞), by simp, by simp⟩
  · simpa only [one_pow] using (hratio.pow 2).congr'
      ((eventually_ge_atTop N).mono fun n hn => (hrow n hn).2.2.1.symm)

private noncomputable def largeStepNorm (n : ℕ) : ℝ := (Real.sqrt 2)⁻¹ * Real.sqrt (n : ℝ)

private theorem large_drift_uniform {ν : ℕ → PMF ℕ} {x : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hpos : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Set.Icc (0 : ℝ) 1,
      |movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n)) t| ≤ ε := by
  intro ε hε
  have hm := largeScale_mean hα hmatch
  filter_upwards [hm.eventually (Iio_mem_nhds hε), hmatch, hpos,
    eventually_ge_atTop 1] with n hn hmn hsn hn1 t
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn1)
  have heq : (n : ℝ) * stepMean (ν n) = (x n : ℝ) := by rw [hmn, mul_div_cancel₀ _ hn0]
  let u := (n : ℝ) * (t : ℝ)
  have hf₁ : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hf₂ : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hf : |(⌊u⌋₊ : ℝ) - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |partialSum (fun _ => stepMean (ν n)) ⌊u⌋₊ / largeEndpointNorm α x n -
    (x n : ℝ) / largeEndpointNorm α x n * (t : ℝ)| ≤ ε
  rw [partialSum_const, ← heq, show
    (⌊u⌋₊ : ℝ) * stepMean (ν n) / largeEndpointNorm α x n -
    ((n : ℝ) * stepMean (ν n)) / largeEndpointNorm α x n * (t : ℝ) =
      ((⌊u⌋₊ : ℝ) - u) * (stepMean (ν n) / largeEndpointNorm α x n) by dsimp [u]; ring]
  rw [abs_mul, abs_of_nonneg (div_nonneg (stepMean_nonneg _) hsn.le)]
  exact (mul_le_of_le_one_left (div_nonneg (stepMean_nonneg _) hsn.le) hf).trans hn.le

private theorem large_walkLaw_eq_map (ν : ℕ → PMF ℕ) (x : ℕ → ℕ) {α : ℝ}
    {ρ : ProbabilityMeasure ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : 0 < largeEndpointNorm α x n)
    (hρ : ρ = (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y)) :
    movingWalkLaw ν x (largeEndpointNorm α x) n = (stepPathLaw ρ 1 largeStepNorm n).map
      (shiftScale (Real.sqrt 2)⁻¹
        (movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n)))) := by
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i =>
    largeRowFactor α x n * ((ω i : ℝ) - stepMean (ν n))
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable
      (fun j : ℕ => largeRowFactor α x n * ((j : ℝ) - stepMean (ν n)))).comp
      (measurable_pi_apply i)
  have hmap : Measure.map ctr (natIidLaw (ν n) : Measure (ℕ → ℕ)) =
      (iidLaw ρ : Measure (ℕ → ℝ)) := by
    have hrow : (ρ : Measure ℝ) = (ν n).toMeasure.map
        (fun j : ℕ => largeRowFactor α x n * ((j : ℝ) - stepMean (ν n))) := by
      rw [hρ, ProbabilityMeasure.toMeasure_map]
      change Measure.map (fun y : ℝ => largeRowFactor α x n * y)
        ((ν n).toMeasure.map (fun j : ℕ => (j : ℝ) - stepMean (ν n))) = _
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      rfl
    change Measure.map ctr _ = Measure.infinitePi (fun _ : ℕ => (ρ : Measure ℝ))
    simp only [hrow]
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => (ν n).toMeasure)
      (f := fun _ (j : ℕ) => largeRowFactor α x n * ((j : ℝ) - stepMean (ν n)))
      (fun _ => measurable_of_countable _)
  have hfun : movingWalkPath (x n) (largeEndpointNorm α x n) n =
      shiftScale (Real.sqrt 2)⁻¹
        (movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n))) ∘
        realStepPath 1 n (largeStepNorm n) ∘ ctr := by
    funext ω
    ext t
    rw [Function.comp_apply, Function.comp_apply, shiftScale_apply]
    let K := ⌊(n : ℝ) * t⌋₊
    change partialSum (fun i => (ω i : ℝ)) K / largeEndpointNorm α x n -
        (x n : ℝ) / largeEndpointNorm α x n * (t : ℝ) =
      (Real.sqrt 2)⁻¹ * (partialSum (ctr ω) K / largeStepNorm n) +
        (partialSum (fun _ => stepMean (ν n)) K / largeEndpointNorm α x n -
          (x n : ℝ) / largeEndpointNorm α x n * (t : ℝ))
    have hK : partialSum (ctr ω) K = largeRowFactor α x n *
        partialSum (fun i => (ω i : ℝ) - stepMean (ν n)) K := by
      simp only [ctr, partialSum, Finset.mul_sum]
    rw [hK, partialSum_sub_const, partialSum_const]
    unfold largeRowFactor largeStepNorm
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp [hs.ne', hsn, show Real.sqrt 2 ≠ 0 by positivity]
    ring
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingWalkLaw, ProbabilityMeasure.toMeasure_map]
  rw [hfun, coe_stepPathLaw, ← hmap,
    Measure.map_map (measurable_realStepPath 1 n _) hctr,
    Measure.map_map (measurable_shiftScale _ _) ((measurable_realStepPath 1 n _).comp hctr)]

private theorem large_driftPath_zero_eq : driftPath 0 = id := by
  funext f
  ext t
  simp [driftPath_apply]

private theorem large_walk_tendsto_of_rows {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hα : 0 < α) (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ))
    {ρ : ℕ → ProbabilityMeasure ℝ} {M : ℝ} (h3 : TriangularThirdMomentBound ρ M)
    (h2 : TriangularSecondMomentBound ρ 4)
    (hvar : Tendsto (fun n => ∫ y, y ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 1))
    (hρ : ∀ᶠ n in atTop, ρ n =
      (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y)) :
    Tendsto (fun n => movingWalkLaw ν x (largeEndpointNorm α x) n) atTop
      (𝓝 (wienerD 1 1)) := by
  have hD : Tendsto (fun n => stepPathLaw (ρ n) 1 largeStepNorm n) atTop
      (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
    change Tendsto (fun n => stepPathLaw (ρ n) 1
      (fun m => (Real.sqrt 2)⁻¹ * Real.sqrt m) n) atTop (𝓝 _)
    simpa only [one_div] using
      tendsto_triangularStepPathLaw (by norm_num : (0 : ℝ) ≤ 4) one_pos h3 h2
        (by simpa only [one_pow] using hvar)
  have hdrift : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      |movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n)) t -
        linearPath (-0) t| ≤ ε := by
    have hz (t : Set.Icc (0 : ℝ) 1) : linearPath (-0) t = (0 : ℝ) := by
      change (-0 : ℝ) * (t : ℝ) = 0
      simp
    simpa only [hz, sub_zero] using large_drift_uniform hα hB hmatch
  have ht := tendsto_map_shiftScale hD (ae_mem_range_ofContinuous_wienerD _ 1)
    (Real.sqrt 2)⁻¹ hdrift
  have hid : (wienerD 1 1).map id = wienerD 1 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rw [map_shiftScale_wienerD_sqrt_two 0, large_driftPath_zero_eq, hid] at ht
  refine ht.congr' ?_
  filter_upwards [hρ, eventually_ge_atTop 1, hB] with n hnρ hn hs
  exact (large_walkLaw_eq_map _ x hn hs hnρ).symm

private theorem large_initial_window_of_rows {ν : ℕ → PMF ℕ} {α : ℝ} {x : ℕ → ℕ}
    (hα : 0 < α) (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n)
    (hmatch : ∀ᶠ n in atTop, stepMean (ν n) = (x n : ℝ) / (n : ℝ))
    {ρ : ℕ → ProbabilityMeasure ℝ} (h2 : TriangularSecondMomentBound ρ 4)
    (hρ : ∀ᶠ n in atTop, ρ n =
      (centeredRealLaw (ν n)).map (fun y => largeRowFactor α x n * y))
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (movingWalkLaw ν x (largeEndpointNorm α x) n : Measure (D 1 ℝ))
        (initialExceed c r) ≤ ENNReal.ofReal q := by
  obtain ⟨a, ha, N, hN⟩ := small_block_max (by norm_num : (0 : ℝ) ≤ 4)
    one_pos h2 (half_pos hr) hq
  let c := min a (1 / 2)
  have hc : 0 < c := lt_min ha (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hρ, hB, eventually_ge_atTop 1, eventually_ge_atTop N,
    large_drift_uniform hα hB hmatch (r / 2) (half_pos hr)] with n hnρ hsn hn hnN hd
  let g := movingDrift (x n) (largeEndpointNorm α x n) n (stepMean (ν n))
  have hns : 0 < Real.sqrt (n : ℝ) := by positivity
  have hE := measurableSet_initialExceed (T := 1) (r := r) hc.le
    ((min_le_right a (1 / 2 : ℝ)).trans (by norm_num))
  rw [large_walkLaw_eq_map _ x hn hsn hnρ, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_shiftScale _ _) hE, coe_stepPathLaw,
    Measure.map_apply (measurable_realStepPath _ _ _) ((measurable_shiftScale _ _) hE)]
  have hsub : realStepPath 1 n (largeStepNorm n) ⁻¹'
      (shiftScale (Real.sqrt 2)⁻¹ g ⁻¹' initialExceed c r) ⊆
        maxExceed ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) := by
    rintro ω ⟨t, ht, hval⟩
    let K := ⌊(n : ℝ) * (t : ℝ)⌋₊
    refine ⟨K, Nat.floor_mono ?_, ?_⟩
    · simpa only [mul_comm c (n : ℝ)] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    · rw [shiftScale_apply] at hval
      change r < |(Real.sqrt 2)⁻¹ * (partialSum ω K / largeStepNorm n) + g t| at hval
      have he : (Real.sqrt 2)⁻¹ * (partialSum ω K / largeStepNorm n) =
          partialSum ω K / Real.sqrt (n : ℝ) := by
        unfold largeStepNorm
        field_simp [hns.ne', show Real.sqrt 2 ≠ 0 by positivity]
      rw [he] at hval
      have ha := abs_add_le (partialSum ω K / Real.sqrt (n : ℝ)) (g t)
      rw [abs_div, abs_of_pos hns] at ha
      apply (lt_div_iff₀ hns).mp
      linarith [hd t]
  have hfloor : (⌊c * n⌋₊ : ℝ) ≤ a * n + 2 := by
    have hf := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
    have hca : c ≤ a := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg (α := ℝ) n)]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  change maxTail (ρ n) ⌊c * n⌋₊ (r / 2 * Real.sqrt (n : ℝ)) ≤ q
  simpa only [one_mul] using hN n hnN ⌊c * n⌋₊ hfloor

private theorem exists_large_tilted_rows
    (μ : PMF ℕ) (G : ℂ → ℂ) (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    ∃ (P : ℕ → ProbabilityMeasure ℝ) (M : ℝ), TriangularThirdMomentBound P M ∧
      TriangularSecondMomentBound P 4 ∧
      Tendsto (fun n => ∫ y, y ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, P n = (centeredRealLaw (tiltRow μ b hθ n)).map
        (fun y => largeRowFactor α x n * y) := by
  have hρ := hΔ.1
  have hF := (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1
  have hσ := largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  have hδ := largeEndpointDelta_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  obtain ⟨hlim, _⟩ := tilt_limits_of μ G hρ hθ hF hb hmatch hx hσ
  have hδ0 := tendsto_delta_nhdsGT hρ hb hlim
  have hδne : ∀ᶠ n in atTop, (1 - b n / ρ) ≠ 0 :=
    (hδ0.eventually self_mem_nhdsWithin).mono fun n hn => ne_of_gt hn
  have hσδ := tendsto_sigma_mul_delta hσ hδne
  have hσtop := tendsto_sigma_atTop hα hσ hδ0
  have hσpos : ∀ᶠ n in atTop, 0 < tiltSigma μ b hθ n := hσtop.eventually_gt_atTop 0
  have hmδ : Tendsto (fun n => stepMean (tiltRow μ b hθ n) * (1 - b n / ρ))
      atTop (𝓝 α) := by
    have h := (Asymptotics.IsEquivalent.refl (u := fun n => (x n : ℝ) / (n : ℝ))
      (l := atTop)).mul hδ
    have h' : ((fun n => (x n : ℝ) / (n : ℝ)) * fun n => 1 - b n / ρ) ~[atTop]
        (fun _ => α) := by
      apply h.congr_right
      filter_upwards [hx.eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hn
        exact lt_irrefl _ hn
      have hx0 : (x n : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hn
        exact lt_irrefl _ hn
      simp only [Pi.mul_apply]
      field_simp
    apply h'.tendsto_const.congr'
    filter_upwards [hmatch] with n hn
    simp only [Pi.mul_apply, hn]
  have hm1 : Tendsto (fun n => stepMean (tiltRow μ b hθ n) / tiltSigma μ b hθ n) atTop
      (𝓝 (Real.sqrt α)) := by
    have h := hmδ.div hσδ (Real.sqrt_pos.mpr hα).ne'
    rw [Real.div_sqrt] at h
    apply h.congr'
    filter_upwards [hδne] with n hn
    exact mul_div_mul_right _ _ hn
  have hm2 := largeEndpointRawMoment_two_div_variance μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx
  have hm3 := largeEndpointRawMoment_three_div_sigma μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx
  obtain ⟨L, hL0, hL⟩ := exists_third_bound μ G hθ hF hb hσpos hm1 hm2 hm3
  have hB := (largeScale_top hα hx).eventually_gt_atTop 0
  have hratio : Tendsto (fun n => largeRowFactor α x n * tiltSigma μ b hθ n)
      atTop (𝓝 1) := by
    have he := largeEndpointNorm_isEquivalent μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
    have hh := (Asymptotics.isEquivalent_iff_tendsto_one (hB.mono fun _ h => h.ne')).mp he.symm
    change Tendsto (fun n => tiltSigma μ b hθ n * Real.sqrt (n : ℝ) /
      largeEndpointNorm α x n) atTop (𝓝 1) at hh
    simpa only [largeRowFactor, div_mul_eq_mul_div, mul_comm] using hh
  apply exists_large_scaled_rows hB hratio hL0
  filter_upwards [hb, hL] with n hbn hLn
  refine ⟨?_, hLn⟩
  have hi := (integrable_pmf_iff (tiltRow μ b hθ n) _).mp
    (integrable_tilt_pow μ G hF hbn.1 hbn.2 (hθ n) 3)
  simpa only [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), mul_comm] using hi

end BGW.Probability.BridgeConvergence
