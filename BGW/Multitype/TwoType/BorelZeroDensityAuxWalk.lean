/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelZeroDensityAuxLyapunov
import all BGW.Multitype.TwoType.BorelZeroDensityAuxMoments
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxWalk
import all BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import all BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge
import all BGW.ContinuumTrees.BridgeConvergence.TriangularAssembly

/-! The exact [FerayKortchemski2018] moments imply the aggregate Lyapunov condition for both
colors. -/

open Filter MeasureTheory
open scoped Topology NNReal BigOperators
open BGW.Probability.BridgeConvergence BGW.Probability.RealWalk
open BGW.ContinuumTrees.BrownianD BGW.Skorokhod BGW.StableTrees

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_centered_cube_bound {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (rowPMF p k).toReal)) :
    ∫ y, |y| ^ 3 ∂(centeredRealLaw (rowPMF p) : Measure ℝ) ≤
      32 * (p : ℝ) / (1 - (p : ℝ)) ^ 5 := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp0
  have h1 : (p : ℝ) < 1 := by exact_mod_cast hp1
  let a := 1 - (p : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have h := integral_centeredRealLaw_abs_cube_le (rowPMF p) h3
  change _ ≤ 4 * (stepRawMoment (rowPMF p) 3 + stepMean (rowPMF p) ^ 3) at h
  apply h.trans
  rw [rowRawThirdMoment_eq hp0 hp1, rowPMF_mean _ hp1]
  change 4 * (((p : ℝ) + 5 * (p : ℝ) ^ 2 - 2 * (p : ℝ) ^ 3 -
    2 * (p : ℝ) ^ 4 + (p : ℝ) ^ 5) / a ^ 5 + ((p : ℝ) / a) ^ 3) ≤ 32 * p / a ^ 5
  have hp2 : (p : ℝ) ^ 2 ≤ p := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le h1.le)
  have hp3 : (p : ℝ) ^ 3 ≤ p := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le h1.le)
  have hp5 : (p : ℝ) ^ 5 ≤ p := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le h1.le)
  have hpa : (p : ℝ) ^ 3 * a ^ 2 ≤ p :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha.le ha1)).trans hp3
  rw [div_pow, show (p : ℝ) ^ 3 / a ^ 3 = (p : ℝ) ^ 3 * a ^ 2 / a ^ 5 by field_simp,
    ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [pow_nonneg h0.le 3, pow_nonneg h0.le 4]

private theorem borelZeroDensity_normalized_walk (p : ℕ → ℝ≥0) (L : ℕ → ℕ)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1) (hL : Tendsto L atTop atTop)
    (hEff : Tendsto (fun n => (L n : ℝ) * p n * (1 - (p n : ℝ))) atTop atTop) :
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (fun ω => realStepPath 1 (L n) (Real.sqrt (variance (p n) * (L n : ℝ)) / Real.sqrt 2)
        (fun i => (ω i : ℝ) - stepMean (rowPMF (p n))))) atTop
      (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
  let ν n := rowPMF (p n)
  let σ n := Real.sqrt (variance (p n))
  let ρ n := (centeredRealLaw (ν n)).map (fun y => (σ n)⁻¹ * y)
  have hs n : 0 < σ n := Real.sqrt_pos.mpr (variance_pos (hp0 n) (hp1 n))
  have hs2 n : σ n ^ 2 = variance (p n) := Real.sq_sqrt (variance_pos (hp0 n) (hp1 n)).le
  have hmeas n : Measurable (fun y : ℝ => (σ n)⁻¹ * y) := by fun_prop
  have hsum n : Summable fun k : ℕ => (k : ℝ) ^ 3 * (ν n k).toReal := by
    have h := (integrable_pmf_iff _ _).mp (row_pow_integrable (p n) (hp1 n) 3)
    simpa only [ν, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), mul_comm] using h
  have hrow n : MemLp id 3 (ρ n : Measure ℝ) ∧
      (∫ x, x ∂(ρ n : Measure ℝ)) = 0 ∧ (∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) = 1 := by
    rw [show (ρ n : Measure ℝ) = Measure.map _ (centeredRealLaw (ν n) : Measure ℝ)
      from ProbabilityMeasure.toMeasure_map (centeredRealLaw (ν n))]
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id (hmeas n).aemeasurable).mpr
      ((memLp_centeredRealLaw _ (hsum n)).const_mul _), ?_, ?_⟩
    · rw [integral_map (hmeas n).aemeasurable (f := fun x : ℝ => x) (by fun_prop),
        integral_const_mul, integral_centeredRealLaw_id _ (hsum n), mul_zero]
    · rw [integral_map (hmeas n).aemeasurable (by fun_prop)]
      simp only [mul_pow, integral_const_mul, integral_centeredRealLaw_sq _ (hsum n)]
      change (σ n)⁻¹ ^ 2 * variance (p n) = (1 : ℝ)
      rw [← hs2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hs n).ne')]
  have hLyap : Tendsto (fun n => (∫ x, |x| ^ 3 ∂(ρ n : Measure ℝ)) / Real.sqrt (L n))
      atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (32 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp hEff)
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have hL0 : (0 : ℝ) < L n := by exact_mod_cast hn
    have hp0' : (0 : ℝ) < p n := by exact_mod_cast hp0 n
    have ha0 : 0 < 1 - (p n : ℝ) := sub_pos.mpr (by exact_mod_cast hp1 n)
    let a := 1 - (p n : ℝ)
    have ha : 0 < a := ha0
    have hr : (p n : ℝ) / a ^ 5 / (σ n ^ 3 * Real.sqrt (L n : ℝ)) =
        1 / Real.sqrt ((L n : ℝ) * p n * a) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      have hσ : (σ n ^ 3) ^ 2 = (σ n ^ 2) ^ 3 := by rw [← pow_mul, ← pow_mul]
      have hn : (Real.sqrt ((L n : ℝ) * p n * a)) ^ 2 =
          (L n : ℝ) * p n * a := Real.sq_sqrt (by positivity)
      rw [div_pow]
      rw [show (σ n ^ 3 * Real.sqrt (L n : ℝ)) ^ 2 =
        (σ n ^ 2) ^ 3 * (L n : ℝ) by rw [mul_pow, hσ, Real.sq_sqrt hL0.le]]
      rw [hs2, variance_eq (hp1 n),
        show (1 / Real.sqrt ((L n : ℝ) * p n * a)) ^ 2 =
          ((L n : ℝ) * p n * a)⁻¹ by rw [div_pow, hn, one_pow, one_div]]
      change ((p n : ℝ) / a ^ 5) ^ 2 / (((p n : ℝ) / a ^ 3) ^ 3 * L n) =
        ((L n : ℝ) * p n * a)⁻¹
      field_simp
    rw [show (ρ n : Measure ℝ) = Measure.map _ (centeredRealLaw (ν n) : Measure ℝ)
      from ProbabilityMeasure.toMeasure_map (centeredRealLaw (ν n)),
      integral_map (hmeas n).aemeasurable (by fun_prop)]
    simp only [abs_mul, abs_of_pos (inv_pos.mpr (hs n)), mul_pow, integral_const_mul]
    calc
      _ ≤ ((σ n)⁻¹ ^ 3 * (32 * (p n : ℝ) / a ^ 5)) / Real.sqrt (L n : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (zeroDensity_centered_cube_bound (hp0 n) (hp1 n) (hsum n))
            (by positivity)) (by positivity)
      _ = 32 * ((p n : ℝ) / a ^ 5 / (σ n ^ 3 * Real.sqrt (L n : ℝ))) := by
        rw [inv_pow]
        ring
      _ = _ := by rw [hr, mul_one_div]; rfl
  have h := zeroDensity_lyapunov_paths ρ L hL
    (fun n => ⟨(hrow n).1.mono_exponent (by norm_num), (hrow n).2.1, (hrow n).2.2.le⟩)
    (fun n => (hrow n).1)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n => (hrow n).2.2.symm) hLyap
  apply h.congr'
  filter_upwards with n
  let F (ω : ℕ → ℕ) (i : ℕ) := (σ n)⁻¹ * ((ω i : ℝ) - stepMean (ν n))
  have hF : Measurable F := Measurable.of_eval fun i =>
    (measurable_of_countable (fun j : ℕ => (σ n)⁻¹ * ((j : ℝ) - stepMean (ν n)))).comp
      (measurable_pi_apply i)
  have hmap : Measure.map F (natIidLaw (ν n) : Measure (ℕ → ℕ)) = iidLaw (ρ n) := by
    have hsingle : (ρ n : Measure ℝ) = (ν n).toMeasure.map
        (fun j : ℕ => (σ n)⁻¹ * ((j : ℝ) - stepMean (ν n))) := by
      rw [show (ρ n : Measure ℝ) = Measure.map _ (centeredRealLaw (ν n) : Measure ℝ)
        from ProbabilityMeasure.toMeasure_map (centeredRealLaw (ν n))]
      exact Measure.map_map (hmeas n) (measurable_of_countable _)
    simp only [iidLaw, hsingle]
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => (ν n).toMeasure)
      (f := fun _ (j : ℕ) => (σ n)⁻¹ * ((j : ℝ) - stepMean (ν n)))
      (fun _ => measurable_of_countable _)
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_stepPathLaw, ← hmap, Measure.map_map (measurable_realStepPath _ _ _) hF,
    ProbabilityMeasure.toMeasure_map]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  simp only [Function.comp_apply, realStepPath_apply, F, partialSum, ← Finset.mul_sum]
  rw [Real.sqrt_mul (variance_pos (hp0 n) (hp1 n)).le]
  change (σ n)⁻¹ * _ / zeroDensity_sqrtNorm (L n) = _ / (σ n * _ / Real.sqrt 2)
  dsimp [zeroDensity_sqrtNorm]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

private theorem zeroDensity_measurable_centered_path (T : ℝ) (L : ℕ) (B : ℝ) (p : ℝ≥0) :
    Measurable (fun (ω : ℕ → ℕ) =>
      realStepPath T L B (fun i => (ω i : ℝ) - stepMean (rowPMF p))) := by
  have hc : Measurable (fun (ω : ℕ → ℕ) i => (ω i : ℝ) - stepMean (rowPMF p)) :=
    Measurable.of_eval fun i =>
      (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean (rowPMF p))).comp
        (measurable_pi_apply i)
  exact (measurable_realStepPath _ _ _).comp hc

private theorem zeroDensity_moving_black (p : ℕ → ℝ≥0) (N A : ℕ → ℕ) (D : ℕ → ℝ)
    (hDb : ∀ᶠ n in atTop, 0 < D n)
    (hmean : ∀ n, stepMean (rowPMF (p n)) = (A n : ℝ) / (N n : ℝ))
    (hN : ∀ n, 0 < N n)
    (hdrift : Tendsto (fun n => stepMean (rowPMF (p n)) / D n) atTop (𝓝 0))
    (hwalk : Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (fun ω => realStepPath 1 (N n) (D n / Real.sqrt 2)
        (fun i => (ω i : ℝ) - stepMean (rowPMF (p n))))) atTop
      (𝓝 (wienerD (NNReal.sqrt 2) 1))) :
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (movingWalkPath (A n) (D n) (N n))) atTop (𝓝 (wienerD 1 1)) := by
  let g n := movingDrift (A n) (D n) (N n) (stepMean (rowPMF (p n)))
  have hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, |g n t - linearPath (-0) t| ≤ ε := by
    intro ε hε
    filter_upwards [hdrift.eventually_lt_const hε, hDb] with n hn hDn
    intro t
    let k := ⌊(N n : ℝ) * (t : ℝ)⌋₊
    let μ := stepMean (rowPMF (p n))
    have hNr : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hN n
    have hm : (A n : ℝ) = (N n : ℝ) * μ := by
      dsimp [μ]
      rw [hmean, mul_div_cancel₀ _ hNr.ne']
    have hk : |(k : ℝ) - (N n : ℝ) * (t : ℝ)| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · linarith [Nat.sub_one_lt_floor ((N n : ℝ) * (t : ℝ))]
      · linarith [Nat.floor_le (mul_nonneg hNr.le t.2.1)]
    have he : g n t - linearPath (-0) t = ((k : ℝ) - (N n : ℝ) * (t : ℝ)) * (μ / D n) := by
      rw [show g n = _ from rfl, movingDrift_apply, hm]
      change partialSum (fun _ => μ) k / D n -
        ((N n : ℝ) * μ / D n * (t : ℝ)) - (-0) * (t : ℝ) = _
      simp only [partialSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [he, abs_mul, abs_of_nonneg (div_nonneg (stepMean_nonneg _) hDn.le)]
    exact (mul_le_of_le_one_left (div_nonneg (stepMean_nonneg _) hDn.le) hk).trans hn.le
  have h := tendsto_map_shiftScale hwalk (ae_mem_range_ofContinuous_wienerD _ 1)
    (Real.sqrt 2)⁻¹ hg
  rw [map_shiftScale_wienerD_sqrt_two 0] at h
  have hid : (wienerD 1 1).map (driftPath 0) = wienerD 1 1 := by
    rw [driftPath_zero_eq]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rw [hid] at h
  apply h.congr'
  filter_upwards [hDb] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_shiftScale _ _)
    (zeroDensity_measurable_centered_path _ _ _ (p n))]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  simp only [Function.comp_apply, shiftScale_apply, movingWalkPath_apply, realStepPath_apply,
    g, movingDrift_apply, partialSum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp [hn.ne', show Real.sqrt (2 : ℝ) ≠ 0 by positivity]
  ring

private theorem zeroDensity_centered_white (p : ℕ → ℝ≥0) (A K : ℕ → ℕ)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1) (hA : Tendsto A atTop atTop)
    (hEff : Tendsto (fun n => (A n : ℝ) * p n * (1 - (p n : ℝ))) atTop atTop)
    (hAK : Tendsto (fun n => (A n : ℝ) / K n) atTop (𝓝 1))
    (hK : Tendsto K atTop atTop) :
    let D n := Real.sqrt (variance (p n) * (K n : ℝ))
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (fun ω => realStepPath 2 (A n) (D n) (fun i => (ω i : ℝ) - stepMean (rowPMF (p n)))))
      atTop (𝓝 (wienerD 1 2)) := by
  dsimp only
  let B n := Real.sqrt (variance (p n) * (A n : ℝ))
  let D n := Real.sqrt (variance (p n) * (K n : ℝ))
  have h2A : Tendsto (fun n => 2 * A n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hA
  have hEf : Tendsto (fun n => ((2 * A n : ℕ) : ℝ) * p n * (1 - (p n : ℝ))) atTop atTop := by
    apply (hEff.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr
    intro n
    push_cast
    ring
  have h := borelZeroDensity_normalized_walk p (fun n => 2 * A n) hp0 hp1 h2A hEf
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    continuous_horizonTwoPath
  rw [horizonTwoPath_wiener] at hh
  have hW : Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (fun ω => realStepPath 2 (A n) (B n) (fun i => (ω i : ℝ) - stepMean (rowPMF (p n)))))
      atTop (𝓝 (wienerD 1 2)) := by
    apply hh.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map continuous_horizonTwoPath.measurable
      (zeroDensity_measurable_centered_path _ _ _ (p n))]
    congr 1
    funext ω
    apply BGW.Skorokhod.ext
    intro t
    simp only [Function.comp_apply, horizonTwoPath_apply, realStepPath_apply]
    have harg : ((2 * A n : ℕ) : ℝ) * (halfTwoPoint t : ℝ) = (A n : ℝ) * (t : ℝ) := by
      change ((2 * A n : ℕ) : ℝ) * ((t : ℝ) / 2) = _
      push_cast
      ring
    rw [harg]
    have hScale : Real.sqrt (variance (p n) * ((2 * A n : ℕ) : ℝ)) / Real.sqrt 2 = B n := by
      rw [Nat.cast_mul, show variance (p n) * (((2 : ℕ) : ℝ) * A n) =
        2 * (variance (p n) * A n) by norm_num; ring]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel_left₀ _ (by positivity)]
    rw [hScale]
  have hBD : Tendsto (fun n => B n / D n) atTop (𝓝 1) := by
    have ht := hAK.sqrt
    rw [Real.sqrt_one] at ht
    apply ht.congr'
    filter_upwards [hK.eventually_gt_atTop 0] with n hn
    have hv := variance_pos (hp0 n) (hp1 n)
    dsimp [B, D]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hv.le, Real.sqrt_mul hv.le]
    have hs : Real.sqrt (variance (p n)) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    rw [mul_div_mul_left _ _ hs]
  have hmap := tendsto_map_mulPath_of_tendsto (by norm_num : (0 : ℝ) ≤ 2) hW hBD
  apply hmap.congr'
  filter_upwards [hK.eventually_gt_atTop 0, hA.eventually_gt_atTop 0] with n hn ha
  have hv := variance_pos (hp0 n) (hp1 n)
  have hbr : 0 < B n := by
    have h : (0 : ℝ) < (A n : ℝ) := by exact_mod_cast ha
    dsimp [B]
    positivity
  have hdr : 0 < D n := by
    have h : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hn
    dsimp [D]
    positivity
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_mulPath_T _) (zeroDensity_measurable_centered_path _ _ _ (p n))]
  congr 1
  funext ω
  exact realStepPath_mulPath_div _ _ _ hbr.ne' hdr.ne' _

end BGW.Multitype.TwoType.LongCycleFactorization
