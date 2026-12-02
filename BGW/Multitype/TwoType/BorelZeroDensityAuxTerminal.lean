/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal
import all BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxBridge
import all BGW.Multitype.TwoType.JointBridgeLimitPrefixAux

/-! Closed-interval terminal controls from scalar Gaussian local limits. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open BGW.Skorokhod BGW.Probability.RealWalk

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_initial_window (p : ℕ → ℝ≥0) (L M : ℕ → ℕ)
    (B : ℕ → ℝ)
    (hp : ∀ n, p n < 1) (hL : Tendsto L atTop atTop) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hmean : Tendsto (fun n => stepMean (rowPMF (p n)) / B n) atTop (𝓝 0))
    (hend : Tendsto (fun n => ((M n : ℝ) - (L n : ℝ) * stepMean (rowPMF (p n))) / B n)
      atTop (𝓝 0))
    (hvar : ∀ᶠ n in atTop, (L n : ℝ) * variance (p n) / (B n) ^ 2 ≤ 2)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingWalkLaw (fun _ => rowPMF (p n)) (fun _ => M n) (fun _ => B n) (L n) :
        Measure (D 1 ℝ)) (initialExceed c r) ≤ ENNReal.ofReal q := by
  let c := min (1 / 2 : ℝ) (q * r ^ 2 / 128)
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcq : c ≤ q * r ^ 2 / 128 := min_le_right _ _
  have hLr : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  refine ⟨c, ⟨hc0, hc1⟩, ?_⟩
  filter_upwards [hB, hvar, (hmean.add hend.abs).eventually_le_const
    (by simpa only [abs_zero, add_zero] using (half_pos hr : 0 < r / 2)),
    (hLr.const_mul_atTop hc0).eventually_ge_atTop 1] with n hn hv hsmall hLn
  let ν := rowPMF (p n)
  let ρ := centeredRealLaw ν
  let μ := stepMean ν
  let d := ⌊c * (L n : ℝ)⌋₊
  have hL0 : 0 < (L n : ℝ) := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hc0.le hh]
  have hs : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal) := by
    have h := (integrable_pmf_iff _ _).mp (row_pow_integrable (p n) (hp n) 3)
    simpa only [ν, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), mul_comm] using h
  have hV : TriangularSecondMomentBound (fun _ => ρ) (variance (p n)) := by
    intro j
    exact ⟨(memLp_centeredRealLaw _ hs).mono_exponent (by norm_num),
      integral_centeredRealLaw_id _ hs, (integral_centeredRealLaw_sq _ hs).le⟩
  let F (ω : ℕ → ℕ) (i : ℕ) := (ω i : ℝ) - μ
  have hF : Measurable F := Measurable.of_eval fun i =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ) - μ)).comp (measurable_pi_apply i)
  have hsub : movingWalkPath (M n) (B n) (L n) ⁻¹' initialExceed c r ⊆
      F ⁻¹' maxExceed d (r / 2 * B n) := by
    rintro ω ⟨t, ht, hex⟩
    let k := ⌊(L n : ℝ) * (t : ℝ)⌋₊
    have hk : k ≤ d := Nat.floor_mono (by nlinarith [mul_le_mul_of_nonneg_left ht hL0.le])
    have hfloor : |(k : ℝ) - (L n : ℝ) * (t : ℝ)| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · linarith [Nat.sub_one_lt_floor ((L n : ℝ) * (t : ℝ))]
      · linarith [Nat.floor_le (mul_nonneg hL0.le t.2.1)]
    let e := ((M n : ℝ) - (L n : ℝ) * μ) / B n
    have he : movingWalkPath (M n) (B n) (L n) ω t =
        partialSum (F ω) k / B n + ((k : ℝ) - (L n : ℝ) * t) * (μ / B n) - e * t := by
      change partialSum (fun i => (ω i : ℝ)) k / B n - (M n : ℝ) / B n * (t : ℝ) = _
      simp only [F, partialSum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, e]
      ring
    have heB : |((k : ℝ) - (L n : ℝ) * t) * (μ / B n) - e * t| ≤ r / 2 := by
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg t.2.1,
        abs_of_nonneg (div_nonneg (stepMean_nonneg _) hn.le)]
      exact (add_le_add (mul_le_of_le_one_left
        (div_nonneg (stepMean_nonneg _) hn.le) hfloor)
        (mul_le_of_le_one_right (abs_nonneg _) t.2.2)).trans hsmall
    have hx : r / 2 < |partialSum (F ω) k| / B n := by
      rw [he, add_sub_assoc] at hex
      have hb := abs_add_le (partialSum (F ω) k / B n)
        (((k : ℝ) - (L n : ℝ) * t) * (μ / B n) - e * t)
      rw [abs_div, abs_of_pos hn] at hb
      linarith
    exact ⟨k, hk, (lt_div_iff₀ hn).mp hx⟩
  have hW := measurableSet_initialExceed (T := 1) (r := r) hc0.le hc1.le
  have hd : (d : ℝ) + 1 ≤ 2 * c * (L n : ℝ) := by
    linarith [Nat.floor_le (mul_nonneg hc0.le hL0.le)]
  have htail := maxTail_le_of_secondMoment hV 0 d (show 0 < r / 2 * B n by positivity)
  have htail' : maxTail ρ d (r / 2 * B n) ≤ q := by
    apply htail.trans
    have hv0 : 0 ≤ variance (p n) := by
      rw [variance_eq (hp n)]
      have hh : (p n : ℝ) < 1 := by exact_mod_cast hp n
      positivity
    calc
      _ ≤ 4 * (2 * c * (L n : ℝ)) * variance (p n) / (r / 2 * B n) ^ 2 := by gcongr
      _ = (32 * c / r ^ 2) * ((L n : ℝ) * variance (p n) / (B n) ^ 2) := by ring
      _ ≤ (32 * c / r ^ 2) * 2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ q := by
        rw [show 32 * c / r ^ 2 * 2 = 64 * c / r ^ 2 by ring]
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
  calc
    _ = (natIidLaw ν : Measure (ℕ → ℕ))
        (movingWalkPath (M n) (B n) (L n) ⁻¹' initialExceed c r) :=
      Measure.map_apply (measurable_movingWalkPath' _ _ _) hW
    _ ≤ (natIidLaw ν : Measure (ℕ → ℕ)) (F ⁻¹' maxExceed d (r / 2 * B n)) :=
      measure_mono hsub
    _ = (iidLaw ρ : Measure (ℕ → ℝ)) (maxExceed d (r / 2 * B n)) := by
      rw [← Measure.map_apply hF (measurableSet_maxExceed _ _), map_natIidLaw_center']
    _ = ENNReal.ofReal (maxTail ρ d (r / 2 * B n)) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal htail'

private theorem zeroDensity_scalar_terminal (p : ℕ → ℝ≥0) (L M : ℕ → ℕ)
    (B : ℕ → ℝ)
    (hp : ∀ n, p n < 1) (hL : Tendsto L atTop atTop) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hmean : Tendsto (fun n => stepMean (rowPMF (p n)) / B n) atTop (𝓝 0))
    (hend : Tendsto (fun n => ((M n : ℝ) - (L n : ℝ) * stepMean (rowPMF (p n))) / B n)
      atTop (𝓝 0))
    (hvar : ∀ᶠ n in atTop, (L n : ℝ) * variance (p n) / (B n) ^ 2 ≤ 2)
    (hllt : UniformRowNormalizerGaussianLLT (fun n => rowPMF (p n)) L
      (fun n => stepMean (rowPMF (p n))) B)
    (hpos : ∀ n, 0 < normalizer (stepWeights (rowPMF (p n))) (L n) (M n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw (rowPMF (p n)) (fun _ => M n) (fun _ => B n) (L n) (hpos n) :
        Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  let a : ℝ≥0 := 1 / 2
  have ha : a ∈ Ioo (0 : ℝ≥0) 1 := by norm_num [a]
  let d := normalDensity 1 0
  have hd : 0 < d := normalDensity_pos one_pos 0
  let C := (1 + 1 / Real.sqrt Real.pi) / (d / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hden := JointBridgeLimitPrefixAux.tendsto_scaled_mass
    (z := fun n => (M n : ℤ)) (k := L) hllt (hL.eventually_gt_atTop 0)
    one_pos (by norm_num : (1 : ℝ) < 2)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr'
      ((hL.eventually_gt_atTop 0).mono fun n hn => (div_self (by exact_mod_cast hn.ne')).symm))
    (by simpa only [Int.cast_natCast] using hend)
  have hres : ∀ᶠ n in atTop, ∀ z : ℤ,
      B n * (sumMeasureZ (rowPMF (p n)) (L n - ⌊(a : ℝ) * (L n : ℝ)⌋₊) {z}).toReal ≤
        1 + 1 / Real.sqrt Real.pi := by
    filter_upwards [hllt (1 / 2) 1 (by norm_num) one_pos, hL.eventually_gt_atTop 0]
      with n hn hLn
    intro z
    let k := L n - ⌊(a : ℝ) * (L n : ℝ)⌋₊
    have hL0 : (0 : ℝ) < L n := by exact_mod_cast hLn
    have hf : (⌊(a : ℝ) * (L n : ℝ)⌋₊ : ℝ) ≤ (1 / 2) * (L n : ℝ) := by
      exact Nat.floor_le (by positivity)
    have hfn : ⌊(a : ℝ) * (L n : ℝ)⌋₊ ≤ L n := by
      exact_mod_cast (show (⌊(a : ℝ) * (L n : ℝ)⌋₊ : ℝ) ≤ (L n : ℝ) by linarith)
    have hk : (1 / 2 : ℝ) * (L n : ℝ) ≤ (k : ℝ) := by
      dsimp [k]
      rw [Nat.cast_sub hfn]
      linarith
    have hk2 : (k : ℝ) ≤ 2 * (L n : ℝ) := by
      have h : (k : ℝ) ≤ L n := by exact_mod_cast Nat.sub_le _ _
      linarith
    have he := (abs_lt.mp (hn k hk hk2 z)).2
    rw [row_sumMeasureZ_if _ (hp n), ← stepWeights_row _ (hp n)]
    have hv : (1 / 2 : ℝ) ≤ (k : ℝ) / L n := (le_div_iff₀ hL0).mpr hk
    have hφ := normalDensity_le (by linarith : 0 ≤ (k : ℝ) / L n)
      (((z : ℝ) - (k : ℝ) * stepMean (rowPMF (p n))) / B n)
    have hπ : Real.sqrt Real.pi ≤ Real.sqrt (2 * Real.pi * ((k : ℝ) / L n)) := by
      apply Real.sqrt_le_sqrt
      linarith [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]
    have hπ' := one_div_le_one_div_of_le (Real.sqrt_pos.mpr Real.pi_pos) hπ
    linarith
  have hbound : ∀ᶠ n in atTop, ∀ x : D (a : ℝ) ℝ,
      movingPrefixDensity (fun _ => rowPMF (p n)) (fun _ => M n) (fun _ => B n) (L n) a x ≤ C :=
    by
      filter_upwards [hden.eventually_const_le (half_lt_self hd), hB, hres] with n hn hb hr x
      simp only [movingPrefixDensity]
      rw [← mul_div_mul_left _ _ hb.ne']
      apply div_le_div₀ (by positivity) (hr _) (half_pos hd)
      simpa only [JointBridgeLimitPrefixAux.signedMass,
        ite_eq_right (not_lt_of_ge (Int.natCast_nonneg (M n))), Int.toNat_natCast,
        row_sumMeasureZ_if _ (hp n), stepWeights_row _ (hp n)] using hn
  obtain ⟨c, hc, hinit⟩ := zeroDensity_initial_window p L M B hp hL hB hmean hend hvar
    (half_pos hε) (show 0 < η / (2 * C) by positivity)
  let δ := min c (a : ℝ) / 2
  have hδ : 0 < δ := half_pos (lt_min hc.1 (by norm_num [a]))
  have hδ' : 2 * δ = min c (a : ℝ) := by dsimp [δ]; ring
  have hδa : 2 * δ ≤ (a : ℝ) := hδ' ▸ min_le_right _ _
  have hδc : 2 * δ ≤ c := hδ' ▸ min_le_left _ _
  have hδ1 : 2 * δ ≤ 1 := hδa.trans (by norm_num [a])
  have hLr : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hdrift : Tendsto (fun n => (M n : ℝ) / ((L n : ℝ) * B n)) atTop (𝓝 0) := by
    have hl := hmean.add (hend.div_atTop hLr)
    rw [add_zero] at hl
    apply hl.congr'
    filter_upwards [hB, hL.eventually_gt_atTop 0] with n hn hLn
    change stepMean (rowPMF (p n)) / B n +
      (((M n : ℝ) - (L n : ℝ) * stepMean (rowPMF (p n))) / B n) / L n = _
    field_simp [hn.ne', show (L n : ℝ) ≠ 0 by exact_mod_cast hLn.ne']
    ring
  refine ⟨δ, ⟨hδ, by linarith⟩, ?_⟩
  filter_upwards [hbound, hinit, hB, hL.eventually_ge_atTop 1,
    (hLr.const_mul_atTop hδ).eventually_ge_atTop 1,
    hdrift.eventually_le_const (half_pos hε)] with n hCn hUn hBn hLn hδn hm
  let ν := rowPMF (p n)
  let θ : ℕ → ℝ := fun _ => 0
  have hθ (j : ℕ) : Summable (fun k : ℕ => Real.exp (θ j * (k : ℝ)) * (ν k).toReal) :=
    by simpa only [θ, zero_mul, Real.exp_zero, one_mul] using summable_pmf_toReal ν
  have hv : movingStepLaw ν θ hθ = fun _ => ν := funext fun j => tiltedStepLaw_zero _ _
  calc
    _ ≤ (movingBridgeLaw ν (fun _ => M n) (fun _ => B n) (L n) (hpos n) :
        Measure (D 1 ℝ)) (initialExceed (2 * δ) (ε / 2)) :=
      movingBridgeLaw_windowExceed_le_initial ν θ _ _ hθ (hpos n) hLn hBn hδ hδ1 hδn hm
    _ ≤ ENNReal.ofReal C * (movingWalkLaw (fun _ => ν) (fun _ => M n) (fun _ => B n) (L n) :
        Measure (D 1 ℝ)) (initialExceed (2 * δ) (ε / 2)) := by
      have h' := movingBridgeLaw_initialExceed_le_of_ne_zero ν θ (fun _ => M n) hθ
        (fun _ => B n) ha (hpos n) hBn.ne'
        (C := C) (c := 2 * δ) (r := ε / 2)
        (by simpa only [hv] using hCn) (by positivity) hδa
      simpa only [hv] using h'
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (η / (2 * C)) := by
      gcongr
      exact (measure_mono (initialExceed_mono hδc)).trans hUn
    _ = ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_mul hC.le]
      congr 1
      field_simp
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)

end BGW.Multitype.TwoType.LongCycleFactorization
