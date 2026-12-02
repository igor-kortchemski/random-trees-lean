/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscape
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimates
import BGW.BranchingRandomWalk.CriticalDaryAHZAuxWeights
import BGW.Probability.ExponentialResidual
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Random-start and boundary tails for critical deterministic d-ary litters

These are implementation-local d-ary versions of the critical binary random-start, conditional
boundary and unconditional boundary tail limits of `RandomStartProgenyTail`, together with the
normalization ratio used by the leaf-to-progeny transfer. The fixed-start limit enters each limit
theorem as a hypothesis, which the home module discharges; the domination comes from
`critical_dary_progeny_tail_le`. Elementary measurability and normalization helpers are copied
from the private binary implementation modules named in their docstrings.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryAHZAux

open BGW.LocallyFinite

/-! ## Normalization ratios (copied from `RandomStartProgenyTailAuxConvolution`) -/

private def weight (n : ℕ) : ℝ := n * Real.log n ^ 2

private theorem weight_top : Tendsto weight atTop atTop := by
  apply tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' _ ((hlog.eventually_ge_atTop 1).mono
    fun _ hx => le_self_pow₀ hx (by norm_num : 2 ≠ 0)) hlog

private theorem weight_eventually_pos : ∀ᶠ n in atTop, 0 < weight n :=
  weight_top.eventually_gt_atTop 0

private theorem log_const_mul_equivalent {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ => Real.log (c * n)) ~[atTop] (fun n : ℕ => Real.log n) := by
  have htop : Tendsto (fun n : ℕ => ‖Real.log (n : ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (IsEquivalent.refl (u := fun n : ℕ => Real.log (n : ℝ))
    (l := atTop)).add_const_of_norm_tendsto_atTop htop (c := Real.log c)
  apply h.congr'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.sub_apply]
    rw [Real.log_mul hc.ne' (show (n : ℝ) ≠ 0 by
      exact_mod_cast (Nat.ne_of_gt hn))]
    ring
  · exact EventuallyEq.rfl

private theorem weight_equivalent {q : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hq : (fun n : ℕ => (q n : ℝ)) ~[atTop] (fun n : ℕ => c * n)) :
    Tendsto (fun n : ℕ => weight (q n) / weight n) atTop (𝓝 c) := by
  have hc_top : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hlog := (hq.log hc_top).trans (log_const_mul_equivalent hc)
  have hw := hq.mul (hlog.pow 2)
  have hw' : Tendsto (fun n => weight (q n) / (c * weight n)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one (v := fun n : ℕ => c * weight n) ?_).mp
    · convert hw using 1 <;> ext n <;> simp [weight, mul_assoc]
    · filter_upwards [weight_eventually_pos] with n hn
      positivity
  have hmul := hw'.const_mul c
  have heq : (fun n => c * (weight (q n) / (c * weight n))) =ᶠ[atTop]
      (fun n => weight (q n) / weight n) := by
    filter_upwards [weight_eventually_pos] with n hn
    field_simp [hc.ne', hn.ne']
  simpa only [mul_one] using hmul.congr' heq

private theorem floor_linear_equivalent {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ)) ~[atTop] (fun n : ℕ => c * n) := by
  have htop : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  exact Asymptotics.isEquivalent_nat_floor.comp_tendsto htop

private theorem nat_sub_equivalent (a : ℕ) :
    (fun n : ℕ => ((n - a : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ => 1 - (a : ℝ) / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop (a + 1)] with n hn
  have ha : a ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change 1 - (a : ℝ) / n = ((n - a : ℕ) : ℝ) / n
  rw [Nat.cast_sub ha]
  field_simp

private theorem weight_ratio_sub_div (a K : ℕ) (hK : 0 < K) :
    Tendsto (fun n : ℕ => weight n / weight ((n - a) / K)) atTop (𝓝 (K : ℝ)) := by
  let c : ℝ := 1 / K
  have hc : 0 < c := by dsimp [c]; positivity
  have hsub := nat_sub_equivalent a
  have hq : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ => c * n) := by
    have hfloor : (fun n : ℕ => (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ)) ~[atTop]
        (fun n : ℕ => c * ((n - a : ℕ) : ℝ)) :=
      (floor_linear_equivalent hc).comp_tendsto (tendsto_sub_atTop_nat a)
    have heq : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ)) := by
      filter_upwards with n
      rw [show c * ((n - a : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) / K by dsimp [c]; ring]
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have hfloor' : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) ~[atTop]
        (fun n : ℕ => c * ((n - a : ℕ) : ℝ)) := by
      apply hfloor.congr'
      · filter_upwards [heq] with n hn
        change (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ) - c * ((n - a : ℕ) : ℝ) =
          (((n - a) / K : ℕ) : ℝ) - c * ((n - a : ℕ) : ℝ)
        rw [hn]
      · exact EventuallyEq.rfl
    exact hfloor'.trans ((IsEquivalent.refl (u := fun _ : ℕ => c)).mul hsub)
  have hw := weight_equivalent hc hq
  have hi := hw.inv₀ hc.ne'
  simpa only [c, inv_div, one_div, inv_inv] using hi

private theorem exists_weight_ratio_sub_div_bound (a K : ℕ) (hK : 0 < K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, weight n / weight ((n - a) / K) ≤ D := by
  obtain ⟨D, hD⟩ := (weight_ratio_sub_div a K hK).bddAbove_range
  have hnonneg (n : ℕ) : 0 ≤ weight n / weight ((n - a) / K) := by
    apply div_nonneg <;> dsimp [weight] <;> positivity
  exact ⟨D, (hnonneg 0).trans (hD ⟨0, rfl⟩), fun n => hD ⟨n, rfl⟩⟩

/-- The normalization at `n` divided by the normalization at the leaf threshold `1 + (d - 1) n`
tends to `1 / (d - 1)`. -/
theorem tendsto_criticalDary_normalization_ratio (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => ((n : ℝ) * Real.log n ^ 2) /
        (((1 + (d - 1) * n : ℕ) : ℝ) * Real.log ((1 + (d - 1) * n : ℕ) : ℝ) ^ 2))
      atTop (𝓝 ((d : ℝ) - 1)⁻¹) := by
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq : (fun n : ℕ => ((1 + (d - 1) * n : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ => ((d : ℝ) - 1) * n) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have h0 : Tendsto (fun n : ℕ => (((d : ℝ) - 1) * n)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc).inv_tendsto_atTop
    have hlim : Tendsto (fun n : ℕ => 1 + (((d : ℝ) - 1) * n)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpos : 0 < ((d : ℝ) - 1) * n := mul_pos hc hn0
    have hcast : ((1 + (d - 1) * n : ℕ) : ℝ) = 1 + ((d : ℝ) - 1) * n := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (show 1 ≤ d by omega),
        Nat.cast_one]
    change 1 + (((d : ℝ) - 1) * n)⁻¹ = ((1 + (d - 1) * n : ℕ) : ℝ) / (((d : ℝ) - 1) * n)
    rw [hcast, add_div, div_self hpos.ne', one_div, add_comm]
  have hi := (weight_equivalent hc hq).inv₀ hc.ne'
  refine hi.congr' (Eventually.of_forall fun n => ?_)
  simp only [weight, inv_div]

/-! ## Elementary facts on clocks and gated progenies -/

/-- The critical clock rate is positive on the deterministic d-ary domain. -/
theorem criticalDary_rate_pos (d : ℕ) (hd : 2 ≤ d) : 0 < sharedShiftCriticalRate d :=
  sharedShiftCriticalRate_pos (by
    norm_num
    exact_mod_cast (show 1 < d by omega))

/-- Joint measurability of a strictly gated count in the recovery time, clock and randomness.
Copied from the private `RandomStartProgenyTail.measurable_gated_joint`. -/
private theorem measurable_gated_joint {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ × Ω → ℝ≥0∞} (hN : Measurable N) :
    Measurable (fun p : ℝ × (ℝ × Ω) =>
      if p.2.1 < p.1 then N (p.1 - p.2.1, p.2.2) else 0) := by
  have hR : Measurable (fun p : ℝ × (ℝ × Ω) => p.1) := measurable_fst
  have he : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.1) := measurable_fst.comp measurable_snd
  have hω : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.2) := measurable_snd.comp measurable_snd
  exact Measurable.ite (measurableSet_lt he hR) (hN.comp ((hR.sub he).prodMk hω))
    measurable_const

/-- Joint measurability of a strictly gated progeny count in the recovery time, clock and field.
Copied from the private `RandomStartProgenyTail.measurable_gatedProgeny_joint`. -/
private theorem measurable_gatedProgeny_joint :
    Measurable (fun p : ℝ × (ℝ × ReproductionField) =>
      if p.2.1 < p.1 then totalSurvivingProgeny (p.1 - p.2.1) p.2.2 else 0) :=
  measurable_gated_joint measurable_totalSurvivingProgeny

/-- A strictly gated progeny count is measurable in its clock and field for a fixed recovery
time. Copied from the private `RandomStartProgenyTail.measurable_gatedProgeny`. -/
private theorem measurable_gatedProgeny (x : ℝ) :
    Measurable (fun z : ℝ × ReproductionField =>
      if z.1 < x then totalSurvivingProgeny (x - z.1) z.2 else 0) :=
  measurable_gatedProgeny_joint.comp (measurable_const.prodMk measurable_id)

/-- The d-ary fixed-start tail is measurable in its real start. -/
private theorem measurable_criticalDaryProgenyTailStart (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    Measurable (fun x : ℝ => criticalDaryProgenyTailStart d hd x n) := by
  have hset : MeasurableSet {p : ℝ × ReproductionField |
      (n : ℝ≥0∞) < totalSurvivingProgeny p.1 p.2} :=
    measurableSet_lt measurable_const measurable_totalSurvivingProgeny
  exact (measurable_measure_prodMk_left hset).ennreal_toReal

/-- A set integral over a strictly earlier exponential clock vanishes at a nonpositive recovery
time, by the support of the clock and the strict gate. -/
private theorem setIntegral_Iio_expMeasure_of_nonpos {lam : ℝ} (hlam : 0 < lam) {R : ℝ} (hR : R ≤ 0)
    (f : ℝ → ℝ) : ∫ e in Set.Iio R, f e ∂expMeasure lam = 0 := by
  apply integral_eq_zero_of_ae
  have henonneg : ∀ᵐ e ∂(expMeasure lam).restrict (Set.Iio R), 0 ≤ e :=
    (ae_restrict_iff' measurableSet_Iio).mpr
      ((BGW.Probability.expMeasure_ae_nonneg hlam).mono fun _ he _ => he)
  filter_upwards [ae_restrict_mem measurableSet_Iio, henonneg] with e heR he
  change e < R at heR
  exfalso
  linarith

/-- Under independent clock-field pairs, every exponential infection clock is almost surely
nonnegative. -/
theorem ae_pi_clock_nonneg (d : ℕ) (hd : 2 ≤ d)
    [IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d))] {ι : Type*} [Fintype ι] :
    ∀ᵐ z ∂Measure.pi (fun _ : ι => (expMeasure (sharedShiftCriticalRate d)).prod
      (fieldLaw (sharedShiftCriticalDaryLaw d hd))), ∀ i, 0 ≤ (z i).1 := by
  have hQ : ∀ᵐ z ∂(expMeasure (sharedShiftCriticalRate d)).prod
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)), 0 ≤ z.1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (measurable_const (a := (0 : ℝ))) measurable_fst)).mpr
    filter_upwards [BGW.Probability.expMeasure_ae_nonneg (criticalDary_rate_pos d hd)] with e he
    exact Filter.Eventually.of_forall fun _ => he
  have hi (i : ι) : ∀ᵐ z ∂Measure.pi (fun _ : ι =>
      (expMeasure (sharedShiftCriticalRate d)).prod
        (fieldLaw (sharedShiftCriticalDaryLaw d hd))), 0 ≤ (z i).1 := by
    have h := (Measure.quasiMeasurePreserving_eval (fun _ : ι =>
      (expMeasure (sharedShiftCriticalRate d)).prod
        (fieldLaw (sharedShiftCriticalDaryLaw d hd))) i).ae hQ
    exact h
  exact ae_all_iff.mpr hi

/-- Every unit exponential recovery clock is almost surely nonnegative. Copied from the private
`chaseEscapeRecoveryClockLaw_ae_nonneg` of `ChaseEscape`. -/
theorem recoveryClockLaw_ae_nonneg :
    ∀ᵐ c ∂chaseEscapeRecoveryClockLaw, ∀ u, 0 ≤ c u := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  apply ae_all_iff.mpr
  intro u
  apply (ae_map_iff (measurable_pi_apply u).aemeasurable measurableSet_Ici).1
  rw [chaseEscapeRecoveryClockLaw, Measure.infinitePi_map_eval]
  exact BGW.Probability.expMeasure_ae_nonneg zero_lt_one

/-! ## Gamma integrability -/

/-- The first exponential moment below rate one is Gamma-integrable. -/
theorem integrable_gamma_first_exp (k : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    Integrable (fun R : ℝ => if 0 ≤ R then R * Real.exp (ρ * R) else 0)
      (gammaMeasure (k + 1) 1) := by
  apply Integrable.of_integral_ne_zero
  rw [criticalDary_gamma_integral k hρ]
  have h1 : 0 < 1 - ρ := by linarith
  exact div_ne_zero (by positivity) (pow_ne_zero _ h1.ne')

/-- The majorant `(x + 1) e^{ρ x}` at the nonnegative part of a Gamma variable is integrable
below rate one. -/
theorem integrable_gamma_max_add_one_exp (k : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    Integrable (fun R : ℝ => (max R 0 + 1) * Real.exp (ρ * max R 0))
      (gammaMeasure (k + 1) 1) := by
  have : IsProbabilityMeasure (gammaMeasure ((k : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hg := integrable_gamma_first_exp k hρ
  have hB : Integrable (fun R : ℝ => Real.exp 1 +
      2 * (if 0 ≤ R then R * Real.exp (ρ * R) else 0)) (gammaMeasure (k + 1) 1) :=
    (integrable_const (Real.exp 1)).add (hg.const_mul 2)
  have hcont : Continuous (fun R : ℝ => (max R 0 + 1) * Real.exp (ρ * max R 0)) :=
    ((continuous_id.max continuous_const).add continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)))
  refine hB.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun R => ?_)
  show ‖(max R 0 + 1) * Real.exp (ρ * max R 0)‖ ≤
    Real.exp 1 + 2 * (if 0 ≤ R then R * Real.exp (ρ * R) else 0)
  have he1 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  by_cases hR : 0 ≤ R
  · have hE : 0 ≤ R * Real.exp (ρ * R) := mul_nonneg hR (Real.exp_pos _).le
    have hpos : 0 ≤ (R + 1) * Real.exp (ρ * R) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    rw [max_eq_left hR, ite_eq_left hR, Real.norm_eq_abs, abs_of_nonneg hpos]
    have hsplit : (R + 1) * Real.exp (ρ * R) = R * Real.exp (ρ * R) + Real.exp (ρ * R) := by
      ring
    rw [hsplit]
    by_cases hR1 : 1 ≤ R
    · have : Real.exp (ρ * R) ≤ R * Real.exp (ρ * R) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hR1
      linarith
    · have hR1' : R < 1 := lt_of_not_ge hR1
      have hlt : ρ * R ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hρ.le) hR]
      have : Real.exp (ρ * R) ≤ Real.exp 1 := Real.exp_le_exp.mpr hlt
      linarith
  · have hR' : R ≤ 0 := le_of_not_ge hR
    rw [max_eq_right hR', ite_eq_right hR]
    have h1 : ‖(0 + 1 : ℝ) * Real.exp (ρ * 0)‖ = 1 := by norm_num
    rw [h1]
    linarith

/-! ## One branch: the random-start tail -/

/-- The strictly gated random-start tail under the product clock-field law is the clock average
of fixed-start tails. Copied from `randomStartProgenyTail_eq_prod_tail`. -/
private theorem criticalDary_prod_tail_eq (d : ℕ) (hd : 2 ≤ d)
    [IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d))] (R : ℝ) (n : ℕ) :
    (((expMeasure (sharedShiftCriticalRate d)).prod
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)))
        {z | (n : ℝ≥0∞) < if z.1 < R then
          totalSurvivingProgeny (R - z.1) z.2 else 0}).toReal =
      ∫ e in Set.Iio R, criticalDaryProgenyTailStart d hd (R - e) n
        ∂expMeasure (sharedShiftCriticalRate d) := by
  let S := {z : ℝ × ReproductionField | (n : ℝ≥0∞) < if z.1 < R then
    totalSurvivingProgeny (R - z.1) z.2 else 0}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_gatedProgeny R)
  have hm : Measurable (fun e : ℝ => (fieldLaw (sharedShiftCriticalDaryLaw d hd))
      (Prod.mk e ⁻¹' S)) := measurable_measure_prodMk_left hS
  rw [Measure.prod_apply (μ := expMeasure (sharedShiftCriticalRate d))
      (ν := fieldLaw (sharedShiftCriticalDaryLaw d hd)) hS,
    ← integral_toReal hm.aemeasurable (Measure.ae_measure_lt_top hS (measure_ne_top _ _)),
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with e
  by_cases he : e < R <;>
    simp [criticalDaryProgenyTailStart, S, Set.indicator, he]

/-- The normalized fixed-start tail is dominated by the uniform estimate at any larger start. -/
private theorem criticalDary_normalized_tailStart_le (d : ℕ) (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt d * x) /
          (n * Real.log n ^ 2)))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {n : ℕ} (hn : 2 ≤ n) :
    (n * Real.log n ^ 2) * criticalDaryProgenyTailStart d hd x n ≤
      C * (y + 1) * Real.exp (sharedShiftCriticalTilt d * y) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hnR).ne'
  have hw : 0 < (n : ℝ) * Real.log n ^ 2 :=
    mul_pos (lt_trans zero_lt_one hnR) (pow_pos (Real.log_pos hnR) 2)
  have hρ := criticalDary_tilt_pos d hd
  have hnn : 0 ≤ C * (x + 1) * Real.exp (sharedShiftCriticalTilt d * x) /
      ((n : ℝ) * Real.log n ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.exp_pos _).le) hw.le
  have hP := hbound x hx n hn
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
  rw [ENNReal.toReal_ofReal hnn] at ht
  have ht' := mul_le_mul_of_nonneg_left ht hw.le
  calc (n * Real.log n ^ 2) * criticalDaryProgenyTailStart d hd x n
      ≤ (n * Real.log n ^ 2) * (C * (x + 1) * Real.exp (sharedShiftCriticalTilt d * x) /
          (n * Real.log n ^ 2)) := ht'
    _ = C * (x + 1) * Real.exp (sharedShiftCriticalTilt d * x) := by
        field_simp [hw.ne', hlog]
    _ ≤ C * (y + 1) * Real.exp (sharedShiftCriticalTilt d * y) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) hC.le
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hρ.le)
        · exact (Real.exp_pos _).le
        · exact mul_nonneg hC.le (by linarith)

/-- The normalized random-start tail is bounded by the uniform majorant at its recovery time.
Copied from the private binary `normalized_randomStartProgenyTail_le`. -/
private theorem criticalDary_normalized_randomStart_le (d : ℕ) (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt d * x) /
          (n * Real.log n ^ 2))) {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : 2 ≤ n) :
    (n * Real.log n ^ 2) * ∫ e in Set.Iio R, criticalDaryProgenyTailStart d hd (R - e) n
        ∂expMeasure (sharedShiftCriticalRate d) ≤
      C * (R + 1) * Real.exp (sharedShiftCriticalTilt d * R) := by
  have hlam := criticalDary_rate_pos d hd
  have : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure hlam
  let w : ℝ := n * Real.log n ^ 2
  let B : ℝ → ℝ := fun _ => C * (R + 1) * Real.exp (sharedShiftCriticalTilt d * R)
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hw : 0 < w := mul_pos (lt_trans zero_lt_one hnR) (pow_pos (Real.log_pos hnR) 2)
  have hBnn : 0 ≤ C * (R + 1) * Real.exp (sharedShiftCriticalTilt d * R) :=
    mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.exp_pos _).le
  have hBint : Integrable B (expMeasure (sharedShiftCriticalRate d)) := integrable_const _
  have htail_nonneg (x : ℝ) : 0 ≤ criticalDaryProgenyTailStart d hd x n := by
    unfold criticalDaryProgenyTailStart
    exact ENNReal.toReal_nonneg
  have htail_one (x : ℝ) : criticalDaryProgenyTailStart d hd x n ≤ 1 := by
    unfold criticalDaryProgenyTailStart
    calc
      _ ≤ (fieldLaw (sharedShiftCriticalDaryLaw d hd) Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp
  have htailmeas : AEStronglyMeasurable
      (fun e => w * criticalDaryProgenyTailStart d hd (R - e) n)
      (expMeasure (sharedShiftCriticalRate d)) :=
    (measurable_const.mul ((measurable_criticalDaryProgenyTailStart d hd n).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have htailint : IntegrableOn (fun e => w * criticalDaryProgenyTailStart d hd (R - e) n)
      (Set.Iio R) (expMeasure (sharedShiftCriticalRate d)) := by
    have hwhole : Integrable (fun e => w * criticalDaryProgenyTailStart d hd (R - e) n)
        (expMeasure (sharedShiftCriticalRate d)) := by
      apply Integrable.of_bound htailmeas w
      filter_upwards with e
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (htail_nonneg (R - e)))]
      exact mul_le_of_le_one_right hw.le (htail_one (R - e))
    exact hwhole.integrableOn
  have hle : (∫ e in Set.Iio R, w * criticalDaryProgenyTailStart d hd (R - e) n
      ∂expMeasure (sharedShiftCriticalRate d)) ≤
      ∫ e in Set.Iio R, B e ∂expMeasure (sharedShiftCriticalRate d) := by
    apply setIntegral_mono_on_ae htailint hBint.integrableOn measurableSet_Iio
    filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
    intro heR
    exact criticalDary_normalized_tailStart_le d hd hC hbound (sub_nonneg.mpr (le_of_lt heR))
      (by linarith) hn
  rw [← integral_const_mul]
  change (∫ e in Set.Iio R, w * criticalDaryProgenyTailStart d hd (R - e) n
    ∂expMeasure (sharedShiftCriticalRate d)) ≤ _
  refine hle.trans ((integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun _ => hBnn)) hBint).trans_eq ?_)
  show ∫ _, C * (R + 1) * Real.exp (sharedShiftCriticalTilt d * R)
    ∂expMeasure (sharedShiftCriticalRate d) = _
  simp

/-- Averaging the normalized fixed-start tail over a strictly gated critical clock gives the
normalized random-start limit, by dominated convergence with the uniform estimate. Copied from
`tendsto_randomStartProgenyTail_mul`, with the fixed-start limit as a hypothesis. -/
private theorem tendsto_criticalDary_randomStart_mul (d : ℕ) (hd : 2 ≤ d)
    (hfix : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ =>
      (n * Real.log n ^ 2) * criticalDaryProgenyTailStart d hd x n)
      atTop (𝓝 (criticalDaryFixedStartWeight d x))) (R : ℝ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        ∫ e in Set.Iio R, criticalDaryProgenyTailStart d hd (R - e) n
          ∂expMeasure (sharedShiftCriticalRate d))
      atTop (𝓝 (∫ e in Set.Iio R, criticalDaryFixedStartWeight d (R - e)
          ∂expMeasure (sharedShiftCriticalRate d))) := by
  have hlam := criticalDary_rate_pos d hd
  have : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure hlam
  by_cases hR0 : R ≤ 0
  · simp only [setIntegral_Iio_expMeasure_of_nonpos hlam hR0, mul_zero]
    exact tendsto_const_nhds
  have hR : 0 < R := lt_of_not_ge hR0
  obtain ⟨C, hC, hbound⟩ := critical_dary_progeny_tail_le d hd
  let w : ℕ → ℝ := fun n => n * Real.log n ^ 2
  let B : ℝ → ℝ := fun _ => C * (R + 1) * Real.exp (sharedShiftCriticalTilt d * R)
  have hBnn : 0 ≤ C * (R + 1) * Real.exp (sharedShiftCriticalTilt d * R) :=
    mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.exp_pos _).le
  have hBint : Integrable B (expMeasure (sharedShiftCriticalRate d)) := integrable_const _
  have hlim : Tendsto (fun n => ∫ e,
      (Set.Iio R).indicator (fun e => w n * criticalDaryProgenyTailStart d hd (R - e) n) e
        ∂expMeasure (sharedShiftCriticalRate d)) atTop
      (𝓝 (∫ e, (Set.Iio R).indicator (fun e => criticalDaryFixedStartWeight d (R - e)) e
        ∂expMeasure (sharedShiftCriticalRate d))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards with n
      apply Measurable.aestronglyMeasurable
      apply Measurable.indicator _ measurableSet_Iio
      exact measurable_const.mul ((measurable_criticalDaryProgenyTailStart d hd n).comp
        (measurable_const.sub measurable_id))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
      by_cases heR : e < R
      · have hw : 0 ≤ w n := by
          dsimp only [w]
          positivity
        simp only [Set.indicator, Set.mem_Iio, heR, ite_true]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (by
          unfold criticalDaryProgenyTailStart
          exact ENNReal.toReal_nonneg))]
        exact criticalDary_normalized_tailStart_le d hd hC hbound
          (sub_nonneg.mpr heR.le) (by linarith) hn
      · simp only [Set.indicator, Set.mem_Iio, heR, ite_false, norm_zero]
        exact hBnn
    · exact hBint
    · filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
      by_cases heR : e < R
      · have hlocal := hfix (R - e) (sub_nonneg.mpr heR.le)
        simpa only [Set.indicator, heR, Set.mem_Iio, ite_true] using hlocal
      · simp [Set.indicator, heR]
  have hind (n : ℕ) :
      (Set.Iio R).indicator (fun e => w n * criticalDaryProgenyTailStart d hd (R - e) n) =
        (w n) • (Set.Iio R).indicator (fun e => criticalDaryProgenyTailStart d hd (R - e) n) := by
    funext e
    by_cases heR : e < R <;> simp [Set.indicator, heR, w]
  simp_rw [hind] at hlim
  simp_rw [← integral_indicator measurableSet_Iio, ← integral_const_mul]
  exact hlim

/-! ## Finitely many branches conditional on their recovery vector -/

/-- Conditional on a fixed recovery vector, the normalized tail of a natural offset plus
independent gated d-ary branch progenies tends to the sum of the one-branch random-start limits.
Copied from `tendsto_conditionalBoundaryProgenyTail_mul`, with the fixed-start limit as a
hypothesis. -/
private theorem tendsto_criticalDary_conditional_mul (d : ℕ) (hd : 2 ≤ d)
    [IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d))]
    (hfix : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ =>
      (n * Real.log n ^ 2) * criticalDaryProgenyTailStart d hd x n)
      atTop (𝓝 (criticalDaryFixedStartWeight d x)))
    {ι : Type*} [Fintype ι] (R : ι → ℝ) (a : ℕ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
        (Measure.pi (fun _ : ι =>
            (expMeasure (sharedShiftCriticalRate d)).prod
              (fieldLaw (sharedShiftCriticalDaryLaw d hd)))
          {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
            ∑ i, if (z i).1 < R i then
              totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal)
      atTop (𝓝 (∑ i, ∫ e in Set.Iio (R i), criticalDaryFixedStartWeight d (R i - e)
          ∂expMeasure (sharedShiftCriticalRate d))) := by
  let Q : Measure (ℝ × ReproductionField) :=
    (expMeasure (sharedShiftCriticalRate d)).prod (fieldLaw (sharedShiftCriticalDaryLaw d hd))
  let g : ι → (ℝ × ReproductionField) → ℝ≥0∞ := fun i z =>
    if z.1 < R i then totalSurvivingProgeny (R i - z.1) z.2 else 0
  have hg (i : ι) : Measurable (g i) := measurable_gatedProgeny (R i)
  let μ : ι → Measure ℝ≥0∞ := fun i => Q.map (g i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) := by
    dsimp [μ]
    infer_instance
  have hmapped (i : ι) (n : ℕ) :
      μ i {z | (n : ℝ≥0∞) < z} = Q {z | (n : ℝ≥0∞) < g i z} := by
    dsimp [μ]
    exact Measure.map_apply (μ := Q) (hg i) (measurableSet_lt measurable_const measurable_id)
  have htail (i : ι) : Tendsto (fun n : ℕ =>
      (n * Real.log n ^ 2) * (μ i {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 (∫ e in Set.Iio (R i), criticalDaryFixedStartWeight d (R i - e)
          ∂expMeasure (sharedShiftCriticalRate d))) := by
    have h := tendsto_criticalDary_randomStart_mul d hd hfix (R i)
    simp_rw [← criticalDary_prod_tail_eq d hd (R i)] at h
    apply Tendsto.congr' ?_ h
    filter_upwards with n
    exact congrArg (fun p : ℝ≥0∞ => (n : ℝ) * Real.log n ^ 2 * p.toReal) (hmapped i n).symm
  have hfin (i : ι) : ∀ᵐ z ∂μ i, z ≠ ⊤ := by
    have htop : MeasurableSet {z : ℝ≥0∞ | z ≠ ⊤} :=
      (measurableSet_singleton (⊤ : ℝ≥0∞)).compl
    apply (ae_map_iff (hg i).aemeasurable htop).mpr
    apply (Measure.ae_prod_iff_ae_ae (htop.preimage (hg i))).mpr
    filter_upwards with e
    by_cases he : e < R i
    · simpa only [g, he, ite_true] using
        ae_criticalDaryTotalSurvivingProgeny_ne_top d hd (R i - e)
    · simp [g, he, ENNReal.zero_ne_top]
  have h := tendsto_mul_pi_add_sum_tail μ hfin
    (fun i => ∫ e in Set.Iio (R i), criticalDaryFixedStartWeight d (R i - e)
      ∂expMeasure (sharedShiftCriticalRate d)) htail a
  let G : (ι → ℝ × ReproductionField) → (ι → ℝ≥0∞) := fun z i => g i (z i)
  have hmap : Measure.pi μ = (Measure.pi (fun _ : ι => Q)).map G :=
    (Measure.pi_map_pi (fun i => (hg i).aemeasurable)).symm
  have hmg : Measurable G :=
    measurable_pi_iff.mpr fun i => (hg i).comp (measurable_pi_apply i)
  apply Tendsto.congr' ?_ h
  filter_upwards with n
  let A : Set (ι → ℝ≥0∞) := {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by
    exact (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).const_add _)
  change (n * Real.log n ^ 2) * (Measure.pi μ A).toReal = _
  rw [hmap, Measure.map_apply hmg hA]
  rfl

/-! ## Integration over a joint recovery law -/

/-- Integrating the conditional boundary tail against an arbitrary joint recovery law with
nonnegative support and an integrable majorant gives the integrated sum of random-start limits.
Copied from `tendsto_boundaryRecoveryProgenyTail_mul`, with the fixed-start limit as a hypothesis
and the majorant evaluated at nonnegative parts. The probability instance on `ρ` is kept from
the binary original although the proof does not use it. -/
@[nolint unusedArguments]
theorem tendsto_criticalDary_boundaryRecovery_mul (d : ℕ) (hd : 2 ≤ d)
    [IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d))]
    (hfix : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ =>
      (n * Real.log n ^ 2) * criticalDaryProgenyTailStart d hd x n)
      atTop (𝓝 (criticalDaryFixedStartWeight d x)))
    {ι : Type*} [Fintype ι] (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (a : ℕ)
    (hsupport : ∀ᵐ R ∂ρ, ∀ i, 0 ≤ R i)
    (hmajorant : Integrable (fun R => ∑ i,
      (max (R i) 0 + 1) * Real.exp (sharedShiftCriticalTilt d * max (R i) 0)) ρ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * ∫ R,
        (Measure.pi (fun _ : ι =>
            (expMeasure (sharedShiftCriticalRate d)).prod
              (fieldLaw (sharedShiftCriticalDaryLaw d hd)))
          {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
            ∑ i, if (z i).1 < R i then
              totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal ∂ρ)
      atTop (𝓝 (∫ R, ∑ i, ∫ e in Set.Iio (R i), criticalDaryFixedStartWeight d (R i - e)
          ∂expMeasure (sharedShiftCriticalRate d) ∂ρ)) := by
  classical
  let T : ℕ → (ι → ℝ) → ℝ := fun n R =>
    (Measure.pi (fun _ : ι =>
        (expMeasure (sharedShiftCriticalRate d)).prod
          (fieldLaw (sharedShiftCriticalDaryLaw d hd)))
      {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
        ∑ i, if (z i).1 < R i then
          totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal
  let W : ℝ → ℝ := fun r => ∫ e in Set.Iio r, criticalDaryFixedStartWeight d (r - e)
    ∂expMeasure (sharedShiftCriticalRate d)
  show Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * ∫ R, T n R ∂ρ) atTop
    (𝓝 (∫ R, ∑ i, W (R i) ∂ρ))
  have hmeas (n : ℕ) : Measurable (T n) := by
    let X := (ι → ℝ) × (ι → ℝ × ReproductionField)
    have hg (i : ι) : Measurable (fun p : X =>
        if (p.2 i).1 < p.1 i then
          totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) := by
      have hi : Measurable (fun p : X => (p.1 i, p.2 i)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      exact measurable_gatedProgeny_joint.comp hi
    have hn : Measurable (fun p : X => (a : ℝ≥0∞) + ∑ i,
        if (p.2 i).1 < p.1 i then
          totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) :=
      (Finset.measurable_fun_sum _ fun i _ => hg i).const_add _
    exact (measurable_measure_prodMk_left
      (measurableSet_lt (measurable_const (a := (n : ℝ≥0∞))) hn)).ennreal_toReal
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
      have hlim : Tendsto (fun n : ℕ => ∫ R : ι → ℝ,
          (n * Real.log n ^ 2) * T n R ∂ρ) atTop (𝓝 0) := by
        apply Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
        filter_upwards [eventually_gt_atTop a] with n hn
        symm
        apply integral_eq_zero_of_ae
        filter_upwards with R
        have hn' : ¬n < a := not_lt_of_ge hn.le
        simp [T, hn']
      simpa only [integral_const_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        integral_zero] using hlim
  | inr hnonempty =>
      let K := Fintype.card ι
      have hK : 0 < K := Fintype.card_pos
      obtain ⟨D, hD, hDratio⟩ := exists_weight_ratio_sub_div_bound a K hK
      obtain ⟨C, hC, hbtail⟩ := critical_dary_progeny_tail_le d hd
      let B : (ι → ℝ) → ℝ := fun R => D * C * ∑ i,
        (max (R i) 0 + 1) * Real.exp (sharedShiftCriticalTilt d * max (R i) 0)
      have hBint : Integrable B ρ := hmajorant.const_mul (D * C)
      have hpoint (R : ι → ℝ) : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * T n R)
          atTop (𝓝 (∑ i, W (R i))) :=
        tendsto_criticalDary_conditional_mul d hd hfix R a
      let Q : Measure (ℝ × ReproductionField) :=
        (expMeasure (sharedShiftCriticalRate d)).prod
          (fieldLaw (sharedShiftCriticalDaryLaw d hd))
      let g : (ι → ℝ) → ι → (ℝ × ReproductionField) → ℝ≥0∞ := fun R i z =>
        if z.1 < R i then totalSurvivingProgeny (R i - z.1) z.2 else 0
      have hg (R : ι → ℝ) (i : ι) : Measurable (g R i) := measurable_gatedProgeny (R i)
      let μ : (ι → ℝ) → ι → Measure ℝ≥0∞ := fun R i => Q.map (g R i)
      let _ (R : ι → ℝ) (i : ι) : IsProbabilityMeasure (μ R i) := by
        dsimp [μ]
        infer_instance
      have hbound (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i) {n : ℕ} (hn : a + 2 * K ≤ n) :
          (n * Real.log n ^ 2) * T n R ≤ B R := by
        let q := (n - a) / K
        have hq : 2 ≤ q := by
          dsimp [q]
          apply Nat.le_div_iff_mul_le hK |>.mpr
          omega
        have hwq : 0 < (q : ℝ) * Real.log q ^ 2 := by
          have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
          exact mul_pos (lt_trans zero_lt_one hqR) (pow_pos (Real.log_pos hqR) 2)
        have hlogq : Real.log (q : ℝ) ≠ 0 := by
          have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
          exact (Real.log_pos hqR).ne'
        let G : (ι → ℝ × ReproductionField) → ι → ℝ≥0∞ := fun z i => g R i (z i)
        have hmg : Measurable G := by
          apply measurable_pi_iff.mpr
          intro i
          exact (hg R i).comp (measurable_pi_apply i)
        have hmap : Measure.pi (μ R) = (Measure.pi (fun _ : ι => Q)).map G :=
          (Measure.pi_map_pi (fun i => (hg R i).aemeasurable)).symm
        let A : Set (ι → ℝ≥0∞) := {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}
        have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
        have hcond : T n R = (Measure.pi (μ R) A).toReal := by
          rw [hmap, Measure.map_apply hmg hA]
          rfl
        have hsubset : A ⊆ ⋃ i, {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i} := by
          intro z hz
          change (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i at hz
          have han : (a : ℝ≥0∞) ≤ n := by exact_mod_cast (show a ≤ n by omega)
          have hna : (n : ℝ≥0∞) - (a : ℝ≥0∞) < ∑ i, z i :=
            (ENNReal.sub_lt_iff_lt_right (ENNReal.natCast_ne_top a) han).mpr
              (by simpa only [add_comm] using hz)
          have hKq : (K : ℝ≥0∞) * q ≤ (n : ℝ≥0∞) - a := by
            have hnat : K * q ≤ n - a := by
              dsimp [q]
              simpa [Nat.mul_comm] using Nat.div_mul_le_self (n - a) K
            rw [← ENNReal.natCast_sub]
            exact_mod_cast hnat
          have hlt : (K : ℝ≥0∞) * q < ∑ i, z i := hKq.trans_lt hna
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          by_contra hall
          have hsum : (∑ i, z i) ≤ (K : ℝ≥0∞) * q := by
            calc
              _ ≤ ∑ _i : ι, (q : ℝ≥0∞) :=
                Finset.sum_le_sum (fun i _ => le_of_not_gt fun hi => hall ⟨i, hi⟩)
              _ = (K : ℝ≥0∞) * q := by simp [K]
          exact (not_lt_of_ge hsum) hlt
        have heval (i : ι) :
            (Measure.pi (μ R)) {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i} =
              μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z} := by
          have hproj := measurePreserving_eval (μ R) i
          have hs : MeasurableSet {z : ℝ≥0∞ | (q : ℝ≥0∞) < z} :=
            measurableSet_lt measurable_const measurable_id
          rw [← hproj.map_eq, Measure.map_apply hproj.measurable hs]
          rfl
        have hmeasure : (Measure.pi (μ R)).real A ≤
            ∑ i, (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal := by
          calc
            _ ≤ (Measure.pi (μ R)).real
                (⋃ i, {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i}) :=
              measureReal_mono hsubset
            _ ≤ ∑ i, (Measure.pi (μ R)).real
                {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i} :=
              measureReal_iUnion_fintype_le _
            _ = _ := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [Measure.real]
              rw [heval i]
        have hmarg (i : ι) : (q * Real.log q ^ 2) *
            (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal ≤
            C * (max (R i) 0 + 1) *
              Real.exp (sharedShiftCriticalTilt d * max (R i) 0) := by
          have hb := criticalDary_normalized_randomStart_le d hd hC hbtail (hR i) hq
          rw [← criticalDary_prod_tail_eq d hd (R i) q] at hb
          have hs : MeasurableSet {z : ℝ≥0∞ | (q : ℝ≥0∞) < z} :=
            measurableSet_lt measurable_const measurable_id
          dsimp only [μ]
          rw [Measure.map_apply (hg R i) hs, max_eq_left (hR i)]
          exact hb
        rw [hcond]
        change (n * Real.log n ^ 2) * (Measure.pi (μ R)).real A ≤ B R
        calc
          _ ≤ (n * Real.log n ^ 2) *
              ∑ i, (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal :=
            mul_le_mul_of_nonneg_left hmeasure (by positivity)
          _ = ∑ i, ((n * Real.log n ^ 2) / (q * Real.log q ^ 2)) *
              ((q * Real.log q ^ 2) *
                (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            field_simp [hwq.ne', hlogq]
          _ ≤ ∑ i, D * (C * (max (R i) 0 + 1) *
              Real.exp (sharedShiftCriticalTilt d * max (R i) 0)) := by
            apply Finset.sum_le_sum
            intro i _
            calc
              _ ≤ D * ((q * Real.log q ^ 2) *
                (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                simpa only [weight] using hDratio n
              _ ≤ D * (C * (max (R i) 0 + 1) *
                  Real.exp (sharedShiftCriticalTilt d * max (R i) 0)) :=
                mul_le_mul_of_nonneg_left (hmarg i) hD
          _ = B R := by simp [B, Finset.mul_sum, mul_assoc]
      have hlim := tendsto_integral_filter_of_dominated_convergence B
        (f := fun R => ∑ i, W (R i))
        (F := fun (n : ℕ) R => (n * Real.log n ^ 2) * T n R)
        (μ := ρ) (l := atTop) ?_ ?_ hBint ?_
      · simpa only [← integral_const_mul] using hlim
      · filter_upwards with n
        exact (measurable_const.mul (hmeas n)).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (a + 2 * K)] with n hn
        filter_upwards [hsupport] with R hR
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (show 0 ≤ T n R from ENNReal.toReal_nonneg))]
        exact hbound R hR hn
      · filter_upwards with R
        exact hpoint R

end BGW.BranchingRandomWalk.CriticalDaryAHZAux
