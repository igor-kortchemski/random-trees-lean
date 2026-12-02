/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryDerivativeTailAuxFixedPoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
import BGW.Probability.ExponentialResidual
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Logarithmic coordinates for the critical binary derivative Laplace transform

Implementation helpers for `CriticalBinaryDerivativeTail`. Let `φ` be the Laplace transform of
the critical binary derivative-martingale limit `D`, `ρ = criticalBinaryTilt` and
`λ = criticalBinaryRate = ρ²`. In logarithmic coordinates put `Φ(u) = φ(exp u)` and
`Γ(u) = ∫ Φ(u - ρ z) Exp_λ(dz)`. The exponential changes of variables give
`Γ(u) = ρ exp (-ρ u) ∫_{-∞}^u exp (ρ v) Φ(v) dv` and, from the Laplace fixed point,
`Φ(u) = ρ⁻¹ exp (u / ρ) ∫_u^∞ exp (-v / ρ) Γ(v)² dv`. The fundamental theorem of calculus then
gives the first-order system `Φ' = (Φ - Γ²) / ρ` and `Γ' = ρ (Φ - Γ)`, while differentiation under
the integral sign gives `Φ'(u) = -E[exp u D exp (-exp u D)]`. Moreover `0 ≤ Φ ≤ Γ ≤ 1` and
`Φ, Γ → 1` at `-∞`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace BGW.BranchingRandomWalk

/-- The Laplace transform of the critical binary derivative-martingale limit in logarithmic
coordinates, `Φ(u) = φ(exp u)`. -/
@[expose] def criticalLaplaceLog (u : ℝ) : ℝ := criticalDerivativeLaplace (Real.exp u)

/-- The sibling-clock smoothing `Γ(u) = ∫ Φ(u - ρ z) Exp_λ(dz)` of `criticalLaplaceLog`, where
`ρ = criticalBinaryTilt` and `λ = criticalBinaryRate`. -/
@[expose] def criticalLaplaceSmoothed (u : ℝ) : ℝ :=
  ∫ z, criticalLaplaceLog (u - criticalBinaryTilt * z) ∂expMeasure criticalBinaryRate

local notation "𝐏" => fieldLaw sharedShiftCriticalBinaryLaw
local notation "𝐃" => criticalDerivativeMartingaleLimit
local notation "ρ" => criticalBinaryTilt

private instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private instance : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
  isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))

/-! ## The constants -/

private theorem tilt_pos : 0 < ρ := sharedShiftCriticalTilt_pos (by norm_num)

private theorem rate_pos : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)

/-- The critical binary rate is the square of the critical binary tilt. -/
private theorem criticalBinaryRate_eq_criticalBinaryTilt_sq :
    criticalBinaryRate = criticalBinaryTilt ^ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [criticalBinaryRate_eq, criticalBinaryTilt_eq]
  linear_combination -h

/-- The critical binary tilt solves `ρ² + 2ρ - 1 = 0`. -/
theorem criticalBinaryTilt_sq_add : criticalBinaryTilt ^ 2 + 2 * criticalBinaryTilt - 1 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [criticalBinaryTilt_eq]
  linear_combination h

/-! ## Exponential changes of variables -/

private theorem exponentialPDF_lt_top (r z : ℝ) : exponentialPDF r z < ⊤ := by
  by_cases hz : 0 ≤ z
  · rw [exponentialPDF_of_nonneg hz]
    exact ENNReal.ofReal_lt_top
  · rw [exponentialPDF_of_neg (lt_of_not_ge hz)]
    exact ENNReal.zero_lt_top

private theorem integral_expMeasure_eq {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ z, f z ∂expMeasure r = ∫ z in Ioi 0, r * Real.exp (-(r * z)) * f z := by
  have hd : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  change ∫ z, f z ∂volume.withDensity (exponentialPDF r) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun z => exponentialPDF_lt_top r z) f,
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : 0 ≤ z
  · rw [indicator_of_mem (show z ∈ Ici 0 from hz), exponentialPDF_of_nonneg hz,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · rw [indicator_of_notMem (show z ∉ Ici 0 from hz), exponentialPDF_of_neg (lt_of_not_ge hz),
      ENNReal.toReal_zero, zero_smul]

private theorem setIntegral_Iic_add (g : ℝ → ℝ) (c d : ℝ) :
    ∫ x in Iic c, g (x + d) = ∫ y in Iic (c + d), g y := by
  have A : MeasurableEmbedding fun x : ℝ => x + d :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have h := A.setIntegral_map (μ := volume) g (Iic (c + d))
  have hs : (fun x : ℝ => x + d) ⁻¹' Iic (c + d) = Iic c := by
    ext x
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro hx <;> linarith
  rw [map_add_right_eq_self, hs] at h
  exact h.symm

private theorem setIntegral_Ioi_add (g : ℝ → ℝ) (c d : ℝ) :
    ∫ x in Ioi c, g (x + d) = ∫ y in Ioi (c + d), g y := by
  have A : MeasurableEmbedding fun x : ℝ => x + d :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have h := A.setIntegral_map (μ := volume) g (Ioi (c + d))
  have hs : (fun x : ℝ => x + d) ⁻¹' Ioi (c + d) = Ioi c := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro hx <;> linarith
  rw [map_add_right_eq_self, hs] at h
  exact h.symm

/-- Change of variables `v = u - a z` for an exponential law of rate `r`. -/
private theorem integral_expMeasure_sub_mul {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (u : ℝ)
    (F : ℝ → ℝ) :
    ∫ z, F (u - a * z) ∂expMeasure r =
      r / a * ∫ v in Iic u, Real.exp (r / a * (v - u)) * F v := by
  let G : ℝ → ℝ := fun y => r * Real.exp (-(r / a * y)) * F (u - y)
  let K : ℝ → ℝ := fun v => r * Real.exp (r / a * (v - u)) * F v
  have h₁ : ∫ z in Ioi 0, r * Real.exp (-(r * z)) * F (u - a * z) =
      ∫ z in Ioi 0, G (a * z) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [G]
    congr 3
    field_simp
  have h₂ : ∫ y in Ioi 0, G y = ∫ x in Iic 0, K (x + u) := by
    have h := integral_comp_neg_Iic (0 : ℝ) G
    rw [neg_zero] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, K]
    congr 2
    · ring_nf
    · ring_nf
  have h₃ := integral_comp_mul_left_Ioi G 0 ha
  rw [mul_zero, smul_eq_mul] at h₃
  rw [integral_expMeasure_eq hr, h₁, h₃, h₂, setIntegral_Iic_add K 0 u, zero_add]
  simp only [K, mul_assoc]
  rw [integral_const_mul]
  field_simp

/-- Change of variables `v = u + a e` for an exponential law of rate `r`. -/
private theorem integral_expMeasure_add_mul {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (u : ℝ)
    (F : ℝ → ℝ) :
    ∫ e, F (u + a * e) ∂expMeasure r =
      r / a * ∫ v in Ioi u, Real.exp (-(r / a * (v - u))) * F v := by
  let G : ℝ → ℝ := fun y => r * Real.exp (-(r / a * y)) * F (u + y)
  let K : ℝ → ℝ := fun v => r * Real.exp (-(r / a * (v - u))) * F v
  have h₁ : ∫ e in Ioi 0, r * Real.exp (-(r * e)) * F (u + a * e) =
      ∫ e in Ioi 0, G (a * e) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [G]
    congr 3
    field_simp
  have h₂ : ∫ y in Ioi 0, G y = ∫ x in Ioi 0, K (x + u) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, K]
    congr 2
    · ring_nf
    · ring_nf
  have h₃ := integral_comp_mul_left_Ioi G 0 ha
  rw [mul_zero, smul_eq_mul] at h₃
  rw [integral_expMeasure_eq hr, h₁, h₃, h₂, setIntegral_Ioi_add K 0 u, zero_add]
  simp only [K, mul_assoc]
  rw [integral_const_mul]
  field_simp

/-! ## Elementary properties of `Φ` and `Γ` -/

/-- `Φ` is nonnegative. -/
private theorem criticalLaplaceLog_nonneg (u : ℝ) : 0 ≤ criticalLaplaceLog u :=
  criticalDerivativeLaplace_nonneg _

/-- `Φ` is at most one. -/
private theorem criticalLaplaceLog_le_one (u : ℝ) : criticalLaplaceLog u ≤ 1 :=
  criticalDerivativeLaplace_le_one (Real.exp_pos u).le

/-- `Φ` is continuous. -/
private theorem continuous_criticalLaplaceLog : Continuous criticalLaplaceLog :=
  continuousOn_criticalDerivativeLaplace.comp_continuous Real.continuous_exp
    fun u => (Real.exp_pos u).le

/-- `Φ` is antitone. -/
private theorem antitone_criticalLaplaceLog : Antitone criticalLaplaceLog := fun _ _ h =>
  antitoneOn_criticalDerivativeLaplace (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_le_exp.mpr h)

private theorem integrable_laplaceLog_comp {g : ℝ → ℝ} (hg : Continuous g) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Integrable (fun z => criticalLaplaceLog (g z)) μ := by
  refine Integrable.of_bound (continuous_criticalLaplaceLog.comp hg).aestronglyMeasurable 1
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (criticalLaplaceLog_nonneg _)]
  exact criticalLaplaceLog_le_one _

/-- `Γ` is nonnegative. -/
private theorem criticalLaplaceSmoothed_nonneg (u : ℝ) : 0 ≤ criticalLaplaceSmoothed u :=
  integral_nonneg fun _ => criticalLaplaceLog_nonneg _

/-- `Γ` is at most one. -/
theorem criticalLaplaceSmoothed_le_one (u : ℝ) : criticalLaplaceSmoothed u ≤ 1 := by
  calc criticalLaplaceSmoothed u ≤ ∫ _z, (1 : ℝ) ∂expMeasure criticalBinaryRate :=
        integral_mono (integrable_laplaceLog_comp (by fun_prop) _) (integrable_const 1)
          fun _ => criticalLaplaceLog_le_one _
    _ = 1 := by simp

/-- `Φ ≤ Γ`, since `Φ` is antitone and the sibling clock is nonnegative. -/
private theorem criticalLaplaceLog_le_smoothed (u : ℝ) :
    criticalLaplaceLog u ≤ criticalLaplaceSmoothed u := by
  calc criticalLaplaceLog u = ∫ _z, criticalLaplaceLog u ∂expMeasure criticalBinaryRate := by
        simp
    _ ≤ criticalLaplaceSmoothed u := by
        refine integral_mono_ae (integrable_const _) (integrable_laplaceLog_comp (by fun_prop) _) ?_
        filter_upwards [BGW.Probability.expMeasure_ae_nonneg rate_pos] with z hz
        exact antitone_criticalLaplaceLog (by nlinarith [tilt_pos])

/-- `Φ → 1` at `-∞`. -/
private theorem tendsto_criticalLaplaceLog_atBot : Tendsto criticalLaplaceLog atBot (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := 𝐏) (l := atBot)
    (F := fun u ω => Real.exp (-(Real.exp u * 𝐃 ω))) (f := fun _ => 1) (fun _ => 1)
    (Eventually.of_forall fun u => (Real.measurable_exp.comp (measurable_const.mul
      measurable_criticalDerivativeMartingaleLimit).neg).aestronglyMeasurable)
    (Eventually.of_forall fun u => ae_criticalDerivativeMartingaleLimit_pos.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
        neg_nonpos]
      exact mul_nonneg (Real.exp_pos _).le hω.le)
    (integrable_const 1) (Eventually.of_forall fun ω => by
      have h₀ : Tendsto (fun u => -(Real.exp u * 𝐃 ω)) atBot (𝓝 (-(0 * 𝐃 ω))) :=
        (Real.tendsto_exp_atBot.mul_const _).neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp h₀)
  convert h using 2 <;> first | rfl | simp

/-- `Γ → 1` at `-∞`. -/
theorem tendsto_criticalLaplaceSmoothed_atBot :
    Tendsto criticalLaplaceSmoothed atBot (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_criticalLaplaceLog_atBot tendsto_const_nhds
    criticalLaplaceLog_le_smoothed criticalLaplaceSmoothed_le_one

/-! ## The integral representations -/

private theorem smoothed_eq (u : ℝ) :
    criticalLaplaceSmoothed u =
      ρ * Real.exp (-(ρ * u)) * ∫ v in Iic u, Real.exp (ρ * v) * criticalLaplaceLog v := by
  have hr : criticalBinaryRate / ρ = ρ := by
    rw [criticalBinaryRate_eq_criticalBinaryTilt_sq]
    field_simp [tilt_pos.ne']
  rw [criticalLaplaceSmoothed, integral_expMeasure_sub_mul rate_pos tilt_pos u, hr, mul_assoc,
    ← integral_const_mul (Real.exp (-(ρ * u)))]
  refine congrArg (fun t => ρ * t) (integral_congr_ae (Eventually.of_forall fun v => ?_))
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

private theorem log_eq (u : ℝ) :
    criticalLaplaceLog u = 1 / ρ * Real.exp (1 / ρ * u) *
      ∫ v in Ioi u, Real.exp (-(1 / ρ * v)) * criticalLaplaceSmoothed v ^ 2 := by
  have hfix := criticalDerivativeLaplace_fixedPoint (Real.exp_pos u).le
  have hinner (e : ℝ) : ∫ z, criticalDerivativeLaplace
      (Real.exp u * Real.exp (ρ * (e - z))) ∂expMeasure criticalBinaryRate =
      criticalLaplaceSmoothed (u + ρ * e) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [criticalLaplaceLog]
    rw [← Real.exp_add]
    ring_nf
  simp only [hinner] at hfix
  have hcv := integral_expMeasure_add_mul zero_lt_one tilt_pos u
    (fun v => criticalLaplaceSmoothed v ^ 2)
  rw [criticalLaplaceLog, hfix, hcv, mul_assoc, ← integral_const_mul (Real.exp (1 / ρ * u))]
  refine congrArg (fun t => 1 / ρ * t) (integral_congr_ae (Eventually.of_forall fun v => ?_))
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-! ## The first-order system -/

private theorem integrableOn_Iic_exp_mul_log (w : ℝ) :
    IntegrableOn (fun v => Real.exp (ρ * v) * criticalLaplaceLog v) (Iic w) := by
  refine (integrableOn_exp_mul_Iic tilt_pos w).mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((by fun_prop : Continuous fun v : ℝ => Real.exp (ρ * v)).mul
      continuous_criticalLaplaceLog).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (criticalLaplaceLog_nonneg _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (criticalLaplaceLog_le_one _)

/-- `Γ' = ρ (Φ - Γ)`. -/
theorem hasDerivAt_criticalLaplaceSmoothed (u : ℝ) :
    HasDerivAt criticalLaplaceSmoothed
      (criticalBinaryTilt * (criticalLaplaceLog u - criticalLaplaceSmoothed u)) u := by
  let f : ℝ → ℝ := fun v => Real.exp (ρ * v) * criticalLaplaceLog v
  have hfc : Continuous f :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (ρ * v)).mul continuous_criticalLaplaceLog
  let I : ℝ → ℝ := fun w => ∫ v in Iic w, f v
  have hI : HasDerivAt I (f u) u := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl : IntervalIntegrable f volume u u)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_add (I u)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change I w = I u + ∫ x in u..w, f x
    rw [← intervalIntegral.integral_Iic_sub_Iic (integrableOn_Iic_exp_mul_log u)
      (integrableOn_Iic_exp_mul_log w)]
    ring
  have hE : HasDerivAt (fun w => Real.exp (-(ρ * w))) (Real.exp (-(ρ * u)) * -(ρ * 1)) u :=
    ((hasDerivAt_id' u).const_mul ρ).neg.exp
  have h := (hE.mul hI).const_mul ρ
  have h₂ : HasDerivAt (fun w => ρ * (Real.exp (-(ρ * w)) * I w))
      (ρ * (criticalLaplaceLog u - criticalLaplaceSmoothed u)) u := by
    refine h.congr_deriv ?_
    rw [smoothed_eq]
    simp only [f, I]
    rw [Real.exp_neg]
    field_simp
    ring
  exact h₂.congr_of_eventuallyEq (Eventually.of_forall fun w => by rw [smoothed_eq, mul_assoc])

private theorem integrableOn_Ioi_exp_mul_smoothed (w : ℝ) :
    IntegrableOn (fun v => Real.exp (-(1 / ρ * v)) * criticalLaplaceSmoothed v ^ 2) (Ioi w) := by
  have hc : Continuous criticalLaplaceSmoothed :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_criticalLaplaceSmoothed u).continuousAt
  have hneg : -(1 / ρ) < 0 := by have := tilt_pos; simp only [neg_lt_zero, one_div_pos]; exact this
  refine (integrableOn_exp_mul_Ioi hneg w).mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((by fun_prop : Continuous fun v : ℝ => Real.exp (-(1 / ρ * v))).mul
      (hc.pow 2)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      show -(1 / ρ * v) = -(1 / ρ) * v by ring]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    have h0 := criticalLaplaceSmoothed_nonneg v
    have h1 := criticalLaplaceSmoothed_le_one v
    nlinarith

/-- `Φ' = (Φ - Γ²) / ρ`. -/
theorem hasDerivAt_criticalLaplaceLog (u : ℝ) :
    HasDerivAt criticalLaplaceLog
      ((criticalLaplaceLog u - criticalLaplaceSmoothed u ^ 2) / criticalBinaryTilt) u := by
  have hc : Continuous criticalLaplaceSmoothed :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_criticalLaplaceSmoothed u).continuousAt
  let f : ℝ → ℝ := fun v => Real.exp (-(1 / ρ * v)) * criticalLaplaceSmoothed v ^ 2
  have hfc : Continuous f :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-(1 / ρ * v))).mul (hc.pow 2)
  let J : ℝ → ℝ := fun w => ∫ v in Ioi w, f v
  have hJ : HasDerivAt J (-f u) u := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl : IntervalIntegrable f volume u u)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_sub (J u)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change J w = J u - ∫ x in u..w, f x
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_Ioi_exp_mul_smoothed u)
      (integrableOn_Ioi_exp_mul_smoothed w)]
    ring
  have hE : HasDerivAt (fun w => Real.exp (1 / ρ * w)) (Real.exp (1 / ρ * u) * (1 / ρ * 1)) u :=
    ((hasDerivAt_id' u).const_mul (1 / ρ)).exp
  have h := (hE.mul hJ).const_mul (1 / ρ)
  have h₂ : HasDerivAt (fun w => 1 / ρ * (Real.exp (1 / ρ * w) * J w))
      ((criticalLaplaceLog u - criticalLaplaceSmoothed u ^ 2) / ρ) u := by
    refine h.congr_deriv ?_
    rw [log_eq]
    simp only [f, J]
    have hρ := tilt_pos.ne'
    rw [Real.exp_neg]
    field_simp
    ring
  exact h₂.congr_of_eventuallyEq (Eventually.of_forall fun w => by rw [log_eq, mul_assoc])

/-- Differentiation under the integral sign: `Φ'(u) = -E[exp u D exp (-exp u D)]`. -/
private theorem hasDerivAt_criticalLaplaceLog_integral (u : ℝ) :
    HasDerivAt criticalLaplaceLog
      (-∫ ω, Real.exp u * criticalDerivativeMartingaleLimit ω *
        Real.exp (-(Real.exp u * criticalDerivativeMartingaleLimit ω))
        ∂fieldLaw sharedShiftCriticalBinaryLaw) u := by
  have hmeas (w : ℝ) : AEStronglyMeasurable (fun ω => Real.exp (-(Real.exp w * 𝐃 ω))) 𝐏 :=
    (Real.measurable_exp.comp (measurable_const.mul
      measurable_criticalDerivativeMartingaleLimit).neg).aestronglyMeasurable
  have hint : Integrable (fun ω => Real.exp (-(Real.exp u * 𝐃 ω))) 𝐏 := by
    refine Integrable.of_bound (hmeas u) 1
      (ae_criticalDerivativeMartingaleLimit_pos.mono fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Real.exp_pos _).le hω.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := 𝐏) (x₀ := u)
    (F := fun w ω => Real.exp (-(Real.exp w * 𝐃 ω)))
    (F' := fun w ω => Real.exp (-(Real.exp w * 𝐃 ω)) * -(Real.exp w * 𝐃 ω))
    (bound := fun _ => 1) univ_mem (Eventually.of_forall hmeas) hint
    ((Real.measurable_exp.comp (measurable_const.mul
      measurable_criticalDerivativeMartingaleLimit).neg).mul
      (measurable_const.mul measurable_criticalDerivativeMartingaleLimit).neg).aestronglyMeasurable
    (ae_criticalDerivativeMartingaleLimit_pos.mono fun ω hω w _ => by
      have ht : 0 ≤ Real.exp w * 𝐃 ω := mul_nonneg (Real.exp_pos _).le hω.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_neg,
        abs_of_nonneg ht]
      have h₁ := Real.add_one_le_exp (Real.exp w * 𝐃 ω)
      have h₂ : Real.exp (-(Real.exp w * 𝐃 ω)) * Real.exp (Real.exp w * 𝐃 ω) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(Real.exp w * 𝐃 ω))])
    (integrable_const 1)
    (Eventually.of_forall fun ω w _ => ((Real.hasDerivAt_exp w).mul_const (𝐃 ω)).neg.exp)
  refine h.2.congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  ring

/-- The two expressions for `Φ'` agree: `(Φ - Γ²) / ρ = -E[exp u D exp (-exp u D)]`. -/
theorem criticalLaplaceLog_deriv_eq_integral (u : ℝ) :
    (criticalLaplaceLog u - criticalLaplaceSmoothed u ^ 2) / criticalBinaryTilt =
      -∫ ω, Real.exp u * criticalDerivativeMartingaleLimit ω *
        Real.exp (-(Real.exp u * criticalDerivativeMartingaleLimit ω))
        ∂fieldLaw sharedShiftCriticalBinaryLaw :=
  (hasDerivAt_criticalLaplaceLog u).unique (hasDerivAt_criticalLaplaceLog_integral u)

end BGW.BranchingRandomWalk
