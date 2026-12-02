/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeTailAuxFixedPoint
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
public import Mathlib.Analysis.Calculus.Deriv.Basic
import BGW.Probability.ExponentialResidual
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Logarithmic coordinates for the critical `d`-ary derivative Laplace transform

Implementation helpers for `CriticalDaryDerivativeTail`. Let `φ` be the Laplace transform of
the critical `d`-ary derivative-martingale limit `D`, `ρ = sharedShiftCriticalTilt d` and
`λ = sharedShiftCriticalRate d`, with `(d - 1) λ = ρ²`. In logarithmic coordinates put
`Φ(u) = φ(exp u)` and `Γ(u) = ∫ Φ(u - ρ z) Exp_λ(dz)`. The exponential changes of variables
give `Γ(u) = (ρ / (d - 1)) exp (-(ρ / (d - 1)) u) ∫_{-∞}^u exp ((ρ / (d - 1)) v) Φ(v) dv`
and, from the Laplace fixed point,
`Φ(u) = ρ⁻¹ exp (u / ρ) ∫_u^∞ exp (-v / ρ) Γ(v)^d dv`.
The fundamental theorem of calculus then gives the first-order system
`Φ' = (Φ - Γ^d) / ρ` and `Γ' = (ρ / (d - 1)) (Φ - Γ)`,
while differentiation under
the integral sign gives `Φ'(u) = -E[exp u D exp (-exp u D)]`. Moreover `0 ≤ Φ ≤ Γ ≤ 1` and
`Φ, Γ → 1` at `-∞`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace BGW.BranchingRandomWalk

variable (d : ℕ) (hd : 2 ≤ d)

/-- The Laplace transform in logarithmic coordinates, `Φ(u) = φ(exp u)`. -/
@[expose] def criticalDaryLaplaceLog (d : ℕ) (hd : 2 ≤ d) (u : ℝ) : ℝ :=
  criticalDaryDerivativeLaplace d hd (Real.exp u)

/-- The sibling-clock smoothing `Γ(u) = ∫ Φ(u-ρ*z) Exp_λ(dz)`. -/
def criticalDaryLaplaceSmoothed (d : ℕ) (hd : 2 ≤ d) (u : ℝ) : ℝ :=
  ∫ z, criticalDaryLaplaceLog d hd (u - sharedShiftCriticalTilt d * z)
    ∂expMeasure (sharedShiftCriticalRate d)

local notation "𝐏" => fieldLaw (sharedShiftCriticalDaryLaw d hd)
local notation "𝐃" => criticalDaryDerivativeMartingaleLimit d hd
local notation "ρ" => sharedShiftCriticalTilt d

private instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem expRate_probability (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
  isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos
    (CriticalDaryProgenyEstimatesAux.one_lt_toReal_natCast hd))

/-! ## The constants -/

private theorem tilt_pos (hd : 2 ≤ d) : 0 < ρ :=
  sharedShiftCriticalTilt_pos (CriticalDaryProgenyEstimatesAux.one_lt_toReal_natCast hd)

private theorem rate_pos (hd : 2 ≤ d) : 0 < sharedShiftCriticalRate d :=
  sharedShiftCriticalRate_pos (CriticalDaryProgenyEstimatesAux.one_lt_toReal_natCast hd)

private theorem criticalDaryRate_div_tilt (hd : 2 ≤ d) :
    sharedShiftCriticalRate d / sharedShiftCriticalTilt d =
      sharedShiftCriticalTilt d / ((d : ℝ) - 1) := by
  have hρ : 0 < sharedShiftCriticalTilt d :=
    sharedShiftCriticalTilt_pos (CriticalDaryProgenyEstimatesAux.one_lt_toReal_natCast hd)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd' : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  have h := criticalDary_rate_mul_sub_one_eq_tilt_sq d
  field_simp [hρ.ne', hd1.ne']
  nlinarith

private theorem criticalDaryTilt_quadratic :
    sharedShiftCriticalTilt d ^ 2 + 2 * ((d : ℝ) - 1) * sharedShiftCriticalTilt d -
      ((d : ℝ) - 1) = 0 := criticalDary_tilt_quadratic d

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
private theorem criticalDaryLaplaceLog_nonneg (u : ℝ) : 0 ≤ criticalDaryLaplaceLog d hd u :=
  criticalDaryDerivativeLaplace_nonneg d hd _

/-- `Φ` is at most one. -/
private theorem criticalDaryLaplaceLog_le_one (u : ℝ) : criticalDaryLaplaceLog d hd u ≤ 1 :=
  criticalDaryDerivativeLaplace_le_one d hd (Real.exp_pos u).le

/-- `Φ` is continuous. -/
private theorem continuous_criticalDaryLaplaceLog : Continuous (criticalDaryLaplaceLog d hd) :=
  (continuousOn_criticalDaryDerivativeLaplace d hd).comp_continuous Real.continuous_exp
    fun u => (Real.exp_pos u).le

/-- `Φ` is antitone. -/
private theorem antitone_criticalDaryLaplaceLog :
    Antitone (criticalDaryLaplaceLog d hd) := fun _ _ h =>
  antitoneOn_criticalDaryDerivativeLaplace d hd (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_le_exp.mpr h)

private theorem integrable_laplaceLog_comp {g : ℝ → ℝ} (hg : Continuous g) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Integrable (fun z => criticalDaryLaplaceLog d hd (g z)) μ := by
  refine Integrable.of_bound
    (((continuous_criticalDaryLaplaceLog d hd)).comp hg).aestronglyMeasurable 1
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (criticalDaryLaplaceLog_nonneg d hd _)]
  exact criticalDaryLaplaceLog_le_one d hd _

/-- `Γ` is nonnegative. -/
private theorem criticalDaryLaplaceSmoothed_nonneg (u : ℝ) :
    0 ≤ criticalDaryLaplaceSmoothed d hd u :=
  integral_nonneg fun _ => criticalDaryLaplaceLog_nonneg d hd _

/-- `Γ` is at most one. -/
theorem criticalDaryLaplaceSmoothed_le_one (u : ℝ) :
    criticalDaryLaplaceSmoothed d hd u ≤ 1 := by
  let _ := expRate_probability d hd
  calc criticalDaryLaplaceSmoothed d hd u ≤
      ∫ _z, (1 : ℝ) ∂expMeasure (sharedShiftCriticalRate d) :=
        integral_mono (integrable_laplaceLog_comp d hd (by fun_prop) _) (integrable_const 1)
          fun _ => criticalDaryLaplaceLog_le_one d hd _
    _ = 1 := by simp

/-- `Φ ≤ Γ`, since `Φ` is antitone and the sibling clock is nonnegative. -/
private theorem criticalDaryLaplaceLog_le_smoothed (u : ℝ) :
    criticalDaryLaplaceLog d hd u ≤ criticalDaryLaplaceSmoothed d hd u := by
  let _ := expRate_probability d hd
  calc criticalDaryLaplaceLog d hd u =
      ∫ _z, criticalDaryLaplaceLog d hd u ∂expMeasure (sharedShiftCriticalRate d) := by
        simp
    _ ≤ criticalDaryLaplaceSmoothed d hd u := by
        refine integral_mono_ae (integrable_const _)
          (integrable_laplaceLog_comp d hd (by fun_prop) _) ?_
        filter_upwards [BGW.Probability.expMeasure_ae_nonneg (rate_pos d hd)] with z hz
        exact antitone_criticalDaryLaplaceLog d hd (by nlinarith [tilt_pos d hd])

/-- `Φ → 1` at `-∞`. -/
private theorem tendsto_criticalDaryLaplaceLog_atBot :
    Tendsto (criticalDaryLaplaceLog d hd) atBot (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := 𝐏) (l := atBot)
    (F := fun u ω => Real.exp (-(Real.exp u * 𝐃 ω))) (f := fun _ => 1) (fun _ => 1)
    (Eventually.of_forall fun u => (Real.measurable_exp.comp (measurable_const.mul
      (measurable_criticalDaryDerivativeMartingaleLimit d hd)).neg).aestronglyMeasurable)
    (Eventually.of_forall fun u =>
      (ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
        neg_nonpos]
      exact mul_nonneg (Real.exp_pos _).le hω.le)
    (integrable_const 1) (Eventually.of_forall fun ω => by
      have h₀ : Tendsto (fun u => -(Real.exp u * 𝐃 ω)) atBot (𝓝 (-(0 * 𝐃 ω))) :=
        (Real.tendsto_exp_atBot.mul_const _).neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp h₀)
  convert h using 2 <;> first | rfl | simp

/-- `Γ → 1` at `-∞`. -/
theorem tendsto_criticalDaryLaplaceSmoothed_atBot :
    Tendsto (criticalDaryLaplaceSmoothed d hd) atBot (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_criticalDaryLaplaceLog_atBot d hd)
    tendsto_const_nhds (criticalDaryLaplaceLog_le_smoothed d hd)
    (criticalDaryLaplaceSmoothed_le_one d hd)

/-! ## The integral representations -/

private theorem smoothed_eq (u : ℝ) :
    criticalDaryLaplaceSmoothed d hd u =
      (ρ / ((d : ℝ) - 1)) * Real.exp (-((ρ / ((d : ℝ) - 1)) * u)) *
        ∫ v in Iic u, Real.exp ((ρ / ((d : ℝ) - 1)) * v) * criticalDaryLaplaceLog d hd v := by
  have hr := criticalDaryRate_div_tilt d hd
  rw [criticalDaryLaplaceSmoothed,
    integral_expMeasure_sub_mul (rate_pos d hd) (tilt_pos d hd) u, hr, mul_assoc,
    ← integral_const_mul (Real.exp (-((ρ / ((d : ℝ) - 1)) * u)))]
  refine congrArg (fun t => (ρ / ((d : ℝ) - 1)) * t)
    (integral_congr_ae (Eventually.of_forall fun v => ?_))
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

private theorem log_eq (u : ℝ) :
    criticalDaryLaplaceLog d hd u = 1 / ρ * Real.exp (1 / ρ * u) *
      ∫ v in Ioi u, Real.exp (-(1 / ρ * v)) * criticalDaryLaplaceSmoothed d hd v ^ d := by
  have hfix := criticalDaryDerivativeLaplace_fixedPoint d hd (Real.exp_pos u).le
  have hinner (e : ℝ) : ∫ z, criticalDaryDerivativeLaplace d hd
      (Real.exp u * Real.exp (ρ * (e - z))) ∂expMeasure (sharedShiftCriticalRate d) =
      criticalDaryLaplaceSmoothed d hd (u + ρ * e) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [criticalDaryLaplaceLog]
    rw [← Real.exp_add]
    ring_nf
  simp only [hinner] at hfix
  have hcv := integral_expMeasure_add_mul zero_lt_one (tilt_pos d hd) u
    (fun v => criticalDaryLaplaceSmoothed d hd v ^ d)
  rw [criticalDaryLaplaceLog, hfix, hcv, mul_assoc, ← integral_const_mul (Real.exp (1 / ρ * u))]
  refine congrArg (fun t => 1 / ρ * t) (integral_congr_ae (Eventually.of_forall fun v => ?_))
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-! ## The first-order system -/

private theorem integrableOn_Iic_exp_mul_log (w : ℝ) :
    IntegrableOn (fun v => Real.exp ((ρ / ((d : ℝ) - 1)) * v) *
      criticalDaryLaplaceLog d hd v) (Iic w) := by
  have hα : 0 < ρ / ((d : ℝ) - 1) := by
    have hd' : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    exact div_pos (tilt_pos d hd) (by linarith)
  refine (integrableOn_exp_mul_Iic hα w).mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((by fun_prop : Continuous fun v : ℝ => Real.exp ((ρ / ((d : ℝ) - 1)) * v)).mul
      (continuous_criticalDaryLaplaceLog d hd)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (criticalDaryLaplaceLog_nonneg d hd _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (criticalDaryLaplaceLog_le_one d hd _)

/-- The second log-coordinate equation, `Γ' = (ρ/(d-1))*(Φ-Γ)`. -/
theorem hasDerivAt_criticalDaryLaplaceSmoothed (d : ℕ) (hd : 2 ≤ d) (u : ℝ) :
    HasDerivAt (criticalDaryLaplaceSmoothed d hd)
      ((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) *
        (criticalDaryLaplaceLog d hd u - criticalDaryLaplaceSmoothed d hd u)) u := by
  let f : ℝ → ℝ := fun v => Real.exp ((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) * v) *
    criticalDaryLaplaceLog d hd v
  have hfc : Continuous f :=
    (by fun_prop :
      Continuous fun v : ℝ => Real.exp ((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) * v)).mul
      (continuous_criticalDaryLaplaceLog d hd)
  let I : ℝ → ℝ := fun w => ∫ v in Iic w, f v
  have hI : HasDerivAt I (f u) u := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl : IntervalIntegrable f volume u u)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_add (I u)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change I w = I u + ∫ x in u..w, f x
    rw [← intervalIntegral.integral_Iic_sub_Iic (integrableOn_Iic_exp_mul_log d hd u)
      (integrableOn_Iic_exp_mul_log d hd w)]
    ring
  have hE : HasDerivAt (fun w => Real.exp (-((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) * w)))
      (Real.exp (-((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) * u)) *
        -((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) * 1)) u :=
    ((hasDerivAt_id' u).const_mul (sharedShiftCriticalTilt d / ((d : ℝ) - 1))).neg.exp
  have h := (hE.mul hI).const_mul (sharedShiftCriticalTilt d / ((d : ℝ) - 1))
  have h₂ : HasDerivAt (fun w => (sharedShiftCriticalTilt d / ((d : ℝ) - 1)) *
    (Real.exp (-((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) * w)) * I w))
      ((sharedShiftCriticalTilt d / ((d : ℝ) - 1)) *
        (criticalDaryLaplaceLog d hd u - criticalDaryLaplaceSmoothed d hd u)) u := by
    refine h.congr_deriv ?_
    rw [smoothed_eq]
    simp only [f, I]
    rw [Real.exp_neg]
    have hd' : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have hm : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [(tilt_pos d hd).ne', hm]
    ring
  exact h₂.congr_of_eventuallyEq (Eventually.of_forall fun w => by rw [smoothed_eq, mul_assoc])

private theorem integrableOn_Ioi_exp_mul_smoothed (w : ℝ) :
    IntegrableOn (fun v => Real.exp (-(1 / ρ * v)) *
      criticalDaryLaplaceSmoothed d hd v ^ d) (Ioi w) := by
  have hc : Continuous (criticalDaryLaplaceSmoothed d hd) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_criticalDaryLaplaceSmoothed d hd u).continuousAt
  have hneg : -(1 / ρ) < 0 := by
    have h := tilt_pos d hd
    simp only [neg_lt_zero, one_div_pos]
    exact h
  refine (integrableOn_exp_mul_Ioi hneg w).mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((by fun_prop : Continuous fun v : ℝ => Real.exp (-(1 / ρ * v))).mul
      (hc.pow d)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (criticalDaryLaplaceSmoothed_nonneg d hd _) _)),
      show -(1 / ρ * v) = -(1 / ρ) * v by ring]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    have h0 := criticalDaryLaplaceSmoothed_nonneg d hd v
    have h1 := criticalDaryLaplaceSmoothed_le_one d hd v
    exact pow_le_one₀ h0 h1

/-- The first log-coordinate equation, `Φ' = (Φ-Γ^d)/ρ`. -/
theorem hasDerivAt_criticalDaryLaplaceLog (d : ℕ) (hd : 2 ≤ d) (u : ℝ) :
    HasDerivAt (criticalDaryLaplaceLog d hd)
      ((criticalDaryLaplaceLog d hd u - criticalDaryLaplaceSmoothed d hd u ^ d) /
        sharedShiftCriticalTilt d) u := by
  have hc : Continuous (criticalDaryLaplaceSmoothed d hd) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_criticalDaryLaplaceSmoothed d hd u).continuousAt
  let f : ℝ → ℝ := fun v => Real.exp (-(1 / sharedShiftCriticalTilt d * v)) *
    criticalDaryLaplaceSmoothed d hd v ^ d
  have hfc : Continuous f :=
    (by fun_prop :
      Continuous fun v : ℝ => Real.exp (-(1 / sharedShiftCriticalTilt d * v))).mul (hc.pow d)
  let J : ℝ → ℝ := fun w => ∫ v in Ioi w, f v
  have hJ : HasDerivAt J (-f u) u := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl : IntervalIntegrable f volume u u)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_sub (J u)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change J w = J u - ∫ x in u..w, f x
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_Ioi_exp_mul_smoothed d hd u)
      (integrableOn_Ioi_exp_mul_smoothed d hd w)]
    ring
  have hE : HasDerivAt (fun w => Real.exp (1 / sharedShiftCriticalTilt d * w))
      (Real.exp (1 / sharedShiftCriticalTilt d * u) * (1 / sharedShiftCriticalTilt d * 1)) u :=
    ((hasDerivAt_id' u).const_mul (1 / sharedShiftCriticalTilt d)).exp
  have h := (hE.mul hJ).const_mul (1 / sharedShiftCriticalTilt d)
  have h₂ : HasDerivAt (fun w => 1 / sharedShiftCriticalTilt d *
      (Real.exp (1 / sharedShiftCriticalTilt d * w) * J w))
      ((criticalDaryLaplaceLog d hd u - criticalDaryLaplaceSmoothed d hd u ^ d) /
        sharedShiftCriticalTilt d) u := by
    refine h.congr_deriv ?_
    rw [log_eq]
    simp only [f, J]
    have hρ := (tilt_pos d hd).ne'
    rw [Real.exp_neg]
    field_simp [hρ]
    ring
  exact h₂.congr_of_eventuallyEq (Eventually.of_forall fun w => by rw [log_eq, mul_assoc])

/-- Differentiation under the integral sign: `Φ'(u) = -E[exp u D exp (-exp u D)]`. -/
private theorem hasDerivAt_criticalDaryLaplaceLog_integral (u : ℝ) :
    HasDerivAt (criticalDaryLaplaceLog d hd)
      (-∫ ω, Real.exp u * criticalDaryDerivativeMartingaleLimit d hd ω *
        Real.exp (-(Real.exp u * criticalDaryDerivativeMartingaleLimit d hd ω))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) u := by
  have hmeas (w : ℝ) : AEStronglyMeasurable (fun ω => Real.exp (-(Real.exp w * 𝐃 ω))) 𝐏 :=
    (Real.measurable_exp.comp (measurable_const.mul
      (measurable_criticalDaryDerivativeMartingaleLimit d hd)).neg).aestronglyMeasurable
  have hint : Integrable (fun ω => Real.exp (-(Real.exp u * 𝐃 ω))) 𝐏 := by
    refine Integrable.of_bound (hmeas u) 1
      ((ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Real.exp_pos _).le hω.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := 𝐏) (x₀ := u)
    (F := fun w ω => Real.exp (-(Real.exp w * 𝐃 ω)))
    (F' := fun w ω => Real.exp (-(Real.exp w * 𝐃 ω)) * -(Real.exp w * 𝐃 ω))
    (bound := fun _ => 1) univ_mem (Eventually.of_forall hmeas) hint
    ((Real.measurable_exp.comp (measurable_const.mul
      (measurable_criticalDaryDerivativeMartingaleLimit d hd)).neg).mul
      (measurable_const.mul
        (measurable_criticalDaryDerivativeMartingaleLimit d hd)).neg).aestronglyMeasurable
    ((ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun ω hω w _ => by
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

/-- The two expressions for `Φ'` agree: `(Φ - Γ^d) / ρ = -E[exp u D exp (-exp u D)]`. -/
theorem criticalDaryLaplaceLog_deriv_eq_integral (u : ℝ) :
    (criticalDaryLaplaceLog d hd u - criticalDaryLaplaceSmoothed d hd u ^ d) /
      sharedShiftCriticalTilt d =
      -∫ ω, Real.exp u * criticalDaryDerivativeMartingaleLimit d hd ω *
        Real.exp (-(Real.exp u * criticalDaryDerivativeMartingaleLimit d hd ω))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) :=
  (hasDerivAt_criticalDaryLaplaceLog d hd u).unique
    (hasDerivAt_criticalDaryLaplaceLog_integral d hd u)

end BGW.BranchingRandomWalk
