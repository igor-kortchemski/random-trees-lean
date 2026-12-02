/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryDerivativeTail
import BGW.Analysis.RegularVariation.CauchyTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Narrow consumer of the Cauchy tails of the critical binary derivative martingale. It uses both
BRW exports at their given types, rewrites the tail constant with `criticalBinaryTilt_eq` to the
exact value `√2 + 1`, and exercises the generic Tauberian corollary on the Pareto law with density
`y⁻²` on `[1, ∞)`: its second-order Laplace remainder is exactly `1 - exp (-s)`, so the premise
holds with `c = 1`, and the conclusion agrees with the exact tail `x * μ.real (Ioi x) = 1`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

/-! ## The BRW exports -/

example : Tendsto (fun s : ℝ => s * (fieldLaw sharedShiftCriticalBinaryLaw).real
    {ω | s < criticalDerivativeMartingaleLimit ω}) atTop
    (𝓝 (1 / sharedShiftCriticalTilt 2)) :=
  tendsto_mul_criticalDerivativeMartingaleLimit_tail

example : Integrable (fun ω => Real.sqrt (criticalDerivativeMartingaleLimit ω))
    (fieldLaw sharedShiftCriticalBinaryLaw) :=
  integrable_sqrt_criticalDerivativeMartingaleLimit

private theorem one_div_sqrt_two_sub_one : 1 / (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_eq_iff (by linarith)]
  linear_combination -h₂

/-- The tail constant is `√2 + 1`. -/
example : Tendsto (fun s : ℝ => s * (fieldLaw sharedShiftCriticalBinaryLaw).real
    {ω | s < criticalDerivativeMartingaleLimit ω}) atTop (𝓝 (Real.sqrt 2 + 1)) := by
  have h := tendsto_mul_criticalDerivativeMartingaleLimit_tail
  rw [show sharedShiftCriticalTilt 2 = criticalBinaryTilt from rfl, criticalBinaryTilt_eq,
    one_div_sqrt_two_sub_one] at h
  exact h

example : 0 < 1 / sharedShiftCriticalTilt 2 := by
  rw [show sharedShiftCriticalTilt 2 = criticalBinaryTilt from rfl, criticalBinaryTilt_eq,
    one_div_sqrt_two_sub_one]
  positivity

/-! ## The Pareto check of the generic theorem -/

/-- The Pareto law on `[1, ∞)` with Lebesgue density `y⁻²`. -/
private def paretoLaw : Measure ℝ :=
  (volume.restrict (Ici 1)).withDensity fun y => ENNReal.ofReal (1 / y ^ 2)

private theorem measurable_paretoDensity :
    Measurable fun y : ℝ => ENNReal.ofReal (1 / y ^ 2) := by
  fun_prop

private theorem integral_Ioi_one_div_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Ioi a) ∧ ∫ y in Ioi a, 1 / y ^ 2 = 1 / a := by
  have hcont : ContinuousWithinAt (fun y : ℝ => -y⁻¹) (Ici a) a :=
    ((continuousAt_inv₀ ha.ne').neg).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt (fun y : ℝ => -y⁻¹) (1 / x ^ 2) x := fun x hx => by
    have hx : x ≠ 0 := (ha.trans hx).ne'
    exact (hasDerivAt_inv hx).neg.congr_deriv (by rw [neg_neg, one_div])
  have hpos : ∀ x ∈ Ioi a, 0 ≤ 1 / x ^ 2 := fun x _ => by positivity
  have hlim : Tendsto (fun y : ℝ => -y⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]
  simp [one_div]

private theorem paretoLaw_Ioi {x : ℝ} (hx : 1 ≤ x) :
    paretoLaw (Ioi x) = ENNReal.ofReal (1 / x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨hint, hval⟩ := integral_Ioi_one_div_sq hx0
  rw [paretoLaw, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi x ∩ Ici (1 : ℝ) = Ioi x from inter_eq_left.mpr fun y hy => hx.trans (le_of_lt hy),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y => by positivity), hval]

private theorem paretoLaw_univ : paretoLaw univ = 1 := by
  obtain ⟨hint, hval⟩ := integral_Ioi_one_div_sq zero_lt_one
  rw [paretoLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => by positivity),
    hval, div_one, ENNReal.ofReal_one]

private instance : IsProbabilityMeasure paretoLaw := ⟨paretoLaw_univ⟩

private theorem paretoLaw_ae_nonneg : ∀ᵐ y ∂paretoLaw, 0 ≤ y := by
  have h : ∀ᵐ y ∂paretoLaw, y ∈ Ici (1 : ℝ) :=
    (withDensity_absolutelyContinuous (volume.restrict (Ici (1 : ℝ)))
      (fun y => ENNReal.ofReal (1 / y ^ 2))).ae_le (ae_restrict_mem measurableSet_Ici)
  filter_upwards [h] with y hy
  exact zero_le_one.trans hy

/-- The exact Pareto tail: `x * μ.real (Ioi x) = 1` for `x ≥ 1`. -/
private theorem mul_paretoLaw_real_Ioi {x : ℝ} (hx : 1 ≤ x) :
    x * paretoLaw.real (Ioi x) = 1 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [measureReal_def, paretoLaw_Ioi hx, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The second-order Laplace remainder of the Pareto law is exactly `1 - exp (-s)`. -/
private theorem integral_paretoLaw_remainder {s : ℝ} (hs : 0 < s) :
    ∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y)) ∂paretoLaw = 1 - Real.exp (-s) := by
  let G : ℝ → ℝ := fun y => -((1 - Real.exp (-(s * y))) * y⁻¹)
  let G' : ℝ → ℝ := fun y => 1 / y ^ 2 * (1 - Real.exp (-(s * y)) * (1 + s * y))
  have hcont : ContinuousWithinAt G (Ici 1) 1 := by
    have h : ContinuousAt G 1 := by
      simp only [G]
      fun_prop (disch := norm_num)
    exact h.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt G (G' x) x := fun x hx => by
    have hx : x ≠ 0 := (zero_lt_one.trans hx).ne'
    have hE : HasDerivAt (fun y => 1 - Real.exp (-(s * y))) (-(Real.exp (-(s * x)) * -(s * 1))) x :=
      ((hasDerivAt_id' x).const_mul s).neg.exp.const_sub 1
    refine (hE.mul (hasDerivAt_inv hx)).neg.congr_deriv ?_
    simp only [G']
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ G' x := fun x _ => by
    have h₁ := Real.add_one_le_exp (s * x)
    have h₂ : Real.exp (-(s * x)) * Real.exp (s * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h₃ : Real.exp (-(s * x)) * (1 + s * x) ≤ 1 := by
      nlinarith [Real.exp_pos (-(s * x))]
    exact mul_nonneg (by positivity) (by linarith)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h₁ : Tendsto (fun y : ℝ => -(s * y)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hs)
    have h₂ : Tendsto (fun y : ℝ => 1 - Real.exp (-(s * y))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h₁)
    simpa using (h₂.mul (tendsto_inv_atTop_zero :
      Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0))).neg
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim
  have hd : Measurable fun y : ℝ => ENNReal.ofReal (1 / y ^ 2) := measurable_paretoDensity
  rw [paretoLaw, integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ y in Ioi (1 : ℝ), (ENNReal.ofReal (1 / y ^ 2)).toReal •
      (1 - Real.exp (-(s * y)) * (1 + s * y)) = ∫ y in Ioi (1 : ℝ), G' y :=
    integral_congr_ae (Eventually.of_forall fun y => by
      simp only [G', smul_eq_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / y ^ 2)])
  rw [hcongr, hval]
  simp only [G]
  ring_nf

/-- The Laplace premise of the generic theorem holds for the Pareto law with `c = 1`. -/
private theorem tendsto_paretoLaw_remainder :
    Tendsto (fun s : ℝ => (∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y)) ∂paretoLaw) / s)
      (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun s : ℝ => -Real.exp (-s)) 1 0 :=
    ((hasDerivAt_id' (0 : ℝ)).neg.exp).neg.congr_deriv (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hmono := tendsto_nhdsWithin_mono_left (fun s (hs : s ∈ Ioi (0 : ℝ)) =>
    (ne_of_gt hs : s ≠ 0)) hslope
  refine hmono.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [integral_paretoLaw_remainder hs, smul_eq_mul, zero_add, neg_zero, Real.exp_zero]
  field_simp
  ring

/-- The generic Tauberian corollary recovers the exact Pareto tail. -/
example : Tendsto (fun x : ℝ => x * paretoLaw.real (Ioi x)) atTop (𝓝 1) :=
  BGW.Analysis.RegularVariation.tendsto_mul_measureReal_Ioi_of_laplace_remainder
    paretoLaw_ae_nonneg zero_lt_one tendsto_paretoLaw_remainder

example : ∀ x : ℝ, 1 ≤ x → x * paretoLaw.real (Ioi x) = 1 := fun _ hx =>
  mul_paretoLaw_real_Ioi hx

end BGW.BranchingRandomWalk
