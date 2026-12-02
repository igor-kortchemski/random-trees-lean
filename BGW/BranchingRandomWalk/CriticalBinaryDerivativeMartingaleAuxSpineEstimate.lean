/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxBK
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A potential for the killed critical spine walk

An exponential test function with a constant boundary correction has an explicit drift under
the killed double-exponential walk. This controls the total cost of branching along the spine.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk

private theorem criticalBinaryDerivative_laplace_right {c b d x : ℝ} (hb : b < c) (hx : 0 ≤ x) :
    IntegrableOn (fun z => d * Real.exp (-c * |z|) * Real.exp (b * z)) (Set.Ici x) ∧
    (∫ z in Set.Ici x, d * Real.exp (-c * |z|) * Real.exp (b * z)) =
      d / (c - b) * Real.exp ((b - c) * x) := by
  have heq (z : ℝ) (hz : z ∈ Set.Ici x) :
      d * Real.exp (-c * |z|) * Real.exp (b * z) = d * Real.exp ((b - c) * z) := by
    rw [abs_of_nonneg (hx.trans hz), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi := (integrableOn_exp_mul_Ioi (sub_neg.mpr hb) x).const_mul d
  have hi' : IntegrableOn (fun z => d * Real.exp ((b - c) * z)) (Set.Ici x) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hi
  refine ⟨hi'.congr_fun (fun z hz => (heq z hz).symm) measurableSet_Ici, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ici heq, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hb)]
  rw [show b - c = -(c - b) by ring]
  simp only [neg_mul, div_neg]
  ring

private theorem criticalBinaryDerivative_laplace_left {c b d : ℝ} (hb : 0 < c + b) :
    IntegrableOn (fun z => d * Real.exp (-c * |z|) * Real.exp (b * z)) (Set.Iic 0) ∧
    (∫ z in Set.Iic 0, d * Real.exp (-c * |z|) * Real.exp (b * z)) = d / (c + b) := by
  have heq (z : ℝ) (hz : z ∈ Set.Iic (0 : ℝ)) :
      d * Real.exp (-c * |z|) * Real.exp (b * z) = d * Real.exp ((c + b) * z) := by
    rw [abs_of_nonpos hz, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi : IntegrableOn (fun z => d * Real.exp ((c + b) * z)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic hb 0).const_mul d
  refine ⟨hi.congr_fun
    (fun z hz => (heq z hz).symm) measurableSet_Iic, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul,
    integral_exp_mul_Iic hb, mul_zero, Real.exp_zero]
  ring

private theorem criticalBinaryDerivative_laplace_right_law {ν : Measure ℝ} {c b d x : ℝ} (hd : 0 ≤ d)
    (hν : ν = volume.withDensity (fun z => ENNReal.ofReal (d * Real.exp (-c * |z|))))
    (hb : b < c) (hx : 0 ≤ x) :
    (∫ z in Set.Ici x, Real.exp (b * z) ∂ν) = d / (c - b) * Real.exp ((b - c) * x) := by
  rw [hν, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ici]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hd (Real.exp_pos _).le), smul_eq_mul] using
    (criticalBinaryDerivative_laplace_right (d := d) hb hx).2

private theorem criticalBinaryDerivative_laplace_mgf {ν : Measure ℝ} {c b d : ℝ} (hd : 0 ≤ d)
    (hν : ν = volume.withDensity (fun z => ENNReal.ofReal (d * Real.exp (-c * |z|))))
    (hb : b < c) (hb' : 0 < c + b) :
    Integrable (fun z => Real.exp (b * z)) ν ∧
    (∫ z, Real.exp (b * z) ∂ν) = d / (c - b) + d / (c + b) := by
  have hL := criticalBinaryDerivative_laplace_left (d := d) hb'
  have hR := criticalBinaryDerivative_laplace_right (d := d) hb (x := 0) le_rfl
  have hi : Integrable (fun z => d * Real.exp (-c * |z|) * Real.exp (b * z)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hL.1.union hR.1
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hi
  have hsum : (∫ z, d * Real.exp (-c * |z|) * Real.exp (b * z)) =
      d / (c - b) + d / (c + b) := by
    rw [← hsplit, Set.compl_Iic, ← integral_Ici_eq_integral_Ioi, hL.2, hR.2]
    simp [add_comm]
  have hpdf : Measurable (fun z : ℝ => ENNReal.ofReal (d * Real.exp (-c * |z|))) := by
    fun_prop
  rw [hν]
  constructor
  · apply (integrable_withDensity_iff hpdf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hd (Real.exp_pos _).le), mul_comm] using hi
  · rw [integral_withDensity_eq_integral_toReal_smul hpdf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hd (Real.exp_pos _).le), smul_eq_mul] using hsum

/-- Boundary-corrected exponential for a double-exponential walk of rate `c`, killed at zero. -/
private def criticalBinaryDerivativeSpinePotential (c b x : ℝ) : ℝ :=
  if 0 < x then c / (c - b) - Real.exp (-b * x) else 0

private theorem criticalBinaryDerivative_spinePotential_nonneg {c b : ℝ} (hb : 0 ≤ b) (hbc : b < c) (x : ℝ) :
    0 ≤ criticalBinaryDerivativeSpinePotential c b x := by
  unfold criticalBinaryDerivativeSpinePotential
  split
  · rename_i hx
    apply sub_nonneg.mpr
    have hexp : Real.exp (-b * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact hexp.trans ((le_div_iff₀ (sub_pos.mpr hbc)).mpr (by linarith))
  · rfl

/-- Under the killed tilted transition, the potential loses a strictly positive exponential
cost at each step. The integral of the unrestricted test function on the killed tail is zero. -/
private theorem criticalBinaryDerivative_spinePotential_drift {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c b d : ℝ} (hd : 0 < d)
    (hν : ν = volume.withDensity (fun z => ENNReal.ofReal (d * Real.exp (-c * |z|))))
    (hb : 0 < b) (hbc : b < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x →
      (∫⁻ z, ENNReal.ofReal (criticalBinaryDerivativeSpinePotential c b (x - z)) ∂ν) +
        ENNReal.ofReal (δ * Real.exp (-b * x)) = ENNReal.ofReal (criticalBinaryDerivativeSpinePotential c b x) := by
  let A := c / (c - b)
  let m := d / (c - b) + d / (c + b)
  have hc : 0 < c := hb.trans hbc
  have hden : 0 < c - b := sub_pos.mpr hbc
  have hplus : 0 < c + b := by positivity
  have hm := criticalBinaryDerivative_laplace_mgf hd.le hν hbc hplus
  have hone := (criticalBinaryDerivative_laplace_mgf (b := 0) hd.le hν hc (by simpa)).2
  have hnorm : 1 = d / c + d / c := by simpa using hone
  have hfactor : c = d + d := by
    have h := congrArg (· * c) hnorm
    simpa only [one_mul, add_mul, div_mul_cancel₀ _ hc.ne'] using h
  have hmpos : 1 < m := by
    unfold m
    rw [div_add_div _ _ hden.ne' hplus.ne', lt_div_iff₀ (mul_pos hden hplus)]
    nlinarith [sq_pos_of_pos hb]
  refine ⟨m - 1, sub_pos.mpr hmpos, fun x hx => ?_⟩
  let e := Real.exp (-b * x)
  let F : ℝ → ℝ := fun z => A - e * Real.exp (b * z)
  have hF : Integrable F ν := (integrable_const A).sub (hm.1.const_mul e)
  have hfull : (∫ z, F z ∂ν) = A - e * m := by
    simp [F, m, integral_sub (integrable_const A) (hm.1.const_mul e),
      integral_const_mul, hm.2]
  have htail : (∫ z in Set.Ici x, F z ∂ν) = 0 := by
    have hmass := criticalBinaryDerivative_laplace_right_law (b := 0) hd.le hν hc hx.le
    have hZ : ν.real (Set.Ici x) = d / c * Real.exp (-c * x) := by
      simpa [measureReal_def] using hmass
    rw [show (fun z => F z) = fun z => A - e * Real.exp (b * z) from rfl,
      integral_sub (integrable_const A) ((hm.1.const_mul e).restrict),
      setIntegral_const, smul_eq_mul, hZ, integral_const_mul,
      criticalBinaryDerivative_laplace_right_law hd.le hν hbc hx.le]
    dsimp only [A, e]
    rw [show Real.exp (-b * x) * (d / (c - b) * Real.exp ((b - c) * x)) =
        d / (c - b) * (Real.exp (-b * x) * Real.exp ((b - c) * x)) by ring,
      ← Real.exp_add, show -b * x + (b - c) * x = -c * x by ring]
    field_simp
    simp
  have hfun : (fun z => criticalBinaryDerivativeSpinePotential c b (x - z)) = (Set.Iio x).indicator F := by
    funext z
    unfold criticalBinaryDerivativeSpinePotential Set.indicator
    by_cases hz : z < x
    · rw [ite_eq_left (sub_pos.mpr hz), ite_eq_left (show z ∈ Set.Iio x from hz)]
      have heq : -b * (x - z) = -b * x + b * z := by ring
      simp only [heq, Real.exp_add, F, A, e]
    · rw [ite_eq_right (fun h => hz (sub_pos.mp h)), ite_eq_right (show z ∉ Set.Iio x from hz)]
  have hi : Integrable (fun z => criticalBinaryDerivativeSpinePotential c b (x - z)) ν := by
    rw [hfun]
    exact hF.indicator measurableSet_Iio
  have hvalue : (∫ z, criticalBinaryDerivativeSpinePotential c b (x - z) ∂ν) = A - e * m := by
    have hs := integral_add_compl (s := Set.Iio x) measurableSet_Iio hF
    rw [Set.compl_Iio, htail, add_zero, hfull] at hs
    rw [hfun, integral_indicator measurableSet_Iio, hs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => criticalBinaryDerivative_spinePotential_nonneg hb.le hbc _),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => criticalBinaryDerivative_spinePotential_nonneg hb.le hbc _)
      (by positivity), hvalue, criticalBinaryDerivativeSpinePotential, ite_eq_left hx]
  congr 1
  change A - e * m + (m - 1) * e = A - e
  ring

end BGW.BranchingRandomWalk
