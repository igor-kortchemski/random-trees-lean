/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscape
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import BGW.Probability.ExponentialResidual

/-!
# Renewal-clock and Gamma integrals for the subcritical chase--escape tail

These implementation helpers are parameter-only calculations. They do not identify any source
process.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalChaseEscapeAux

private theorem integral_expMeasure_Iio_eq {lam : ℝ} (hlam : 0 < lam)
    (R : ℝ) (F : ℝ → ℝ) :
    (∫ e in Set.Iio R, F e ∂expMeasure lam) =
      ∫ e in Set.Ico 0 R, lam * Real.exp (-lam * e) * F e := by
  rw [← integral_indicator measurableSet_Iio]
  change (∫ e, (Set.Iio R).indicator F e ∂volume.withDensity (exponentialPDF lam)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := exponentialPDF lam)
    (measurable_exponentialPDFReal lam).ennreal_ofReal (by simp [exponentialPDF])]
  rw [← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with e
  by_cases heR : e < R
  · by_cases he0 : 0 ≤ e
    · have heI : e ∈ Set.Ico 0 R := ⟨he0, heR⟩
      have hpdf : (exponentialPDF lam e).toReal = lam * Real.exp (-lam * e) := by
        rw [exponentialPDF_of_nonneg he0]
        simp [neg_mul]
        positivity
      rw [hpdf]
      simp [Set.indicator, heR, heI, smul_eq_mul]
    · have hn0 : e < 0 := lt_of_not_ge he0
      simp [Set.indicator, he0, exponentialPDF_of_neg hn0]
  · simp [Set.indicator, heR]

/-- Strict exponential-clock average of the two-exponential renewal profile. -/
theorem integral_clock_renewal_exp (rho kappa lam R : ℝ) (hlam : 0 < lam)
    (hkappa : kappa = 2 * rho + lam - 1) :
    (∫ e in Set.Iio R, (if 0 ≤ R - e then
        ((rho + lam) / kappa + ((rho - 1) / kappa) * Real.exp (-kappa * (R - e))) *
          Real.exp (rho * (R - e)) else 0) ∂expMeasure lam) =
      if 0 ≤ R then lam / kappa *
        (Real.exp (rho * R) - Real.exp ((1 - rho - lam) * R)) else 0 := by
  by_cases hR : 0 ≤ R
  · rw [integral_expMeasure_Iio_eq hlam]
    simp only [hR, ite_true]
    have hconvert : (∫ e in Set.Ico 0 R, lam * Real.exp (-lam * e) *
        (if 0 ≤ R - e then
          ((rho + lam) / kappa + ((rho - 1) / kappa) * Real.exp (-kappa * (R - e))) *
            Real.exp (rho * (R - e)) else 0)) =
        ∫ e in Set.Ico 0 R,
          ((rho + lam) * lam / kappa * Real.exp (rho * R - (rho + lam) * e) -
            (1 - rho) * lam / kappa *
              Real.exp ((rho - kappa) * R - (1 - rho) * e)) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro e he
      have heR : e < R := he.2
      have hx : 0 ≤ R - e := by linarith
      simp only [hx, ite_true]
      have hb : rho - kappa + lam = 1 - rho := by
        rw [hkappa]
        ring
      have hfirst : Real.exp (-lam * e) * Real.exp (rho * (R - e)) =
          Real.exp (rho * R - (rho + lam) * e) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hsecond : Real.exp (-kappa * (R - e)) * Real.exp (rho * (R - e)) *
          Real.exp (-lam * e) =
          Real.exp ((rho - kappa) * R - (1 - rho) * e) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [← hb]
        ring
      calc
        _ = (rho + lam) * lam / kappa *
              (Real.exp (-lam * e) * Real.exp (rho * (R - e))) +
            (rho - 1) * lam / kappa *
              (Real.exp (-kappa * (R - e)) * Real.exp (rho * (R - e)) *
                Real.exp (-lam * e)) := by ring
        _ = _ := by rw [hfirst, hsecond]; ring
    rw [hconvert, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hR]
    let F : ℝ → ℝ := fun e => lam / kappa *
      (Real.exp ((rho - kappa) * R - (1 - rho) * e) -
        Real.exp (rho * R - (rho + lam) * e))
    let f : ℝ → ℝ := fun e =>
      (rho + lam) * lam / kappa * Real.exp (rho * R - (rho + lam) * e) -
        (1 - rho) * lam / kappa *
          Real.exp ((rho - kappa) * R - (1 - rho) * e)
    have hd (e : ℝ) : HasDerivAt F (f e) e := by
      have h₁ : HasDerivAt (fun e : ℝ => (rho - kappa) * R - (1 - rho) * e)
          (-(1 - rho)) e := by
        convert (hasDerivAt_const e ((rho - kappa) * R)).sub
          ((hasDerivAt_id e).const_mul (1 - rho)) using 1
        case e'_8 =>
          funext x
          simp [Pi.sub_apply]
        case e'_9 => ring
      have h₂ : HasDerivAt (fun e : ℝ => rho * R - (rho + lam) * e)
          (-(rho + lam)) e := by
        convert (hasDerivAt_const e (rho * R)).sub
          ((hasDerivAt_id e).const_mul (rho + lam)) using 1
        case e'_8 =>
          funext x
          simp [Pi.sub_apply]
        case e'_9 => ring
      have h := (h₁.exp.sub h₂.exp).const_mul (lam / kappa)
      convert h using 1
      dsimp [F, f]
      ring
    have hi : IntervalIntegrable f MeasureTheory.volume 0 R := by
      apply Continuous.intervalIntegrable
      dsimp [f]
      fun_prop
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun e _ => hd e) hi
    calc
      _ = F R - F 0 := hv
      _ = _ := by
        dsimp [F]
        have he₁ : (rho - kappa) * R - (1 - rho) * R = -lam * R := by
          rw [hkappa]
          ring
        have he₂ : rho * R - (rho + lam) * R = -lam * R := by ring
        have he₀ : (rho - kappa) * R = (1 - rho - lam) * R := by
          rw [hkappa]
          ring
        rw [he₁, he₂, he₀]
        ring
  · simp only [hR, ite_false]
    apply integral_eq_zero_of_ae
    have henonneg : ∀ᵐ e ∂(expMeasure lam).restrict (Set.Iio R), 0 ≤ e :=
      (ae_restrict_iff' measurableSet_Iio).mpr
        ((BGW.Probability.expMeasure_ae_nonneg hlam).mono fun _ he _ => he)
    filter_upwards [ae_restrict_mem measurableSet_Iio, henonneg] with e heR he
    change e < R at heR
    exfalso
    linarith

/-- Exponential moments are finite below rate one for every natural Gamma shape. -/
theorem integrable_gamma_exp (k : ℕ) {rho : ℝ} (hrho : rho < 1) :
    Integrable (fun R : ℝ => if 0 ≤ R then Real.exp (rho * R) else 0)
      (gammaMeasure (k + 1) 1) := by
  have hb : 0 < 1 - rho := by linarith
  change Integrable (fun R : ℝ => if 0 ≤ R then Real.exp (rho * R) else 0)
    (volume.withDensity (gammaPDF ((k : ℝ) + 1) 1))
  refine (integrable_withDensity_iff_integrable_smul'
    (measurable_gammaPDFReal ((k : ℝ) + 1) 1).ennreal_ofReal (by simp)).2 ?_
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ))
    (p := (1 : ℝ)) (b := 1 - rho)
    (by have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) one_pos hb
  have hbase' := hbase.const_mul (1 / (Nat.factorial k : ℝ))
  have hIoi : IntegrableOn (fun R => (gammaPDF ((k : ℝ) + 1) 1 R).toReal •
      (if 0 ≤ R then Real.exp (rho * R) else 0)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun hbase' (fun R hR => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hR
    have hnonneg : 0 ≤ 1 ^ ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1) *
        R ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 * R)) := by
      simpa only [gammaPDFReal, hR.le, ite_true, Nat.cast_add, Nat.cast_one] using
        (gammaPDFReal_nonneg (a := (k : ℝ) + 1) (r := 1) (x := R)
          (by positivity) zero_lt_one)
    rw [gammaPDF_of_nonneg hR.le, ENNReal.toReal_ofReal hnonneg,
      Real.Gamma_nat_eq_factorial]
    simp only [smul_eq_mul, hR.le, ite_true, Real.one_rpow, Real.rpow_one,
      show (k : ℝ) + 1 - 1 = k by ring, Real.rpow_natCast]
    rw [show -(1 - rho) * R = -(1 * R) + rho * R by ring, Real.exp_add]
    ring
  have hIci : IntegrableOn (fun R => (gammaPDF ((k : ℝ) + 1) 1 R).toReal •
      (if 0 ≤ R then Real.exp (rho * R) else 0)) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  apply hIci.integrable_of_forall_notMem_eq_zero
  intro R hR
  have hneg : R < 0 := by simpa using hR
  rw [gammaPDF_of_neg hneg]
  simp

/-- The exponential moment of a natural-shape Gamma law of rate one. -/
theorem integral_gamma_exp (k : ℕ) {rho : ℝ} (hrho : rho < 1) :
    (∫ R : ℝ, (if 0 ≤ R then Real.exp (rho * R) else 0)
      ∂gammaMeasure (k + 1) 1) = (1 - rho) ^ (-(k + 1) : ℤ) := by
  change (∫ R : ℝ, (if 0 ≤ R then Real.exp (rho * R) else 0)
    ∂volume.withDensity (gammaPDF (k + 1) 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF (k + 1) 1)
    (measurable_gammaPDFReal (k + 1) 1).ennreal_ofReal (by simp [gammaPDF])]
  let a : ℝ := k + 1
  let r : ℝ := 1 - rho
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := by dsimp [r]; linarith
  have heq : (fun R => (gammaPDF (k + 1) 1 R).toReal •
      (if 0 ≤ R then Real.exp (rho * R) else 0)) =
      (Set.Ici 0).indicator (fun R => (1 / (Nat.factorial k : ℝ)) *
        R ^ (a - 1) * Real.exp (-(r * R))) := by
    funext R
    by_cases hR : 0 ≤ R
    · simp only [Set.indicator, Set.mem_Ici, hR, ite_true, smul_eq_mul]
      rw [gammaPDF_of_nonneg hR]
      have hnonneg : 0 ≤ 1 ^ ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1) *
          R ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 * R)) := by
        simpa only [gammaPDFReal, hR, ite_true, Nat.cast_add, Nat.cast_one] using
          (gammaPDFReal_nonneg (a := (k : ℝ) + 1) (r := 1) (x := R)
            (by positivity) zero_lt_one)
      rw [ENNReal.toReal_ofReal hnonneg, Real.Gamma_nat_eq_factorial]
      dsimp [a, r]
      simp only [show (k : ℝ) + 1 - 1 = k by ring, Real.rpow_natCast]
      calc
        _ = (1 / (Nat.factorial k : ℝ)) * R ^ (k : ℝ) *
            (Real.exp (-(1 * R)) * Real.exp (rho * R)) := by
              simp only [Real.one_rpow, one_div, one_mul, Real.rpow_natCast]
              ring
        _ = _ := by
          rw [← Real.exp_add, Real.rpow_natCast]
          ring_nf
    · have hneg : R < 0 := lt_of_not_ge hR
      simp [Set.indicator, hR, gammaPDF_of_neg hneg]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simp_rw [mul_assoc]
  rw [MeasureTheory.integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  dsimp [a, r]
  rw [Real.Gamma_nat_eq_factorial]
  have hfact : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hr0 : (1 - rho) ≠ 0 := by linarith
  rw [zpow_neg]
  have hinv : (1 / (1 - rho)) ^ ((k : ℝ) + 1) =
      ((1 - rho) ^ ((k : ℝ) + 1))⁻¹ := by
    rw [one_div, Real.inv_rpow (by linarith : 0 ≤ 1 - rho)]
  rw [hinv]
  have hrpow : (1 - rho) ^ ((k : ℝ) + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith) _).ne'
  field_simp [hfact, hrpow]
  norm_cast

/-- The full exponential function is Gamma-integrable below rate one. -/
theorem integrable_gamma_exp_full (k : ℕ) {rho : ℝ} (hrho : rho < 1) :
    Integrable (fun R : ℝ => Real.exp (rho * R)) (gammaMeasure (k + 1) 1) := by
  apply (integrable_gamma_exp k hrho).congr
  have hnonneg : ∀ᵐ R ∂gammaMeasure ((k : ℝ) + 1) 1, 0 ≤ R := by
    rw [ae_iff]
    simp only [not_le]
    rw [show {R : ℝ | R < 0} = Set.Iio 0 from rfl, gammaMeasure,
      withDensity_apply _ measurableSet_Iio,
      setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iio]
    · exact lintegral_zero
    · intro R hR
      simp [gammaPDF_of_neg hR]
  filter_upwards [hnonneg] with R hR
  simp [hR]

end BGW.BranchingRandomWalk.SubcriticalChaseEscapeAux
