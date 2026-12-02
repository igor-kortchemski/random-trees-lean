/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Stable.Power
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Complex compensated stable kernel

Analytic continuation evaluates the closed-unit compensated stable kernel. The positive-real
identity is supplied by `StableKernel.integral_powKernel_cutoff`; dominated convergence gives the
imaginary boundary needed for characteristic functions.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace BGW.StableTrees

open BGW.Probability.Stable

noncomputable section

private noncomputable def comp (r : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-r * x) - 1 + if x ≤ 1 then r * x else 0

private noncomputable def compDeriv (r : ℂ) (x : ℝ) : ℂ :=
  -(x : ℂ) * Complex.exp (-r * x) + if x ≤ 1 then (x : ℂ) else 0

private noncomputable def weight (θ x : ℝ) : ℝ :=
  levyConst θ * x ^ (-1 - θ)

private noncomputable def kernel (θ : ℝ) (r : ℂ) (x : ℝ) : ℂ :=
  comp r x * (weight θ x : ℂ)

private noncomputable def kernelDeriv (θ : ℝ) (r : ℂ) (x : ℝ) : ℂ :=
  compDeriv r x * (weight θ x : ℂ)

private noncomputable def kernelIntegral (θ : ℝ) (r : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), kernel θ r x

private noncomputable def kernelBound (θ M x : ℝ) : ℝ :=
  if x ≤ 1 then ((2 + 3 * M ^ 2) * levyConst θ) * x ^ (1 - θ)
  else (2 * levyConst θ) * x ^ (-1 - θ)

private noncomputable def derivBound (θ δ M x : ℝ) : ℝ :=
  if x ≤ 1 then (2 * M * levyConst θ) * x ^ (1 - θ)
  else levyConst θ * (Real.exp (-(δ * x)) * x ^ (-θ))

private theorem weight_nonneg {θ x : ℝ} (hθ : 1 < θ ∧ θ < 2) (hx : 0 < x) :
    0 ≤ weight θ x :=
  mul_nonneg (levyConst_pos hθ.1 hθ.2).le (Real.rpow_nonneg hx.le _)

private theorem norm_exp_comp_le_one {r : ℂ} {x : ℝ} (hr : 0 ≤ r.re) (hx : 0 < x) :
    ‖Complex.exp (-r * x)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact neg_nonpos.mpr (mul_nonneg hr hx.le)

private theorem norm_mul_ofReal_le {r : ℂ} {M x : ℝ} (hr : ‖r‖ ≤ M) (hx : 0 < x) :
    ‖r * (x : ℂ)‖ ≤ M * x := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  exact mul_le_mul_of_nonneg_right hr hx.le

private theorem norm_comp_le {θ M : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {r : ℂ} (hr : 0 ≤ r.re) (hrM : ‖r‖ ≤ M) {x : ℝ} (hx : 0 < x) :
    ‖kernel θ r x‖ ≤ kernelBound θ M x := by
  have hexp := norm_exp_comp_le_one hr hx
  have hsub : ‖Complex.exp (-r * (x : ℂ)) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp (-r * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hexp]
  have hz : ‖r * (x : ℂ)‖ ≤ M * x := norm_mul_ofReal_le hrM hx
  have hcomp : ‖comp r x‖ ≤ if x ≤ 1 then (2 + 3 * M ^ 2) * x ^ 2 else 2 := by
    by_cases hx1 : x ≤ 1
    · rw [comp, ite_eq_left hx1, ite_eq_left hx1]
      have hsq : ‖-r * (x : ℂ)‖ ^ 2 ≤ M ^ 2 * x ^ 2 := by
        simp only [neg_mul, norm_neg]
        calc
          ‖r * (x : ℂ)‖ ^ 2 ≤ (M * x) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hz 2
          _ = _ := by rw [mul_pow]
      rw [show Complex.exp (-r * (x : ℂ)) - 1 + r * (x : ℂ) =
        Complex.exp (-r * (x : ℂ)) - 1 - (-r * (x : ℂ)) by ring]
      by_cases hsmall : ‖-r * (x : ℂ)‖ ≤ 1
      · exact (Complex.norm_exp_sub_one_sub_id_le hsmall).trans (hsq.trans (by nlinarith))
      · have hlarge : 1 ≤ ‖-r * (x : ℂ)‖ := le_of_not_ge hsmall
        calc
          _ ≤ ‖Complex.exp (-r * (x : ℂ)) - 1‖ + ‖-r * (x : ℂ)‖ := norm_sub_le _ _
          _ ≤ 3 * ‖-r * (x : ℂ)‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (norm_nonneg (-r * (x : ℂ)))]
          _ ≤ 3 * (M ^ 2 * x ^ 2) := by nlinarith [hsq]
          _ ≤ _ := by
            nlinarith [sq_nonneg M, sq_nonneg x, mul_nonneg (sq_nonneg M) (sq_nonneg x)]
    · rw [comp, ite_eq_right hx1, ite_eq_right hx1, add_zero]
      exact hsub.trans (by nlinarith [sq_nonneg M])
  rw [kernel, kernelBound, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg hθ hx)]
  by_cases hx1 : x ≤ 1
  · rw [ite_eq_left hx1] at hcomp ⊢
    calc
      ‖comp r x‖ * weight θ x ≤ ((2 + 3 * M ^ 2) * x ^ 2) * weight θ x :=
        mul_le_mul_of_nonneg_right hcomp (weight_nonneg hθ hx)
      _ = _ := by
        dsimp [weight]
        rw [show (1 - θ) = 2 + (-1 - θ) by ring, Real.rpow_add hx, Real.rpow_two]
        ring
  · rw [ite_eq_right hx1] at hcomp ⊢
    calc
      ‖comp r x‖ * weight θ x ≤ 2 * weight θ x :=
        mul_le_mul_of_nonneg_right hcomp (weight_nonneg hθ hx)
      _ = _ := by dsimp [weight]; ring

private theorem hasDerivAt_comp (r : ℂ) (x : ℝ) :
    HasDerivAt (fun q => comp q x) (compDeriv r x) r := by
  have hexp : HasDerivAt (fun q : ℂ => Complex.exp (-q * (x : ℂ)))
      (-(x : ℂ) * Complex.exp (-r * (x : ℂ))) r := by
    convert! ((hasDerivAt_id r).neg.mul_const (x : ℂ)).cexp using 1;
      simp [id_eq, mul_comm]
  by_cases hx : x ≤ 1
  · unfold comp compDeriv
    simp only [hx, ↓reduceIte]
    convert! (hexp.sub_const 1).add ((hasDerivAt_id r).mul_const (x : ℂ)) using 1;
      ring
  · unfold comp compDeriv
    simp only [hx, ↓reduceIte, add_zero]
    exact hexp.sub_const 1

private theorem hasDerivAt_kernel (θ : ℝ) (r : ℂ) (x : ℝ) :
    HasDerivAt (fun q => kernel θ q x) (kernelDeriv θ r x) r := by
  exact (hasDerivAt_comp r x).mul_const (weight θ x : ℂ)

private theorem norm_kernelDeriv_le {θ δ M : ℝ} (hθ : 1 < θ ∧ θ < 2) (hδ : 0 < δ)
    {r : ℂ} (hr : δ ≤ r.re) (hrM : ‖r‖ ≤ M) {x : ℝ} (hx : 0 < x) :
    ‖kernelDeriv θ r x‖ ≤ derivBound θ δ M x := by
  have hr0 : 0 ≤ r.re := hδ.le.trans hr
  have hexp := norm_exp_comp_le_one hr0 hx
  have hz := norm_mul_ofReal_le hrM hx
  have hcomp : ‖compDeriv r x‖ ≤
      if x ≤ 1 then (2 * M) * x ^ 2 else Real.exp (-(δ * x)) * x := by
    by_cases hx1 : x ≤ 1
    · rw [compDeriv, ite_eq_left hx1, ite_eq_left hx1]
      have heq : -(x : ℂ) * Complex.exp (-r * (x : ℂ)) + (x : ℂ) =
          (x : ℂ) * (1 - Complex.exp (-r * (x : ℂ))) := by ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      by_cases hsmall : ‖-r * (x : ℂ)‖ ≤ 1
      · have hb := Complex.norm_exp_sub_one_le hsmall
        have hzneg : ‖-r * (x : ℂ)‖ ≤ M * x := by simpa only [neg_mul, norm_neg] using hz
        calc
          x * ‖1 - Complex.exp (-r * (x : ℂ))‖ =
              x * ‖Complex.exp (-r * (x : ℂ)) - 1‖ := by rw [norm_sub_rev]
          _ ≤ x * (2 * ‖-r * (x : ℂ)‖) := by gcongr
          _ ≤ x * (2 * (M * x)) := by gcongr
          _ = _ := by ring
      · have hlarge : 1 ≤ ‖r * (x : ℂ)‖ := by
          simpa only [neg_mul, norm_neg] using le_of_not_ge hsmall
        have hb : ‖1 - Complex.exp (-r * (x : ℂ))‖ ≤ 2 := by
          calc
            _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-r * (x : ℂ))‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [norm_one]; linarith [hexp]
        calc
          x * ‖1 - Complex.exp (-r * (x : ℂ))‖ ≤ x * 2 := by gcongr
          _ ≤ x * (2 * (M * x)) := by
            have hxM : 1 ≤ M * x := hlarge.trans hz
            calc
              x * 2 = (2 * x) * 1 := by ring
              _ ≤ (2 * x) * (M * x) :=
                mul_le_mul_of_nonneg_left hxM (by positivity)
              _ = _ := by ring
          _ = _ := by ring
    · rw [compDeriv, ite_eq_right hx1, ite_eq_right hx1, add_zero, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, Complex.norm_exp]
      have hre : (-r * (x : ℂ)).re ≤ -δ * x := by
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) hx.le]
      have he : Real.exp ((-r * (x : ℂ)).re) ≤ Real.exp (-(δ * x)) := by
        exact Real.exp_le_exp.mpr (by simpa [neg_mul] using hre)
      simpa [mul_comm] using mul_le_mul_of_nonneg_left he hx.le
  rw [kernelDeriv, derivBound, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg hθ hx)]
  by_cases hx1 : x ≤ 1
  · rw [ite_eq_left hx1] at hcomp ⊢
    calc
      ‖compDeriv r x‖ * weight θ x ≤ ((2 * M) * x ^ 2) * weight θ x :=
        mul_le_mul_of_nonneg_right hcomp (weight_nonneg hθ hx)
      _ = _ := by
        dsimp [weight]
        rw [show (1 - θ) = 2 + (-1 - θ) by ring, Real.rpow_add hx, Real.rpow_two]
        ring
  · rw [ite_eq_right hx1] at hcomp ⊢
    calc
      ‖compDeriv r x‖ * weight θ x ≤ (Real.exp (-(δ * x)) * x) * weight θ x :=
        mul_le_mul_of_nonneg_right hcomp (weight_nonneg hθ hx)
      _ = _ := by
        dsimp [weight]
        rw [show -θ = 1 + (-1 - θ) by ring, Real.rpow_add hx, Real.rpow_one]
        ring

private theorem integrable_kernelBound {θ M : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    IntegrableOn (kernelBound θ M) (Ioi 0) := by
  have hlocal : IntegrableOn (kernelBound θ M) (Ioc 0 1) := by
    have hp : IntegrableOn (fun x : ℝ =>
        ((2 + 3 * M ^ 2) * levyConst θ) * x ^ (1 - θ)) (Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).2
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith : (-1 : ℝ) < 1 - θ)).const_mul _)
    apply hp.congr_fun
    · intro x hx
      simp only [kernelBound, hx.2, ite_eq_left]
    · exact measurableSet_Ioc
  have htail : IntegrableOn (kernelBound θ M) (Ioi 1) := by
    have hp : IntegrableOn (fun x : ℝ => (2 * levyConst θ) * x ^ (-1 - θ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1]) zero_lt_one).const_mul _
    apply hp.congr_fun
    · intro x hx
      simp only [kernelBound, not_le.mpr hx, ↓reduceIte]
    · exact measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  exact ⟨hlocal, htail⟩

private theorem integrable_derivBound {θ δ M : ℝ} (hθ : 1 < θ ∧ θ < 2) (hδ : 0 < δ) :
    IntegrableOn (derivBound θ δ M) (Ioi 0) := by
  have hlocal : IntegrableOn (derivBound θ δ M) (Ioc 0 1) := by
    have hp : IntegrableOn (fun x : ℝ =>
        (2 * M * levyConst θ) * x ^ (1 - θ)) (Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).2
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith : (-1 : ℝ) < 1 - θ)).const_mul _)
    apply hp.congr_fun
    · intro x hx
      simp only [derivBound, hx.2, ite_eq_left]
    · exact measurableSet_Ioc
  have htail : IntegrableOn (derivBound θ δ M) (Ioi 1) := by
    have hp : IntegrableOn (fun x : ℝ => levyConst θ * x ^ (-θ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1]) zero_lt_one).const_mul _
    apply hp.mono'
    · unfold derivBound
      apply Measurable.aestronglyMeasurable
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        (by fun_prop) (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [derivBound, not_le.mpr hx, ↓reduceIte]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (levyConst_pos hθ.1 hθ.2).le, abs_mul,
        abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)]
      have he : Real.exp (-(δ * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hδ, zero_lt_one.trans hx])
      have hpow : 0 ≤ x ^ (-θ) := Real.rpow_nonneg (zero_lt_one.trans hx).le _
      nlinarith [mul_nonneg (levyConst_pos hθ.1 hθ.2).le hpow,
        mul_le_mul_of_nonneg_left he hpow]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  exact ⟨hlocal, htail⟩

private theorem integrable_kernel {θ M : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {r : ℂ} (hr : 0 ≤ r.re) (hrM : ‖r‖ ≤ M) :
    IntegrableOn (kernel θ r) (Ioi 0) := by
  apply (integrable_kernelBound hθ (M := M)).mono'
  · unfold kernel comp weight
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul ?_ (by fun_prop)
    apply Measurable.add (Measurable.sub (by fun_prop) measurable_const)
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      (by fun_prop) measurable_const
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_comp_le hθ hr hrM hx

private theorem differentiableOn_kernelIntegral {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    DifferentiableOn ℂ (kernelIntegral θ) {r : ℂ | 0 < r.re} := by
  intro r hr
  let δ := r.re / 2
  let M := ‖r‖ + δ + 1
  have hδ : 0 < δ := half_pos hr
  have hprop {q : ℂ} (hq : q ∈ Metric.ball r δ) : δ ≤ q.re ∧ ‖q‖ ≤ M := by
    have hre : |q.re - r.re| < δ := by
      calc
        |q.re - r.re| = |(q - r).re| := rfl
        _ ≤ ‖q - r‖ := Complex.abs_re_le_norm _
        _ = dist q r := (dist_eq_norm _ _).symm
        _ < δ := Metric.mem_ball.mp hq
    have hqre : δ < q.re := by
      rw [abs_lt] at hre
      dsimp [δ] at hre ⊢
      linarith [hre.1, hre.2]
    have hnorm : ‖q‖ < M := by
      calc
        ‖q‖ = ‖r + (q - r)‖ := by ring_nf
        _ ≤ ‖r‖ + ‖q - r‖ := norm_add_le _ _
        _ = ‖r‖ + dist q r := by rw [dist_eq_norm]
        _ < M := by dsimp [M]; linarith [Metric.mem_ball.mp hq]
    exact ⟨hqre.le, hnorm.le⟩
  have hint {q : ℂ} (hq : q ∈ Metric.ball r δ) : IntegrableOn (kernel θ q) (Ioi 0) :=
    integrable_kernel hθ (hδ.le.trans (hprop hq).1) (hprop hq).2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel θ) (F' := kernelDeriv θ) (s := Metric.ball r δ)
    (bound := derivBound θ δ M) (Metric.ball_mem_nhds r hδ)
    (by filter_upwards [Metric.ball_mem_nhds r hδ] with q hq
        exact (hint hq).aestronglyMeasurable)
    (hint (Metric.mem_ball_self hδ))
    (by
      unfold kernelDeriv compDeriv weight
      apply Measurable.aestronglyMeasurable
      apply Measurable.mul ?_ (by fun_prop)
      apply Measurable.add (by fun_prop)
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        Complex.continuous_ofReal.measurable measurable_const)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro q hq
      exact norm_kernelDeriv_le hθ hδ (hprop hq).1 (hprop hq).2 hx)
    (integrable_derivBound hθ hδ)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro q _
      exact hasDerivAt_kernel θ q x)).2
  exact hd.differentiableAt.differentiableWithinAt

private theorem kernelIntegral_ofReal {θ s : ℝ} (hθ : 1 < θ ∧ θ < 2) (hs : 0 < s) :
    kernelIntegral θ (s : ℂ) =
      (s : ℂ) ^ (θ : ℂ) - ((levyConst θ / (θ - 1) : ℝ) : ℂ) * (s : ℂ) := by
  have hΓ : levyConst θ * Real.Gamma (-θ) = 1 := by
    rw [levyConst, inv_mul_cancel₀
      (ne_of_gt (BGW.Analysis.StableKernel.Gamma_neg_pos hθ.1 hθ.2))]
  have hk := BGW.Analysis.StableKernel.integral_powKernel_cutoff hθ.1 hθ.2 hs.le
  rw [kernelIntegral]
  calc
    (∫ x in Ioi (0 : ℝ), kernel θ (s : ℂ) x) =
        (levyConst θ : ℂ) * ∫ x in Ioi (0 : ℝ),
          (((Real.exp (-(s * x)) - 1 + if x ≤ 1 then s * x else 0) *
            x ^ (-1 - θ) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [kernel, comp, weight,
        show -(s : ℂ) * (x : ℂ) = ((-(s * x) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      push_cast
      split_ifs <;> push_cast <;> ring
    _ = (s : ℂ) ^ (θ : ℂ) - ((levyConst θ / (θ - 1) : ℝ) : ℂ) * (s : ℂ) := by
      rw [integral_complex_ofReal, hk.2]
      rw [← Complex.ofReal_cpow hs.le]
      have hΓc : (levyConst θ : ℂ) * (Real.Gamma (-θ) : ℂ) = 1 := by exact_mod_cast hΓ
      push_cast
      linear_combination ((s ^ θ : ℝ) : ℂ) * hΓc

private theorem kernelIntegral_eq_open {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    Set.EqOn (kernelIntegral θ)
      (fun r : ℂ => r ^ (θ : ℂ) - ((levyConst θ / (θ - 1) : ℝ) : ℂ) * r)
      {r : ℂ | 0 < r.re} := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_kernelIntegral hθ).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re))
    (fun r hr => by
      apply AnalyticAt.sub
      · apply AnalyticAt.cpow analyticAt_id analyticAt_const
        rw [Complex.mem_slitPlane_iff]
        exact Or.inl hr
      · exact analyticAt_const.mul analyticAt_id)
    (convex_halfSpace_re_gt 0).isPreconnected (show (1 : ℂ) ∈ {r : ℂ | 0 < r.re} by simp)
  have ht : Tendsto (fun n : ℕ => (((1 : ℝ) - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have hlim : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
    · refine Eventually.of_forall fun n => ?_
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have h2 : (1 - 1 / ((n : ℝ) + 2) : ℝ) = 1 := by exact_mod_cast h
      have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  apply ht.frequently
  refine Frequently.of_forall fun n => kernelIntegral_ofReal hθ ?_
  have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

private theorem tendsto_kernelIntegral_boundary {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (r : ℂ) :
    Tendsto (kernelIntegral θ) (𝓝[{q : ℂ | 0 ≤ q.re}] r) (𝓝 (kernelIntegral θ r)) := by
  let M := ‖r‖ + 1
  have hclose : ∀ᶠ q in 𝓝[{q : ℂ | 0 ≤ q.re}] r, ‖q‖ ≤ M := by
    have hb : ∀ᶠ q in 𝓝[{q : ℂ | 0 ≤ q.re}] r, q ∈ Metric.ball r 1 :=
      mem_inf_of_left (Metric.ball_mem_nhds r (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hb] with q hq
    calc
      ‖q‖ = ‖r + (q - r)‖ := by ring_nf
      _ ≤ ‖r‖ + ‖q - r‖ := norm_add_le _ _
      _ = ‖r‖ + dist q r := by rw [dist_eq_norm]
      _ ≤ M := by dsimp [M]; linarith [Metric.mem_ball.mp hq]
  unfold kernelIntegral
  apply tendsto_integral_filter_of_dominated_convergence (kernelBound θ M)
  · filter_upwards [hclose, self_mem_nhdsWithin] with q hq hqr
    exact (integrable_kernel hθ hqr hq).aestronglyMeasurable
  · filter_upwards [hclose, self_mem_nhdsWithin] with q hq hqr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_comp_le hθ hqr hq hx
  · exact integrable_kernelBound hθ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hc : ContinuousAt (fun q => kernel θ q x) r := by
      unfold kernel comp weight
      by_cases hx1 : x ≤ 1
      · simp only [hx1, ↓reduceIte]
        fun_prop
      · simp only [hx1, ↓reduceIte]
        fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The complex closed-unit compensated stable kernel, including the imaginary boundary. -/
theorem integral_complex_compensated_stableKernel {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) {r : ℂ}
    (hr : 0 ≤ r.re) :
    (∫ x in Ioi (0 : ℝ),
      (Complex.exp (-r * x) - 1 + if x ≤ 1 then r * x else 0) *
        ((levyConst θ * x ^ (-1 - θ) : ℝ) : ℂ)) =
      r ^ (θ : ℂ) - ((levyConst θ / (θ - 1) : ℝ) : ℂ) * r := by
  let seq : ℕ → ℂ := fun n => r + (((n : ℝ) + 1)⁻¹ : ℝ)
  have hseq : Tendsto seq atTop (𝓝 r) := by
    have hz : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using hbase
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [seq] using tendsto_const_nhds.add hz
  have hmem : ∀ n, seq n ∈ {q : ℂ | 0 ≤ q.re} := by
    intro n
    change 0 ≤ (seq n).re
    dsimp [seq]
    positivity
  have hopen : ∀ n, 0 < (seq n).re := by
    intro n
    dsimp [seq]
    have : 0 < (((n : ℝ) + 1)⁻¹ : ℝ) := by positivity
    linarith
  have hleft : Tendsto (fun n => kernelIntegral θ (seq n)) atTop (𝓝 (kernelIntegral θ r)) :=
    ((tendsto_kernelIntegral_boundary hθ r).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq
        (Eventually.of_forall hmem)))
  have hright : Tendsto (fun n => kernelIntegral θ (seq n)) atTop
      (𝓝 (r ^ (θ : ℂ) - ((levyConst θ / (θ - 1) : ℝ) : ℂ) * r)) := by
    have hg : ContinuousAt
        (fun q : ℂ => q ^ (θ : ℂ) - ((levyConst θ / (θ - 1) : ℝ) : ℂ) * q) r := by
      apply ContinuousAt.sub
      · exact Complex.continuousAt_cpow_const_of_re_pos (Or.inl hr) (by exact_mod_cast
          (show 0 < θ by linarith [hθ.1]))
      · fun_prop
    apply hg.tendsto.comp hseq |>.congr'
    exact Eventually.of_forall fun n => (kernelIntegral_eq_open hθ (hopen n)).symm
  exact tendsto_nhds_unique hleft hright

end

end BGW.StableTrees
