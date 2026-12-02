/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Power-law stable kernels

This file proves positivity of the normalizing Gamma factor and evaluates the compensated
Laplace kernel attached to a power-law Lévy density. It also gives the cutoff-one form,
truncation identities, and convergence as the truncation level tends to zero.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BGW.Analysis.StableKernel

noncomputable section

/-- Two steps of the functional equation: `Γ(2-θ) = θ(θ-1)Γ(-θ)`. -/
theorem Gamma_two_sub_eq {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) :
    Real.Gamma (2 - θ) = θ * (θ - 1) * Real.Gamma (-θ) := by
  calc
    Real.Gamma (2 - θ) = Real.Gamma ((1 - θ) + 1) := by ring_nf
    _ = (1 - θ) * Real.Gamma (1 - θ) := Real.Gamma_add_one (by linarith)
    _ = (1 - θ) * Real.Gamma (-θ + 1) := by ring_nf
    _ = (1 - θ) * ((-θ) * Real.Gamma (-θ)) := by
      rw [Real.Gamma_add_one (by linarith : -θ ≠ 0)]
    _ = θ * (θ - 1) * Real.Gamma (-θ) := by ring

/-- `Γ(-θ)` is positive on `1 < θ < 2` (between the poles `-2` and `-1`). -/
theorem Gamma_neg_pos {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) : 0 < Real.Gamma (-θ) := by
  have hpos : 0 < Real.Gamma (2 - θ) := Real.Gamma_pos_of_pos (by linarith)
  have hfac : 0 < θ * (θ - 1) := mul_pos (by linarith) (by linarith)
  rw [Gamma_two_sub_eq hθ₁ hθ₂] at hpos
  exact (mul_pos_iff_of_pos_left hfac).mp hpos

private lemma abs_exp_sub_one_add_le {y : ℝ} (hy : 0 ≤ y) :
    |Real.exp (-y) - 1 + y| ≤ y ^ 2 := by
  have hlo : 0 ≤ Real.exp (-y) - 1 + y := by
    linarith [Real.add_one_le_exp (-y)]
  have hup : Real.exp (-y) ≤ 1 - y + y ^ 2 := by
    rcases le_total y 1 with hy1 | hy1
    · have hmul : (1 + y) * Real.exp (-y) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y)
          (Real.exp_pos (-y)).le
        simpa [← Real.exp_add, mul_comm, add_comm y 1] using h
      have he : Real.exp (-y) ≤ 1 / (1 + y) := by
        apply (le_div_iff₀ (by linarith : 0 < 1 + y)).2
        nlinarith
      calc
        Real.exp (-y) ≤ 1 / (1 + y) := he
        _ ≤ 1 - y + y ^ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < 1 + y)]
          nlinarith [sq_nonneg y]
    · calc
        Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        _ ≤ 1 - y + y ^ 2 := by nlinarith [sq_nonneg y]
  rw [abs_of_nonneg hlo]
  linarith

private lemma abs_one_sub_exp_le {y : ℝ} (hy : 0 ≤ y) :
    |1 - Real.exp (-y)| ≤ y := by
  have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hl : 1 - y ≤ Real.exp (-y) := by
    linarith [Real.add_one_le_exp (-y)]
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma rpow_one_add {x p : ℝ} (hx : 0 < x) :
    x * x ^ p = x ^ (1 + p) := by
  calc
    x * x ^ p = x ^ (1 : ℝ) * x ^ p := by rw [Real.rpow_one]
    _ = x ^ (1 + p) := (Real.rpow_add hx 1 p).symm

private lemma sq_mul_rpow {x p s : ℝ} (hx : 0 < x) :
    (s * x) ^ 2 * x ^ p = s ^ 2 * x ^ (2 + p) := by
  calc
    (s * x) ^ 2 * x ^ p = s ^ 2 * (x ^ (2 : ℝ) * x ^ p) := by
      rw [Real.rpow_two]
      ring
    _ = s ^ 2 * x ^ (2 + p) := by rw [Real.rpow_add hx]

private lemma integrableOn_powKernel_aux {θ s : ℝ} (hθ₁ : 1 < θ)
    (hθ₂ : θ < 2) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ))
      (Ioi 0) := by
  have hcont : ContinuousOn
      (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) (Ioi 0) := by
    apply ContinuousOn.mul (by fun_prop)
    exact continuousOn_id.rpow_const fun x hx => Or.inl hx.ne'
  have hlocal : IntegrableOn
      (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) (Ioc 0 1) := by
    have hp : IntegrableOn (fun x : ℝ => s ^ 2 * x ^ (1 - θ)) (Ioc 0 1) := by
      have hp0 : IntegrableOn (fun x : ℝ => x ^ (1 - θ)) (Ioc 0 1) := by
        rw [← integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact hp0.const_mul _
    apply hp.mono'
    · exact (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have hg := abs_exp_sub_one_add_le (mul_nonneg hs hx0.le)
      have hg0 : 0 ≤ Real.exp (-(s * x)) - 1 + s * x := by
        linarith [Real.add_one_le_exp (-(s * x))]
      have hgr : 0 ≤ (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ) :=
        mul_nonneg hg0 (Real.rpow_nonneg hx0.le _)
      rw [abs_of_nonneg hg0] at hg
      rw [Real.norm_eq_abs, abs_of_nonneg hgr]
      calc
        (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ) ≤
            (s * x) ^ 2 * x ^ (-1 - θ) :=
          mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hx0.le _)
        _ = s ^ 2 * x ^ (1 - θ) := by rw [sq_mul_rpow hx0]; ring_nf
  have htail : IntegrableOn
      (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) (Ioi 1) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (-1 - θ) + s * x ^ (-θ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).add
        ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul s)
    apply hp.mono'
    · exact (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have he0 : 0 < Real.exp (-(s * x)) := Real.exp_pos _
      have he1 : Real.exp (-(s * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have habs : |Real.exp (-(s * x)) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      calc
        ‖(Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)‖ ≤
            ‖(Real.exp (-(s * x)) - 1) * x ^ (-1 - θ)‖ +
              ‖(s * x) * x ^ (-1 - θ)‖ := by
          rw [add_mul]
          exact norm_add_le _ _
        _ ≤ x ^ (-1 - θ) + s * x ^ (-θ) := by
          have hfirst : ‖(Real.exp (-(s * x)) - 1) * x ^ (-1 - θ)‖ ≤
              x ^ (-1 - θ) := by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
            simpa using mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hx0.le _)
          have hsecond : ‖(s * x) * x ^ (-1 - θ)‖ = s * x ^ (-θ) := by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hs hx0.le),
              abs_of_nonneg (Real.rpow_nonneg hx0.le _), mul_assoc, rpow_one_add hx0]
            ring_nf
          exact add_le_add hfirst hsecond.le
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  exact ⟨hlocal, htail⟩

private lemma integrableOn_oneSubExp_rpow_aux {θ s : ℝ} (hθ₁ : 1 < θ)
    (hθ₂ : θ < 2) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (-θ)) (Ioi 0) := by
  have hcont : ContinuousOn
      (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (-θ)) (Ioi 0) := by
    apply ContinuousOn.mul (by fun_prop)
    exact continuousOn_id.rpow_const fun x hx => Or.inl hx.ne'
  have hlocal : IntegrableOn
      (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (-θ)) (Ioc 0 1) := by
    have hp : IntegrableOn (fun x : ℝ => s * x ^ (1 - θ)) (Ioc 0 1) := by
      have hp0 : IntegrableOn (fun x : ℝ => x ^ (1 - θ)) (Ioc 0 1) := by
        rw [← integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact hp0.const_mul _
    apply hp.mono'
    · exact (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have hg := abs_one_sub_exp_le (mul_nonneg hs hx0.le)
      have hg0 : 0 ≤ 1 - Real.exp (-(s * x)) := by
        have : Real.exp (-(s * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      rw [abs_of_nonneg hg0] at hg
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 (Real.rpow_nonneg hx0.le _))]
      calc
        (1 - Real.exp (-(s * x))) * x ^ (-θ) ≤ (s * x) * x ^ (-θ) :=
          mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hx0.le _)
        _ = s * x ^ (1 - θ) := by rw [mul_assoc, rpow_one_add hx0]; ring_nf
  have htail : IntegrableOn
      (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (-θ)) (Ioi 1) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (-θ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    apply hp.mono'
    · exact (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have he0 : 0 < Real.exp (-(s * x)) := Real.exp_pos _
      have he1 : Real.exp (-(s * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have habs : |1 - Real.exp (-(s * x))| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      simpa using mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hx0.le _)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  exact ⟨hlocal, htail⟩

private lemma integrableOn_exp_rpow_aux {θ s : ℝ} (hθ₂ : θ < 2) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-(s * x)) * x ^ (1 - θ)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 - θ) (p := 1) (b := s)
    (by linarith) one_pos hs
  apply h.congr_fun
  · intro x _
    dsimp only
    rw [Real.rpow_one, show -s * x = -(s * x) by ring]
    ring
  · exact measurableSet_Ioi

private lemma tendsto_rpow_zero_aux {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa [Real.zero_rpow ha.ne'] using h

private lemma tendsto_exp_rpow_atTop_aux {s p : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => Real.exp (-(s * x)) * x ^ p) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p s hs
  apply h.congr'
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [show -s * x = -(s * x) by ring, mul_comm]

private lemma tendsto_first_boundary_zero {θ s : ℝ} (hθ₁ : 1 < θ)
    (hθ₂ : θ < 2) (hs : 0 ≤ s) :
    Tendsto (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-θ) / (-θ))
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    have hg := abs_exp_sub_one_add_le (mul_nonneg hs hx0.le)
    calc
      ‖(Real.exp (-(s * x)) - 1 + s * x) * x ^ (-θ) / (-θ)‖ =
          |Real.exp (-(s * x)) - 1 + s * x| * x ^ (-θ) / θ := by
        simp only [norm_div, norm_mul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (show 0 < θ by linarith),
          abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      _ ≤ (s * x) ^ 2 * x ^ (-θ) / θ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hx0.le _)) (by linarith)
      _ = (s ^ 2 / θ) * x ^ (2 - θ) := by rw [sq_mul_rpow hx0]; ring_nf
  · simpa using (tendsto_rpow_zero_aux (by linarith : 0 < 2 - θ)).const_mul (s ^ 2 / θ)

private lemma tendsto_second_boundary_zero {θ s : ℝ} (hθ₁ : 1 < θ)
    (hθ₂ : θ < 2) (hs : 0 ≤ s) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (1 - θ) / (1 - θ))
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    have hg := abs_one_sub_exp_le (mul_nonneg hs hx0.le)
    calc
      ‖(1 - Real.exp (-(s * x))) * x ^ (1 - θ) / (1 - θ)‖ =
          |1 - Real.exp (-(s * x))| * x ^ (1 - θ) / (θ - 1) := by
        simp only [norm_div, norm_mul, Real.norm_eq_abs,
          abs_of_nonpos (by linarith : 1 - θ ≤ 0), neg_sub,
          abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      _ ≤ (s * x) * x ^ (1 - θ) / (θ - 1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hx0.le _)) (by linarith)
      _ = (s / (θ - 1)) * x ^ (2 - θ) := by rw [mul_assoc, rpow_one_add hx0]; ring_nf
  · simpa using
      (tendsto_rpow_zero_aux (by linarith : 0 < 2 - θ)).const_mul (s / (θ - 1))

private lemma tendsto_first_boundary_top {θ s : ℝ} (hθ₁ : 1 < θ) (hs : 0 < s) :
    Tendsto (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-θ) / (-θ))
      atTop (𝓝 0) := by
  have hE := tendsto_exp_rpow_atTop_aux (p := -θ) hs
  have hr : Tendsto (fun x : ℝ => x ^ (-θ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hq : Tendsto (fun x : ℝ => x ^ (1 - θ)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hθ₁)
  have h := ((hE.sub hr).add (hq.const_mul s)).div_const (-θ)
  simp only [sub_zero, add_zero, mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [show s * x ^ (1 - θ) = s * x * x ^ (-θ) by
    rw [mul_assoc, rpow_one_add hx]; ring_nf]
  ring

private lemma tendsto_second_boundary_top {θ s : ℝ} (hθ₁ : 1 < θ) (hs : 0 < s) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-(s * x))) * x ^ (1 - θ) / (1 - θ))
      atTop (𝓝 0) := by
  have hE := tendsto_exp_rpow_atTop_aux (p := 1 - θ) hs
  have hq : Tendsto (fun x : ℝ => x ^ (1 - θ)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hθ₁)
  have h := (hq.sub hE).div_const (1 - θ)
  simp only [sub_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  ring

/-- The Gamma kernel identity: for `1 < θ < 2` and `s ≥ 0`, the mean-compensated
kernel `(e^{-sx} - 1 + sx) x^{-1-θ}` is integrable on `(0, ∞)` with integral `Γ(-θ) s^θ`. -/
theorem integral_powKernel {θ s : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) =
      Real.Gamma (-θ) * s ^ θ := by
  refine ⟨integrableOn_powKernel_aux hθ₁ hθ₂ hs, ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp [Real.zero_rpow (by linarith : θ ≠ 0)]
  have hderiv₁ : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => Real.exp (-(s * y)) - 1 + s * y)
        (s * (1 - Real.exp (-(s * x)))) x := by
    intro x hx
    have hE : HasDerivAt (fun y : ℝ => Real.exp (-(s * y)))
        (-s * Real.exp (-(s * x))) x := by
      convert ((hasDerivAt_id x).const_mul s).neg.exp using 1
      · funext y
        dsimp [id]
      · dsimp [id]
        ring
    convert (hE.sub_const 1).add ((hasDerivAt_id x).const_mul s) using 1
    · funext y
      dsimp [id]
    · ring
  have hderiv₁v : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => y ^ (-θ) / (-θ)) (x ^ (-1 - θ)) x := by
    intro x hx
    convert (Real.hasDerivAt_rpow_const (x := x) (p := -θ) (Or.inl hx.ne')).div_const (-θ)
      using 1
    field_simp [show -θ ≠ 0 by linarith]
    ring_nf
  have hint₁ : IntegrableOn (fun x : ℝ =>
      (s * (1 - Real.exp (-(s * x)))) * (x ^ (-θ) / (-θ))) (Ioi 0) := by
    have h := (integrableOn_oneSubExp_rpow_aux hθ₁ hθ₂ hs.le).const_mul (s / (-θ))
    apply IntegrableOn.congr_fun h
    · intro x _
      dsimp only
      ring
    · exact measurableSet_Ioi
  have hparts₁ := integral_Ioi_mul_deriv_eq_deriv_mul hderiv₁ hderiv₁v
    (integrableOn_powKernel_aux hθ₁ hθ₂ hs.le) hint₁
    (by
      simpa only [Pi.mul_def, div_eq_mul_inv, mul_assoc] using
        tendsto_first_boundary_zero hθ₁ hθ₂ hs.le)
    (by simpa only [Pi.mul_def, div_eq_mul_inv, mul_assoc] using tendsto_first_boundary_top hθ₁ hs)
  simp only [zero_sub, sub_zero] at hparts₁
  have hfirst : (∫ x in Ioi (0 : ℝ),
      (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) =
      (s / θ) * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(s * x))) * x ^ (-θ) := by
    calc
      _ = -∫ x in Ioi (0 : ℝ),
          (s * (1 - Real.exp (-(s * x)))) * (x ^ (-θ) / (-θ)) := hparts₁
      _ = -(s / (-θ)) * ∫ x in Ioi (0 : ℝ),
          (1 - Real.exp (-(s * x))) * x ^ (-θ) := by
        rw [← integral_neg, ← integral_const_mul]
        congr 1
        funext x
        ring
      _ = _ := by ring
  have hderiv₂ : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => 1 - Real.exp (-(s * y)))
        (s * Real.exp (-(s * x))) x := by
    intro x hx
    have hE : HasDerivAt (fun y : ℝ => Real.exp (-(s * y)))
        (-s * Real.exp (-(s * x))) x := by
      convert ((hasDerivAt_id x).const_mul s).neg.exp using 1
      · funext y
        dsimp [id]
      · dsimp [id]
        ring
    convert (hasDerivAt_const x (1 : ℝ)).sub hE using 1; ring
  have hderiv₂v : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => y ^ (1 - θ) / (1 - θ)) (x ^ (-θ)) x := by
    intro x hx
    convert (Real.hasDerivAt_rpow_const (x := x) (p := 1 - θ) (Or.inl hx.ne')).div_const (1 - θ)
      using 1
    field_simp [show 1 - θ ≠ 0 by linarith]
    ring_nf
  have hint₂ : IntegrableOn (fun x : ℝ =>
      (s * Real.exp (-(s * x))) * (x ^ (1 - θ) / (1 - θ))) (Ioi 0) := by
    have h := (integrableOn_exp_rpow_aux hθ₂ hs).const_mul (s / (1 - θ))
    apply IntegrableOn.congr_fun h
    · intro x _
      dsimp only
      ring
    · exact measurableSet_Ioi
  have hparts₂ := integral_Ioi_mul_deriv_eq_deriv_mul hderiv₂ hderiv₂v
    (integrableOn_oneSubExp_rpow_aux hθ₁ hθ₂ hs.le) hint₂
    (by
      simpa only [Pi.mul_def, div_eq_mul_inv, mul_assoc] using
        tendsto_second_boundary_zero hθ₁ hθ₂ hs.le)
    (by simpa only [Pi.mul_def, div_eq_mul_inv, mul_assoc] using tendsto_second_boundary_top hθ₁ hs)
  simp only [zero_sub, sub_zero] at hparts₂
  have hsecond : (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(s * x))) * x ^ (-θ)) =
      (s / (θ - 1)) * ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * x ^ (1 - θ) := by
    calc
      _ = -∫ x in Ioi (0 : ℝ),
          (s * Real.exp (-(s * x))) * (x ^ (1 - θ) / (1 - θ)) := hparts₂
      _ = -(s / (1 - θ)) * ∫ x in Ioi (0 : ℝ),
          Real.exp (-(s * x)) * x ^ (1 - θ) := by
        rw [← integral_neg, ← integral_const_mul]
        congr 1
        funext x
        ring
      _ = _ := by
        field_simp [show 1 - θ ≠ 0 by linarith]
        ring
  have hgamma : (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * x ^ (1 - θ)) =
      (1 / s) ^ (2 - θ) * Real.Gamma (2 - θ) := by
    simpa only [show 2 - θ - 1 = 1 - θ by ring, mul_comm] using
      (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2 - θ) (r := s) (by linarith) hs)
  have hinv : (1 / s) ^ (2 - θ) = s ^ (θ - 2) := by
    rw [one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    congr 1
    ring
  rw [hfirst, hsecond, hgamma, hinv, Gamma_two_sub_eq hθ₁ hθ₂]
  have hrpow : s ^ (2 : ℕ) * s ^ (θ - 2) = s ^ θ := by
    calc
      s ^ (2 : ℕ) * s ^ (θ - 2) = s ^ (2 : ℝ) * s ^ (θ - 2) := by rw [Real.rpow_two]
      _ = s ^ (2 + (θ - 2)) := (Real.rpow_add hs 2 (θ - 2)).symm
      _ = s ^ θ := by ring_nf
  calc
    s / θ * (s / (θ - 1) * (s ^ (θ - 2) * (θ * (θ - 1) * Real.Gamma (-θ)))) =
        (s ^ (2 : ℕ) * s ^ (θ - 2)) * Real.Gamma (-θ) := by
      field_simp [show θ ≠ 0 by linarith, show θ - 1 ≠ 0 by linarith]
    _ = Real.Gamma (-θ) * s ^ θ := by rw [hrpow]; ring

/-- With the compensation `s x 1_{x ≤ 1}` (cutoff `1`) instead of `s x`, the kernel integral is
`Γ(-θ) s^θ - s/(θ-1)`: compared with `integral_powKernel`, it loses `s ∫₁^∞ x^{-θ} dx = s/(θ-1)`. -/
theorem integral_powKernel_cutoff {θ s : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ =>
      (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) * x ^ (-1 - θ)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ),
      (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) * x ^ (-1 - θ)) =
      Real.Gamma (-θ) * s ^ θ - s / (θ - 1) := by
  let c : ℝ → ℝ := fun x => (if x ≤ 1 then 0 else s * x) * x ^ (-1 - θ)
  have hc : IntegrableOn c (Ioi 0) := by
    have hlocal : IntegrableOn c (Ioc 0 1) := by
      apply integrableOn_zero.congr_fun
      · intro x hx
        simp [c, hx.2]
      · exact measurableSet_Ioc
    have htail : IntegrableOn c (Ioi 1) := by
      have hp := (integrableOn_Ioi_rpow_of_lt (a := -θ) (by linarith) zero_lt_one).const_mul s
      apply IntegrableOn.congr_fun hp
      · intro x hx
        have hx0 : 0 < x := zero_lt_one.trans hx
        simp only [c, not_le.mpr hx, ↓reduceIte]
        rw [mul_assoc, rpow_one_add hx0]
        ring_nf
      · exact measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    exact ⟨hlocal, htail⟩
  have hk := integral_powKernel hθ₁ hθ₂ hs
  have hcut : IntegrableOn (fun x : ℝ =>
      (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) * x ^ (-1 - θ))
      (Ioi 0) := by
    apply IntegrableOn.congr_fun (hk.1.sub hc)
    · intro x _
      dsimp [c]
      split_ifs <;> ring
    · exact measurableSet_Ioi
  refine ⟨hcut, ?_⟩
  have hcint : (∫ x in Ioi (0 : ℝ), c x) = s / (θ - 1) := by
    calc
      (∫ x in Ioi (0 : ℝ), c x) = ∫ x in Ioi (1 : ℝ), c x := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (s := Ioi (1 : ℝ)) (t := Ioi 0) measurableSet_Ioi
          (fun x hx => zero_lt_one.trans hx) (by
            intro x hx
            have hx1 : x ≤ 1 := le_of_not_gt hx.2
            simp [c, hx1])]
      _ = ∫ x in Ioi (1 : ℝ), s * x ^ (-θ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx0 : 0 < x := zero_lt_one.trans hx
        simp only [c, not_le.mpr hx, ↓reduceIte]
        rw [mul_assoc, rpow_one_add hx0]
        ring_nf
      _ = s * ∫ x in Ioi (1 : ℝ), x ^ (-θ) := integral_const_mul _ _
      _ = s / (θ - 1) := by
        rw [integral_Ioi_rpow_of_lt (a := -θ) (by linarith) zero_lt_one]
        norm_num
        field_simp [show θ - 1 ≠ 0 by linarith, show 1 - θ ≠ 0 by linarith]
        have hi : (1 - θ) * (1 - θ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
        calc
          _ = s * (1 - θ) * (1 - θ)⁻¹ := by ring
          _ = s := by rw [mul_assoc, hi, mul_one]
  calc
    (∫ x in Ioi (0 : ℝ),
      (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) * x ^ (-1 - θ)) =
        (∫ x in Ioi (0 : ℝ),
          (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) - ∫ x in Ioi 0, c x := by
      rw [← integral_sub hk.1 hc]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp [c]
      split_ifs <;> ring
    _ = Real.Gamma (-θ) * s ^ θ - s / (θ - 1) := by rw [hk.2, hcint]

/-- On `(ε, ∞)`, `ε > 0`, the uncompensated and the mean-compensated kernels are
integrable, and they differ by the truncated mean `s ε^{1-θ}/(θ-1)`. -/
theorem integral_exp_sub_one_rpow_Ioi_eq {θ ε s : ℝ} (hθ₁ : 1 < θ) (hε : 0 < ε) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ => (Real.exp (-(s * x)) - 1) * x ^ (-1 - θ)) (Ioi ε) ∧
    IntegrableOn (fun x : ℝ => (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) (Ioi ε) ∧
    (∫ x in Ioi ε, (Real.exp (-(s * x)) - 1) * x ^ (-1 - θ)) =
      (∫ x in Ioi ε, (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) -
        s * ε ^ (1 - θ) / (θ - 1) := by
  have hu : IntegrableOn (fun x : ℝ => (Real.exp (-(s * x)) - 1) * x ^ (-1 - θ))
      (Ioi ε) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (-1 - θ)) (Ioi ε) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hε
    apply hp.mono'
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply ContinuousOn.mul (by fun_prop)
      exact continuousOn_id.rpow_const fun x hx => Or.inl (hε.trans hx).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hε.trans hx
      have he0 : 0 < Real.exp (-(s * x)) := Real.exp_pos _
      have he1 : Real.exp (-(s * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have habs : |Real.exp (-(s * x)) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      simpa using mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hx0.le _)
  have hc : IntegrableOn (fun x : ℝ => (s * x) * x ^ (-1 - θ)) (Ioi ε) := by
    have hp := (integrableOn_Ioi_rpow_of_lt (a := -θ) (by linarith) hε).const_mul s
    apply IntegrableOn.congr_fun hp
    · intro x hx
      dsimp only
      rw [mul_assoc, rpow_one_add (hε.trans hx)]
      ring_nf
    · exact measurableSet_Ioi
  have hk : IntegrableOn (fun x : ℝ =>
      (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) (Ioi ε) := by
    apply IntegrableOn.congr_fun (hu.add hc)
    · intro x _
      simp only [Pi.add_apply]
      ring
    · exact measurableSet_Ioi
  refine ⟨hu, hk, ?_⟩
  have hcint : (∫ x in Ioi ε, (s * x) * x ^ (-1 - θ)) =
      s * ε ^ (1 - θ) / (θ - 1) := by
    calc
      _ = ∫ x in Ioi ε, s * x ^ (-θ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [mul_assoc, rpow_one_add (hε.trans hx)]
        ring_nf
      _ = s * ∫ x in Ioi ε, x ^ (-θ) := integral_const_mul _ _
      _ = s * ε ^ (1 - θ) / (θ - 1) := by
        rw [integral_Ioi_rpow_of_lt (a := -θ) (by linarith) hε]
        field_simp [show θ - 1 ≠ 0 by linarith, show 1 - θ ≠ 0 by linarith]
        have hi : (1 - θ) * (1 - θ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
        calc
          _ = s * ε ^ (1 - θ) * (1 - θ) * (1 - θ)⁻¹ := by ring_nf
          _ = s * ε ^ (1 - θ) := by rw [mul_assoc, hi, mul_one]
  calc
    (∫ x in Ioi ε, (Real.exp (-(s * x)) - 1) * x ^ (-1 - θ)) =
        ((∫ x in Ioi ε, (Real.exp (-(s * x)) - 1) * x ^ (-1 - θ)) +
          ∫ x in Ioi ε, (s * x) * x ^ (-1 - θ)) -
            ∫ x in Ioi ε, (s * x) * x ^ (-1 - θ) := by ring
    _ = (∫ x in Ioi ε, (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ)) -
          ∫ x in Ioi ε, (s * x) * x ^ (-1 - θ) := by
      rw [← integral_add hu hc]
      congr 2
      funext x
      ring
    _ = _ := by rw [hcint]

/-- The truncated mean-compensated integrals converge to `Γ(-θ) s^θ` as the
cutoff `ε` decreases to `0`. -/
theorem tendsto_integral_powKernel_Ioi {θ s : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 2) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ =>
      ∫ x in Ioi ε, (Real.exp (-(s * x)) - 1 + s * x) * x ^ (-1 - θ))
      (𝓝[>] 0) (𝓝 (Real.Gamma (-θ) * s ^ θ)) := by
  have hcont := (integral_powKernel hθ₁ hθ₂ hs).1.continuousWithinAt_Ici_primitive_Ioi
  have h := hcont.tendsto.mono_left
    (nhdsWithin_mono 0 (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0))
  simpa only [(integral_powKernel hθ₁ hθ₂ hs).2] using h

end
end BGW.Analysis.StableKernel
