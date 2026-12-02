/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAssembly
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAperiodicity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lattice Fourier estimate at an arbitrary real scale

For a lattice sum law at a positive real scale, the scaled atom is a Fourier integral of the
centered characteristic power. Its distance to the standard Gaussian density splits into a fixed
central band, a Gaussian band and a tail with an inverse-square bound. The central band is
controlled by the third absolute central moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace BGW.Probability.BridgeConvergence

private theorem bd_charFun_sub_variance (ν : PMF ℕ)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure) (t : ℝ) :
    ‖centeredStepCharFun ν t - (1 - stepVariance ν * t ^ 2 / 2 : ℝ)‖ ≤
      |t| ^ 3 * stepThirdCentralMoment ν := by
  have : IsProbabilityMeasure (stepRealMeasure ν) := by
    unfold stepRealMeasure
    infer_instance
  have hi1 := integrable_stepReal_pow _ 1 h1
  have hi2 := integrable_stepReal_pow _ 2 h2
  have hc1 : Integrable (fun x : ℝ => x - stepMean ν) (stepRealMeasure ν) := by
    convert hi1.sub (integrable_const (stepMean ν)) using 1
    ext x
    simp
  have hc2 : Integrable (fun x : ℝ => (x - stepMean ν) ^ 2) (stepRealMeasure ν) := by
    convert (hi2.sub (hi1.const_mul (2 * stepMean ν))).add
      (integrable_const (stepMean ν ^ 2)) using 1
    ext x
    simp
    ring
  have ht := norm_centeredStepCharFun_sub ν (by simpa using hi1)
    (by simpa only [pow_one, stepRawMoment_one] using integral_stepReal_pow _ 1 h1)
    hc1 hc2 (integrable_central_third _ h1 h2 h3) t
  rw [stepCentralVariance_eq _ h1 h2] at ht
  unfold stepVariance
  rw [← stepRawMoment_two, ← stepRawMoment_one]
  push_cast
  rw [stepRawMoment_one]
  push_cast at ht ⊢
  exact ht

private theorem bd_scaled_atom (ν : PMF ℕ) {B : ℝ} (hB : 0 < B) (k : ℕ) (z : ℤ) :
    ((B * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in -(B * Real.pi)..(B * Real.pi),
          Complex.exp (-(((z : ℝ) - k * stepMean ν) / B) * t * Complex.I) *
            centeredStepCharFun ν (t / B) ^ k := by
  let m : ℝ := stepMean ν
  let Y : ℝ := ((z : ℝ) - k * m) / B
  have hs : B ≠ 0 := hB.ne'
  have h := sumMeasureZ_atom_eq_integral ν k z
  have hcenter (t : ℝ) :
      Complex.exp (-(z : ℝ) * t * Complex.I) * stepCharFun ν t ^ k =
        Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) *
          centeredStepCharFun ν t ^ k := by
    rw [centeredStepCharFun_eq, mul_pow, ← Complex.exp_nat_mul]
    rw [show Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) *
        (Complex.exp (k * (-t * stepMean ν * Complex.I)) * stepCharFun ν t ^ k) =
        (Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) *
          Complex.exp (k * (-t * stepMean ν * Complex.I))) * stepCharFun ν t ^ k by ring]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hcenter] at h
  let F : ℝ → ℂ := fun t => Complex.exp (-Y * t * Complex.I) *
    centeredStepCharFun ν (t / B) ^ k
  have hscale : (∫ t in -Real.pi..Real.pi,
      Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) * centeredStepCharFun ν t ^ k) =
      (B⁻¹ : ℂ) * ∫ t in -(B * Real.pi)..(B * Real.pi), F t := by
    have hi := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi)
      (c := B) F hs
    convert hi using 1
    · apply intervalIntegral.integral_congr
      intro t _ht
      dsimp [F, Y, m]
      have ht : B * t / B = t := by field_simp
      rw [ht]
      have hs0c : (B : ℂ) ≠ 0 := by exact_mod_cast hs
      congr 2
      push_cast
      field_simp [hs0c]
    · rw [RCLike.real_smul_eq_coe_mul]
      push_cast
      congr 1
      ring_nf
  rw [hscale] at h
  have hs0c : (B : ℂ) ≠ 0 := by exact_mod_cast hs
  let I : ℂ := ∫ t in -(B * Real.pi)..(B * Real.pi),
    Complex.exp (-↑(((z : ℝ) - k * stepMean ν) / B) * t * Complex.I) *
      centeredStepCharFun ν (t / B) ^ k
  change ((2 * Real.pi : ℝ) : ℂ) * ((sumMeasureZ ν k {z}).toReal : ℂ) =
    (B : ℂ)⁻¹ * I at h
  have hI : (∫ t in -(B * Real.pi)..(B * Real.pi),
      Complex.exp (-(((z : ℝ) - k * stepMean ν) / B) * t * Complex.I) *
        centeredStepCharFun ν (t / B) ^ k) = I := by
    dsimp only [I]
    apply intervalIntegral.integral_congr
    intro t _ht
    push_cast
    field_simp [hs0c]
  rw [hI]
  calc
    _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (B : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) * ((sumMeasureZ ν k {z}).toReal : ℂ)) := by
      push_cast
      field_simp [Real.pi_ne_zero]
    _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (B : ℂ) * ((B : ℂ)⁻¹ * I) := by
      rw [h]
    _ = _ := by
      field_simp [hs0c]

private theorem bd_integral_sides_le (F : ℝ → ℂ) (hF : Continuous F) (H : ℝ → ℝ)
    {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hH : IntervalIntegrable H volume X Y)
    (hb : ∀ u : ℝ, X ≤ |u| → |u| ≤ Y → ‖F u‖ ≤ H |u|) :
    ‖∫ u in X..Y, F u‖ + ‖∫ u in -Y..-X, F u‖ ≤ 2 * ∫ u in X..Y, H u := by
  have h1 : ‖∫ u in X..Y, F u‖ ≤ ∫ u in X..Y, H u := by
    refine (intervalIntegral.norm_integral_le_integral_norm hXY).trans ?_
    apply intervalIntegral.integral_mono_on hXY (hF.norm.intervalIntegrable _ _) hH
    intro u hu
    have hu0 : 0 ≤ u := hX.trans hu.1
    have h := hb u (by rw [abs_of_nonneg hu0]; exact hu.1) (by rw [abs_of_nonneg hu0]; exact hu.2)
    rwa [abs_of_nonneg hu0] at h
  have h2 : ‖∫ u in -Y..-X, F u‖ ≤ ∫ u in X..Y, H u := by
    rw [← intervalIntegral.integral_comp_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hXY).trans ?_
    apply intervalIntegral.integral_mono_on hXY
      ((hF.comp continuous_neg).norm.intervalIntegrable _ _) hH
    intro u hu
    have hu0 : 0 ≤ u := hX.trans hu.1
    have h := hb (-u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu.1)
      (by rw [abs_neg, abs_of_nonneg hu0]; exact hu.2)
    rwa [abs_neg, abs_of_nonneg hu0] at h
  linarith


private theorem bd_pieces (ν : PMF ℕ) {k : ℕ} (z : ℤ)
    (Y B A X E D : ℝ) (hA : 8 ≤ A) (hAX : A ≤ X) (hXB : X ≤ B * Real.pi) (hD : 0 ≤ D)
    (hcentral : ∀ u : ℝ, |u| ≤ A →
      ‖centeredStepCharFun ν (u / B) ^ k - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ E)
    (hgauss : ∀ u : ℝ, A ≤ |u| → |u| ≤ X →
      ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ Real.exp (-(1 / 8) * |u| ^ 2))
    (hpow : ∀ u : ℝ, X ≤ |u| → |u| ≤ B * Real.pi →
      ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ D * |u| ^ (-2 : ℤ))
    (hscaled : ((B * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -(B * Real.pi)..(B * Real.pi),
        Complex.exp (-Y * u * Complex.I) * centeredStepCharFun ν (u / B) ^ k) :
    |B * (sumMeasureZ ν k {z}).toReal - normalDensity 1 Y| ≤
      (2 * Real.pi)⁻¹ * (2 * A * E + 4 * Real.exp (-A) + 2 * (D / X)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = B * Real.pi := ⟨_, rfl⟩
  rw [← hP] at hXB hscaled hpow
  let F : ℝ → ℂ := fun u => Complex.exp (-Y * u * Complex.I) *
    centeredStepCharFun ν (u / B) ^ k
  let G : ℝ → ℂ := fun u => Complex.exp (-Y * u * Complex.I - ((1 : ℝ) : ℂ) * u ^ 2 / 2)
  have hFcont : Continuous F := by
    apply Continuous.mul (by fun_prop)
    exact ((continuous_centeredStepCharFun ν).comp (by fun_prop)).pow k
  have hFint (x y : ℝ) : IntervalIntegrable F volume x y := hFcont.intervalIntegrable _ _
  have hG : Integrable G := integrable_centeredGaussianCharFun one_pos Y
  have hnormF (u : ℝ) : ‖F u‖ = ‖centeredStepCharFun ν (u / B)‖ ^ k := by
    rw [show F u = Complex.exp (-Y * u * Complex.I) * centeredStepCharFun ν (u / B) ^ k
      from rfl, norm_mul, norm_pow]
    have he : ‖Complex.exp (-Y * u * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    rw [he, one_mul]
  have hA0 : 0 ≤ A := by linarith
  have hX : 0 < X := by linarith
  have hP1 : ‖∫ u in A..X, F u‖ + ‖∫ u in -X..-A, F u‖ ≤ 2 * Real.exp (-A) := by
    have h := bd_integral_sides_le F hFcont (fun x => Real.exp (-(1 / 8) * x ^ 2)) hA0 hAX
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(1 / 8) * x ^ 2)).intervalIntegrable
        _ _)
      (fun u h1 h2 => by rw [hnormF]; exact hgauss u h1 h2)
    refine h.trans ?_
    have hI : ∫ u in A..X, Real.exp (-(1 / 8) * u ^ 2) ≤ Real.exp (-A) := by
      rw [intervalIntegral.integral_of_le hAX]
      refine (setIntegral_mono_set
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).integrableOn
        (Filter.Eventually.of_forall (fun t => Real.exp_nonneg _))
        (Filter.Eventually.of_forall (fun t ht => ht.1))).trans ?_
      exact integral_Ioi_exp_neg_sq_le (1 / 8) A (by norm_num) (by linarith) (by linarith)
    linarith
  have hP3 : ‖∫ u in X..P, F u‖ + ‖∫ u in -P..-X, F u‖ ≤ 2 * (D / X) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc X P := by
      rw [Set.uIcc_of_le hXB]
      intro h
      linarith [h.1]
    have h := bd_integral_sides_le F hFcont (fun x => D * x ^ (-2 : ℤ)) hX.le hXB
      ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul D)
      (fun u h1 h2 => by rw [hnormF]; exact hpow u h1 h2)
    refine h.trans ?_
    have hint : ∫ x in X..P, x ^ (-2 : ℤ) = X⁻¹ - P⁻¹ := by
      rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
      norm_num
      ring
    rw [intervalIntegral.integral_const_mul, hint]
    have hPpos : 0 < P := lt_of_lt_of_le hX hXB
    have hPinv : 0 ≤ P⁻¹ := inv_nonneg.mpr hPpos.le
    have hle : D * (X⁻¹ - P⁻¹) ≤ D * X⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hD
    rw [div_eq_mul_inv]
    linarith
  have hC : ‖∫ u in -A..A, (F u - G u)‖ ≤ 2 * A * E := by
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -A) (b := A) (f := fun u => F u - G u) (C := E) (by
        intro u hu
        rw [Set.uIoc_of_le (by linarith : -A ≤ A)] at hu
        rw [show F u - G u = Complex.exp (-Y * u * Complex.I) *
            (centeredStepCharFun ν (u / B) ^ k - Complex.exp (-(u : ℂ) ^ 2 / 2)) by
          simp only [F, G]
          rw [mul_sub]
          congr 1
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring]
        rw [norm_mul]
        have he : ‖Complex.exp (-Y * u * Complex.I)‖ = 1 := by
          simp [Complex.norm_exp, Complex.mul_re]
        rw [he, one_mul]
        exact hcentral u (abs_le.mpr ⟨hu.1.le, hu.2⟩))
    have hlen : |A - (-A)| = 2 * A := by
      rw [show A - (-A) = 2 * A by ring, abs_of_nonneg (by linarith)]
    rw [hlen] at hconst
    exact hconst.trans_eq (by ring)
  have hGout : ‖∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u‖ ≤ 2 * Real.exp (-A) :=
    norm_gaussian_complement_le Y 1 A one_pos hA0 (by linarith) (by linarith)
  have hIntGcentral : (∫ u in -A..A, G u) = ∫ u in Set.Ioc (-A) A, G u := by
    rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
  have hGadd : (∫ u in Set.Ioc (-A) A, G u) + ∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u =
      ∫ u : ℝ, G u := integral_add_compl measurableSet_Ioc hG
  have hD5 : (∫ u in -P..P, F u) =
      (∫ u in -P..-X, F u) + (∫ u in -X..-A, F u) + (∫ u in -A..A, F u) +
        (∫ u in A..X, F u) + (∫ u in X..P, F u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) X) (hFint X P),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) A) (hFint A X),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-A)) (hFint (-A) A),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-X)) (hFint (-X) (-A))]
  have hCInt : (∫ u in -A..A, (F u - G u)) =
      (∫ u in -A..A, F u) - ∫ u in Set.Ioc (-A) A, G u := by
    rw [intervalIntegral.integral_sub (hFint _ _) hG.intervalIntegrable, hIntGcentral]
  have hreal : B * (sumMeasureZ ν k {z}).toReal - normalDensity 1 Y =
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((∫ u in -P..P, F u) - ∫ u : ℝ, G u)).re := by
    change ((B * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -P..P, F u at hscaled
    have hsre : B * (sumMeasureZ ν k {z}).toReal =
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -P..P, F u).re := by
      simpa using congrArg Complex.re hscaled
    rw [normalDensity_eq_integral one_pos Y, hsre]
    simp only [← Complex.ofReal_inv, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [hreal]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  have hnorm : ‖(((2 * Real.pi : ℝ)⁻¹ : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsplit : (∫ u in -P..P, F u) - ∫ u : ℝ, G u =
      ((∫ u in -P..-X, F u) + (∫ u in X..P, F u)) +
        ((∫ u in -X..-A, F u) + (∫ u in A..X, F u)) +
          (∫ u in -A..A, (F u - G u)) - ∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u := by
    rw [hCInt, hD5]
    linear_combination hGadd
  rw [hsplit]
  have t1 := norm_add_le (∫ u in -P..-X, F u) (∫ u in X..P, F u)
  have t3 := norm_add_le (∫ u in -X..-A, F u) (∫ u in A..X, F u)
  have t4 := norm_sub_le (((∫ u in -P..-X, F u) + (∫ u in X..P, F u)) +
        ((∫ u in -X..-A, F u) + (∫ u in A..X, F u)) +
          (∫ u in -A..A, (F u - G u))) (∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u)
  have t5 := norm_add_le (((∫ u in -P..-X, F u) + (∫ u in X..P, F u)) +
        ((∫ u in -X..-A, F u) + (∫ u in A..X, F u))) (∫ u in -A..A, (F u - G u))
  have t6 := norm_add_le ((∫ u in -P..-X, F u) + (∫ u in X..P, F u))
        ((∫ u in -X..-A, F u) + (∫ u in A..X, F u))
  linarith

private theorem bd_central_row_bound (ν : PMF ℕ) {n : ℕ} {σ B L A u : ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hB : 0 < B) (hv : stepVariance ν = σ ^ 2)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hL : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 ≤ L)
    (hκ : σ * Real.sqrt n ≤ 2 * B) (hA : 0 ≤ A) (hu : |u| ≤ A)
    (hn1 : 2 * A ^ 2 ≤ (n : ℝ)) (hn2 : |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 ≤ 2) :
    ‖centeredStepCharFun ν (u / B) ^ n - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤
      8 * L * A ^ 3 * (Real.sqrt n)⁻¹ + 4 * A ^ 4 * ((n : ℝ))⁻¹ +
        |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hsdef] at hκ ⊢
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hN
  have hs2 : s ^ 2 = n := by rw [hsdef]; exact Real.sq_sqrt hN.le
  have hw : |u / B| ≤ A / B := by
    rw [abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right hu hB.le
  have hw2 : (u / B) ^ 2 ≤ (A / B) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hσB : σ / B ≤ 2 / s := by
    rw [div_le_div_iff₀ hB hs]
    linarith
  have hσB0 : 0 ≤ σ / B := by positivity
  set M := stepThirdCentralMoment ν with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef, stepThirdCentralMoment]
    exact integral_nonneg fun x => by positivity
  have hid : σ ^ 2 - B ^ 2 / n = B ^ 2 / n * (σ ^ 2 * n / B ^ 2 - 1) := by
    field_simp
  have hb3 : (n : ℝ) * (|stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) ≤
      |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 := by
    rw [hv, hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < B ^ 2 / n)]
    calc
      (n : ℝ) * (B ^ 2 / n * |σ ^ 2 * n / B ^ 2 - 1| * (u / B) ^ 2) ≤
          n * (B ^ 2 / n * |σ ^ 2 * n / B ^ 2 - 1| * (A / B) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 := by
        field_simp
  have hb2 : (n : ℝ) * (stepVariance ν * (u / B) ^ 2 / 2) ^ 2 ≤ 4 * A ^ 4 * ((n : ℝ))⁻¹ := by
    rw [hv]
    have hσ4 : (σ / B) ^ 4 ≤ (2 / s) ^ 4 := pow_le_pow_left₀ hσB0 hσB 4
    have hbase : σ ^ 2 * (u / B) ^ 2 / 2 ≤ σ ^ 2 * (A / B) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (sq_nonneg σ)) (by norm_num)
    calc
      (n : ℝ) * (σ ^ 2 * (u / B) ^ 2 / 2) ^ 2 ≤ n * (σ ^ 2 * (A / B) ^ 2 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 2) hN.le
      _ = n * (A ^ 4 * (σ / B) ^ 4 / 4) := by ring
      _ ≤ n * (A ^ 4 * (2 / s) ^ 4 / 4) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hσ4 (by positivity)) (by norm_num)
      _ = 4 * A ^ 4 * ((n : ℝ))⁻¹ := by
        rw [← hs2]
        field_simp
        ring
  have hb1 : (n : ℝ) * (M * |u / B| ^ 3) ≤ 8 * L * A ^ 3 * s⁻¹ := by
    have hM : M * |u / B| ^ 3 ≤ L * σ ^ 3 * (A / B) ^ 3 :=
      mul_le_mul hL (pow_le_pow_left₀ (abs_nonneg _) hw 3) (by positivity) (by positivity)
    have hσ3 : (σ / B) ^ 3 ≤ (2 / s) ^ 3 := pow_le_pow_left₀ hσB0 hσB 3
    calc
      (n : ℝ) * (M * |u / B| ^ 3) ≤ n * (L * σ ^ 3 * (A / B) ^ 3) :=
        mul_le_mul_of_nonneg_left hM hN.le
      _ = n * (L * A ^ 3 * (σ / B) ^ 3) := by ring
      _ ≤ n * (L * A ^ 3 * (2 / s) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact mul_le_mul_of_nonneg_left hσ3 (by positivity)
      _ = 8 * L * A ^ 3 * s⁻¹ := by
        rw [← hs2]
        field_simp
        ring
  have hvu : stepVariance ν * (u / B) ^ 2 / 2 ≤ 1 := by
    rw [hv]
    have hσ2 : (σ / B) ^ 2 ≤ (2 / s) ^ 2 := pow_le_pow_left₀ hσB0 hσB 2
    have e1 : σ ^ 2 * (A / B) ^ 2 = A ^ 2 * (σ / B) ^ 2 := by ring
    have e2 : A ^ 2 * (2 / s) ^ 2 = 4 * A ^ 2 / n := by
      rw [← hs2]
      field_simp
      ring
    have h4 : 4 * A ^ 2 / n ≤ 2 := by
      rw [div_le_iff₀ hN]
      linarith
    have h5 : σ ^ 2 * (u / B) ^ 2 ≤ σ ^ 2 * (A / B) ^ 2 :=
      mul_le_mul_of_nonneg_left hw2 (sq_nonneg σ)
    have h6 : A ^ 2 * (σ / B) ^ 2 ≤ A ^ 2 * (2 / s) ^ 2 :=
      mul_le_mul_of_nonneg_left hσ2 (sq_nonneg A)
    linarith
  have hd : |stepVariance ν - B ^ 2 / n| * (u / B) ^ 2 / 2 ≤ 1 := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h7 : |stepVariance ν - B ^ 2 / n| * (u / B) ^ 2 ≤ 2 := by
      by_contra hcon
      have hcon' := not_le.mp hcon
      have : (n : ℝ) * 2 < n * (|stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) :=
        mul_lt_mul_of_pos_left hcon' hN
      linarith
    linarith
  have htay := bd_charFun_sub_variance ν h1 h2 h3 (u / B)
  rw [← hMdef] at htay
  have hpow := norm_centered_pow_sub_gaussian_pow (centeredStepCharFun ν (u / B)) (u / B)
    (stepVariance ν) (B ^ 2 / n) M n (norm_centeredStepCharFun_le ν _)
    (by rw [hv]; positivity) (by positivity) hvu hd htay
  have hexp : (Complex.exp (-((B ^ 2 / n : ℝ) : ℂ) * ((u / B : ℝ) : ℂ) ^ 2 / 2)) ^ n =
      Complex.exp (-(u : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  rw [hexp] at hpow
  refine hpow.trans ?_
  have hsplit : (n : ℝ) * (M * |u / B| ^ 3 + (stepVariance ν * (u / B) ^ 2 / 2) ^ 2 +
      |stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) =
      n * (M * |u / B| ^ 3) + n * (stepVariance ν * (u / B) ^ 2 / 2) ^ 2 +
        n * (|stepVariance ν - B ^ 2 / n| * (u / B) ^ 2) := by ring
  rw [hsplit]
  linarith


/-- One-row lattice Gaussian estimate at a real scale `B`: the central band is controlled by
the third absolute central moment, the Gaussian band and the inverse-square tail are inputs. -/
private theorem bd_row_error_le (ν : PMF ℕ) {n xn : ℕ} (z : ℤ) {σ B L A X D : ℝ}
    (hn1 : 1 ≤ n) (hσ : 0 < σ) (hσdef : σ = Real.sqrt (stepVariance ν))
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hL : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 ≤ L)
    (hB : 0 < B) (hκ : σ * Real.sqrt n ≤ 2 * B)
    (hA8 : 8 ≤ A) (hAX : A ≤ X) (hXB : X ≤ B * Real.pi) (hD : 0 ≤ D)
    (hnA : 2 * A ^ 2 ≤ (n : ℝ)) (hd2 : |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2 ≤ 2)
    (hnm : (n : ℝ) * stepMean ν = xn)
    (hgauss : ∀ u : ℝ, A ≤ |u| → |u| ≤ X →
      ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(1 / 8) * |u| ^ 2))
    (hpow : ∀ u : ℝ, X ≤ |u| → |u| ≤ B * Real.pi →
      ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ D * |u| ^ (-2 : ℤ)) :
    |B * (sumMeasureZ ν n {(xn : ℤ) + z}).toReal - normalDensity 1 ((z : ℝ) / B)| ≤
      (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
        4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / B ^ 2 - 1| * A ^ 2) +
          4 * Real.exp (-A) + 2 * (D / X)) := by
  have hv0 : 0 < stepVariance ν := by
    rw [hσdef] at hσ
    exact Real.sqrt_pos.mp hσ
  have hv : stepVariance ν = σ ^ 2 := by
    rw [hσdef]
    exact (Real.sq_sqrt hv0.le).symm
  have hs := bd_scaled_atom ν hB n ((xn : ℤ) + z)
  have hnmc : (n : ℂ) * (stepMean ν : ℂ) = (xn : ℂ) := by exact_mod_cast hnm
  have hs' : ((B * (sumMeasureZ ν n {(xn : ℤ) + z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -(B * Real.pi)..(B * Real.pi),
        Complex.exp (-(((z : ℝ) / B : ℝ) : ℂ) * u * Complex.I) *
          centeredStepCharFun ν (u / B) ^ n := by
    rw [hs]
    congr 2
    funext t
    congr 1
    push_cast
    rw [hnmc]
    ring_nf
  exact bd_pieces ν ((xn : ℤ) + z) ((z : ℝ) / B) B A X _ D hA8 hAX hXB hD
    (fun u hu => bd_central_row_bound ν hn1 hσ hB hv h1 h2 h3 hL hL0 hκ
      (by linarith only [hA8]) hu hnA hd2) hgauss hpow hs'

end BGW.Probability.BridgeConvergence
