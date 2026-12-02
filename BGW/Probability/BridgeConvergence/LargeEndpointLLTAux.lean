/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxTilted
public import Mathlib.RingTheory.Polynomial.Pochhammer

import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAssembly
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Power-series derivatives and lattice Fourier bounds for large-endpoint asymptotics

Absolute convergence on an open complex disc permits termwise iterated differentiation. Local
uniform bounds are obtained by comparing polynomial weights with a slightly larger geometric
radius.

For a lattice sum law at an arbitrary positive real scale, the scaled atom is a Fourier integral
of the centered characteristic power. Its distance to the standard Gaussian density splits into
a fixed central band, a Gaussian band, a compact annulus with a geometric bound and a tail with
an integrable inverse-square bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace BGW.Probability.BridgeConvergence

private theorem summable_abs_coefficient_power (a : ℕ → ℝ) (F : ℂ → ℂ) {ρ r : ℝ}
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => (a j : ℂ) * w ^ j) (F w))
    (hr0 : 0 ≤ r) (hr : r < ρ) :
    Summable (fun j : ℕ => |a j| * r ^ j) := by
  have hs := (hF (r : ℂ)
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr)).summable.norm
  apply hs.congr
  intro j
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr0]

private theorem summableLocallyUniformly_iteratedDeriv_monomial
    (a : ℕ → ℝ) (F : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => (a j : ℂ) * w ^ j) (F w))
    (k : ℕ) :
    SummableLocallyUniformlyOn
      (fun j : ℕ => iteratedDerivWithin k
        (fun w : ℂ => (a j : ℂ) * w ^ j) {w : ℂ | ‖w‖ < ρ})
      {w : ℂ | ‖w‖ < ρ} := by
  classical
  apply SummableLocallyUniformlyOn_of_locally_bounded
    (isOpen_lt continuous_norm continuous_const)
  intro K hKρ hK
  obtain ⟨q₀, hq₀ρ, hKq₀⟩ : ∃ q : ℝ, q < ρ ∧ ∀ w ∈ K, ‖w‖ ≤ q := by
    by_cases hne : K.Nonempty
    · obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z‖, hKρ hzK, fun w hw => hzmax hw⟩
    · exact ⟨0, hρ, by simp [Set.not_nonempty_iff_eq_empty.mp hne]⟩
  let q : ℝ := max q₀ (ρ / 4)
  let s : ℝ := (q + ρ) / 2
  let γ : ℝ := Real.log (s / q)
  have hq : 0 < q := lt_of_lt_of_le (by positivity : 0 < ρ / 4) (le_max_right _ _)
  have hqρ : q < ρ := max_lt hq₀ρ (by linarith)
  have hqs : q < s := by dsimp [s]; linarith [hqρ]
  have hsρ : s < ρ := by dsimp [s]; linarith [hqρ]
  let C : ℝ := polynomialExpFactor k γ / q ^ k
  have hγ : 0 < γ := Real.log_pos ((one_lt_div hq).mpr hqs)
  have hs : Summable (fun j : ℕ => C * (|a j| * s ^ j)) :=
    (summable_abs_coefficient_power a F hF (by positivity) hsρ).mul_left C
  refine ⟨fun j => C * (|a j| * s ^ j), hs, fun j w hw => ?_⟩
  have hwρ : ‖w‖ < ρ :=
    (hKq₀ w hw).trans_lt ((le_max_left q₀ (ρ / 4)).trans_lt hqρ)
  rw [iteratedDerivWithin_of_isOpen (isOpen_lt continuous_norm continuous_const) hwρ,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_pow]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, norm_pow]
  have hd : (j.descFactorial k : ℝ) ≤ (j : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow j k
  have hbound : ‖w‖ ≤ q := (hKq₀ w hw).trans (le_max_left _ _)
  by_cases hjk : j < k
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjk]
    simp only [Nat.cast_zero, zero_mul, mul_zero]
    apply mul_nonneg
    · apply div_nonneg
      · rw [polynomialExpFactor]
        positivity
      · positivity
    · positivity
  have hkj : k ≤ j := Nat.le_of_not_gt hjk
  have hwpow : ‖w‖ ^ (j - k) ≤ q ^ (j - k) := pow_le_pow_left₀ (norm_nonneg w) hbound _
  calc
    |(a j)| * ((j.descFactorial k : ℝ) * ‖w‖ ^ (j - k)) ≤
        |a j| * ((j : ℝ) ^ k * q ^ (j - k)) := by
      gcongr
    _ ≤ |a j| * ((polynomialExpFactor k γ * Real.exp (γ * (j : ℝ))) * q ^ (j - k)) := by
      gcongr
      exact polynomial_mul_exp_le k hγ j
    _ = C * (|a j| * s ^ j) := by
      have hexp : Real.exp (γ * (j : ℝ)) = (s / q) ^ j := by
        rw [mul_comm, Real.exp_nat_mul, show γ = Real.log (s / q) by rfl,
          Real.exp_log (div_pos (by positivity) hq)]
      have hqpow : q ^ j = q ^ (j - k) * q ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp, div_pow]
      dsimp [C]
      field_simp [pow_ne_zero k hq.ne']
      calc
        |a j| * polynomialExpFactor k γ * s ^ j * q ^ (j - k) * q ^ k =
            |a j| * polynomialExpFactor k γ * s ^ j * (q ^ (j - k) * q ^ k) := by
          ring
        _ = |a j| * polynomialExpFactor k γ * s ^ j * q ^ j := by rw [← hqpow]

/-- A real-coefficient series summing to `F` throughout the disc of radius `ρ` differentiates
termwise at every interior point. The `j < p` terms vanish with `Nat.descFactorial`. -/
theorem hasSum_iteratedDeriv_of_hasSum_ball (a : ℕ → ℝ) (F : ℂ → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => (a j : ℂ) * w ^ j) (F w)) {w : ℂ} (hw : ‖w‖ < ρ) (p : ℕ) :
    HasSum (fun j : ℕ => (j.descFactorial p : ℂ) * (a j : ℂ) * w ^ (j - p))
      (iteratedDeriv p F w) := by
  let S : Set ℂ := {w : ℂ | ‖w‖ < ρ}
  have hS : IsOpen S := isOpen_lt continuous_norm continuous_const
  have hfun : F =ᶠ[𝓝[S] w] fun w : ℂ => ∑' j : ℕ, (a j : ℂ) * w ^ j := by
    filter_upwards [(self_mem_nhdsWithin : S ∈ 𝓝[S] w)] with y hy
    exact (hF y hy).tsum_eq.symm
  have hsw : Summable (fun j : ℕ => (a j : ℂ) * w ^ j) := (hF w hw).summable
  have hsum : ∀ y ∈ S, Summable (fun j : ℕ => (a j : ℂ) * y ^ j) :=
    fun y hy => (hF y hy).summable
  have hdiff : ∀ j k y, k ≤ p → y ∈ S → DifferentiableAt ℂ
      (iteratedDerivWithin k (fun z : ℂ => (a j : ℂ) * z ^ j) S) y := by
    intro j k y hk hy
    have hsmooth : ContDiff ℂ (k + 1) (fun z : ℂ => (a j : ℂ) * z ^ j) :=
      contDiff_const.mul (contDiff_id.pow j)
    have hbase : DifferentiableAt ℂ (iteratedDeriv k (fun z : ℂ => (a j : ℂ) * z ^ j)) y :=
      hsmooth.differentiable_iteratedDeriv' k y
    apply hbase.congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds hy] with z hz
    exact iteratedDerivWithin_of_isOpen (n := k) hS hz
  have hD := iteratedDerivWithin_tsum p hS hw hsum
    (fun k _ _ => summableLocallyUniformly_iteratedDeriv_monomial a F hρ hF k) hdiff
  have hFw : iteratedDerivWithin p F S w = iteratedDerivWithin p
      (fun z : ℂ => ∑' j : ℕ, (a j : ℂ) * z ^ j) S w :=
    hfun.iteratedDerivWithin_eq (hfun.eq_of_nhdsWithin hw)
  rw [← hFw, iteratedDerivWithin_of_isOpen hS hw] at hD
  have heq : iteratedDeriv p F w =
      ∑' j : ℕ, (j.descFactorial p : ℂ) * (a j : ℂ) * w ^ (j - p) := by
    rw [hD]
    apply tsum_congr
    intro j
    rw [iteratedDerivWithin_of_isOpen hS hw, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    ring
  rw [heq]
  by_cases hp : p = 0
  · subst p
    simpa using hsw.hasSum
  · have hloc := summableLocallyUniformly_iteratedDeriv_monomial a F hρ hF p
    have hs := hloc.summable hw
    have hs' : Summable
        (fun j : ℕ => (j.descFactorial p : ℂ) * (a j : ℂ) * w ^ (j - p)) := by
      apply hs.congr
      intro j
      rw [iteratedDerivWithin_of_isOpen hS hw, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      ring
    exact hs'.hasSum


/-- Multiplication by `b ^ p` turns the differentiated monomial series into the falling-factorial
moment series, without truncated powers. -/
theorem hasSum_descFactorial_of_hasSum_ball (a : ℕ → ℝ) (F : ℂ → ℂ) {ρ b : ℝ}
    (hρ : 0 < ρ) (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => (a j : ℂ) * w ^ j) (F w)) (hb : 0 < b) (hbρ : b < ρ) (p : ℕ) :
    HasSum (fun j : ℕ => (j.descFactorial p : ℂ) * (a j : ℂ) * (b : ℂ) ^ j)
      ((b : ℂ) ^ p * iteratedDeriv p F (b : ℂ)) := by
  have hD := hasSum_iteratedDeriv_of_hasSum_ball a F hρ hF (w := (b : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hb.le] using hbρ) p
  convert hD.mul_left ((b : ℂ) ^ p) using 1
  · funext j
    by_cases hjp : j < p
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjp]
      simp
    · have hpj : p ≤ j := Nat.le_of_not_gt hjp
      have hp : (b : ℂ) ^ j = (b : ℂ) ^ (j - p) * (b : ℂ) ^ p := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp]
      ring

/-- The real-valued form of the falling-factorial moment series. -/
theorem hasSum_descFactorial_real_of_hasSum_ball (a : ℕ → ℝ) (F : ℂ → ℂ) {ρ b : ℝ}
    (hρ : 0 < ρ) (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => (a j : ℂ) * w ^ j) (F w)) (hb : 0 < b) (hbρ : b < ρ) (p : ℕ) :
    HasSum (fun j : ℕ => (j.descFactorial p : ℝ) * a j * b ^ j)
      (((b : ℂ) ^ p * iteratedDeriv p F (b : ℂ)).re) := by
  have h := hasSum_descFactorial_of_hasSum_ball a F hρ hF hb hbρ p
  convert Complex.hasSum_re h using 1
  simp [Complex.mul_re, ← Complex.ofReal_pow]

private theorem norm_centeredStepCharFun_sub_variance (ν : PMF ℕ)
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

private theorem scaled_atom_real (ν : PMF ℕ) {B : ℝ} (hB : 0 < B) (k : ℕ) (z : ℤ) :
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

private theorem norm_integral_sides_le (F : ℝ → ℂ) (hF : Continuous F) (H : ℝ → ℝ)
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

private theorem abs_scaled_sub_normalDensity_le_pieces (ν : PMF ℕ) {k : ℕ} (z : ℤ)
    (Y B A X1 X2 E q D : ℝ) (hA : 8 ≤ A) (hAX1 : A ≤ X1) (hX12 : X1 ≤ X2)
    (hX2B : X2 ≤ B * Real.pi) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hcentral : ∀ u : ℝ, |u| ≤ A →
      ‖centeredStepCharFun ν (u / B) ^ k - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ E)
    (hgauss : ∀ u : ℝ, A ≤ |u| → |u| ≤ X1 →
      ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ Real.exp (-(1 / 8) * |u| ^ 2))
    (hann : ∀ u : ℝ, X1 ≤ |u| → |u| ≤ X2 → ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ q)
    (hpow : ∀ u : ℝ, X2 ≤ |u| → |u| ≤ B * Real.pi →
      ‖centeredStepCharFun ν (u / B)‖ ^ k ≤ D * |u| ^ (-2 : ℤ))
    (hscaled : ((B * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -(B * Real.pi)..(B * Real.pi),
        Complex.exp (-Y * u * Complex.I) * centeredStepCharFun ν (u / B) ^ k) :
    |B * (sumMeasureZ ν k {z}).toReal - normalDensity 1 Y| ≤
      (2 * Real.pi)⁻¹ * (2 * A * E + 4 * Real.exp (-A) + 2 * (q * X2) + 2 * (D / X2)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = B * Real.pi := ⟨_, rfl⟩
  rw [← hP] at hX2B hscaled hpow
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
  have hX1 : 0 ≤ X1 := by linarith
  have hX2 : 0 < X2 := by linarith
  have hP1 : ‖∫ u in A..X1, F u‖ + ‖∫ u in -X1..-A, F u‖ ≤ 2 * Real.exp (-A) := by
    have h := norm_integral_sides_le F hFcont (fun x => Real.exp (-(1 / 8) * x ^ 2)) hA0 hAX1
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(1 / 8) * x ^ 2)).intervalIntegrable
        _ _)
      (fun u h1 h2 => by rw [hnormF]; exact hgauss u h1 h2)
    refine h.trans ?_
    have hI : ∫ u in A..X1, Real.exp (-(1 / 8) * u ^ 2) ≤ Real.exp (-A) := by
      rw [intervalIntegral.integral_of_le hAX1]
      refine (setIntegral_mono_set
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).integrableOn
        (Filter.Eventually.of_forall (fun t => Real.exp_nonneg _))
        (Filter.Eventually.of_forall (fun t ht => ht.1))).trans ?_
      exact integral_Ioi_exp_neg_sq_le (1 / 8) A (by norm_num) (by linarith) (by linarith)
    linarith
  have hP2 : ‖∫ u in X1..X2, F u‖ + ‖∫ u in -X2..-X1, F u‖ ≤ 2 * (q * X2) := by
    have h := norm_integral_sides_le F hFcont (fun _ => q) hX1 hX12 intervalIntegrable_const
      (fun u h1 h2 => by rw [hnormF]; exact hann u h1 h2)
    refine h.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  have hP3 : ‖∫ u in X2..P, F u‖ + ‖∫ u in -P..-X2, F u‖ ≤ 2 * (D / X2) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc X2 P := by
      rw [Set.uIcc_of_le hX2B]
      intro h
      linarith [h.1]
    have h := norm_integral_sides_le F hFcont (fun x => D * x ^ (-2 : ℤ)) hX2.le hX2B
      ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul D)
      (fun u h1 h2 => by rw [hnormF]; exact hpow u h1 h2)
    refine h.trans ?_
    have hint : ∫ x in X2..P, x ^ (-2 : ℤ) = X2⁻¹ - P⁻¹ := by
      rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
      norm_num
      ring
    rw [intervalIntegral.integral_const_mul, hint]
    have hPpos : 0 < P := lt_of_lt_of_le hX2 hX2B
    have hPinv : 0 ≤ P⁻¹ := inv_nonneg.mpr hPpos.le
    have hle : D * (X2⁻¹ - P⁻¹) ≤ D * X2⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hD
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
  have hD7 : (∫ u in -P..P, F u) =
      (∫ u in -P..-X2, F u) + (∫ u in -X2..-X1, F u) + (∫ u in -X1..-A, F u) +
        (∫ u in -A..A, F u) + (∫ u in A..X1, F u) + (∫ u in X1..X2, F u) +
          (∫ u in X2..P, F u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) X2) (hFint X2 P),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) X1) (hFint X1 X2),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) A) (hFint A X1),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-A)) (hFint (-A) A),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-X1)) (hFint (-X1) (-A)),
      ← intervalIntegral.integral_add_adjacent_intervals (hFint (-P) (-X2))
        (hFint (-X2) (-X1))]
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
      ((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)) +
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u)) +
            (∫ u in -A..A, (F u - G u)) - ∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u := by
    rw [hCInt, hD7]
    linear_combination hGadd
  rw [hsplit]
  have t1 := norm_add_le (∫ u in -P..-X2, F u) (∫ u in X2..P, F u)
  have t2 := norm_add_le (∫ u in -X2..-X1, F u) (∫ u in X1..X2, F u)
  have t3 := norm_add_le (∫ u in -X1..-A, F u) (∫ u in A..X1, F u)
  have t4 := norm_sub_le (((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)) +
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u)) +
            (∫ u in -A..A, (F u - G u))) (∫ u : ℝ in (Set.Ioc (-A) A)ᶜ, G u)
  have t5 := norm_add_le (((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)) +
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u))) (∫ u in -A..A, (F u - G u))
  have t6 := norm_add_le (((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u)) +
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u)))
          ((∫ u in -X1..-A, F u) + (∫ u in A..X1, F u))
  have t7 := norm_add_le ((∫ u in -P..-X2, F u) + (∫ u in X2..P, F u))
        ((∫ u in -X2..-X1, F u) + (∫ u in X1..X2, F u))
  linarith

private theorem central_row_bound (ν : PMF ℕ) {n : ℕ} {σ B L A u : ℝ}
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
  have htay := norm_centeredStepCharFun_sub_variance ν h1 h2 h3 (u / B)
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

private theorem gauss_row_bound (ν : PMF ℕ) {n : ℕ} {σ B L a u : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hv : stepVariance ν = σ ^ 2)
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3 : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hL : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 ≤ L)
    (ha1 : a ≤ 1) (haL : L * a ≤ 1 / 4)
    (hκ : B ^ 2 ≤ 2 * σ ^ 2 * n) (hu : |u| ≤ a * (B / σ)) :
    ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(1 / 8) * |u| ^ 2) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = σ * (u / B) := ⟨_, rfl⟩
  have hyabs : |y| ≤ a := by
    rw [hy, abs_mul, abs_of_pos hσ, abs_div, abs_of_pos hB]
    calc
      σ * (|u| / B) ≤ σ * (a * (B / σ) / B) := by gcongr
      _ = a := by field_simp
  have hy2 : y ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) (hyabs.trans ha1) 2
    rwa [sq_abs, one_pow] at h
  have htay := norm_centeredStepCharFun_sub_variance ν h1 h2 h3 (u / B)
  have hvw : stepVariance ν * (u / B) ^ 2 = y ^ 2 := by
    rw [hv, hy]
    ring
  rw [hvw] at htay
  have hM : |u / B| ^ 3 * stepThirdCentralMoment ν ≤ L * |y| ^ 3 := by
    calc
      |u / B| ^ 3 * stepThirdCentralMoment ν ≤ |u / B| ^ 3 * (L * σ ^ 3) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = L * |y| ^ 3 := by
        rw [hy, abs_mul, abs_of_pos hσ]
        ring
  have hnorm1 : ‖(((1 - y ^ 2 / 2 : ℝ)) : ℂ)‖ = 1 - y ^ 2 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hcube : L * |y| ^ 3 ≤ y ^ 2 / 4 := by
    have hy3 : |y| ^ 3 = |y| * y ^ 2 := by
      rw [← sq_abs y]
      ring
    rw [hy3]
    have hLy : L * |y| ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hyabs hL0).trans haL
    nlinarith [sq_nonneg y]
  have hψ : ‖centeredStepCharFun ν (u / B)‖ ≤ Real.exp (-(y ^ 2 / 4)) := by
    have hsub := norm_sub_norm_le (centeredStepCharFun ν (u / B))
      (((1 - y ^ 2 / 2 : ℝ)) : ℂ)
    have hexp := Real.add_one_le_exp (-(y ^ 2 / 4))
    rw [hnorm1] at hsub
    linarith
  have hfin : (n : ℝ) * (-(y ^ 2 / 4)) ≤ -(1 / 8) * |u| ^ 2 := by
    have hyu : y ^ 2 = σ ^ 2 * u ^ 2 / B ^ 2 := by
      rw [hy]
      field_simp
    rw [hyu, sq_abs]
    have hkey : (1 / 8) * u ^ 2 ≤ n * (σ ^ 2 * u ^ 2 / B ^ 2 / 4) := by
      rw [show (n : ℝ) * (σ ^ 2 * u ^ 2 / B ^ 2 / 4) = u ^ 2 * (σ ^ 2 * n) / (4 * B ^ 2) by
        ring]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg u]
    linarith
  calc
    ‖centeredStepCharFun ν (u / B)‖ ^ n ≤ Real.exp (-(y ^ 2 / 4)) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) hψ n
    _ = Real.exp ((n : ℝ) * (-(y ^ 2 / 4))) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-(1 / 8) * |u| ^ 2) := Real.exp_le_exp.mpr hfin

private theorem pow_row_bound {φ : ℝ} {n : ℕ} {σ B C A' α u : ℝ} (hσ : 0 < σ) (hB : 0 < B)
    (hA' : 1 ≤ A') (hCA : C * A' ^ (-α) ≤ 1 / 2) (hαn : 2 ≤ α * n)
    (hy : A' ≤ |σ * (u / B)|) (hφ : φ ≤ C * |σ * (u / B)| ^ (-α)) (hφ0 : 0 ≤ φ) :
    φ ^ n ≤ (1 / 2) ^ n * A' ^ 2 * (B / σ) ^ 2 * |u| ^ (-2 : ℤ) := by
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = |σ * (u / B)| := ⟨_, rfl⟩
  rw [← hYdef] at hy hφ
  have hA'0 : 0 < A' := by linarith
  have hY : 0 < Y := lt_of_lt_of_le hA'0 hy
  have hYA : 1 ≤ Y / A' := (one_le_div hA'0).mpr hy
  have hsplit : Y ^ (-α) = A' ^ (-α) * (Y / A') ^ (-α) := by
    rw [Real.div_rpow hY.le hA'0.le]
    have : A' ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hA'0 _).ne'
    field_simp
  have h1 : φ ≤ 1 / 2 * (Y / A') ^ (-α) := by
    calc
      φ ≤ C * Y ^ (-α) := hφ
      _ = C * A' ^ (-α) * (Y / A') ^ (-α) := by rw [hsplit]; ring
      _ ≤ 1 / 2 * (Y / A') ^ (-α) :=
        mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (by positivity) _)
  have h2 : φ ^ n ≤ (1 / 2) ^ n * (Y / A') ^ (-α * n) := by
    calc
      φ ^ n ≤ (1 / 2 * (Y / A') ^ (-α)) ^ n := pow_le_pow_left₀ hφ0 h1 n
      _ = (1 / 2) ^ n * (Y / A') ^ (-α * n) := by
        rw [mul_pow, ← Real.rpow_natCast ((Y / A') ^ (-α)) n,
          ← Real.rpow_mul (by positivity)]
  have h3 : (Y / A') ^ (-α * n) ≤ (Y / A') ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hYA (by linarith)
  have hu0 : u ≠ 0 := by
    intro h
    rw [hYdef, h] at hY
    simp at hY
  have h4 : (Y / A') ^ (-2 : ℝ) = A' ^ 2 * (B / σ) ^ 2 * |u| ^ (-2 : ℤ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, hYdef, zpow_neg, abs_mul,
      abs_of_pos hσ, abs_div, abs_of_pos hB]
    have hu' : |u| ≠ 0 := abs_ne_zero.mpr hu0
    simp only [zpow_ofNat]
    field_simp
  calc
    φ ^ n ≤ (1 / 2) ^ n * (Y / A') ^ (-α * n) := h2
    _ ≤ (1 / 2) ^ n * (Y / A') ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 / 2) ^ n * A' ^ 2 * (B / σ) ^ 2 * |u| ^ (-2 : ℤ) := by
      rw [h4]
      ring

private theorem tendsto_sqrt_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => Real.sqrt n * q ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rwa [abs_of_nonneg hq0])
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr h1)
  simpa using mul_le_mul_of_nonneg_right hs (pow_nonneg hq0 n)

private theorem row_error_lt (ν : PMF ℕ) {n xn : ℕ} (z : ℤ) {σ Bn L a A' Cp q0 A ε α : ℝ}
    (hα : 0 < α) (hn1 : 1 ≤ n) (hσn : 0 < σ) (hσdef : σ = Real.sqrt (stepVariance ν))
    (h1 : Integrable (fun j : ℕ => (j : ℝ) ^ 1) ν.toMeasure)
    (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) ν.toMeasure)
    (h3' : Integrable (fun j : ℕ => (j : ℝ) ^ 3) ν.toMeasure)
    (hLn : stepThirdCentralMoment ν ≤ L * σ ^ 3) (hL0 : 0 < L)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (haL : L * a ≤ 1 / 4)
    (hA'1 : 1 ≤ A') (hCA : Cp * A' ^ (-α) ≤ 1 / 2) (hq00 : 0 ≤ q0) (hA8 : 8 ≤ A)
    (hannn : ∀ s : ℝ, a ≤ |s| → |s| ≤ A' → ‖stepCharFun ν (s / σ)‖ ≤ q0)
    (hptn : ∀ s : ℝ, 1 ≤ |s| → |s| ≤ Real.pi * σ → ‖stepCharFun ν (s / σ)‖ ≤ Cp * |s| ^ (-α))
    (hnm : (n : ℝ) * stepMean ν = xn)
    (hrn : Bn / (σ * Real.sqrt n) ∈ Set.Ioo (1 / 2 : ℝ) 2)
    (hκn : 1 / 2 < σ ^ 2 * n / Bn ^ 2)
    (hd2n : |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2 < 2)
    (hEn : (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
      4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2)) < ε / 4)
    (hQn : (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * q0 ^ n) < ε / 4)
    (hHn : (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * (1 / 2) ^ n) < ε / 4)
    (hAε : (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) < ε / 4)
    (hσA : A' / Real.pi ≤ σ) (hsqA : 2 * A / a ≤ Real.sqrt n)
    (hnbig : ⌈2 * A ^ 2 + 2 / α⌉₊ ≤ n) :
    |Bn * (sumMeasureZ ν n {(xn : ℤ) + z}).toReal - normalDensity 1 ((z : ℝ) / Bn)| < ε := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hN
  have hσsq : 0 < σ * Real.sqrt (n : ℝ) := mul_pos hσn hsq
  have hBpos : 0 < Bn := by
    have h' : 0 < Bn / (σ * Real.sqrt (n : ℝ)) := by linarith only [hrn.1]
    exact (div_pos_iff_of_pos_right hσsq).mp h'
  have hv0 : 0 < stepVariance ν := by
    rw [hσdef] at hσn
    exact Real.sqrt_pos.mp hσn
  have hv : stepVariance ν = σ ^ 2 := by
    rw [hσdef]
    exact (Real.sq_sqrt hv0.le).symm
  have hA'0 : 0 < A' := by linarith only [hA'1]
  have hκle : σ * Real.sqrt n ≤ 2 * Bn := by
    have h := hrn.1
    rw [lt_div_iff₀ hσsq] at h
    linarith only [h]
  have hBle : Bn ^ 2 ≤ 2 * σ ^ 2 * n := by
    have h := hκn
    rw [lt_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hBσ : Bn / σ ≤ 2 * Real.sqrt n := by
    have h := hrn.2
    rw [div_lt_iff₀ hσsq] at h
    rw [div_le_iff₀ hσn]
    linarith only [h]
  have hBσ' : Real.sqrt n / 2 ≤ Bn / σ := by
    rw [div_le_div_iff₀ (by norm_num) hσn]
    linarith only [hκle]
  have hnbig' : 2 * A ^ 2 + 2 / α ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnbig)
  have hαpos : 0 ≤ 2 / α := by positivity
  have hnA : 2 * A ^ 2 ≤ (n : ℝ) := by linarith only [hnbig', hαpos]
  have hαn : 2 ≤ α * n := by
    have h : 2 / α ≤ n := by linarith only [hnbig', sq_nonneg A]
    rw [div_le_iff₀ hα] at h
    linarith only [h]
  have hA'σ : A' ≤ σ * Real.pi := (div_le_iff₀ Real.pi_pos).mp hσA
  have hAX1 : A ≤ a * (Bn / σ) := by
    have h := (div_le_iff₀ ha0).mp hsqA
    calc
      A ≤ a * (Real.sqrt n / 2) := by linarith only [h]
      _ ≤ a * (Bn / σ) := mul_le_mul_of_nonneg_left hBσ' ha0.le
  have hX12 : a * (Bn / σ) ≤ A' * (Bn / σ) :=
    mul_le_mul_of_nonneg_right (ha1.trans hA'1) (by positivity)
  have hX2B : A' * (Bn / σ) ≤ Bn * Real.pi := by
    calc
      A' * (Bn / σ) ≤ (σ * Real.pi) * (Bn / σ) :=
        mul_le_mul_of_nonneg_right hA'σ (by positivity)
      _ = Bn * Real.pi := by field_simp
  have hs := scaled_atom_real ν hBpos n ((xn : ℤ) + z)
  have hnmc : (n : ℂ) * (stepMean ν : ℂ) = (xn : ℂ) := by exact_mod_cast hnm
  have hs' : ((Bn * (sumMeasureZ ν n {(xn : ℤ) + z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in -(Bn * Real.pi)..(Bn * Real.pi),
        Complex.exp (-(((z : ℝ) / Bn : ℝ) : ℂ) * u * Complex.I) *
          centeredStepCharFun ν (u / Bn) ^ n := by
    rw [hs]
    congr 2
    funext t
    congr 1
    push_cast
    rw [hnmc]
    ring_nf
  have hbound := abs_scaled_sub_normalDensity_le_pieces ν (k := n) ((xn : ℤ) + z)
    ((z : ℝ) / Bn) Bn A (a * (Bn / σ)) (A' * (Bn / σ))
    (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ + 4 * A ^ 4 * ((n : ℝ))⁻¹ +
      |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2) (q0 ^ n) ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2)
    hA8 hAX1 hX12 hX2B (pow_nonneg hq00 n) (by positivity)
    (fun u hu => central_row_bound ν hn1 hσn hBpos hv h1 h2 h3' hLn hL0.le hκle
      (by linarith only [hA8]) hu hnA (le_of_lt hd2n))
    (fun u _ hu2 => gauss_row_bound ν hσn hBpos hv h1 h2 h3' hLn hL0.le ha1 haL hBle hu2)
    (fun u hu1 hu2 => by
      have hy1 : a ≤ |σ * (u / Bn)| := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          a = σ * (a * (Bn / σ) / Bn) := by field_simp
          _ ≤ σ * (|u| / Bn) := by gcongr
      have hy2 : |σ * (u / Bn)| ≤ A' := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          σ * (|u| / Bn) ≤ σ * (A' * (Bn / σ) / Bn) := by gcongr
          _ = A' := by field_simp
      have heq : u / Bn = σ * (u / Bn) / σ := by field_simp
      have h := hannn _ hy1 hy2
      rw [← heq] at h
      rw [norm_centeredStepCharFun]
      exact pow_le_pow_left₀ (norm_nonneg _) h n)
    (fun u hu1 hu2 => by
      have hy1 : A' ≤ |σ * (u / Bn)| := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          A' = σ * (A' * (Bn / σ) / Bn) := by field_simp
          _ ≤ σ * (|u| / Bn) := by gcongr
      have hy2 : |σ * (u / Bn)| ≤ Real.pi * σ := by
        rw [abs_mul, abs_of_pos hσn, abs_div, abs_of_pos hBpos]
        calc
          σ * (|u| / Bn) ≤ σ * (Bn * Real.pi / Bn) := by gcongr
          _ = Real.pi * σ := by field_simp
      have heq : u / Bn = σ * (u / Bn) / σ := by field_simp
      have h := hptn _ (hA'1.trans hy1) hy2
      rw [← heq, ← norm_centeredStepCharFun] at h
      exact pow_row_bound hσn hBpos hA'1 hCA hαn hy1 h (norm_nonneg _))
    hs'
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hBσ0 : 0 < Bn / σ := by positivity
  have hS3 : (2 * Real.pi)⁻¹ * (2 * (q0 ^ n * (A' * (Bn / σ)))) ≤
      (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * q0 ^ n) := by
    have hq : 0 ≤ q0 ^ n := pow_nonneg hq00 n
    have h : 2 * (q0 ^ n * (A' * (Bn / σ))) ≤ 4 * A' * (Real.sqrt n * q0 ^ n) := by
      have h' := mul_le_mul_of_nonneg_left hBσ (mul_nonneg hq hA'0.le)
      linarith only [h']
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (4 * A' * (Real.sqrt n * q0 ^ n)) :=
        mul_le_mul_of_nonneg_left h hpi.le
      _ = _ := by ring
  have hS4 : (2 * Real.pi)⁻¹ * (2 * ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)))) ≤
      (2 * Real.pi)⁻¹ * (4 * A') * (Real.sqrt n * (1 / 2) ^ n) := by
    have heq : (1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)) =
        (1 / 2) ^ n * A' * (Bn / σ) := by
      field_simp
    rw [heq]
    have hh : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have h : 2 * ((1 / 2) ^ n * A' * (Bn / σ)) ≤ 4 * A' * (Real.sqrt n * (1 / 2) ^ n) := by
      have h' := mul_le_mul_of_nonneg_left hBσ (mul_nonneg hh hA'0.le)
      linarith only [h']
    calc
      _ ≤ (2 * Real.pi)⁻¹ * (4 * A' * (Real.sqrt n * (1 / 2) ^ n)) :=
        mul_le_mul_of_nonneg_left h hpi.le
      _ = _ := by ring
  calc
    _ ≤ _ := hbound
    _ = (2 * Real.pi)⁻¹ * (2 * A * (8 * L * A ^ 3 * (Real.sqrt (n : ℝ))⁻¹ +
          4 * A ^ 4 * ((n : ℝ))⁻¹ + |σ ^ 2 * n / Bn ^ 2 - 1| * A ^ 2)) +
        (2 * Real.pi)⁻¹ * (4 * Real.exp (-A)) +
        (2 * Real.pi)⁻¹ * (2 * (q0 ^ n * (A' * (Bn / σ)))) +
        (2 * Real.pi)⁻¹ * (2 * ((1 / 2) ^ n * A' ^ 2 * (Bn / σ) ^ 2 / (A' * (Bn / σ)))) := by
      ring
    _ < ε := by linarith only [hEn, hAε, hS3, hS4, hQn, hHn]

end BGW.Probability.BridgeConvergence
