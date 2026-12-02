/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAperiodicity
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxFourier

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Frequency-band estimates

A uniform quadratic characteristic-function bound near zero, the scaled power comparison on a
fixed band, and elementary Gaussian and geometric tails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- Vanishing tilts have a uniform Gaussian upper bound for their centered characteristic
functions in a fixed neighborhood of the origin. -/
theorem exists_local_centeredStepCharFun_bound (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {V : ℝ} (hV : 0 < V)
    (hvar : Tendsto (fun n => stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n)))
      atTop (𝓝 V)) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ a →
      ‖centeredStepCharFun (tiltedStepLaw μ (θ n) (hθsum n)) u‖ ≤
        Real.exp (-c * u ^ 2) := by
  let B : ℝ := stepRawMoment μ 3 + 3 * stepMean μ * stepRawMoment μ 2 +
    3 * stepMean μ ^ 2 * stepRawMoment μ 1 + stepMean μ ^ 3 + 1
  let M : ℝ := |B| + 1
  let a : ℝ := min 1 (min (V / (16 * M)) (Real.sqrt (1 / (V + 2))))
  let c : ℝ := V / 16
  have hM : 0 < M := by dsimp [M]; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have haM : a ≤ V / (16 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have haV : a ≤ Real.sqrt (1 / (V + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  have ha : 0 < a := by
    apply lt_min zero_lt_one
    apply lt_min (div_pos hV (by positivity))
    exact Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < c := div_pos hV (by norm_num)
  have hMa : M * a ≤ V / 16 := by
    have h := mul_le_mul_of_nonneg_left haM hM.le
    calc
      M * a ≤ M * (V / (16 * M)) := h
      _ = V / 16 := by field_simp
  have haSq : a ^ 2 ≤ 1 / (V + 2) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 / (V + 2) by positivity)
    have hsqrt := Real.sqrt_nonneg (1 / (V + 2))
    nlinarith
  have hevθ : ∀ᶠ n in atTop, θ n ∈ Set.Icc (-(η / 2)) (η / 2) := by
    have hopen : Set.Ioo (-(η / 2)) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by simp [half_pos hη])
    exact hθ.eventually hopen |>.mono (fun n hn => ⟨hn.1.le, hn.2.le⟩)
  have hevV : ∀ᶠ n in atTop,
      stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n)) ∈ Set.Ioo (V / 2) (V + 1) := by
    apply hvar.eventually
    exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hev3 := eventually_thirdCentralMoment_lt μ hμ0 hη hμ θ hθ hθsum
  refine ⟨a, c, ha, hc, ?_⟩
  filter_upwards [hevθ, hevV, hev3] with n hn hvn h3n u hu
  let ν := tiltedStepLaw μ (θ n) (hθsum n)
  let v := stepCentralVariance ν
  let m := stepThirdCentralMoment ν
  have hvlow : V / 2 < v := hvn.1
  have hvhigh : v < V + 1 := hvn.2
  have huSq : u ^ 2 ≤ a ^ 2 := by
    have hs := sq_abs u
    have hp : 0 ≤ (a - |u|) * (a + |u|) :=
      mul_nonneg (sub_nonneg.mpr hu) (by positivity)
    nlinarith
  have huVaSq : u ^ 2 ≤ 1 / (V + 2) := huSq.trans haSq
  have hvu : v * u ^ 2 / 2 ≤ 1 := by
    have hnon : 0 ≤ u ^ 2 := sq_nonneg u
    have hmul : v * u ^ 2 ≤ (V + 1) * (1 / (V + 2)) := by
      apply le_trans (mul_le_mul_of_nonneg_right hvhigh.le hnon)
      exact mul_le_mul_of_nonneg_left huVaSq (by positivity)
    calc
      v * u ^ 2 / 2 ≤ (V + 1) * (1 / (V + 2)) / 2 := by linarith
      _ ≤ 1 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_one_div]
        apply (div_le_iff₀ (by positivity : 0 < V + 2)).mpr
        nlinarith
  have hpoly : 0 ≤ 1 - v * u ^ 2 / 2 := by linarith
  have htaylor := norm_centeredStepCharFun_tilted_sub μ hμ0 hη hμ hn (hθsum n) u
  change ‖centeredStepCharFun ν u - (1 - v * u ^ 2 / 2)‖ ≤ |u| ^ 3 * m at htaylor
  have hnorm : ‖centeredStepCharFun ν u‖ ≤ 1 - v * u ^ 2 / 2 + |u| ^ 3 * m := by
    have htr : ‖centeredStepCharFun ν u‖ ≤
        ‖centeredStepCharFun ν u - (1 - v * u ^ 2 / 2 : ℝ)‖ +
          ‖((1 - v * u ^ 2 / 2 : ℝ) : ℂ)‖ := by
      simpa only [add_comm] using
        norm_le_norm_add_norm_sub' (centeredStepCharFun ν u) ((1 - v * u ^ 2 / 2 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hpoly] at htr
    have htaylor' : ‖centeredStepCharFun ν u - ((1 - v * u ^ 2 / 2 : ℝ) : ℂ)‖ ≤
        |u| ^ 3 * m := by
      convert htaylor using 1
      push_cast
      ring
    calc
      ‖centeredStepCharFun ν u‖ ≤ ‖centeredStepCharFun ν u -
          (1 - v * u ^ 2 / 2 : ℝ)‖ + (1 - v * u ^ 2 / 2) := htr
      _ ≤ |u| ^ 3 * m + (1 - v * u ^ 2 / 2) := add_le_add htaylor' le_rfl
      _ = 1 - v * u ^ 2 / 2 + |u| ^ 3 * m := by ring
  have hu3 : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) _
  have hmM : m ≤ M := by
    exact h3n.le.trans (by dsimp [M, B]; linarith [le_abs_self B])
  have hrem : |u| ^ 3 * m ≤ (V / 16) * u ^ 2 := by
    calc
      |u| ^ 3 * m ≤ |u| ^ 3 * M := mul_le_mul_of_nonneg_left hmM hu3
      _ = (M * |u|) * u ^ 2 := by rw [pow_succ, sq_abs]; ring
      _ ≤ (M * a) * u ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hM.le) (sq_nonneg u)
      _ ≤ (V / 16) * u ^ 2 := mul_le_mul_of_nonneg_right hMa (sq_nonneg u)
  have hquad : ‖centeredStepCharFun ν u‖ ≤ 1 - c * u ^ 2 := by
    apply hnorm.trans
    dsimp [c]
    nlinarith [sq_nonneg u]
  exact hquad.trans (by
    have h := Real.add_one_le_exp (-c * u ^ 2)
    linarith)


/-- A cubic characteristic-function approximation controls a power against a Gaussian power. -/
theorem norm_centered_pow_sub_gaussian_pow (ψ : ℂ) (u v V M : ℝ) (k : ℕ)
    (hψ : ‖ψ‖ ≤ 1) (hv : 0 ≤ v) (hV : 0 ≤ V)
    (hvu : v * u ^ 2 / 2 ≤ 1) (hd : |v - V| * u ^ 2 / 2 ≤ 1)
    (htaylor : ‖ψ - (1 - v * u ^ 2 / 2 : ℝ)‖ ≤ |u| ^ 3 * M) :
    ‖ψ ^ k - (Complex.exp (-V * u ^ 2 / 2)) ^ k‖ ≤
      k * (M * |u| ^ 3 + (v * u ^ 2 / 2) ^ 2 + |v - V| * u ^ 2) := by
  have hexp (w : ℝ) (hw : 0 ≤ w) : ‖Complex.exp (-w * u ^ 2 / 2)‖ =
      Real.exp (-w * u ^ 2 / 2) := by
    have he : (-w * (u : ℂ) ^ 2 / 2) = ((-w * u ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, Complex.norm_exp, Complex.ofReal_re]
  have hvnorm : ‖Complex.exp (-v * u ^ 2 / 2)‖ ≤ 1 := by
    rw [hexp v hv]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hVnorm : ‖Complex.exp (-V * u ^ 2 / 2)‖ ≤ 1 := by
    rw [hexp V hV]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hpoly : ‖(1 - v * u ^ 2 / 2 : ℝ) - Complex.exp (-v * u ^ 2 / 2)‖ ≤
      (v * u ^ 2 / 2) ^ 2 := by
    have hx : ‖(-(v * u ^ 2 / 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hvu
    have h := Complex.norm_exp_sub_one_sub_id_le hx
    rw [norm_sub_rev]
    convert h using 1
    · congr 1
      push_cast
      ring_nf
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexpdiff : ‖Complex.exp (-v * u ^ 2 / 2) - Complex.exp (-V * u ^ 2 / 2)‖ ≤
      |v - V| * u ^ 2 := by
    have hx : ‖(-((v - V) * u ^ 2 / 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg u), Nat.abs_ofNat]
      exact hd
    have h := Complex.norm_exp_sub_one_le hx
    rw [show Complex.exp (-v * u ^ 2 / 2) - Complex.exp (-V * u ^ 2 / 2) =
        Complex.exp (-V * u ^ 2 / 2) *
          (Complex.exp (-((v - V) * u ^ 2 / 2 : ℝ)) - 1) by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 1
      push_cast
      ring_nf]
    rw [norm_mul, hexp V hV]
    have he0 : 0 ≤ Real.exp (-V * u ^ 2 / 2) := Real.exp_nonneg _
    calc
      Real.exp (-V * u ^ 2 / 2) * ‖Complex.exp (-((v - V) * u ^ 2 / 2 : ℝ)) - 1‖ ≤
          1 * (2 * ‖(-((v - V) * u ^ 2 / 2 : ℝ) : ℂ)‖) := by
        apply mul_le_mul _ h (norm_nonneg _) zero_le_one
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      _ = |v - V| * u ^ 2 := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (sq_nonneg u), Nat.abs_ofNat]
        norm_num
        ring
  have hbase : ‖ψ - Complex.exp (-V * u ^ 2 / 2)‖ ≤
      M * |u| ^ 3 + (v * u ^ 2 / 2) ^ 2 + |v - V| * u ^ 2 := by
    calc
      ‖ψ - Complex.exp (-V * u ^ 2 / 2)‖ ≤
          ‖ψ - (1 - v * u ^ 2 / 2 : ℝ)‖ +
            ‖(1 - v * u ^ 2 / 2 : ℝ) - Complex.exp (-V * u ^ 2 / 2)‖ :=
        by simpa only [dist_eq_norm] using
          (dist_triangle ψ ((1 - v * u ^ 2 / 2 : ℝ) : ℂ) (Complex.exp (-V * u ^ 2 / 2)))
      _ ≤ ‖ψ - (1 - v * u ^ 2 / 2 : ℝ)‖ +
          (‖(1 - v * u ^ 2 / 2 : ℝ) - Complex.exp (-v * u ^ 2 / 2)‖ +
            ‖Complex.exp (-v * u ^ 2 / 2) - Complex.exp (-V * u ^ 2 / 2)‖) :=
        add_le_add le_rfl (by simpa only [dist_eq_norm] using
          (dist_triangle ((1 - v * u ^ 2 / 2 : ℝ) : ℂ) (Complex.exp (-v * u ^ 2 / 2))
            (Complex.exp (-V * u ^ 2 / 2))))
      _ ≤ (|u| ^ 3 * M) + ((v * u ^ 2 / 2) ^ 2 + |v - V| * u ^ 2) := by
        exact add_le_add htaylor (add_le_add hpoly hexpdiff)
      _ = M * |u| ^ 3 + (v * u ^ 2 / 2) ^ 2 + |v - V| * u ^ 2 := by ring
  calc
    ‖ψ ^ k - (Complex.exp (-V * u ^ 2 / 2)) ^ k‖ ≤ k * ‖ψ - Complex.exp (-V * u ^ 2 / 2)‖ :=
      by simpa using (norm_pow_sub_pow_le (a := ψ) (b := Complex.exp (-V * u ^ 2 / 2))
        (k := k) (r := 1) hψ hVnorm zero_le_one)
    _ ≤ k * (M * |u| ^ 3 + (v * u ^ 2 / 2) ^ 2 + |v - V| * u ^ 2) :=
      mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg k)


/-- Algebraic packaging of the three scaled central-band contributions. -/
theorem central_sum_le {X Y Z sN dN d : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hsN : 0 ≤ sN) (hdN : 0 ≤ dN) (hd : 0 ≤ d) :
    X * sN + Z * dN + Y * d ≤ (X + Y + Z) * (sN + d + dN) := by
  have hX' : X ≤ X + Y + Z := by linarith
  have hY' : Y ≤ X + Y + Z := by linarith
  have hZ' : Z ≤ X + Y + Z := by linarith
  calc
    X * sN + Z * dN + Y * d ≤ (X + Y + Z) * sN + (X + Y + Z) * dN +
        (X + Y + Z) * d :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hX' hsN)
        (mul_le_mul_of_nonneg_right hZ' hdN)) (mul_le_mul_of_nonneg_right hY' hd)
    _ = (X + Y + Z) * (sN + d + dN) := by ring

/-- Arithmetic form of the fixed-band scaled power estimate. -/
theorem scaled_central_arithmetic (n k : ℕ) (u v V M A T : ℝ)
    (hn : 0 < n) (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) (hV : 0 < V)
    (hv0 : 0 ≤ v) (hv1 : v < V + 1) (hk : (k : ℝ) ≤ T * (n : ℝ))
    (huA : |u| ≤ A / Real.sqrt n) (huSqA : u ^ 2 ≤ A ^ 2 / (n : ℝ)) :
    (k : ℝ) * (M * |u| ^ 3 + (v * u ^ 2 / 2) ^ 2 + |v - V| * u ^ 2) ≤
      (M * T * A ^ 3 + T * A ^ 2 + T * (V + 1) ^ 2 * A ^ 4 / 4) *
        ((Real.sqrt n)⁻¹ + |v - V| + (n : ℝ)⁻¹) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hN
  have h1 : (k : ℝ) * (M * |u| ^ 3) ≤ M * T * A ^ 3 * (Real.sqrt n)⁻¹ := by
    calc
      (k : ℝ) * (M * |u| ^ 3) ≤ (k : ℝ) * (M * (A / Real.sqrt n) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        apply mul_le_mul_of_nonneg_left _ hM
        exact pow_le_pow_left₀ (abs_nonneg u) huA 3
      _ ≤ (T * (n : ℝ)) * (M * (A / Real.sqrt n) ^ 3) := by
        apply mul_le_mul_of_nonneg_right hk
        positivity
      _ = M * T * A ^ 3 * (Real.sqrt n)⁻¹ := by
        have hsN : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hN.le
        field_simp [hs.ne', hN.ne']
        rw [hsN]
        ring
  have hprod : v * u ^ 2 ≤ (V + 1) * (A ^ 2 / (n : ℝ)) := by
    apply (mul_le_mul hv1.le huSqA (sq_nonneg u) (by positivity)).trans_eq
    ring
  have hdiv : v * u ^ 2 / 2 ≤ (V + 1) * (A ^ 2 / (n : ℝ)) / 2 := by linarith
  have hsquare : (v * u ^ 2 / 2) ^ 2 ≤ ((V + 1) * (A ^ 2 / (n : ℝ)) / 2) ^ 2 := by
    have hv0' : 0 ≤ v * u ^ 2 / 2 := div_nonneg (mul_nonneg hv0 (sq_nonneg u)) (by norm_num)
    simpa only [pow_two] using mul_self_le_mul_self hv0' hdiv
  have h2 : (k : ℝ) * (v * u ^ 2 / 2) ^ 2 ≤
      T * (V + 1) ^ 2 * A ^ 4 / 4 * (n : ℝ)⁻¹ := by
    calc
      (k : ℝ) * (v * u ^ 2 / 2) ^ 2 ≤
          (k : ℝ) * ((V + 1) * (A ^ 2 / (n : ℝ)) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg k)
      _ ≤ (T * (n : ℝ)) * ((V + 1) * (A ^ 2 / (n : ℝ)) / 2) ^ 2 := by
        apply mul_le_mul_of_nonneg_right hk
        positivity
      _ = T * (V + 1) ^ 2 * A ^ 4 / 4 * (n : ℝ)⁻¹ := by
        field_simp [hN.ne']
        ring
  have h3 : (k : ℝ) * (|v - V| * u ^ 2) ≤ T * A ^ 2 * |v - V| := by
    calc
      (k : ℝ) * (|v - V| * u ^ 2) ≤ (k : ℝ) * (|v - V| * (A ^ 2 / (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        exact mul_le_mul_of_nonneg_left huSqA (abs_nonneg _)
      _ ≤ (T * (n : ℝ)) * (|v - V| * (A ^ 2 / (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_right hk
        positivity
      _ = T * A ^ 2 * |v - V| := by
        field_simp [hN.ne']
  calc
    (k : ℝ) * (M * |u| ^ 3 + (v * u ^ 2 / 2) ^ 2 + |v - V| * u ^ 2) =
        (k : ℝ) * (M * |u| ^ 3) + (k : ℝ) * (v * u ^ 2 / 2) ^ 2 +
          (k : ℝ) * (|v - V| * u ^ 2) := by ring
    _ ≤ M * T * A ^ 3 * (Real.sqrt n)⁻¹ + T * (V + 1) ^ 2 * A ^ 4 / 4 * (n : ℝ)⁻¹ +
        T * A ^ 2 * |v - V| := add_le_add (add_le_add h1 h2) h3
    _ ≤ (M * T * A ^ 3 + T * A ^ 2 + T * (V + 1) ^ 2 * A ^ 4 / 4) *
        ((Real.sqrt n)⁻¹ + |v - V| + (n : ℝ)⁻¹) := by
      apply central_sum_le
      · positivity
      · positivity
      · positivity
      · exact inv_nonneg.mpr hs.le
      · exact inv_nonneg.mpr hN.le
      · exact abs_nonneg _

/-- On every fixed frequency band, the scaled triangular powers approach their Gaussian targets
uniformly in all step counts in a linear window. -/
theorem eventually_scaled_centered_pow_bound (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hμ : ∀ θ ∈ Set.Icc (-η) η,
      Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {V : ℝ} (hV : 0 < V)
    (hvar : Tendsto (fun n => stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n)))
      atTop (𝓝 V)) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ T * (n : ℝ) → ∀ t : ℝ,
      |t| ≤ A → ‖centeredStepCharFun (tiltedStepLaw μ (θ n) (hθsum n))
          (t / Real.sqrt n) ^ k -
        Complex.exp (-V * (k : ℝ) / (n : ℝ) * t ^ 2 / 2)‖ ≤
      C * ((Real.sqrt n)⁻¹ +
        |stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n)) - V| + (n : ℝ)⁻¹) := by
  let B : ℝ := stepRawMoment μ 3 + 3 * stepMean μ * stepRawMoment μ 2 +
    3 * stepMean μ ^ 2 * stepRawMoment μ 1 + stepMean μ ^ 3 + 1
  let M : ℝ := |B| + 1
  let a : ℝ := min 1 (Real.sqrt (1 / (V + 2)))
  let C : ℝ := M * T * A ^ 3 + T * A ^ 2 + T * (V + 1) ^ 2 * A ^ 4 / 4
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have haV : a ≤ Real.sqrt (1 / (V + 2)) := min_le_right _ _
  have ha : 0 < a := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have haSq : a ^ 2 ≤ 1 / (V + 2) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 / (V + 2) by positivity)
    have hsqrt := Real.sqrt_nonneg (1 / (V + 2))
    nlinarith
  have hevθ : ∀ᶠ n in atTop, θ n ∈ Set.Icc (-(η / 2)) (η / 2) := by
    have hopen : Set.Ioo (-(η / 2)) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by simp [half_pos hη])
    exact hθ.eventually hopen |>.mono (fun n hn => ⟨hn.1.le, hn.2.le⟩)
  have hevV : ∀ᶠ n in atTop,
      stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n)) ∈ Set.Ioo 0 (V + 1) := by
    apply hvar.eventually
    exact isOpen_Ioo.mem_nhds ⟨hV, by linarith⟩
  have hDlim : Tendsto (fun n =>
      |stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n)) - V|) atTop (𝓝 0) := by
    simpa using (hvar.sub_const V).norm
  have hevD : ∀ᶠ n in atTop,
      |stepCentralVariance (tiltedStepLaw μ (θ n) (hθsum n)) - V| < 1 :=
    hDlim.eventually (gt_mem_nhds zero_lt_one)
  have hev3 := eventually_thirdCentralMoment_lt μ hμ0 hη hμ θ hθ hθsum
  have hsTop : Tendsto (fun n : ℕ => a * Real.sqrt (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < a)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hevA : ∀ᶠ n : ℕ in atTop, A ≤ a * Real.sqrt (n : ℝ) :=
    hsTop.eventually (eventually_ge_atTop A)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hevθ, hevV, hevD, hev3, hevA, eventually_ge_atTop 1] with n hθmem hvn hd h3n
    hAn hn1 k hk t ht
  have hn : 0 < n := hn1
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hN
  have hsN : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hN.le
  let ν := tiltedStepLaw μ (θ n) (hθsum n)
  let v := stepCentralVariance ν
  let m := stepThirdCentralMoment ν
  let u : ℝ := t / Real.sqrt n
  have hu : |u| ≤ a := by
    dsimp [u]
    rw [abs_div, abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr (ht.trans hAn)
  have hu1 : |u| ≤ 1 := hu.trans ha1
  have huSq : u ^ 2 ≤ a ^ 2 := by
    have hp : 0 ≤ (a - |u|) * (a + |u|) :=
      mul_nonneg (sub_nonneg.mpr hu) (by positivity)
    have hsabs := sq_abs u
    nlinarith
  have huVaSq : u ^ 2 ≤ 1 / (V + 2) := huSq.trans haSq
  have hvu : v * u ^ 2 / 2 ≤ 1 := by
    have hmul : v * u ^ 2 ≤ (V + 1) * (1 / (V + 2)) := by
      apply le_trans (mul_le_mul_of_nonneg_right hvn.2.le (sq_nonneg u))
      exact mul_le_mul_of_nonneg_left huVaSq (by positivity)
    calc
      v * u ^ 2 / 2 ≤ (V + 1) * (1 / (V + 2)) / 2 := by linarith
      _ ≤ 1 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_one_div]
        apply (div_le_iff₀ (by positivity : 0 < V + 2)).mpr
        nlinarith
  have huSq1 : u ^ 2 ≤ 1 := by
    have hp : 0 ≤ (1 - |u|) * (1 + |u|) :=
      mul_nonneg (sub_nonneg.mpr hu1) (by positivity)
    have hsabs := sq_abs u
    nlinarith
  have hd' : |v - V| * u ^ 2 / 2 ≤ 1 := by
    have hmul : |v - V| * u ^ 2 ≤ 1 := by nlinarith [abs_nonneg (v - V)]
    linarith
  have htaylor0 := norm_centeredStepCharFun_tilted_sub μ hμ0 hη hμ hθmem (hθsum n) u
  change ‖centeredStepCharFun ν u - (1 - (v : ℂ) * (u : ℂ) ^ 2 / 2)‖ ≤
    |u| ^ 3 * m at htaylor0
  have hmM : m ≤ M := h3n.le.trans (by dsimp [M, B]; linarith [le_abs_self B])
  have htaylor : ‖centeredStepCharFun ν u - (1 - v * u ^ 2 / 2 : ℝ)‖ ≤ |u| ^ 3 * M := by
    convert htaylor0.trans (mul_le_mul_of_nonneg_left hmM (pow_nonneg (abs_nonneg u) _)) using 1
    push_cast
    ring
  have hpow := norm_centered_pow_sub_gaussian_pow (centeredStepCharFun ν u) u v V M k
    (norm_centeredStepCharFun_le ν u) hvn.1.le hV.le hvu hd' htaylor
  have hgauss : (Complex.exp (-V * u ^ 2 / 2)) ^ k =
      Complex.exp (-V * (k : ℝ) / (n : ℝ) * t ^ 2 / 2) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [u]
    push_cast
    have hsNc : ((Real.sqrt (n : ℝ) : ℂ)) ^ 2 = (n : ℂ) := by exact_mod_cast hsN
    field_simp [hs.ne', hN.ne']
    rw [hsNc]
    have hNc : (n : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_div_cancel_right₀ _ hNc]
  rw [← hgauss]
  apply hpow.trans
  have htSq : t ^ 2 ≤ A ^ 2 := by
    have hp : 0 ≤ (A - |t|) * (A + |t|) :=
      mul_nonneg (sub_nonneg.mpr ht) (by positivity)
    have hsabs := sq_abs t
    nlinarith
  have huA : |u| ≤ A / Real.sqrt n := by
    dsimp [u]
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right ht hs.le
  have huSqA : u ^ 2 ≤ A ^ 2 / (n : ℝ) := by
    dsimp [u]
    rw [div_pow, hsN]
    exact div_le_div_of_nonneg_right htSq hN.le
  exact scaled_central_arithmetic n k u v V M A T hn hM.le hA hT hV hvn.1.le hvn.2
    hk huA huSqA



/-- A one-sided Gaussian tail is bounded by an exponential tail for a sufficiently large cutoff. -/
theorem integral_Ioi_exp_neg_sq_le (c A : ℝ) (hc : 0 < c) (hA : 1 ≤ A) (hcA : 1 ≤ c * A) :
    (∫ t : ℝ in Set.Ioi A, Real.exp (-c * t ^ 2)) ≤ Real.exp (-A) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t ^ 2)) (Set.Ioi A) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  calc
    (∫ t : ℝ in Set.Ioi A, Real.exp (-c * t ^ 2)) ≤ ∫ t : ℝ in Set.Ioi A, Real.exp (-t) := by
      apply setIntegral_mono_on hint (integrableOn_exp_neg_Ioi A) measurableSet_Ioi
      intro t ht
      apply Real.exp_le_exp.mpr
      have htA : A ≤ t := le_of_lt ht
      have hct : 1 ≤ c * t := hcA.trans (mul_le_mul_of_nonneg_left htA hc.le)
      nlinarith [sq_nonneg t]
    _ = Real.exp (-A) := integral_exp_neg_Ioi A

/-- The reflected one-sided Gaussian tail has the same exponential bound. -/
theorem integral_Iic_exp_neg_sq_le (c A : ℝ) (hc : 0 < c) (hA : 1 ≤ A) (hcA : 1 ≤ c * A) :
    (∫ t : ℝ in Set.Iic (-A), Real.exp (-c * t ^ 2)) ≤ Real.exp (-A) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t ^ 2)) (Set.Iic (-A)) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  calc
    (∫ t : ℝ in Set.Iic (-A), Real.exp (-c * t ^ 2)) ≤
        ∫ t : ℝ in Set.Iic (-A), Real.exp t := by
      apply setIntegral_mono_on hint (integrableOn_exp_Iic (-A)) measurableSet_Iic
      intro t ht
      apply Real.exp_le_exp.mpr
      have hnt : -t ≥ A := by simpa using neg_le_neg ht
      have hct : 1 ≤ c * (-t) := hcA.trans (mul_le_mul_of_nonneg_left hnt hc.le)
      nlinarith [sq_nonneg t]
    _ = Real.exp (-A) := integral_exp_Iic (-A)

/-- A square-root factor does not affect geometric decay on a linear sequence of exponents. -/
theorem tendsto_sqrt_nat_mul_pow_floor (δ r : ℝ) (hδ : 0 < δ) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r ^ (Nat.floor (δ * (n : ℝ)))) atTop (𝓝 0) := by
  let b : ℝ := -δ * Real.log r
  have hlog : Real.log r < 0 := Real.log_neg hr0 hr1
  have hb : 0 < b := by
    dsimp [b]
    rw [show -δ * Real.log r = δ * (-Real.log r) by ring]
    exact mul_pos hδ (neg_pos.mpr hlog)
  have hlim : Tendsto (fun x : ℝ => x * Real.exp (-b * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb
  have hlimN := (hlim.comp tendsto_natCast_atTop_atTop).const_mul r⁻¹
  have hzero : Tendsto (fun n : ℕ => r⁻¹ * ((n : ℝ) * Real.exp (-b * (n : ℝ)))) atTop
      (𝓝 (r⁻¹ * 0)) := by
    change Tendsto ((fun x : ℝ => r⁻¹ * (x * Real.exp (-b * x))) ∘ (fun n : ℕ => (n : ℝ)))
      atTop (𝓝 (r⁻¹ * 0))
    exact hlimN
  rw [mul_zero] at hzero
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hN1)
    have hfloor : δ * (n : ℝ) - 1 ≤ (Nat.floor (δ * (n : ℝ)) : ℝ) :=
      (Nat.sub_one_lt_floor (δ * (n : ℝ))).le
    have hmlog : (Nat.floor (δ * (n : ℝ)) : ℝ) * Real.log r ≤
        (δ * (n : ℝ) - 1) * Real.log r := mul_le_mul_of_nonpos_right hfloor hlog.le
    have hexp : Real.exp ((Nat.floor (δ * (n : ℝ)) : ℝ) * Real.log r) ≤
        r⁻¹ * Real.exp (-b * (n : ℝ)) := by
      calc
        Real.exp ((Nat.floor (δ * (n : ℝ)) : ℝ) * Real.log r) ≤
            Real.exp ((δ * (n : ℝ) - 1) * Real.log r) := Real.exp_le_exp.mpr hmlog
        _ = r⁻¹ * Real.exp (-b * (n : ℝ)) := by
          rw [show (δ * (n : ℝ) - 1) * Real.log r = -Real.log r + -b * (n : ℝ) by
            dsimp [b]
            ring, Real.exp_add, Real.exp_neg, Real.exp_log hr0]
    have hpow : r ^ (Nat.floor (δ * (n : ℝ))) = 
        Real.exp ((Nat.floor (δ * (n : ℝ)) : ℝ) * Real.log r) := by
      rw [Real.exp_nat_mul, Real.exp_log hr0]
    calc
      Real.sqrt (n : ℝ) * r ^ (Nat.floor (δ * (n : ℝ))) ≤
          (n : ℝ) * r ^ (Nat.floor (δ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hr0.le _)
      _ = (n : ℝ) * Real.exp ((Nat.floor (δ * (n : ℝ)) : ℝ) * Real.log r) := by rw [hpow]
      _ ≤ (n : ℝ) * (r⁻¹ * Real.exp (-b * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg n)
      _ = r⁻¹ * ((n : ℝ) * Real.exp (-b * (n : ℝ))) := by ring
  · exact hzero

end BGW.Probability.BridgeConvergence
