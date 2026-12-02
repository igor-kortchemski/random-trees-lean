/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxBands

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Assembly of the triangular Fourier estimate

Continuity and modulus formulas, followed by the central/middle/far frequency decomposition of
the scaled lattice error.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Probability.RandomWalk

namespace BGW.Probability.BridgeConvergence

/-- The centered characteristic function is continuous. -/
theorem continuous_centeredStepCharFun (ν : PMF ℕ) : Continuous (centeredStepCharFun ν) := by
  rw [show centeredStepCharFun ν = fun (t : ℝ) =>
    Complex.exp (-t * stepMean ν * Complex.I) * stepCharFun ν t by
      funext t
      exact centeredStepCharFun_eq ν t]
  have : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  unfold stepCharFun integerCharFun
  fun_prop

/-- Modulus of the centered and scaled lattice Fourier integrand. -/
theorem norm_scaled_integrand (ν : PMF ℕ) (n : ℕ) (Y t : ℝ) (k : ℕ) :
    ‖Complex.exp (-Y * t * Complex.I) * centeredStepCharFun ν (t / Real.sqrt n) ^ k‖ =
      ‖centeredStepCharFun ν (t / Real.sqrt n)‖ ^ k := by
  rw [norm_mul]
  have he : ‖Complex.exp (-Y * t * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [he, one_mul, norm_pow]

/-- Modulus of the Gaussian Fourier integrand. -/
theorem norm_gaussian_integrand (Y q t : ℝ) :
    ‖Complex.exp (-Y * t * Complex.I - q * t ^ 2 / 2)‖ =
      Real.exp (-(q / 2) * t ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have ht2 : ((t : ℂ) ^ 2).re = t ^ 2 := by norm_cast
  simp [Complex.sub_re, Complex.mul_re, ht2]
  ring

/-- The complement of a symmetric open-closed frequency band is the union of its two tails. -/
theorem compl_Ioc_neg_self (A : ℝ) :
    (Set.Ioc (-A) A)ᶜ = Set.Iic (-A) ∪ Set.Ioi A := by
  ext t
  simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
    not_and]
  constructor
  · intro h
    by_cases ht : t ≤ -A
    · exact Or.inl ht
    · have ht' : -A < t := lt_of_not_ge ht
      exact Or.inr (lt_of_not_ge (fun hle => h ht' hle))
  · rintro (ht | ht) hleft
    · exact ((not_le_of_gt hleft) ht).elim
    · exact not_le_of_gt ht


/-- A middle interval on the negative side is bounded by the corresponding Gaussian tail. -/
theorem norm_interval_le_left_tail (F : ℝ → ℂ) (c A b : ℝ) (hc : 0 < c)
    (hAb : A ≤ b) (hFint : IntervalIntegrable F MeasureTheory.volume (-b) (-A))
    (hbound : ∀ t ∈ Set.Icc (-b) (-A), ‖F t‖ ≤ Real.exp (-c * t ^ 2)) :
    ‖∫ t in -b..-A, F t‖ ≤ ∫ t : ℝ in Set.Iic (-A), Real.exp (-c * t ^ 2) := by
  have hnorm : IntervalIntegrable (fun t => ‖F t‖) MeasureTheory.volume (-b) (-A) := hFint.norm
  have hexp : IntervalIntegrable (fun t : ℝ => Real.exp (-c * t ^ 2))
      MeasureTheory.volume (-b) (-A) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-c * t ^ 2))).intervalIntegrable _ _
  calc
    ‖∫ t in -b..-A, F t‖ ≤ ∫ t in -b..-A, ‖F t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t in -b..-A, Real.exp (-c * t ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) hnorm hexp (by
        intro t ht
        exact hbound t ht)
    _ = ∫ t in Set.Ioc (-b) (-A), Real.exp (-c * t ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
    _ ≤ _ := by
      apply setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
        (Filter.Eventually.of_forall (fun t => Real.exp_nonneg _))
      exact Filter.Eventually.of_forall (fun t ht => ht.2)

/-- A middle interval on the positive side is bounded by the corresponding Gaussian tail. -/
theorem norm_interval_le_right_tail (F : ℝ → ℂ) (c A b : ℝ) (hc : 0 < c)
    (hAb : A ≤ b) (hFint : IntervalIntegrable F MeasureTheory.volume A b)
    (hbound : ∀ t ∈ Set.Icc A b, ‖F t‖ ≤ Real.exp (-c * t ^ 2)) :
    ‖∫ t in A..b, F t‖ ≤ ∫ t : ℝ in Set.Ioi A, Real.exp (-c * t ^ 2) := by
  have hnorm : IntervalIntegrable (fun t => ‖F t‖) MeasureTheory.volume A b := hFint.norm
  have hexp : IntervalIntegrable (fun t : ℝ => Real.exp (-c * t ^ 2))
      MeasureTheory.volume A b :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-c * t ^ 2))).intervalIntegrable _ _
  calc
    ‖∫ t in A..b, F t‖ ≤ ∫ t in A..b, ‖F t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hAb
    _ ≤ ∫ t in A..b, Real.exp (-c * t ^ 2) :=
      intervalIntegral.integral_mono_on hAb hnorm hexp (by
        intro t ht
        exact hbound t ht)
    _ = ∫ t in Set.Ioc A b, Real.exp (-c * t ^ 2) := by
      rw [intervalIntegral.integral_of_le hAb]
    _ ≤ _ := by
      apply setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
        (Filter.Eventually.of_forall (fun t => Real.exp_nonneg _))
      exact Filter.Eventually.of_forall (fun t ht => ht.1)

/-- The non-central Gaussian Fourier integral is bounded by its two exponential tails. -/
theorem norm_gaussian_complement_le (Y q A : ℝ) (hq : 0 < q) (_hA : 0 ≤ A)
    (hA1 : 1 ≤ A) (hcA : 1 ≤ (q / 2) * A) :
    ‖∫ t : ℝ in (Set.Ioc (-A) A)ᶜ,
      Complex.exp (-Y * t * Complex.I - q * t ^ 2 / 2)‖ ≤ 2 * Real.exp (-A) := by
  let G : ℝ → ℂ := fun t => Complex.exp (-Y * t * Complex.I - q * t ^ 2 / 2)
  have hG : Integrable G := integrable_centeredGaussianCharFun hq Y
  have hdis : Disjoint (Set.Iic (-A)) (Set.Ioi A) := Set.disjoint_left.mpr (by
    intro t ht ht'
    change t ≤ -A at ht
    change A < t at ht'
    linarith)
  have hleft : ‖∫ t : ℝ in Set.Iic (-A), G t‖ ≤ Real.exp (-A) := by
    calc
      ‖∫ t : ℝ in Set.Iic (-A), G t‖ ≤ ∫ t : ℝ in Set.Iic (-A), ‖G t‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ t : ℝ in Set.Iic (-A), Real.exp (-(q / 2) * t ^ 2) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _ht
        exact norm_gaussian_integrand Y q t
      _ ≤ Real.exp (-A) := integral_Iic_exp_neg_sq_le (q / 2) A (by positivity) hA1 hcA
  have hright : ‖∫ t : ℝ in Set.Ioi A, G t‖ ≤ Real.exp (-A) := by
    calc
      ‖∫ t : ℝ in Set.Ioi A, G t‖ ≤ ∫ t : ℝ in Set.Ioi A, ‖G t‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ t : ℝ in Set.Ioi A, Real.exp (-(q / 2) * t ^ 2) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _ht
        exact norm_gaussian_integrand Y q t
      _ ≤ Real.exp (-A) := integral_Ioi_exp_neg_sq_le (q / 2) A (by positivity) hA1 hcA
  rw [show (Set.Ioc (-A) A)ᶜ = Set.Iic (-A) ∪ Set.Ioi A from compl_Ioc_neg_self A,
    setIntegral_union hdis measurableSet_Ioi hG.integrableOn hG.integrableOn]
  exact (norm_add_le _ _).trans (by linarith)


/-- One-row decomposition of the scaled lattice-minus-Gaussian error into a fixed central band,
Gaussian middle tails, and geometric far tails. -/
theorem abs_scaled_sub_normalDensity_le (ν : PMF ℕ) {n k : ℕ} (z : ℤ) (Y q A a c δ r E : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hδ : 0 < δ) (hδk : δ * (n : ℝ) ≤ (k : ℝ))
    (ha : 0 < a) (hapi : a < Real.pi) (hc : 0 < c) (hr0 : 0 ≤ r) (_hr1 : r < 1)
    (hA0 : 0 ≤ A) (hA1 : 1 ≤ A) (hcA : 1 ≤ (c * δ) * A) (hqA : 1 ≤ (q / 2) * A)
    (hAb : A ≤ a * Real.sqrt n)
    (hlocal : ∀ u : ℝ, |u| ≤ a →
      ‖centeredStepCharFun ν u‖ ≤ Real.exp (-c * u ^ 2))
    (hfar : ∀ u : ℝ, a ≤ |u| → |u| ≤ Real.pi → ‖stepCharFun ν u‖ ≤ r)
    (hcentral : ∀ t : ℝ, |t| ≤ A →
      ‖centeredStepCharFun ν (t / Real.sqrt n) ^ k - Complex.exp (-q * t ^ 2 / 2)‖ ≤ E)
    (hscaled : ((Real.sqrt n * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in -(Real.sqrt n * Real.pi)..(Real.sqrt n * Real.pi),
          Complex.exp (-Y * t * Complex.I) * centeredStepCharFun ν (t / Real.sqrt n) ^ k) :
    |Real.sqrt n * (sumMeasureZ ν k {z}).toReal - normalDensity q Y| ≤
      (2 * Real.pi)⁻¹ * (2 * A * E + 4 * Real.exp (-A) +
        2 * Real.pi * Real.sqrt n * r ^ k) := by
  let s : ℝ := Real.sqrt n
  let b : ℝ := a * s
  let B : ℝ := s * Real.pi
  let F : ℝ → ℂ := fun t => Complex.exp (-Y * t * Complex.I) *
    centeredStepCharFun ν (t / s) ^ k
  let G : ℝ → ℂ := fun t => Complex.exp (-Y * t * Complex.I - q * t ^ 2 / 2)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := Real.sqrt_pos.mpr hN
  have hsN : s ^ 2 = (n : ℝ) := Real.sq_sqrt hN.le
  have hb : 0 < b := mul_pos ha hs
  have hAb' : A ≤ b := hAb
  have hbB : b ≤ B := by
    dsimp [b, B]
    calc
      a * s ≤ Real.pi * s := mul_le_mul_of_nonneg_right hapi.le hs.le
      _ = s * Real.pi := mul_comm _ _
  have hB0 : 0 ≤ B - b := sub_nonneg.mpr hbB
  have hFcont : Continuous F := by
    dsimp [F]
    apply Continuous.mul (by fun_prop)
    exact ((continuous_centeredStepCharFun ν).comp (by fun_prop)).pow k
  have hFint (x y : ℝ) : IntervalIntegrable F MeasureTheory.volume x y :=
    hFcont.intervalIntegrable _ _
  have hG : Integrable G := integrable_centeredGaussianCharFun hq Y
  have hkn : δ ≤ (k : ℝ) / (n : ℝ) := (le_div_iff₀ hN).mpr hδk
  have hmid (t : ℝ) (ht : |t| ≤ b) : ‖F t‖ ≤ Real.exp (-(c * δ) * t ^ 2) := by
    have hu : |t / s| ≤ a := by
      rw [abs_div, abs_of_pos hs]
      apply (div_le_iff₀ hs).mpr
      exact ht
    have hp := hlocal (t / s) hu
    rw [show F t = Complex.exp (-Y * t * Complex.I) *
      centeredStepCharFun ν (t / s) ^ k by rfl, norm_scaled_integrand]
    have hexp : (c * δ) * t ^ 2 ≤ c * (k : ℝ) * (t / s) ^ 2 := by
      calc
        (c * δ) * t ^ 2 ≤ (c * ((k : ℝ) / (n : ℝ))) * t ^ 2 := by
          gcongr
        _ = c * (k : ℝ) * (t / s) ^ 2 := by
          dsimp [s]
          field_simp [hN.ne', hs.ne']
          rw [Real.sq_sqrt hN.le]
          ring
    calc
      ‖centeredStepCharFun ν (t / s)‖ ^ k ≤ (Real.exp (-c * (t / s) ^ 2)) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) hp k
      _ = Real.exp ((k : ℝ) * (-c * (t / s) ^ 2)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-(c * δ) * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith
  have hML : ‖∫ t in -b..-A, F t‖ ≤ Real.exp (-A) := by
    apply (norm_interval_le_left_tail F (c * δ) A b (mul_pos hc hδ) hAb' (hFint _ _) ?_).trans
    · exact integral_Iic_exp_neg_sq_le (c * δ) A (mul_pos hc hδ) hA1 hcA
    · intro t ht
      apply hmid
      have ht0 : t ≤ 0 := ht.2.trans (neg_nonpos.mpr (zero_le_one.trans hA1))
      rw [abs_of_nonpos ht0]
      exact neg_le_neg ht.1 |>.trans_eq (neg_neg b)
  have hMR : ‖∫ t in A..b, F t‖ ≤ Real.exp (-A) := by
    apply (norm_interval_le_right_tail F (c * δ) A b (mul_pos hc hδ) hAb' (hFint _ _) ?_).trans
    · exact integral_Ioi_exp_neg_sq_le (c * δ) A (mul_pos hc hδ) hA1 hcA
    · intro t ht
      apply hmid
      simpa only [abs_of_nonneg (hA0.trans ht.1)] using ht.2
  have hfarPoint (t : ℝ) (hbt : b ≤ |t|) (htB : |t| ≤ B) : ‖F t‖ ≤ r ^ k := by
    have huA : a ≤ |t / s| := by
      rw [abs_div, abs_of_pos hs]
      exact (le_div_iff₀ hs).mpr hbt
    have huB : |t / s| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hs]
      exact (div_le_iff₀ hs).mpr (by simpa only [B, mul_comm] using htB)
    rw [show F t = Complex.exp (-Y * t * Complex.I) *
      centeredStepCharFun ν (t / s) ^ k by rfl, norm_scaled_integrand,
      norm_centeredStepCharFun]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfar (t / s) huA huB) k
  have hFL : ‖∫ t in -B..-b, F t‖ ≤ r ^ k * B := by
    calc
      ‖∫ t in -B..-b, F t‖ ≤ r ^ k * |-b - (-B)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [Set.uIoc_of_le (by linarith : -B ≤ -b)] at ht
        have ht0 : t ≤ 0 := ht.2.trans (neg_nonpos.mpr hb.le)
        apply hfarPoint
        · rw [abs_of_nonpos ht0]
          simpa using neg_le_neg ht.2
        · rw [abs_of_nonpos ht0]
          simpa using neg_le_neg ht.1.le
      _ = r ^ k * (B - b) := by rw [show -b - (-B) = B - b by ring, abs_of_nonneg hB0]
      _ ≤ r ^ k * B := by
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hb.le) (pow_nonneg hr0 k)
  have hFR : ‖∫ t in b..B, F t‖ ≤ r ^ k * B := by
    calc
      ‖∫ t in b..B, F t‖ ≤ r ^ k * |B - b| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [Set.uIoc_of_le hbB] at ht
        have ht0 : 0 ≤ t := hb.le.trans ht.1.le
        apply hfarPoint
        · rw [abs_of_nonneg ht0]
          exact ht.1.le
        · rw [abs_of_nonneg ht0]
          exact ht.2
      _ = r ^ k * (B - b) := by rw [abs_of_nonneg hB0]
      _ ≤ r ^ k * B := by
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hb.le) (pow_nonneg hr0 k)
  have hC : ‖∫ t in -A..A, (F t - G t)‖ ≤ 2 * A * E := by
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -A) (b := A) (f := fun t => F t - G t) (C := E) (by
        intro t ht
        rw [Set.uIoc_of_le (by linarith : -A ≤ A)] at ht
        dsimp only [F, G]
        rw [show Complex.exp (-Y * t * Complex.I) * centeredStepCharFun ν (t / s) ^ k -
            Complex.exp (-Y * t * Complex.I - q * t ^ 2 / 2) =
          Complex.exp (-Y * t * Complex.I) *
            (centeredStepCharFun ν (t / s) ^ k - Complex.exp (-q * t ^ 2 / 2)) by
          rw [mul_sub]
          congr 1
          rw [← Complex.exp_add]
          congr 1
          ring]
        rw [norm_mul]
        have he : ‖Complex.exp (-Y * t * Complex.I)‖ = 1 := by
          simp [Complex.norm_exp, Complex.mul_re]
        rw [he, one_mul]
        exact hcentral t (abs_le.mpr ⟨ht.1.le, ht.2⟩))
    have hlen : |A - (-A)| = 2 * A := by
      rw [show A - (-A) = 2 * A by ring, abs_of_nonneg (by linarith)]
    rw [hlen] at hconst
    exact hconst.trans_eq (by ring)
  have hGout : ‖∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t‖ ≤ 2 * Real.exp (-A) :=
    norm_gaussian_complement_le Y q A hq hA0 hA1 hqA
  have hIntGcentral : (∫ t in -A..A, G t) = ∫ t in Set.Ioc (-A) A, G t := by
    rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
  have hGadd : (∫ t in Set.Ioc (-A) A, G t) + ∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t =
      ∫ t : ℝ, G t := integral_add_compl measurableSet_Ioc hG
  have hD : (∫ t in -B..B, F t) =
      (∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) + (∫ t in -A..A, F t) +
        (∫ t in A..b, F t) + (∫ t in b..B, F t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := -B) (b := -b) (c := -A)
      (hFint _ _) (hFint _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (a := -B) (b := -A) (c := A)
      (hFint _ _) (hFint _ _)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (a := -B) (b := A) (c := b)
      (hFint _ _) (hFint _ _)
    have h4 := intervalIntegral.integral_add_adjacent_intervals (a := -B) (b := b) (c := B)
      (hFint _ _) (hFint _ _)
    calc
      (∫ t in -B..B, F t) = (∫ t in -B..b, F t) + (∫ t in b..B, F t) := h4.symm
      _ = (∫ t in -B..A, F t) + (∫ t in A..b, F t) + (∫ t in b..B, F t) := by rw [← h3]
      _ = (∫ t in -B..-A, F t) + (∫ t in -A..A, F t) + (∫ t in A..b, F t) +
          (∫ t in b..B, F t) := by rw [← h2]
      _ = (∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) + (∫ t in -A..A, F t) +
          (∫ t in A..b, F t) + (∫ t in b..B, F t) := by rw [← h1]
  have hCInt : (∫ t in -A..A, (F t - G t)) =
      (∫ t in -A..A, F t) - ∫ t in Set.Ioc (-A) A, G t := by
    rw [intervalIntegral.integral_sub (hFint _ _) hG.intervalIntegrable, hIntGcentral]
  have hDiff : (∫ t in -B..B, F t) - ∫ t : ℝ, G t =
      (∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) + (∫ t in -A..A, (F t - G t)) +
        (∫ t in A..b, F t) + (∫ t in b..B, F t) -
          ∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t := by
    rw [hCInt, hD]
    linear_combination hGadd
  have hreal : Real.sqrt n * (sumMeasureZ ν k {z}).toReal - normalDensity q Y =
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((∫ t in -B..B, F t) - ∫ t : ℝ, G t)).re := by
    have hs' := hscaled
    change ((Real.sqrt n * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t in -B..B, F t at hs'
    have hsre : Real.sqrt n * (sumMeasureZ ν k {z}).toReal =
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t in -B..B, F t).re := by
      simpa using congrArg Complex.re hs'
    rw [normalDensity_eq_integral hq Y, hsre]
    simp only [← Complex.ofReal_inv, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  have hBdef : B = Real.sqrt n * Real.pi := by rfl
  rw [hreal, hDiff]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  have hnorm : ‖(((2 * Real.pi : ℝ)⁻¹ : ℂ))‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have htri : ‖(∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) +
      (∫ t in -A..A, (F t - G t)) + (∫ t in A..b, F t) + (∫ t in b..B, F t) -
        ∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t‖ ≤
      ‖∫ t in -B..-b, F t‖ + ‖∫ t in -b..-A, F t‖ + ‖∫ t in -A..A, (F t - G t)‖ +
        ‖∫ t in A..b, F t‖ + ‖∫ t in b..B, F t‖ +
          ‖∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t‖ := by
    have hleft : ‖(∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) +
        (∫ t in -A..A, (F t - G t)) + (∫ t in A..b, F t)‖ ≤
        ‖∫ t in -B..-b, F t‖ + ‖∫ t in -b..-A, F t‖ +
          ‖∫ t in -A..A, (F t - G t)‖ + ‖∫ t in A..b, F t‖ := by
      calc
        _ ≤ ‖(∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) +
            (∫ t in -A..A, (F t - G t))‖ + ‖∫ t in A..b, F t‖ := norm_add_le _ _
        _ ≤ (‖(∫ t in -B..-b, F t) + (∫ t in -b..-A, F t)‖ +
            ‖∫ t in -A..A, (F t - G t)‖) + ‖∫ t in A..b, F t‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    calc
      _ ≤ ‖(∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) +
          (∫ t in -A..A, (F t - G t)) + (∫ t in A..b, F t) + (∫ t in b..B, F t)‖ +
          ‖∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t‖ := norm_sub_le _ _
      _ ≤ (‖(∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) +
          (∫ t in -A..A, (F t - G t)) + (∫ t in A..b, F t)‖ +
          ‖∫ t in b..B, F t‖) + ‖∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by simpa only [add_assoc] using add_le_add hleft le_rfl
  calc
    ‖(∫ t in -B..-b, F t) + (∫ t in -b..-A, F t) + (∫ t in -A..A, (F t - G t)) +
        (∫ t in A..b, F t) + (∫ t in b..B, F t) -
          ∫ t : ℝ in (Set.Ioc (-A) A)ᶜ, G t‖ ≤ _ := htri
    _ ≤ r ^ k * B + Real.exp (-A) + 2 * A * E + Real.exp (-A) + r ^ k * B +
        2 * Real.exp (-A) := by gcongr
    _ = 2 * A * E + 4 * Real.exp (-A) + 2 * Real.pi * Real.sqrt n * r ^ k := by
      rw [hBdef]
      ring


end BGW.Probability.BridgeConvergence
