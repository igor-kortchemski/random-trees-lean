/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitMoments
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The survival function of the `ρ₊`-tilted walk and the mean exit sum

Implementation helpers for the subcritical fixed-start AHZ asymptotic. With `a = 1 - ρ₊`,
`b = λ + ρ₊` and `κ = ρ₊ - ρ₋ = b - a`, the function `F(y) = exp (ρ₊ y) - (a / b) exp (ρ₋ y)` on
`[0, ∞)`, zero below, is harmonic for the subcritical d-ary intensity on `[0, ∞)`: under the
`ρ₊`-tilt the step law is two-sided exponential with decays `a` and `b`, the integrals over the
whole line are the unit exponential intensities at `ρ₊` and `ρ₋`, and the integrals below `-y`
cancel. Hence `E[Σ_{u ∈ H(L)} F(V(u))] = F(x)` for `0 ≤ x ≤ L`, and since
`F(V) / exp (ρ₊ V) ∈ [1 - (a / b) exp (-κ L), 1]` above `L`,
`E[Σ_{u ∈ H(L)} exp (ρ₊ V(u))] → exp (ρ₊ x) g(x)` ([AidekonHuZindy2013], (8.1) and the constant
`Q_x(τ_0^- = ∞) = R(x) / C_R`, by Feller's closed form).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-- The harmonic function `F(y) = exp (ρ₊ y) - (a / b) exp (ρ₋ y)` for `y ≥ 0`, zero below. -/
private def exitHarmonicFun (d : ℕ) (lam y : ℝ) : ℝ≥0∞ :=
  if 0 ≤ y then ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * y) -
    (1 - sharedShiftRhoPlus d lam) / (lam + sharedShiftRhoPlus d lam) *
      Real.exp (sharedShiftRhoMinus d lam * y)) else 0

private theorem measurable_exitHarmonicFun (d : ℕ) (lam : ℝ) :
    Measurable (exitHarmonicFun d lam) := by
  unfold exitHarmonicFun
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private theorem lintegral_intensity_exp_mul' (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ}
    (hθ : θ = sharedShiftRhoMinus d lam ∨ θ = sharedShiftRhoPlus d lam) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) * G y
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ∫⁻ y, ENNReal.ofReal (twoSidedExpDensity (1 - θ) (lam + θ) y) * G y := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hθ1 : -lam < θ ∧ θ < 1 := by
    rcases hθ with rfl | rfl <;> constructor <;> linarith
  have hE := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub hθ
  have hν : tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ =
      volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity (1 - θ) (lam + θ) u)) :=
    tiltedStepLaw_sharedShiftLaw_eq (Measure.dirac d) hlam hθ1 hE
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one _ hE, weightedIntensity] at hν
  have hm1 : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (θ * y)) := by fun_prop
  have hm2 : Measurable fun y : ℝ => ENNReal.ofReal (twoSidedExpDensity (1 - θ) (lam + θ) y) := by
    unfold twoSidedExpDensity
    exact (measurable_const.mul (Measurable.ite measurableSet_Ici (by fun_prop)
      (by fun_prop))).ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) * G y
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      = ∫⁻ y, G y ∂(intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).withDensity
          (fun y => ENNReal.ofReal (Real.exp (θ * y))) :=
        (lintegral_withDensity_eq_lintegral_mul _ hm1 hG).symm
    _ = ∫⁻ y, G y ∂volume.withDensity (fun u => ENNReal.ofReal
          (twoSidedExpDensity (1 - θ) (lam + θ) u)) := by rw [hν]
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ hm2 hG

/-- The integral below `-y`, `y ≥ 0`, of `q(u) exp (c u)` for the two-sided density
`q = twoSidedExpDensity a b`, `b + c > 0`. -/
private theorem integral_Iio_twoSided_exp {a b c y : ℝ} (hbc : 0 < b + c) (hy : 0 ≤ y) :
    ∫ u in Iio (-y), twoSidedExpDensity a b u * Real.exp (c * u) =
      a * b / (a + b) * (Real.exp (-((b + c) * y)) / (b + c)) := by
  have hcongr : ∀ u ∈ Iio (-y), twoSidedExpDensity a b u * Real.exp (c * u) =
      a * b / (a + b) * Real.exp ((b + c) * u) := by
    intro u hu
    have hu0 : u < 0 := lt_of_lt_of_le hu (by linarith)
    simp only [twoSidedExpDensity, not_le.mpr hu0, ↓reduceIte]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Iio hcongr, integral_const_mul,
    ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hbc]
  congr 2
  ring

/-- The function `exitHarmonicFun` is harmonic on `[0, ∞)` for the subcritical d-ary intensity. -/
private theorem lintegral_exitHarmonicFun (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ u, exitHarmonicFun d lam (y + u)
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      exitHarmonicFun d lam y := by
  obtain ⟨hr0, hrs, hs1, hsum, hab⟩ := subcriticalDary_roots d hd hlam hsub
  set r := sharedShiftRhoMinus d lam with hr
  set s := sharedShiftRhoPlus d lam with hs
  set a := 1 - s with ha
  set b := lam + s with hb
  set q := twoSidedExpDensity a b with hq
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hκ : b + (-(s - r)) = a := by rw [ha, hb]; linarith
  have hq0 (u : ℝ) : 0 ≤ q u := by
    simp only [hq, twoSidedExpDensity]
    split_ifs <;> positivity
  have hqm : Measurable q := by
    simp only [hq]
    exact measurable_const.mul (Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop))
  -- the two unit integrals
  have hI1 : ∫⁻ u, ENNReal.ofReal (q u) = 1 := by
    have h := lintegral_intensity_exp_mul' d hd lam hlam hsub (θ := s) (Or.inr rfl)
      (G := fun _ => 1) measurable_const
    simp only [mul_one] at h
    rw [← h, ← exponentialIntensity, exponentialIntensity_subcriticalDary_eq_one d hd lam hlam
      hsub (Or.inr rfl)]
  have hI2 : ∫⁻ u, ENNReal.ofReal (q u * Real.exp (-(s - r) * u)) = 1 := by
    have h := lintegral_intensity_exp_mul' d hd lam hlam hsub (θ := s) (Or.inr rfl)
      (G := fun u => ENNReal.ofReal (Real.exp (-(s - r) * u))) (by fun_prop)
    simp_rw [ENNReal.ofReal_mul (hq0 _)]
    rw [← h, ← exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (θ := r)
      (Or.inl rfl), exponentialIntensity]
    refine lintegral_congr fun u => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hqint : Integrable q := by
    refine ⟨hqm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0), hI1]
    exact ENNReal.one_lt_top
  have hqeint : Integrable (fun u => q u * Real.exp (-(s - r) * u)) := by
    refine ⟨(hqm.mul (by fun_prop)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => mul_nonneg (hq0 u) (Real.exp_nonneg _)),
      hI2]
    exact ENNReal.one_lt_top
  have hJ1 : ∫ u, q u = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hq0) hqm.aestronglyMeasurable, hI1,
      ENNReal.toReal_one]
  have hJ2 : ∫ u, q u * Real.exp (-(s - r) * u) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u =>
      mul_nonneg (hq0 u) (Real.exp_nonneg _)) (hqm.mul (by fun_prop)).aestronglyMeasurable, hI2,
      ENNReal.toReal_one]
  -- the integrand after the tilt
  set A := Real.exp (s * y) with hA
  set B := a / b * Real.exp (r * y) with hB
  set k : ℝ → ℝ := fun u => if -y ≤ u then A - B * Real.exp (-(s - r) * u) else 0 with hk
  have hBA : B * Real.exp (-(s - r) * (-y)) ≤ A := by
    have e : B * Real.exp (-(s - r) * (-y)) = a / b * Real.exp (s * y) := by
      rw [hB, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e]
    have : a / b ≤ 1 := (div_le_one hb0).mpr hab.le
    nlinarith [Real.exp_pos (s * y)]
  have hB0 : 0 ≤ B := by positivity
  have hk0 (u : ℝ) : 0 ≤ k u := by
    simp only [hk]
    split_ifs with hu
    · have : Real.exp (-(s - r) * u) ≤ Real.exp (-(s - r) * (-y)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · exact le_rfl
  have hkA (u : ℝ) : k u ≤ A := by
    simp only [hk]
    split_ifs
    · nlinarith [Real.exp_pos (-(s - r) * u)]
    · exact (Real.exp_pos _).le
  have hkm : Measurable k := by
    simp only [hk]
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hpt (u : ℝ) : exitHarmonicFun d lam (y + u) =
      ENNReal.ofReal (Real.exp (s * u)) * ENNReal.ofReal (k u) := by
    unfold exitHarmonicFun
    by_cases hu : -y ≤ u
    · have e1 : Real.exp (s * (y + u)) = Real.exp (s * u) * Real.exp (s * y) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have e2 : Real.exp (r * (y + u)) =
          Real.exp (s * u) * (Real.exp (r * y) * Real.exp (-(s - r) * u)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have key : Real.exp (s * (y + u)) - a / b * Real.exp (r * (y + u)) =
          Real.exp (s * u) * (A - B * Real.exp (-(s - r) * u)) := by
        rw [e1, e2, hA, hB]
        ring
      rw [ite_eq_left (show 0 ≤ y + u by linarith), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      simp only [hk, ite_eq_left hu]
      exact congrArg ENNReal.ofReal key
    · rw [ite_eq_right (show ¬ 0 ≤ y + u by intro h; exact hu (by linarith))]
      simp only [hk, ite_eq_right hu, ENNReal.ofReal_zero, mul_zero]
  have hqk : Integrable (fun u => q u * k u) :=
    Integrable.mono' (hqint.mul_const A) (hqm.mul hkm).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (mul_nonneg (hq0 u) (hk0 u))]
        exact mul_le_mul_of_nonneg_left (hkA u) (hq0 u))
  have hlin : ∫⁻ u, exitHarmonicFun d lam (y + u)
      ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ENNReal.ofReal (∫ u, q u * k u) := by
    simp_rw [hpt]
    rw [lintegral_intensity_exp_mul' d hd lam hlam hsub (θ := s) (Or.inr rfl) hkm.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hqk (ae_of_all _ fun u => mul_nonneg (hq0 u) (hk0 u))]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.ofReal_mul (hq0 u)]
  -- the real integral
  have hsplit : ∫ u, q u * k u =
      A * (∫ u in Ici (-y), q u) - B * ∫ u in Ici (-y), q u * Real.exp (-(s - r) * u) := by
    have heq : (fun u => q u * k u) = (Ici (-y)).indicator
        (fun u => A * q u - B * (q u * Real.exp (-(s - r) * u))) := by
      funext u
      by_cases hu : -y ≤ u
      · rw [Set.indicator_of_mem (show u ∈ Ici (-y) from hu)]
        simp only [hk, ite_eq_left hu]
        ring
      · rw [Set.indicator_of_notMem (show u ∉ Ici (-y) from hu)]
        simp only [hk, ite_eq_right hu, mul_zero]
    rw [heq, integral_indicator measurableSet_Ici,
      integral_sub (hqint.integrableOn.const_mul A) (hqeint.integrableOn.const_mul B),
      integral_const_mul, integral_const_mul]
  have hc1 : ∫ u in Ici (-y), q u = 1 - a * b / (a + b) * (Real.exp (-(b * y)) / b) := by
    have h := integral_add_compl (s := Ici (-y)) measurableSet_Ici hqint
    rw [Set.compl_Ici, hJ1] at h
    have h2 : ∫ u in Iio (-y), q u = a * b / (a + b) * (Real.exp (-(b * y)) / b) := by
      have := integral_Iio_twoSided_exp (a := a) (b := b) (c := 0) (by linarith) hy
      simp only [zero_mul, Real.exp_zero, mul_one, add_zero] at this
      exact this
    linarith
  have hc2 : ∫ u in Ici (-y), q u * Real.exp (-(s - r) * u) =
      1 - a * b / (a + b) * (Real.exp (-(a * y)) / a) := by
    have h := integral_add_compl (s := Ici (-y)) measurableSet_Ici hqeint
    rw [Set.compl_Ici, hJ2] at h
    have h2 := integral_Iio_twoSided_exp (a := a) (b := b) (c := -(s - r)) (by linarith) hy
    rw [hκ] at h2
    linarith
  have hval : ∫ u, q u * k u = A - B := by
    rw [hsplit, hc1, hc2]
    have hlx : Real.exp (s * y) * Real.exp (-(b * y)) = Real.exp (r * y) * Real.exp (-(a * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [ha, hb]
      linear_combination (-y) * hsum
    have ha' : a ≠ 0 := ha0.ne'
    have hb' : b ≠ 0 := hb0.ne'
    have hab' : a + b ≠ 0 := by linarith
    have key : A * (a * b / (a + b) * (Real.exp (-(b * y)) / b)) =
        B * (a * b / (a + b) * (Real.exp (-(a * y)) / a)) := by
      rw [hA, hB]
      calc Real.exp (s * y) * (a * b / (a + b) * (Real.exp (-(b * y)) / b)) =
            a / (a + b) * (Real.exp (s * y) * Real.exp (-(b * y))) := by field_simp
        _ = a / (a + b) * (Real.exp (r * y) * Real.exp (-(a * y))) := by rw [hlx]
        _ = _ := by field_simp
    linear_combination (-1 : ℝ) * key
  rw [hlin, hval]
  unfold exitHarmonicFun
  rw [ite_eq_left hy]

/-- The weighted sum of `F(V(u))` over the first strict upper exits has mean `F(x)`. -/
private theorem lintegral_tsum_upperExit_exitHarmonicFun (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {L x : ℝ} :
    ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => exitHarmonicFun d lam (position x ω u)) ω
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) = exitHarmonicFun d lam x := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hR := sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub
  have hm := measurable_exitHarmonicFun d lam
  refine le_antisymm (lintegral_tsum_upperExit_le hR hm (fun y _ => le_rfl)
    (fun y hy => (lintegral_exitHarmonicFun d hd lam hlam hsub hy.1).le)) ?_
  set θ := (sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam) / 2 with hθ
  have hq := expIntensity_lt_one d hd lam hlam hsub (θ := θ) (by rw [hθ]; linarith)
    (by rw [hθ]; linarith)
  refine le_lintegral_tsum_upperExit hR hm (q := exponentialIntensity
      (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ)
    (B := fun y => ENNReal.ofReal (Real.exp ((sharedShiftRhoPlus d lam - θ) * L) *
      Real.exp (θ * y))) hq (fun y _ => le_rfl) (fun y hy => ?_)
    (fun y hy => (lintegral_exitHarmonicFun d hd lam hlam hsub hy.1).ge) (fun y hy => ?_)
    (fun y => ?_) ENNReal.ofReal_ne_top
  · unfold exitHarmonicFun
    rw [ite_eq_right (not_le.mpr hy)]
  · unfold exitHarmonicFun
    rw [ite_eq_left hy.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (sharedShiftRhoPlus d lam * y) ≤
        Real.exp ((sharedShiftRhoPlus d lam - θ) * L) * Real.exp (θ * y) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : θ ≤ sharedShiftRhoPlus d lam := by rw [hθ]; linarith
      nlinarith [hy.2]
    have h2 : 0 ≤ (1 - sharedShiftRhoPlus d lam) / (lam + sharedShiftRhoPlus d lam) *
        Real.exp (sharedShiftRhoMinus d lam * y) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.exp_nonneg _)
    linarith
  · set c := Real.exp ((sharedShiftRhoPlus d lam - θ) * L)
    have hc0 : 0 ≤ c := Real.exp_nonneg _
    calc (∫⁻ u, ENNReal.ofReal (c * Real.exp (θ * (y + u)))
          ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub))
        = ∫⁻ u, ENNReal.ofReal (c * Real.exp (θ * y)) * ENNReal.ofReal (Real.exp (θ * u))
            ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
          refine lintegral_congr fun u => ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hc0 (Real.exp_nonneg _)), mul_add, Real.exp_add,
            mul_assoc]
      _ = ENNReal.ofReal (c * Real.exp (θ * y)) *
            exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ := by
          rw [lintegral_const_mul _ (by fun_prop), exponentialIntensity]
      _ ≤ _ := le_of_eq (mul_comm _ _)

/-- The mean of `Σ_{u ∈ H(L)} exp (ρ₊ V(u))` converges to `exp (ρ₊ x) g(x)` as `L → ∞`. -/
theorem tendsto_lintegral_tsum_upperExit_exp_rhoPlus (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℝ => (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * position x ω u))) ω
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).toReal)
      atTop (𝓝 (Real.exp (sharedShiftRhoPlus d lam * x) * subcriticalExitHarmonic d lam x)) := by
  obtain ⟨hr0, hrs, hs1, hsum, hab⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set r := sharedShiftRhoMinus d lam
  set s := sharedShiftRhoPlus d lam
  set a := 1 - s
  set b := lam + s
  have hb0 : 0 < b := by linarith
  have hab1 : a / b < 1 := (div_lt_one hb0).mpr hab
  have hab0 : 0 ≤ a / b := div_nonneg (by linarith) hb0.le
  set g : ℝ → ℝ := fun L => 1 - a / b * Real.exp (-((s - r) * L)) with hg
  set E : ℝ → ℝ≥0∞ := fun L => ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
    (fun ω => ENNReal.ofReal (Real.exp (s * position x ω u))) ω ∂P with hE
  set F0 := Real.exp (s * x) - a / b * Real.exp (r * x) with hF0
  have hFx : exitHarmonicFun d lam x = ENNReal.ofReal F0 := by
    unfold exitHarmonicFun
    rw [ite_eq_left hx]
  have hF0nn : 0 ≤ F0 := by
    have : Real.exp (r * x) ≤ Real.exp (s * x) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (r * x)]
  have htarget : Real.exp (s * x) * subcriticalExitHarmonic d lam x = F0 := by
    unfold subcriticalExitHarmonic
    rw [hF0, mul_sub, mul_one]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    linear_combination (-x) * hsum
  rw [htarget]
  -- the two bounds
  have hlow (L : ℝ) : ENNReal.ofReal F0 ≤ E L := by
    rw [← hFx, ← lintegral_tsum_upperExit_exitHarmonicFun d hd lam hlam hsub (L := L)]
    refine lintegral_mono fun ω => ENNReal.tsum_le_tsum fun u => ?_
    by_cases hu : ω ∈ upperExitEvent L x u
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      unfold exitHarmonicFun
      split_ifs
      · refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ a / b * Real.exp (r * position x ω u) := by positivity
        linarith
      · exact zero_le
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
  have hup (L : ℝ) (hL : 0 ≤ L) : ENNReal.ofReal (g L) * E L ≤ ENNReal.ofReal F0 := by
    rw [← hFx, ← lintegral_tsum_upperExit_exitHarmonicFun d hd lam hlam hsub (L := L)]
    simp only [hE]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun u => ?_
    by_cases hu : ω ∈ upperExitEvent L x u
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      have hV : L < position x ω u := hu.2.2
      unfold exitHarmonicFun
      rw [ite_eq_left (show 0 ≤ position x ω u by linarith), ← ENNReal.ofReal_mul']
      · refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.exp (-((s - r) * position x ω u)) ≤ Real.exp (-((s - r) * L)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h2 : Real.exp (r * position x ω u) =
            Real.exp (s * position x ω u) * Real.exp (-((s - r) * position x ω u)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        simp only [hg]
        rw [h2]
        have h3 := Real.exp_pos (s * position x ω u)
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hab0 h3.le)]
      · exact (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
  have hfin (L : ℝ) (hL : 0 ≤ L) : E L ≠ ⊤ := by
    have hg0 : 0 < g L := by
      have : Real.exp (-((s - r) * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [hg]
      nlinarith
    intro htop
    have h := hup L hL
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hg0).ne'] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have hglim : Tendsto g atTop (𝓝 1) := by
    have h : Tendsto (fun L : ℝ => Real.exp (-((s - r) * L))) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show 0 < s - r by linarith))
      simpa [Function.comp_def] using this
    have := (h.const_mul (a / b)).const_sub 1
    simpa [hg] using this
  have hupper : Tendsto (fun L => F0 / g L) atTop (𝓝 F0) := by
    have h := Filter.Tendsto.div (tendsto_const_nhds (x := F0)) hglim one_ne_zero
    rw [div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with L hL
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin L hL)).mp (hlow L)
  · filter_upwards [eventually_ge_atTop 0, hglim.eventually (lt_mem_nhds
      (show (0 : ℝ) < 1 by norm_num))] with L hL hgL
    rw [le_div_iff₀ hgL]
    have h := hup L hL
    rw [← ENNReal.ofReal_toReal (hfin L hL), ← ENNReal.ofReal_mul hgL.le] at h
    have := (ENNReal.ofReal_le_ofReal_iff hF0nn).mp h
    linarith

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
