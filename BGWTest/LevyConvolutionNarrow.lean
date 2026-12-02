/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Levy.Convolution

/-! # Narrow consumer for Lévy convolution semigroups. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.Levy

example : IsValidRealLevyTriple ⟨0, 0, 0⟩ := by
  simp [IsValidRealLevyTriple]

example (u : ℝ) : levyExponent ⟨0, 0, 0⟩ u = 0 := by
  simp [levyExponent]

example : ∃ ν, IsContinuousConvolutionSemigroup ν ∧ HasLevyExponent ⟨0, 0, 0⟩ ν ∧
    (ν 1 : Measure ℝ) = Measure.dirac 0 := by
  obtain ⟨ν, hν, hψ⟩ := exists_levy_convolution_semigroup ⟨0, 0, 0⟩ (by
    simp [IsValidRealLevyTriple])
  refine ⟨ν, hν, hψ, Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [hψ 1 u]
  simp [levyExponent]

example : ∃ ν, IsContinuousConvolutionSemigroup ν ∧ HasLevyExponent ⟨1, 0, 0⟩ ν ∧
    (ν 1 : Measure ℝ) = Measure.dirac 1 := by
  obtain ⟨ν, hν, hψ⟩ := exists_levy_convolution_semigroup ⟨1, 0, 0⟩ (by
    simp [IsValidRealLevyTriple])
  refine ⟨ν, hν, hψ, Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [hψ 1 u, charFun_dirac]
  simp [levyExponent]
  congr 1
  ring

example : levyExponent ⟨0, 1, 0⟩ 2 = -2 := by
  norm_num [levyExponent]

example : ∃ ν, IsContinuousConvolutionSemigroup ν ∧ HasLevyExponent ⟨0, 1, 0⟩ ν ∧
    (ν 1 : Measure ℝ) = gaussianReal 0 1 := by
  obtain ⟨ν, hν, hψ⟩ := exists_levy_convolution_semigroup ⟨0, 1, 0⟩ (by
    simp [IsValidRealLevyTriple])
  refine ⟨ν, hν, hψ, Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [hψ 1 u, charFun_gaussianReal]
  simp [levyExponent]
  congr 1
  ring

example : ∃ ν, IsContinuousConvolutionSemigroup ν ∧ HasLevyExponent ⟨0, 1, 0⟩ ν ∧
    (ν (1 + 1) : Measure ℝ) =
      ((ν 1 : Measure ℝ).prod (ν 1 : Measure ℝ)).map (fun p => p.1 + p.2) := by
  obtain ⟨ν, hν, hψ⟩ := exists_levy_convolution_semigroup ⟨0, 1, 0⟩ (by
    simp [IsValidRealLevyTriple])
  exact ⟨ν, hν, hψ, hν.2.1 1 1⟩

private theorem valid_dirac (a : ℝ) (h₀ : a ≠ 0) (hm : a ≠ -1) (hp : a ≠ 1) :
    IsValidRealLevyTriple ⟨0, 0, Measure.dirac a⟩ := by
  refine ⟨?_, ?_, ?_, integrable_dirac (by simp)⟩
  all_goals
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [*]

private theorem exponent_dirac (a u : ℝ) :
    levyExponent ⟨0, 0, Measure.dirac a⟩ u =
      Complex.exp (Complex.I * u * a) - 1 -
        (Icc (-1 : ℝ) 1).indicator (fun z => Complex.I * u * z) a := by
  simp [levyExponent]

example : ∃ ν, HasLevyExponent ⟨0, 0, Measure.dirac 2⟩ ν ∧
    charFun (ν 1 : Measure ℝ) (Real.pi / 2) = Complex.exp (-2) := by
  obtain ⟨ν, -, hψ⟩ := exists_levy_convolution_semigroup ⟨0, 0, Measure.dirac 2⟩
    (valid_dirac 2 (by norm_num) (by norm_num) (by norm_num))
  refine ⟨ν, hψ, ?_⟩
  rw [hψ 1 (Real.pi / 2), exponent_dirac]
  have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  have hout : (2 : ℝ) ∉ Icc (-1 : ℝ) 1 := by norm_num
  rw [indicator_of_notMem hout, harg, Complex.exp_pi_mul_I]
  norm_num

example : ∃ ν, HasLevyExponent ⟨0, 0, Measure.dirac (1 / 2)⟩ ν ∧ ∀ u,
    charFun (ν 1 : Measure ℝ) u =
      Complex.exp (Complex.exp (Complex.I * u / 2) - 1 - Complex.I * u / 2) := by
  obtain ⟨ν, -, hψ⟩ := exists_levy_convolution_semigroup ⟨0, 0, Measure.dirac (1 / 2)⟩
    (valid_dirac (1 / 2) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨ν, hψ, fun u => ?_⟩
  rw [hψ 1 u, exponent_dirac]
  have hin : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have harg : Complex.I * (u : ℂ) * ((1 / 2 : ℝ) : ℂ) = Complex.I * u / 2 := by
    push_cast
    ring
  rw [indicator_of_mem hin, harg]
  simp

example (u : ℝ) : levyExponent ⟨0, 0, Measure.dirac 1⟩ u =
    Complex.exp (Complex.I * u) - 1 - Complex.I * u := by
  simp [levyExponent]

example (u : ℝ) : levyExponent ⟨0, 0, Measure.dirac (-1)⟩ u =
    Complex.exp (-Complex.I * u) - 1 + Complex.I * u := by
  norm_num [levyExponent]

example (u : ℝ) : levyExponent ⟨0, 0, Measure.dirac 2⟩ u =
    Complex.exp (2 * Complex.I * u) - 1 := by
  norm_num [levyExponent]
  ring_nf

end BGW.Probability.Levy
