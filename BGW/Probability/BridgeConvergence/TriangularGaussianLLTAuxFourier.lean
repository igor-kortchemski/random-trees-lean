/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxGaussian

/-!
# Scaled Fourier formula for the triangular lattice error

Change of variables in the lattice inversion formula and the common-phase Gaussian comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- Centering and scaling the lattice inversion formula. -/
theorem scaled_sumMeasureZ_atom (ν : PMF ℕ) {n : ℕ} (hn : 0 < n) (k : ℕ) (z : ℤ) :
    ((Real.sqrt n * (sumMeasureZ ν k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in -(Real.sqrt n * Real.pi)..(Real.sqrt n * Real.pi),
          Complex.exp (-(((z : ℝ) - k * stepMean ν) / Real.sqrt n) * t * Complex.I) *
            centeredStepCharFun ν (t / Real.sqrt n) ^ k := by
  let s : ℝ := Real.sqrt n
  let m : ℝ := stepMean ν
  let Y : ℝ := ((z : ℝ) - k * m) / s
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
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
    centeredStepCharFun ν (t / s) ^ k
  have hscale : (∫ t in -Real.pi..Real.pi,
      Complex.exp (-((z : ℝ) - k * m) * t * Complex.I) * centeredStepCharFun ν t ^ k) =
      (s⁻¹ : ℂ) * ∫ t in -(s * Real.pi)..(s * Real.pi), F t := by
    have hi := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi)
      (c := s) F hs
    convert hi using 1
    · apply intervalIntegral.integral_congr
      intro t _ht
      dsimp [F, Y, s, m]
      have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have ht : Real.sqrt (n : ℝ) * t / Real.sqrt n = t := by field_simp
      rw [ht]
      have hs0c : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
      congr 2
      push_cast
      field_simp [hs0c]
    · rw [RCLike.real_smul_eq_coe_mul]
      push_cast
      congr 1
      ring_nf
  rw [hscale] at h
  have hs0c : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  let I : ℂ := ∫ t in -(Real.sqrt n * Real.pi)..(Real.sqrt n * Real.pi),
    Complex.exp (-↑(((z : ℝ) - k * stepMean ν) / Real.sqrt n) * t * Complex.I) *
      centeredStepCharFun ν (t / Real.sqrt n) ^ k
  change ((2 * Real.pi : ℝ) : ℂ) * ((sumMeasureZ ν k {z}).toReal : ℂ) =
    (Real.sqrt n : ℂ)⁻¹ * I at h
  have hI : (∫ t in -(Real.sqrt n * Real.pi)..(Real.sqrt n * Real.pi),
      Complex.exp (-(((z : ℝ) - k * stepMean ν) / Real.sqrt n) * t * Complex.I) *
        centeredStepCharFun ν (t / Real.sqrt n) ^ k) = I := by
    dsimp only [I]
    apply intervalIntegral.integral_congr
    intro t _ht
    push_cast
    field_simp [hs0c]
  rw [hI]
  calc
    _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (Real.sqrt n : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) * ((sumMeasureZ ν k {z}).toReal : ℂ)) := by
      push_cast
      field_simp [Real.pi_ne_zero]
    _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (Real.sqrt n : ℂ) * ((Real.sqrt n : ℂ)⁻¹ * I) := by
      rw [h]
    _ = _ := by
      field_simp [hs0c]

end BGW.Probability.BridgeConvergence
