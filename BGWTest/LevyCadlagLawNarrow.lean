/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Levy.CadlagLaw
import BGW.Probability.Levy.Convolution

/-! # Gaussian realization through the global càdlàg law

This consumer checks zero start, independence of the increments on `0, 1, 2`, and the unit
Gaussian increment law from `1` to `2` for one realization of the Gaussian convolution semigroup.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory
open BGW.Skorokhod

namespace BGW.Probability.Levy

example : ∃ μ : ProbabilityMeasure DLoc,
    (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0 ∧
    iIndepFun (fun (i : Fin 2) (p : DLoc) =>
      p.1 (![0, 1, 2] i.succ) - p.1 (![0, 1, 2] i.castSucc)) (μ : Measure DLoc) ∧
    (μ : Measure DLoc).map (fun p => p.1 2 - p.1 1) = gaussianReal 0 1 := by
  obtain ⟨ν, hν, hψ⟩ := exists_levy_convolution_semigroup ⟨0, 1, 0⟩ (by
    simp [IsValidRealLevyTriple])
  have hgauss : (ν 1 : Measure ℝ) = gaussianReal 0 1 := by
    apply Measure.ext_of_charFun
    funext u
    rw [hψ 1 u, charFun_gaussianReal]
    simp [levyExponent]
    congr 1
    ring
  obtain ⟨μ, hzero, hindep, hlaw⟩ := exists_cadlag_convolution_law ν hν.1
    (fun s t => hν.2.1 s t) hν.2.2
  have hmono : Monotone (![0, 1, 2] : Fin 3 → ℝ≥0) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i <;> norm_num
  refine ⟨μ, hzero, hindep 2 ![0, 1, 2] hmono, ?_⟩
  have hinc := hlaw 1 2 (by norm_num)
  have hsub : (2 : ℝ≥0) - 1 = 1 := tsub_eq_of_eq_add (by norm_num)
  rw [hsub] at hinc
  exact hinc.trans hgauss

end BGW.Probability.Levy
