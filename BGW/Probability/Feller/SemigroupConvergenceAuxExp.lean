/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAux

/-!
# Private exponential and derivative helpers for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private noncomputable def boundedExp (B : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  NormedSpace.exp (t • B)

omit [CompleteSpace X] in
private theorem boundedExp_zero (B : X →L[ℝ] X) :
    boundedExp B 0 = ContinuousLinearMap.id ℝ X := by
  ext f
  simp [boundedExp]

private theorem hasDerivAt_boundedExp (B : X →L[ℝ] X) (t : ℝ) :
    HasDerivAt (boundedExp B) (B * boundedExp B t) t := by
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t

private theorem hasDerivAt_boundedExp_apply (B : X →L[ℝ] X) (f : X) (t : ℝ) :
    HasDerivAt (fun s => boundedExp B s f) (B (boundedExp B t f)) t := by
  simpa using (hasDerivAt_boundedExp B t).clm_apply (hasDerivAt_const t f)

private theorem continuous_boundedExp (B : X →L[ℝ] X) : Continuous (boundedExp B) := by
  exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_boundedExp B t).continuousAt

private theorem continuous_boundedExp_apply (B : X →L[ℝ] X) (f : X) :
    Continuous (fun t => boundedExp B t f) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_boundedExp_apply B f t).continuousAt

omit [CompleteSpace X] in
private theorem commute_boundedExp (B : X →L[ℝ] X) (t : ℝ) :
    Commute B (boundedExp B t) := by
  exact ((Commute.refl B).smul_right t).exp_right

/-- A supplied right derivative at the origin of a semigroup orbit. -/
private def HasGenerator (T : ContractionSemigroup X) (f g : X) : Prop :=
  Tendsto (fun h : ℝ => h⁻¹ • (T.op h.toNNReal f - f)) (𝓝[>] 0) (𝓝 g)

omit [CompleteSpace X] in
private theorem hasDerivWithinAt_orbitReal_zero {T : ContractionSemigroup X} {f g : X}
    (h : HasGenerator T f g) :
    HasDerivWithinAt (orbitReal T f) g (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show 0 ∉ Ioi (0 : ℝ) from lt_irrefl 0)]
  rw [slope_fun_def]
  simpa [HasGenerator, orbitReal, op_zero_apply] using h

end BGW.Probability.Feller.TrotterKatoConvergence
