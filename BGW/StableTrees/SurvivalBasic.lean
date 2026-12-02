/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Defs
public import BGW.LocallyFinite.Normalization
public import BGW.LocallyFinite.Survival
public import BGW.StableTrees.Scalar.Normalization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Real

/-!
# Basic survival facts for critical BGW trees

This module defines the survival probability and expresses it through the offspring generating
function. It also records the vanishing of survival in the critical case and the growth of the
stable norming sequence.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace BGW.StableTrees.Survival

/-- The survival function `v(δ) = ((θ-1) δ)^(-1/(θ-1))` of the continuous-state branching
process with branching mechanism `λ^θ` (solution of `v' = -v^θ` with `v(0+) = ∞`). -/
noncomputable def csbpSurvival (θ δ : ℝ) : ℝ := ((θ - 1) * δ) ^ (-1 / (θ - 1))

/-- Critical non-degenerate trees are almost surely finite. -/
theorem tendsto_survivalProb_zero {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (survivalProb μ) atTop (𝓝 0) := by
  have hcrit : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
    rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hc.le
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using hne
  have hfin := BGW.LocallyFinite.bienaymeLaw_finiteVertices_eq_one μ.toMeasure hcrit hne'
  have ht := BGW.LocallyFinite.tendsto_iterate_offspringGF μ.toMeasure
  rw [hfin] at ht
  have hr := (ENNReal.tendsto_toReal (by simp)).comp ht
  simp only [ENNReal.toReal_one] at hr
  have hsub : Tendsto (fun n : ℕ => 1 -
      ((BGW.offspringGF μ.toMeasure)^[n] 0).toReal) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub hr
  convert hsub using 1
  · ext n
    exact survivalProb_eq_one_sub_iterate μ n
  · simp

/-- `B_n / n → 0` (regular variation of index `1/θ < 1`). -/
theorem tendsto_B_div_n {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (h : StableDomain μ θ B) :
    Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := by
  have hθ : 0 < θ := by linarith [h.alpha_mem.1]
  exact (Scalar.regularlyVaryingSeq h).tendsto_div_self h.monotone h.pos
    (one_div_pos.mpr hθ).le ((div_lt_one hθ).mpr h.alpha_mem.1)

/-- `B_n → ∞`. -/
theorem tendsto_B_atTop {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (h : StableDomain μ θ B) :
    Tendsto B atTop atTop := by
  exact Scalar.tendsto_atTop h

end BGW.StableTrees.Survival
