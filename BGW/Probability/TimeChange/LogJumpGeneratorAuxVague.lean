/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A1 on compactly supported log-jump observables

The compactified positive ratio line is order-homeomorphic to `EReal`. This transports A1 of
[BertoinKortchemski2016] from ratio observables to log observables on the same punctured
compactification.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

private noncomputable def logOrderIso : ℝ≥0∞ ≃o EReal :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofStrictMono ENNReal.log ENNReal.log_strictMono) ENNReal.log_surjective

private theorem logOrderIso_apply (z : ℝ≥0∞) : logOrderIso z = ENNReal.log z := rfl

private noncomputable def vagueLogHomeomorph : VagueRatioState ≃ₜ {y : EReal // y ≠ 0} :=
  Homeomorph.subtype logOrderIso.toHomeomorph (fun z => by
    change ((z : ℝ≥0∞) ≠ 1) ↔ (ENNReal.log (z : ℝ≥0∞) ≠ 0)
    simp)

private noncomputable def logPoint (y : ℝ) : {z : EReal // z ≠ 0} :=
  if hy : y = 0 then ⟨⊥, EReal.bot_ne_zero⟩ else ⟨(y : EReal), by exact_mod_cast hy⟩

private noncomputable def logTransform (H : C({z : EReal // z ≠ 0}, ℝ)) (y : ℝ) : ℝ :=
  ({0}ᶜ : Set ℝ).indicator (fun z => H (logPoint z)) y

private theorem measurable_logPoint : Measurable logPoint := by
  unfold logPoint
  have hm := Measurable.dite (s := ({0} : Set ℝ))
    (f := fun _ : ({0} : Set ℝ) => (⟨⊥, EReal.bot_ne_zero⟩ : {z : EReal // z ≠ 0}))
    (g := fun y : ({0}ᶜ : Set ℝ) => ⟨((y : ℝ) : EReal), by
      have hy : (y : ℝ) ≠ 0 := by
        intro hy
        exact y.2 (by simp [hy])
      exact_mod_cast hy⟩)
    measurable_const (by fun_prop) (measurableSet_singleton 0)
  simpa only [Set.mem_singleton_iff] using hm

/-- The log transform vanishes at the neutral jump. -/
private theorem logTransform_zero (H : C({z : EReal // z ≠ 0}, ℝ)) :
    logTransform H 0 = 0 := by
  simp [logTransform]

/-- Evaluation of the log transform at a nonzero finite logarithmic jump. -/
private theorem logTransform_of_ne_zero (H : C({z : EReal // z ≠ 0}, ℝ))
    (y : ℝ) (hy : y ≠ 0) : logTransform H y = H ⟨(y : EReal), by exact_mod_cast hy⟩ := by
  simp [logTransform, logPoint, hy]

private theorem measurable_logTransform (H : C({z : EReal // z ≠ 0}, ℝ)) :
    Measurable (logTransform H) := by
  exact (H.continuous.measurable.comp measurable_logPoint).indicator
    (measurableSet_singleton 0).compl

private theorem log_homeomorph_apply {y : ℝ} (hy : y ≠ 0) (hexp : vagueRatioExp y ≠ 1) :
    vagueLogHomeomorph ⟨vagueRatioExp y, hexp⟩ = logPoint y := by
  rw [logPoint, dite_eq_right hy]
  apply Subtype.ext
  rw [vagueLogHomeomorph]
  change logOrderIso (vagueRatioExp y) = (y : EReal)
  rw [logOrderIso_apply, vagueRatioExp, ENNReal.log_ofReal_of_pos (Real.exp_pos y),
    Real.log_exp]

private theorem ratio_extend_eq_logTransform (H : C({z : EReal // z ≠ 0}, ℝ))
    (F : C(VagueRatioState, ℝ)) (hF : F = H.comp vagueLogHomeomorph) (y : ℝ) :
    vagueRatioExtend F (vagueRatioExp y) = logTransform H y := by
  by_cases hy : y = 0
  · subst y
    simp [logTransform, vagueRatioExtend, vagueRatioExp]
  · have hexp : vagueRatioExp y ≠ 1 := by
      simp [vagueRatioExp, hy]
    rw [logTransform, Set.indicator_of_mem (by simp [hy]),
      vagueRatioExtend, dite_eq_right hexp]
    rw [hF, ContinuousMap.comp_apply]
    exact congrArg H (log_homeomorph_apply hy hexp)

/-- A1 evaluated on compactly supported continuous log-jump observables. -/
private theorem scaledJumpRatioVagueConvergence_log (data : LogJumpGeneratorData) (hA1 : scaledJumpRatioVagueConvergence data)
    (H : C({z : EReal // z ≠ 0}, ℝ)) (hH : HasCompactSupport H) :
    Tendsto (fun n => data.a n * ∫ y, logTransform H y ∂logRatioJumpLaw data.P n)
      atTop (𝓝 (∫ y, logTransform H y ∂data.Pi)) := by
  let F : C(VagueRatioState, ℝ) := H.comp vagueLogHomeomorph
  have hF : HasCompactSupport F := hH.comp_homeomorph vagueLogHomeomorph
  simpa only [ratio_extend_eq_logTransform H F rfl] using hA1 F hF

end BGW.Probability.TimeChange
