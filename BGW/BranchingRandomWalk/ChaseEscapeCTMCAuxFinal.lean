/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteLaw
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteLaw

/-!
# Rate-law consequences of the finite identification

In the positive-rate branch, finite-restriction projectivity yields existence of the whole
source law satisfying the rate-law interface. In the nonpositive branch, projectivity is proved
via the recovery-only path.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFinal

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxFiniteLaw
open scoped BigOperators Classical ENNReal NNReal Topology

private theorem finiteRateLaw_restrict_of_pos (T : Tree) {lam : ℝ} (hlam : 0 < lam)
    {A U V : Finset Address} (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) (hV : IsChaseEscapeSubtree T V) (hUV : U ⊆ V) :
    (chaseEscapeFiniteRateLaw T lam A V).map (chaseEscapeFiniteRestrictPath hUV) =
      chaseEscapeFiniteRateLaw T lam A U := by
  have hsourceV : Measurable (fun c => chaseEscapeRestrictPath V
      (chaseEscapeClockPath T A 0 c)) :=
    (measurable_chaseEscapeRestrictPath V).comp (measurable_chaseEscapeClockPath T A 0)
  rw [← finite_source_path_eq_rateLaw hlam T hA hV,
    Measure.map_map (measurable_chaseEscapeFiniteRestrictPath hUV) hsourceV]
  change (chaseEscapeClockFieldLaw lam).map
    ((chaseEscapeFiniteRestrictPath hUV) ∘ (fun c => chaseEscapeRestrictPath V
      (chaseEscapeClockPath T A 0 c))) = _
  rw [show (chaseEscapeFiniteRestrictPath hUV) ∘ (fun c => chaseEscapeRestrictPath V
      (chaseEscapeClockPath T A 0 c)) = fun c => chaseEscapeRestrictPath U
      (chaseEscapeClockPath T A 0 c) from rfl]
  exact finite_source_path_eq_rateLaw hlam T hA hU

private theorem finiteRateLaw_restrict_of_nonpos (T : Tree) {lam : ℝ} (hlam : ¬0 < lam)
    {A U V : Finset Address} (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) (hV : IsChaseEscapeSubtree T V) (hUV : U ⊆ V) :
    (chaseEscapeFiniteRateLaw T lam A V).map (chaseEscapeFiniteRestrictPath hUV) =
      chaseEscapeFiniteRateLaw T lam A U := by
  let path (W : Finset Address) := fun c : Address → ℝ × ℝ => chaseEscapeRestrictPath W
    (ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath .S .I .R T A (fun u => (c u).1))
  have hfirst : Measurable (fun c : Address → ℝ × ℝ => fun u => (c u).1) := by
    apply Measurable.of_eval
    intro u
    exact measurable_fst.comp (measurable_pi_apply u)
  have hpath : Measurable (fun c : Address → ℝ × ℝ =>
      ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath ChaseEscapeStatus.S
        ChaseEscapeStatus.I ChaseEscapeStatus.R T A (fun u => (c u).1)) :=
    (ChaseEscapeCTMCAuxRecovery.measurable_recoveryOnlyPath ChaseEscapeStatus.S
      ChaseEscapeStatus.I ChaseEscapeStatus.R T A).comp hfirst
  have hsourceV : Measurable (path V) :=
    (measurable_chaseEscapeRestrictPath V).comp hpath
  rw [← finite_recovery_source_path_eq_rateLaw hlam T hA hV,
    Measure.map_map (measurable_chaseEscapeFiniteRestrictPath hUV) hsourceV]
  change (chaseEscapeClockFieldLaw 1).map
    ((chaseEscapeFiniteRestrictPath hUV) ∘ path V) = _
  rw [show (chaseEscapeFiniteRestrictPath hUV) ∘ path V = path U from rfl]
  exact finite_recovery_source_path_eq_rateLaw hlam T hA hU

private theorem clockPathLaw_rateLaw (T : Tree) (lam : ℝ) (hlam : 0 < lam)
    (A : Finset Address) (hA : IsChaseEscapeInitialConfiguration T A) :
    ChaseEscapeRateLaw T lam A (chaseEscapeClockPathLaw T lam A 0) := by
  let _ : IsProbabilityMeasure (chaseEscapeClockFieldLaw lam) := by
    rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    infer_instance
  refine ⟨?_, ?_, ?_⟩
  · unfold chaseEscapeClockPathLaw
    infer_instance
  · intro U hU
    unfold chaseEscapeClockPathLaw
    rw [Measure.map_map (measurable_chaseEscapeRestrictPath U)
      (measurable_chaseEscapeClockPath T A 0)]
    exact finite_source_path_eq_rateLaw hlam T hA hU
  · intro t u hu
    unfold chaseEscapeClockPathLaw
    apply (ae_map_iff (measurable_chaseEscapeClockPath T A 0).aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)).2
    exact Filter.Eventually.of_forall fun c => by simp [chaseEscapeClockPath,
      chaseEscapeSurvives, hu]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFinal
