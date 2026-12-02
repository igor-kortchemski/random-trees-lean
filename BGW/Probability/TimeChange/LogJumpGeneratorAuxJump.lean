/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.JumpHold
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxProcessBase
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxContinuity

/-!
# Jump-and-hold adapters for the [BertoinKortchemski2016] cemetery process

The generic regularization and compensation theorems are packaged directly in the interface of
[BertoinKortchemski2016]. The normalized kernel and generator identities specific to that article
are explicit premises of these adapters.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

/-- Package the generic regularized jump-and-hold construction as the minimal process of
[BertoinKortchemski2016]. -/
theorem exists_minimalProcess_of_jumpHold (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ)
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [hκ : IsMarkovKernel κ]
    (hκapply : ∀ z, κ z = if cemeteryRate data n z = 0 then Measure.dirac z
      else (cemeteryRate data n z)⁻¹ • cemeteryJumpMeasure data n z)
    (hq : Measurable (cemeteryRate data n))
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b →
      cemeteryRate data n z ≤ C) :
    Nonempty (MinimalCemeteryProcess data n x) := by
  classical
  let F : ∀ T : ℝ≥0, ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → CemeteryPath (T : ℝ) :=
    fun T => Classical.choose (JumpHold.exists_regularized_jumpHold κ
      (cemeteryRate data n) hq hfinite hbounded x T)
  have hF (T : ℝ≥0) : Measurable (F T) :=
    (Classical.choose_spec (JumpHold.exists_regularized_jumpHold κ
      (cemeteryRate data n) hq hfinite hbounded x T)).1
  have hFeval (T : ℝ≥0) : ∀ᵐ w ∂((canonicalCemeteryChainLaw κ hκ (x : WithTop ℝ)).prod
      iidUnitExponentialLaw), ∀ t : Set.Icc (0 : ℝ) (T : ℝ), (F T w).1 t =
        minimalCemeteryPathValue w.1 (cemeteryRate data n) w.2 t.1 := by
    exact (Classical.choose_spec (JumpHold.exists_regularized_jumpHold κ
      (cemeteryRate data n) hq hfinite hbounded x T)).2
  let law : ∀ T : ℝ≥0, ProbabilityMeasure (CemeteryPath (T : ℝ)) := fun T =>
    ⟨JumpHold.pathLaw κ hκ x (F T), JumpHold.isProbabilityMeasure_pathLaw κ hκ x (F T)⟩
  exact ⟨{
    jumpKernel := κ
    jumpKernel_markov := hκ
    jumpKernel_apply := hκapply
    path := F
    measurable_path := hF
    path_eval := hFeval
    law := law
    law_eq := fun T => rfl }⟩


end LogJumpApproximation
end BGW.Probability.TimeChange
