/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxPath
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxPath
import BGW.Probability.CompetingClocksAuxLaw
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveCoupling
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveCoupling
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveRate
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveRate

/-!
# Source and rate trajectory laws

The competing-clock trajectory has the finite chase--escape rate law. Kernel comparisons are
needed only on latest histories whose configuration is ordered.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxTrajectoryLaw

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxRates
open ChaseEscapeCTMCAuxCoupling ChaseEscapeCTMCAuxRateIdentity
open ChaseEscapeCTMCAuxNonpositiveSpec ChaseEscapeCTMCAuxNonpositiveCoupling
open ChaseEscapeCTMCAuxNonpositiveRate
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private theorem competingClockLaw_eq_chaseRateClockLaw {lam : ℝ} (hlam : 0 < lam)
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) :
    competingClockLaw (chaseEscapeClockSpec lam hlam U)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) =
      chaseEscapeRateClockLaw T lam A U := by
  let S := chaseEscapeClockSpec lam hlam U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let _ : IsProbabilityMeasure (competingClockSourceLaw S) :=
    isProbabilityMeasure_competingClockSourceLaw S
  let _ : IsProbabilityMeasure (competingClockLaw S cI) := by
    unfold competingClockLaw
    infer_instance
  let _ : ∀ n, IsMarkovKernel (chaseEscapeStepKernel T lam U n) :=
    fun n => chaseEscapeStepKernel_isMarkov T lam U n
  let _ : ∀ n, IsMarkovKernel (competingClockStepKernel S n) :=
    fun n => isMarkovKernel_competingClockStepKernel S n
  have hzero : ∀ᵐ z ∂(competingClockLaw S cI), z 0 = (0, cI) := by
    have hset : MeasurableSet {z : ℕ → ℝ × ChaseEscapeFiniteConfig U |
        z 0 = (0, cI)} := measurableSet_eq_fun (by fun_prop) measurable_const
    change ∀ᵐ z ∂(competingClockSourceLaw S).map (competingClockTrajectory S cI),
      z 0 = (0, cI)
    apply (ae_map_iff (measurable_competingClockTrajectory S cI).aemeasurable hset).2
    exact Filter.Eventually.of_forall fun ξ => competingClockTrajectory_zero S cI ξ
  have hpair : ∀ n, (competingClockLaw S cI).map (fun z =>
      (frestrictLe n z, z (n + 1))) = ((competingClockLaw S cI).map
        (fun z => frestrictLe n z)) ⊗ₘ chaseEscapeStepKernel T lam U n := by
    intro n
    have hlatest : Measurable (fun h : Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U =>
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) := by fun_prop
    have hset : MeasurableSet {h : Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U |
        competingClockStepKernel S n h = chaseEscapeStepKernel T lam U n h} := by
      have hs : MeasurableSet {c : ChaseEscapeFiniteConfig U |
          competingClockExitKernel S c = chaseEscapeExitKernel T lam U c} :=
        MeasurableSet.of_discrete
      exact hlatest hs
    have hK : ∀ᵐ h ∂(competingClockLaw S cI).map (frestrictLe n),
        competingClockStepKernel S n h = chaseEscapeStepKernel T lam U n h := by
      change ∀ᵐ h ∂(competingClockLaw S cI).map (frestrictLe n), _
      unfold competingClockLaw
      rw [Measure.map_map (measurable_frestrictLe n)
        (measurable_competingClockTrajectory S cI)]
      apply (ae_map_iff ((measurable_frestrictLe n).comp
        (measurable_competingClockTrajectory S cI)).aemeasurable hset).2
      filter_upwards [] with ξ
      have hord := orderedTrajectory (lam := lam) (hlam := hlam) T hA hU ξ n
      change competingClockExitKernel S
        ((frestrictLe n (competingClockTrajectory S cI ξ))
          ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 = chaseEscapeExitKernel T lam U
        ((frestrictLe n (competingClockTrajectory S cI ξ))
          ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
      exact (exitKernel_eq_of_ordered hlam hU _ hord).symm
    calc
      (competingClockLaw S cI).map (fun z => (frestrictLe n z, z (n + 1))) =
          ((competingClockLaw S cI).map (fun z => frestrictLe n z)) ⊗ₘ
            competingClockStepKernel S n := by
        rw [competingClockLaw_eq_rateLaw S cI (chaseEscapeClockSpec_initial_fresh U cI)]
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
      _ = ((competingClockLaw S cI).map (fun z => frestrictLe n z)) ⊗ₘ
        chaseEscapeStepKernel T lam U n :=
        Measure.compProd_congr hK
  have hfinal := BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law
    (competingClockLaw S cI) id measurable_id (0, cI) hzero
    (chaseEscapeStepKernel T lam U) hpair
  rw [Measure.map_id] at hfinal
  change competingClockLaw S cI = chaseEscapeRateClockLaw T lam A U at hfinal
  exact hfinal

private theorem recoveryClockLaw_eq_chaseRateClockLaw {lam : ℝ} (hlam : ¬0 < lam)
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) :
    competingClockLaw (recoveryClockSpec U)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) =
      chaseEscapeRateClockLaw T lam A U := by
  let S := recoveryClockSpec U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let _ : IsProbabilityMeasure (competingClockSourceLaw S) :=
    isProbabilityMeasure_competingClockSourceLaw S
  let _ : IsProbabilityMeasure (competingClockLaw S cI) := by
    unfold competingClockLaw
    infer_instance
  let _ : ∀ n, IsMarkovKernel (chaseEscapeStepKernel T lam U n) :=
    fun n => chaseEscapeStepKernel_isMarkov T lam U n
  let _ : ∀ n, IsMarkovKernel (competingClockStepKernel S n) :=
    fun n => isMarkovKernel_competingClockStepKernel S n
  have hzero : ∀ᵐ z ∂(competingClockLaw S cI), z 0 = (0, cI) := by
    have hset : MeasurableSet {z : ℕ → ℝ × ChaseEscapeFiniteConfig U |
        z 0 = (0, cI)} := measurableSet_eq_fun (by fun_prop) measurable_const
    change ∀ᵐ z ∂(competingClockSourceLaw S).map (competingClockTrajectory S cI),
      z 0 = (0, cI)
    apply (ae_map_iff (measurable_competingClockTrajectory S cI).aemeasurable hset).2
    exact Filter.Eventually.of_forall fun ξ => competingClockTrajectory_zero S cI ξ
  have hpair : ∀ n, (competingClockLaw S cI).map (fun z =>
      (frestrictLe n z, z (n + 1))) = ((competingClockLaw S cI).map
        (fun z => frestrictLe n z)) ⊗ₘ chaseEscapeStepKernel T lam U n := by
    intro n
    have hlatest : Measurable (fun h : Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U =>
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) := by fun_prop
    have hset : MeasurableSet {h : Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U |
        competingClockStepKernel S n h = chaseEscapeStepKernel T lam U n h} := by
      have hs : MeasurableSet {c : ChaseEscapeFiniteConfig U |
          competingClockExitKernel S c = chaseEscapeExitKernel T lam U c} :=
        MeasurableSet.of_discrete
      exact hlatest hs
    have hK : ∀ᵐ h ∂(competingClockLaw S cI).map (frestrictLe n),
        competingClockStepKernel S n h = chaseEscapeStepKernel T lam U n h := by
      change ∀ᵐ h ∂(competingClockLaw S cI).map (frestrictLe n), _
      unfold competingClockLaw
      rw [Measure.map_map (measurable_frestrictLe n)
        (measurable_competingClockTrajectory S cI)]
      apply (ae_map_iff ((measurable_frestrictLe n).comp
        (measurable_competingClockTrajectory S cI)).aemeasurable hset).2
      filter_upwards [] with ξ
      have hord := recovery_orderedTrajectory T hA hU ξ n
      change competingClockExitKernel S
        ((frestrictLe n (competingClockTrajectory S cI ξ))
          ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 = chaseEscapeExitKernel T lam U
        ((frestrictLe n (competingClockTrajectory S cI ξ))
          ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
      exact (recovery_exitKernel_eq_of_ordered hlam hU _ hord).symm
    calc
      (competingClockLaw S cI).map (fun z => (frestrictLe n z, z (n + 1))) =
          ((competingClockLaw S cI).map (fun z => frestrictLe n z)) ⊗ₘ
            competingClockStepKernel S n := by
        rw [competingClockLaw_eq_rateLaw S cI (recoveryClockSpec_initial_fresh U cI)]
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
      _ = ((competingClockLaw S cI).map (fun z => frestrictLe n z)) ⊗ₘ
        chaseEscapeStepKernel T lam U n := Measure.compProd_congr hK
  have hfinal := BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law
    (competingClockLaw S cI) id measurable_id (0, cI) hzero
    (chaseEscapeStepKernel T lam U) hpair
  rw [Measure.map_id] at hfinal
  change competingClockLaw S cI = chaseEscapeRateClockLaw T lam A U at hfinal
  exact hfinal

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxTrajectoryLaw
