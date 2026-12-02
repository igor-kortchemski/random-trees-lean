/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositivePath
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositivePath
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRateIdentity
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRateIdentity

/-!
# Nonpositive-rate finite kernel identification

On ordered configurations, disabling every infection clock identifies the nonpositive finite
chase--escape exit kernel with the recovery-only competing-clock kernel.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveRate

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxRates
open ChaseEscapeCTMCAuxRateIdentity ChaseEscapeCTMCAuxNonpositiveSpec
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private theorem status_sum {α : Type*} [AddCommMonoid α] (f : ChaseEscapeStatus → α) :
    (∑ x : ChaseEscapeStatus, f x) = f .S + (f .I + (f .R + 0)) := rfl

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private theorem recovery_totalRate_eq {lam : ℝ} (hlam : ¬0 < lam) {U : Finset Address}
    (hU : IsChaseEscapeSubtree T U) (c : ChaseEscapeFiniteConfig U)
    (hord : OrderedConfig U c) : chaseEscapeTotalRate T lam U c =
      competingClockTotalRate (recoveryClockSpec U) c := by
  classical
  rw [chaseEscapeTotalRate, Fintype.sum_sigma]
  simp_rw [status_sum]
  unfold competingClockTotalRate recoveryClockSpec
  simp only [Finset.sum_filter]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hR := recoveryRate_eq_active 1 zero_lt_one hU hord u
  have he : chaseEscapeExtendConfig U c = fun u =>
      if h : u ∈ U then c ⟨u, h⟩ else ChaseEscapeStatus.S := rfl
  rw [he] at hR
  simp only [chaseEscapeClockSpec, Finset.mem_filter, Finset.mem_univ,
    true_and, Subtype.exists, exists_and_left] at hR
  simp [chaseEscapeTransitionRate_eq, chaseEscapeInfectionRate, hlam]
  rw [hR]

private theorem recovery_nextMeasure_eq {lam : ℝ} (hlam : ¬0 < lam) {U : Finset Address}
    (hU : IsChaseEscapeSubtree T U) (c : ChaseEscapeFiniteConfig U)
    (hord : OrderedConfig U c) : chaseEscapeTransitionMeasure T lam U c =
      competingClockNextMeasure (recoveryClockSpec U) c := by
  classical
  unfold chaseEscapeTransitionMeasure competingClockNextMeasure
  rw [Fintype.sum_sigma]
  simp_rw [status_sum]
  simp only [recoveryClockSpec, Finset.sum_filter]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hR := recoveryRate_eq_active 1 zero_lt_one hU hord u
  have he : chaseEscapeExtendConfig U c = fun u =>
      if h : u ∈ U then c ⟨u, h⟩ else ChaseEscapeStatus.S := rfl
  rw [he] at hR
  simp only [chaseEscapeClockSpec, Finset.mem_filter, Finset.mem_univ,
    true_and, Subtype.exists, exists_and_left] at hR
  simp [chaseEscapeApplyTransition, chaseEscapeTransitionRate_eq,
    chaseEscapeInfectionRate, hlam]
  rw [hR]
  split_ifs <;> simp

private theorem recovery_exitKernel_eq_of_ordered {lam : ℝ} (hlam : ¬0 < lam)
    {U : Finset Address} (hU : IsChaseEscapeSubtree T U) (c : ChaseEscapeFiniteConfig U)
    (hord : OrderedConfig U c) : chaseEscapeExitKernel T lam U c =
      competingClockExitKernel (recoveryClockSpec U) c := by
  classical
  let S := recoveryClockSpec U
  have htotal := recovery_totalRate_eq hlam hU c hord
  have hnext := recovery_nextMeasure_eq hlam hU c hord
  rw [competingClockExitKernel_apply]
  change chaseEscapeExitMeasure T lam U c = if (S.active c).Nonempty then
    (expMeasure (competingClockTotalRate S c)).prod
      ((ENNReal.ofReal (competingClockTotalRate S c))⁻¹ •
        competingClockNextMeasure S c) else Measure.dirac (0, c)
  by_cases ha : (S.active c).Nonempty
  · have hpos : 0 < competingClockTotalRate S c :=
      Finset.sum_pos (fun l _ => S.rate_pos l) ha
    have hne : chaseEscapeTotalRate T lam U c ≠ 0 := by
      rw [htotal]
      exact ne_of_gt hpos
    rw [chaseEscapeExitMeasure, ite_eq_right hne, htotal, hnext]
    simp only [S, ha, ↓reduceIte]
  · have ha0 : S.active c = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    have hzero : chaseEscapeTotalRate T lam U c = 0 := by
      rw [htotal, competingClockTotalRate, ha0]
      simp
    rw [chaseEscapeExitMeasure, ite_eq_left hzero]
    simp only [S, ha, ↓reduceIte]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveRate
