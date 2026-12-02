/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxCoupling
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxCoupling

/-!
# Ordered finite-state kernel identification

On reachable ordered configurations, the finite chase--escape exit kernel is the exit kernel of
its infection/recovery competing-clock specification.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRateIdentity

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxRates
open ChaseEscapeCTMCAuxCoupling
open scoped BigOperators Classical ENNReal NNReal Topology

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private theorem status_sum {α : Type*} [AddCommMonoid α] (f : ChaseEscapeStatus → α) :
    (∑ x : ChaseEscapeStatus, f x) = f .S + (f .I + (f .R + 0)) := rfl

private theorem totalRate_eq {T : Tree} {lam : ℝ} (hlam : 0 < lam) {U : Finset Address}
    (hU : IsChaseEscapeSubtree T U) (c : ChaseEscapeFiniteConfig U)
    (hord : OrderedConfig U c) : chaseEscapeTotalRate T lam U c =
      competingClockTotalRate (chaseEscapeClockSpec lam hlam U) c := by
  classical
  rw [chaseEscapeTotalRate, Fintype.sum_sigma]
  simp_rw [status_sum]
  unfold competingClockTotalRate chaseEscapeClockSpec
  simp only [Finset.sum_filter]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hI := infectionRate_eq_active lam hlam hU hord u
  have hR := recoveryRate_eq_active lam hlam hU hord u
  have he : chaseEscapeExtendConfig U c = fun u =>
      if h : u ∈ U then c ⟨u, h⟩ else ChaseEscapeStatus.S := rfl
  rw [he] at hI hR
  simp [chaseEscapeTransitionRate_eq]
  simp only [chaseEscapeClockSpec, Finset.mem_filter, Finset.mem_univ,
    true_and, Subtype.exists, exists_and_left] at hI hR
  rw [hI, hR]

private theorem nextMeasure_eq {T : Tree} {lam : ℝ} (hlam : 0 < lam) {U : Finset Address}
    (hU : IsChaseEscapeSubtree T U) (c : ChaseEscapeFiniteConfig U)
    (hord : OrderedConfig U c) : chaseEscapeTransitionMeasure T lam U c =
      competingClockNextMeasure (chaseEscapeClockSpec lam hlam U) c := by
  classical
  unfold chaseEscapeTransitionMeasure competingClockNextMeasure
  rw [Fintype.sum_sigma]
  simp_rw [status_sum]
  simp only [chaseEscapeClockSpec, Finset.sum_filter]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hI := infectionRate_eq_active lam hlam hU hord u
  have hR := recoveryRate_eq_active lam hlam hU hord u
  have he : chaseEscapeExtendConfig U c = fun u =>
      if h : u ∈ U then c ⟨u, h⟩ else ChaseEscapeStatus.S := rfl
  rw [he] at hI hR
  simp [chaseEscapeApplyTransition, chaseEscapeTransitionRate_eq]
  simp only [chaseEscapeClockSpec, Finset.mem_filter, Finset.mem_univ,
    true_and, Subtype.exists, exists_and_left] at hI hR
  rw [hI, hR]
  split_ifs <;> simp

private theorem exitKernel_eq_of_ordered {T : Tree} {lam : ℝ} (hlam : 0 < lam)
    {U : Finset Address} (hU : IsChaseEscapeSubtree T U) (c : ChaseEscapeFiniteConfig U)
    (hord : OrderedConfig U c) : chaseEscapeExitKernel T lam U c =
      competingClockExitKernel (chaseEscapeClockSpec lam hlam U) c := by
  classical
  let S := chaseEscapeClockSpec lam hlam U
  have htotal := totalRate_eq hlam hU c hord
  have hnext := nextMeasure_eq hlam hU c hord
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

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRateIdentity
