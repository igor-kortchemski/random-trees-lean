/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRateIdentity
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRateIdentity

/-!
# Finite graphical paths as competing-clock jump paths

On positive-clock strict-winner trajectories, the coupled jump states determine the exact
finite graphical path, including the absorbing fallback branch.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxPath

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxRates
open ChaseEscapeCTMCAuxCoupling ChaseEscapeCTMCAuxRateIdentity
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private theorem arrival_succ_le_event {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) {c : Address → ℝ × ℝ} {ξ : ChaseEscapeClockLabel U → ℝ}
    (hwin : StrictWinners (lam := lam) (hlam := hlam)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ)
    {n : ℕ} {s : ℝ≥0}
    (h : CoupledAt (A := A) (lam := lam) (hlam := hlam) T
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ n s)
    {l : ChaseEscapeClockLabel U}
    (hl : l ∈ (chaseEscapeClockSpec lam hlam U).active
      (competingClockTrajectory (chaseEscapeClockSpec lam hlam U)
        (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ n).2) :
    arrivalTime (competingClockTrajectory (chaseEscapeClockSpec lam hlam U)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ) (n + 1) ≤
        sourceEvent A c l := by
  let S := chaseEscapeClockSpec lam hlam U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let z := competingClockTrajectory S cI ξ
  change arrivalTime z (n + 1) ≤ sourceEvent A c l
  have hl' : l ∈ S.active (z n).2 := by simpa only [S, cI, z] using hl
  obtain ⟨w, hw, hwmin⟩ := hwin n ⟨l, hl'⟩
  let w' : ↥(S.active (z n).2) := ⟨w, hw⟩
  have hwins : (fun j : ↥(S.active (z n).2) =>
      competingClockResidual S cI ξ n j) ∈ clockWins w' := by
    intro j hj
    apply hwmin j.1 j.2
    intro hjw
    apply hj
    exact Subtype.ext hjw
  have hstep := competingClockResidual_succ_of_clockWins S cI
    (chaseEscapeClockSpec_initial_fresh U cI) ξ n w' hwins
  have hstep1 : z (n + 1) = (competingClockResidual S cI ξ n w, S.next (z n).2 w) := by
    simpa only [z, w'] using hstep.1
  rw [show arrivalTime z (n + 1) = arrivalTime z n + (z (n + 1)).1 by
    simp [arrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
  rw [hstep1, ← h.1]
  by_cases hlw : l = w
  · cases hlw
    exact (h.2.2.1 l hl').2.le
  · have hlt := hwmin l hl' hlw
    have heqW := (h.2.2.1 w hw).2
    have heqL := (h.2.2.1 l hl').2
    linarith

private theorem source_eq_jumpPath {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {ξ : ChaseEscapeClockLabel U → ℝ}
    (hξ : ξ = sourceClock c)
    (hwin : StrictWinners (lam := lam) (hlam := hlam)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ)
    (t : ℝ≥0) (u : ↥U) : chaseEscapeClockPath T A 0 c t u.1 =
      ChaseEscapeCTMCAuxLaw.jumpPath (competingClockTrajectory
        (chaseEscapeClockSpec lam hlam U)
        (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ) t u := by
  subst ξ
  let S := chaseEscapeClockSpec lam hlam U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let z := competingClockTrajectory S cI (sourceClock c)
  change chaseEscapeClockPath T A 0 c t u.1 = ChaseEscapeCTMCAuxLaw.jumpPath z t u
  by_cases hex : ∃ n : ℕ, (t : ℝ) < arrivalTime z (n + 1)
  · have hex' : ∃ n : ℕ, (t : ℝ) < ChaseEscapeCTMCAuxLaw.jumpTime z (n + 1) := hex
    rw [ChaseEscapeCTMCAuxLaw.jumpPath, dite_eq_left hex']
    obtain ⟨s, hs⟩ := coupledAt_exists T hA hU hc (ξ := sourceClock c) rfl hwin (Nat.find hex)
    have hupper : (t : ℝ) < arrivalTime z (Nat.find hex + 1) := Nat.find_spec hex
    have hlower : arrivalTime z (Nat.find hex) ≤ (t : ℝ) := by
      cases hN : Nat.find hex with
      | zero => simp [arrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime]
      | succ m =>
          exact le_of_not_gt (Nat.find_min hex (by omega))
    have hst : s ≤ t := by
      change (s : ℝ) ≤ (t : ℝ)
      rw [hs.1]
      exact hlower
    exact source_eq_of_before_active T hA hU
      (orderedTrajectory T hA hU (sourceClock c) (Nat.find hex)) hc hst hs.2.1
      (fun l hl => hupper.trans_le (arrival_succ_le_event T hwin hs hl)) u.1 u.2
  · have hex' : ¬∃ n : ℕ, (t : ℝ) < ChaseEscapeCTMCAuxLaw.jumpTime z (n + 1) := hex
    rw [ChaseEscapeCTMCAuxLaw.jumpPath, dite_eq_right hex']
    let N := 2 * U.card
    obtain ⟨s, hs⟩ := coupledAt_exists T hA hU hc (ξ := sourceClock c) rfl hwin N
    have ha : S.active (z N).2 = ∅ := trajectory_absorbs_two_card hU cI (sourceClock c)
    have hn : z (N + 1) = (0, (z N).2) := by
      simpa only [Nat.add_zero] using
        competingClockTrajectory_absorbing S cI (sourceClock c) N ha 0
    have htime : arrivalTime z (N + 1) = arrivalTime z N := by
      rw [show arrivalTime z (N + 1) = arrivalTime z N + (z (N + 1)).1 by
        simp [arrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
      rw [hn]
      simp
    have hle : arrivalTime z (N + 1) ≤ (t : ℝ) := le_of_not_gt (fun h => hex ⟨N, h⟩)
    have hst : s ≤ t := by
      change (s : ℝ) ≤ (t : ℝ)
      rw [hs.1, ← htime]
      exact hle
    exact source_eq_of_before_active T hA hU (orderedTrajectory T hA hU (sourceClock c) N)
      hc hst hs.2.1
      (fun l hl => by
        have he : (chaseEscapeClockSpec lam hlam U).active
            (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) cI
              (sourceClock c) N).2 = ∅ := trajectory_absorbs_two_card hU cI (sourceClock c)
        rw [he] at hl
        simp at hl) u.1 u.2

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxPath
