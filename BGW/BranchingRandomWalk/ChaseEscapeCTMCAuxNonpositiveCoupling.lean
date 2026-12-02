/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositivePath
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositivePath

/-!
# Deterministic recovery-only trajectory coupling

Strict winners and fresh unit exponential clocks identify finite recovery paths with jump paths
of the disabled-infection competing-clock trajectories.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveCoupling

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxCoupling
open ChaseEscapeCTMCAuxNonpositiveSpec ChaseEscapeCTMCAuxNonpositivePath
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private abbrev recoveryArrivalTime {U : Finset Address}
    (z : ℕ → ℝ × ChaseEscapeFiniteConfig U) (n : ℕ) : ℝ :=
  ChaseEscapeCTMCAuxLaw.jumpTime z n

private def RecoveryMemoryState {U : Finset Address} (c₀ : ChaseEscapeFiniteConfig U)
    (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ) : Prop :=
  OrderedConfig U (competingClockMemory (recoveryClockSpec U) c₀ ξ n).state ∧
    ∀ l ∉ (competingClockMemory (recoveryClockSpec U) c₀ ξ n).used,
      (competingClockMemory (recoveryClockSpec U) c₀ ξ n).clocks l = ξ l

private def RecoveryCoupledAt {A U : Finset Address} (c₀ : ChaseEscapeFiniteConfig U)
    (c : Address → ℝ × ℝ) (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ) (s : ℝ≥0) : Prop :=
  (s : ℝ) = recoveryArrivalTime (competingClockTrajectory (recoveryClockSpec U) c₀ ξ) n ∧
    (∀ u : ↥U, finiteRecoveryPath A c s u =
      (competingClockTrajectory (recoveryClockSpec U) c₀ ξ n).2 u) ∧
    (∀ l ∈ (recoveryClockSpec U).active
      (competingClockTrajectory (recoveryClockSpec U) c₀ ξ n).2,
      0 < competingClockResidual (recoveryClockSpec U) c₀ ξ n l ∧
        (s : ℝ) + competingClockResidual (recoveryClockSpec U) c₀ ξ n l = sourceEvent A c l) ∧
    RecoveryMemoryState c₀ ξ n

private theorem recovery_memoryState_zero {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    (ξ : ChaseEscapeClockLabel U → ℝ) : RecoveryMemoryState
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ 0 := by
  exact ⟨ordered_initial T hA hU, fun _ _ => rfl⟩

private theorem recovery_memoryState_succ {U : Finset Address}
    (c₀ : ChaseEscapeFiniteConfig U) (ξ : ChaseEscapeClockLabel U → ℝ) {n : ℕ}
    (h : RecoveryMemoryState c₀ ξ n) : RecoveryMemoryState c₀ ξ (n + 1) := by
  let S := recoveryClockSpec U
  let m := competingClockMemory S c₀ ξ n
  by_cases ha : (S.active m.state).Nonempty
  · let w := competingClockWinner ha (fun l => m.clocks l)
    constructor
    · change OrderedConfig U (competingClockStep S m).2.state
      simpa only [competingClockStep, ha, ↓reduceDIte, w] using recovery_ordered_next h.1 w
    · intro l hl
      change l ∉ (competingClockStep S m).2.used at hl
      have hused : (competingClockStep S m).2.used = m.used ∪ S.active (S.next m.state w) := by
        simp only [competingClockStep, ha, ↓reduceDIte, w]
      rw [hused] at hl
      have hloldUsed : l ∉ m.used := by
        intro hl0
        exact hl (Finset.mem_union_left _ hl0)
      have hlold : l ∉ S.active m.state := by
        intro hla
        exact hloldUsed (competingClockMemory_active_subset_used S c₀ ξ n hla)
      have hclocks : (competingClockStep S m).2.clocks l = m.clocks l := by
        simp [competingClockStep, ha, hlold]
      change (competingClockStep S m).2.clocks l = ξ l
      rw [hclocks]
      exact h.2 l hloldUsed
  · have hm : competingClockStep S m = (0, m) := by simp [competingClockStep, ha]
    change RecoveryMemoryState c₀ ξ (n + 1)
    change OrderedConfig U (competingClockStep S m).2.state ∧
      ∀ l ∉ (competingClockStep S m).2.used, (competingClockStep S m).2.clocks l = ξ l
    rw [hm]
    exact h

private theorem recovery_coupledAt_zero {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) (ξ : ChaseEscapeClockLabel U → ℝ)
    (hξ : ξ = sourceClock c) : RecoveryCoupledAt (A := A)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ 0 0 := by
  subst ξ
  refine ⟨rfl, ?_, ?_, recovery_memoryState_zero T hA hU _⟩
  · intro u
    rw [recovery_initial T hU hc, competingClockTrajectory_zero]
  · intro l hl
    rw [competingClockResidual_zero]
    constructor
    · exact sourceClock_pos hc l
    · simpa using (recovery_initial_active_clock T hU l hl).symm

private theorem recovery_coupledAt_succ {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {ξ : ChaseEscapeClockLabel U → ℝ}
    (hξ : ξ = sourceClock c)
    (hwin : RecoveryStrictWinners
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ)
    {n : ℕ} {s : ℝ≥0} (h : RecoveryCoupledAt (A := A)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ n s) :
    ∃ t : ℝ≥0, RecoveryCoupledAt (A := A)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ (n + 1) t := by
  subst ξ
  rcases h with ⟨hs, hstate, hres, hmem⟩
  let S := recoveryClockSpec U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let z := competingClockTrajectory S cI (sourceClock c)
  have hstate' : ∀ u : ↥U, finiteRecoveryPath A c s u = (z n).2 u := by
    simpa only [S, cI, z] using hstate
  by_cases ha : (S.active (z n).2).Nonempty
  · obtain ⟨w, hw, hwmin⟩ := hwin n ha
    cases w with
    | inl w => exact (recovery_active_inl _ _ hw).elim
    | inr w =>
      let w' : ↥(S.active (z n).2) := ⟨Sum.inr w, hw⟩
      have hwins : (fun j : ↥(S.active (z n).2) =>
          competingClockResidual S cI (sourceClock c) n j) ∈ clockWins w' := by
        intro j hj
        apply hwmin j.1 j.2
        intro hjw
        apply hj
        exact Subtype.ext hjw
      have hstep := competingClockResidual_succ_of_clockWins S cI
        (recoveryClockSpec_initial_fresh U cI) (sourceClock c) n w' hwins
      dsimp only at hstep
      have hstep1 : z (n + 1) = (competingClockResidual S cI (sourceClock c) n (Sum.inr w),
          S.next (z n).2 (Sum.inr w)) := by
        simpa only [z, w'] using hstep.1
      have hstep2 := hstep.2
      have hs' : (s : ℝ) = recoveryArrivalTime z n := by simpa only [S, cI, z] using hs
      have hres' : ∀ l ∈ S.active (z n).2,
          0 < competingClockResidual S cI (sourceClock c) n l ∧
            (s : ℝ) + competingClockResidual S cI (sourceClock c) n l = sourceEvent A c l := by
        simpa only [S, cI, z] using hres
      have hresW := hres' (Sum.inr w) hw
      let t : ℝ≥0 := s + ⟨competingClockResidual S cI (sourceClock c) n (Sum.inr w),
        hresW.1.le⟩
      have htW : (t : ℝ) = chaseEscapeRecoveryTime 0 c w.1 := by
        change (s : ℝ) + competingClockResidual S cI (sourceClock c) n (Sum.inr w) = _
        exact hresW.2
      have htime : ∀ l ∈ S.active (z n).2,
          (t : ℝ) ≤ ChaseEscapeCTMCAuxSource.sourceEvent A c l := by
        intro l hl
        by_cases hlw : l = Sum.inr w
        · change (s : ℝ) + competingClockResidual S cI (sourceClock c) n (Sum.inr w) ≤
            sourceEvent A c l
          rw [hlw]
          exact (hres' (Sum.inr w) hw).2.le
        · have hlt := hwmin l hl hlw
          have heqW := (hres' (Sum.inr w) hw).2
          have heqL := (hres' l hl).2
          change (s : ℝ) + competingClockResidual S cI (sourceClock c) n (Sum.inr w) ≤ _
          linarith
      have htimeStrict : ∀ l ∈ S.active (z n).2, l ≠ Sum.inr w →
          (t : ℝ) < ChaseEscapeCTMCAuxSource.sourceEvent A c l := by
        intro l hl hlw
        have hlt := hwmin l hl hlw
        have heqW := (hres' (Sum.inr w) hw).2
        have heqL := (hres' l hl).2
        change (s : ℝ) + competingClockResidual S cI (sourceClock c) n (Sum.inr w) < _
        linarith
      have hst : s ≤ t := by
        change s ≤ s + _
        exact le_add_right le_rfl
      refine ⟨t, ?_, ?_, ?_, recovery_memoryState_succ cI (sourceClock c) hmem⟩
      · change (t : ℝ) = recoveryArrivalTime z (n + 1)
        rw [show recoveryArrivalTime z (n + 1) = recoveryArrivalTime z n + (z (n + 1)).1 by
          simp [recoveryArrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
        rw [hstep1, ← hs']
        rfl
      · intro u
        change finiteRecoveryPath A c t u = (z (n + 1)).2 u
        rw [hstep1]
        exact recovery_next_at_winner T hA hU hc hst hstate' w hw htW htimeStrict u.1 u.2
      · intro l hlnew
        change l ∈ S.active (z (n + 1)).2 at hlnew
        change 0 < competingClockResidual S cI (sourceClock c) (n + 1) l ∧
          (t : ℝ) + competingClockResidual S cI (sourceClock c) (n + 1) l = _
        rw [hstep1] at hlnew
        rw [hstep2 l]
        by_cases hlold : l ∈ S.active (z n).2
        · have hlbranch : l ∈ S.active (z n).2 ∧ l ∈ S.active (S.next (z n).2 w') :=
            ⟨hlold, hlnew⟩
          rw [ite_eq_left hlbranch]
          have hlw : l ≠ Sum.inr w := by
            intro hlw
            cases hlw
            exact recovery_next_w_not_active (z n).2 (Sum.inr w) hw hlnew
          have hlt := hwmin l hlold hlw
          have hresL := hres' l hlold
          constructor
          · exact sub_pos.mpr hlt
          · rw [← hresL.2]
            change (s : ℝ) + competingClockResidual S cI (sourceClock c) n (Sum.inr w) +
              (competingClockResidual S cI (sourceClock c) n l -
                competingClockResidual S cI (sourceClock c) n (Sum.inr w)) =
              (s : ℝ) + competingClockResidual S cI (sourceClock c) n l
            ring
        · have hlbranch : ¬(l ∈ S.active (z n).2 ∧ l ∈ S.active (S.next (z n).2 w')) := by
            simp only [hlold, false_and, not_false_eq_true]
          rw [ite_eq_right hlbranch, ite_eq_left (Or.inl hlnew)]
          have hloldMem : l ∉ S.active (competingClockMemory S cI (sourceClock c) n).state := by
            simpa only [competingClockTrajectory_snd, z] using hlold
          let wm : ↥(S.active (competingClockMemory S cI (sourceClock c) n).state) :=
            ⟨Sum.inr w, by simpa only [competingClockTrajectory_snd, z] using hw⟩
          have hlMem : l ∈ S.active (S.next
              (competingClockMemory S cI (sourceClock c) n).state wm) := by
            simpa only [wm, competingClockTrajectory_snd, z] using hlnew
          have hfresh := (recoveryClockSpec_initial_fresh U cI) (sourceClock c) n wm hlMem
          have hlcomp : l ∈ ((competingClockMemory S cI (sourceClock c) n).used ∪
              S.active (competingClockMemory S cI (sourceClock c) n).state)ᶜ := by
            rcases Finset.mem_union.mp hfresh with he | hc
            · exact ((hloldMem (Finset.mem_erase.mp he).2).elim)
            · exact hc
          have hlunused : l ∉ (competingClockMemory S cI (sourceClock c) n).used := by
            intro hl
            exact (Finset.mem_compl.mp hlcomp) (Finset.mem_union_left _ hl)
          have hresold : competingClockResidual S cI (sourceClock c) n l = sourceClock c l := by
            change (if l ∈ S.active (competingClockMemory S cI (sourceClock c) n).state ∨
              l ∉ (competingClockMemory S cI (sourceClock c) n).used then
                (competingClockMemory S cI (sourceClock c) n).clocks l else 0) = sourceClock c l
            rw [ite_eq_left (Or.inr hlunused), hmem.2 l hlunused]
          rw [hresold]
          constructor
          · exact sourceClock_pos hc l
          · exact (recovery_event_next_of_inactive w hw htW l hlnew hlold).symm
  · have ha0 : S.active (z n).2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    have hnext : z (n + 1) = (0, (z n).2) := by
      simpa only [S, cI, z, Nat.add_zero] using
        competingClockTrajectory_absorbing S cI (sourceClock c) n ha0 0
    refine ⟨s, ?_, ?_, ?_, recovery_memoryState_succ cI (sourceClock c) hmem⟩
    · change (s : ℝ) = recoveryArrivalTime z (n + 1)
      rw [show recoveryArrivalTime z (n + 1) = recoveryArrivalTime z n + (z (n + 1)).1 by
        simp [recoveryArrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
      rw [hnext, ← hs]
      simp
    · change ∀ u : ↥U, finiteRecoveryPath A c s u = (z (n + 1)).2 u
      rw [hnext]
      intro u
      exact recovery_eq_of_before_active T hA hU hc le_rfl hstate'
        (fun l hl => (ha ⟨l, hl⟩).elim) u.1 u.2
    · change ∀ l ∈ S.active (z (n + 1)).2,
        0 < competingClockResidual S cI (sourceClock c) (n + 1) l ∧
          (s : ℝ) + competingClockResidual S cI (sourceClock c) (n + 1) l = _
      rw [hnext]
      intro l hl
      exact (ha ⟨l, hl⟩).elim

private theorem recovery_coupledAt_exists {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {ξ : ChaseEscapeClockLabel U → ℝ}
    (hξ : ξ = sourceClock c)
    (hwin : RecoveryStrictWinners
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ) (n : ℕ) :
    ∃ s : ℝ≥0, RecoveryCoupledAt (A := A)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ n s := by
  induction n with
  | zero => exact ⟨0, recovery_coupledAt_zero T hA hU hc ξ hξ⟩
  | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact recovery_coupledAt_succ T hA hU hc hξ hwin hs

private theorem recovery_configScore_next {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ↥((recoveryClockSpec U).active c)) :
    configScore ((recoveryClockSpec U).next c w) = configScore c + 1 := by
  rcases w with ⟨w, hw⟩
  cases w with
  | inl w => exact (recovery_active_inl _ _ hw).elim
  | inr w =>
      have hw : Sum.inr w ∈ (chaseEscapeClockSpec 1 zero_lt_one _).active c :=
        recovery_active_subset c hw
      exact configScore_next c ⟨Sum.inr w, hw⟩

private theorem recovery_configScore_lt_of_active {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ↥((recoveryClockSpec U).active c)) :
    configScore c < 2 * U.card := by
  rcases w with ⟨w, hw⟩
  cases w with
  | inl w => exact (recovery_active_inl _ _ hw).elim
  | inr w =>
      have hw : Sum.inr w ∈ (chaseEscapeClockSpec 1 zero_lt_one _).active c :=
        recovery_active_subset c hw
      exact configScore_lt_of_active c ⟨Sum.inr w, hw⟩

private theorem recovery_active_absorbing {U : Finset Address}
    (c₀ : ChaseEscapeFiniteConfig U) (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ)
    (ha : (recoveryClockSpec U).active
      (competingClockTrajectory (recoveryClockSpec U) c₀ ξ n).2 = ∅) :
    ∀ k : ℕ, competingClockTrajectory (recoveryClockSpec U) c₀ ξ
      (n + 1 + k) = (0, (competingClockTrajectory (recoveryClockSpec U) c₀ ξ n).2) := by
  exact competingClockTrajectory_absorbing _ _ _ _ ha

private theorem recovery_trajectory_absorbs_two_card {U : Finset Address}
    (hU : IsChaseEscapeSubtree T U) (c₀ : ChaseEscapeFiniteConfig U)
    (ξ : ChaseEscapeClockLabel U → ℝ) : (recoveryClockSpec U).active
      (competingClockTrajectory (recoveryClockSpec U) c₀ ξ (2 * U.card)).2 = ∅ := by
  classical
  let S := recoveryClockSpec U
  let z := competingClockTrajectory S c₀ ξ
  by_contra hn
  have hne : (S.active (z (2 * U.card)).2).Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
  have hall : ∀ n : ℕ, n < 2 * U.card → (S.active (z n).2).Nonempty := by
    intro n hn
    by_contra h
    have he : S.active (z n).2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hz := recovery_active_absorbing c₀ ξ n he (2 * U.card - n - 1)
    have hind : n + 1 + (2 * U.card - n - 1) = 2 * U.card := by omega
    rw [hind] at hz
    have heq : z (2 * U.card) = (0, (z n).2) := hz
    rw [heq, he] at hne
    exact (Finset.not_nonempty_empty hne).elim
  have hstep (n : ℕ) (hn : n < 2 * U.card) :
      configScore (z (n + 1)).2 = configScore (z n).2 + 1 := by
    let m := competingClockMemory S c₀ ξ n
    have ha : (S.active m.state).Nonempty := by
      simpa [m, z, competingClockTrajectory_snd] using hall n hn
    let w := competingClockWinner ha (fun l => m.clocks l)
    change configScore (competingClockStep S m).2.state = configScore (z n).2 + 1
    simpa only [competingClockStep, ha, ↓reduceDIte, w, z,
      competingClockTrajectory_snd] using recovery_configScore_next m.state w
  have hscore : ∀ n : ℕ, n ≤ 2 * U.card → configScore (z n).2 = configScore c₀ + n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn
        have hi := ih (by omega)
        rw [hstep n (by omega), hi]
        omega
  have hfinal := hscore (2 * U.card) le_rfl
  have hle0 := configScore_le c₀
  have hleN := recovery_configScore_lt_of_active (z (2 * U.card)).2
    ⟨hne.choose, hne.choose_spec⟩
  have hUne : 0 < U.card := Finset.card_pos.mpr ⟨[], hU.1⟩
  omega

private theorem recovery_arrival_succ_le_event {A U : Finset Address}
    {c : Address → ℝ × ℝ} {ξ : ChaseEscapeClockLabel U → ℝ}
    (hwin : RecoveryStrictWinners
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ)
    {n : ℕ} {s : ℝ≥0} (h : RecoveryCoupledAt (A := A)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ n s)
    {l : ChaseEscapeClockLabel U}
    (hl : l ∈ (recoveryClockSpec U).active
      (competingClockTrajectory (recoveryClockSpec U)
        (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ n).2) :
    recoveryArrivalTime (competingClockTrajectory (recoveryClockSpec U)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ) (n + 1) ≤
        sourceEvent A c l := by
  let S := recoveryClockSpec U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let z := competingClockTrajectory S cI ξ
  change recoveryArrivalTime z (n + 1) ≤ sourceEvent A c l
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
    (recoveryClockSpec_initial_fresh U cI) ξ n w' hwins
  have hstep1 : z (n + 1) = (competingClockResidual S cI ξ n w, S.next (z n).2 w) := by
    simpa only [z, w'] using hstep.1
  rw [show recoveryArrivalTime z (n + 1) = recoveryArrivalTime z n + (z (n + 1)).1 by
    simp [recoveryArrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
  rw [hstep1, ← h.1]
  by_cases hlw : l = w
  · cases hlw
    exact (h.2.2.1 l hl').2.le
  · have hlt := hwmin l hl' hlw
    have heqW := (h.2.2.1 w hw).2
    have heqL := (h.2.2.1 l hl').2
    linarith

private theorem recovery_eq_jumpPath {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {ξ : ChaseEscapeClockLabel U → ℝ}
    (hξ : ξ = sourceClock c)
    (hwin : RecoveryStrictWinners
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ)
    (t : ℝ≥0) (u : ↥U) : finiteRecoveryPath A c t u =
      ChaseEscapeCTMCAuxLaw.jumpPath (competingClockTrajectory (recoveryClockSpec U)
        (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ) t u := by
  subst ξ
  let S := recoveryClockSpec U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let z := competingClockTrajectory S cI (sourceClock c)
  change finiteRecoveryPath A c t u = ChaseEscapeCTMCAuxLaw.jumpPath z t u
  by_cases hex : ∃ n : ℕ, (t : ℝ) < recoveryArrivalTime z (n + 1)
  · have hex' : ∃ n : ℕ, (t : ℝ) < ChaseEscapeCTMCAuxLaw.jumpTime z (n + 1) := hex
    rw [ChaseEscapeCTMCAuxLaw.jumpPath, dite_eq_left hex']
    obtain ⟨s, hs⟩ := recovery_coupledAt_exists T hA hU hc (ξ := sourceClock c) rfl hwin
      (Nat.find hex)
    have hupper : (t : ℝ) < recoveryArrivalTime z (Nat.find hex + 1) := Nat.find_spec hex
    have hlower : recoveryArrivalTime z (Nat.find hex) ≤ (t : ℝ) := by
      cases hN : Nat.find hex with
      | zero => simp [recoveryArrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime]
      | succ m => exact le_of_not_gt (Nat.find_min hex (by omega))
    have hst : s ≤ t := by
      change (s : ℝ) ≤ (t : ℝ)
      rw [hs.1]
      exact hlower
    exact recovery_eq_of_before_active T hA hU hc hst hs.2.1
      (fun l hl => hupper.trans_le (recovery_arrival_succ_le_event hwin hs hl)) u.1 u.2
  · have hex' : ¬∃ n : ℕ, (t : ℝ) < ChaseEscapeCTMCAuxLaw.jumpTime z (n + 1) := hex
    rw [ChaseEscapeCTMCAuxLaw.jumpPath, dite_eq_right hex']
    let N := 2 * U.card
    obtain ⟨s, hs⟩ := recovery_coupledAt_exists T hA hU hc (ξ := sourceClock c) rfl hwin N
    have ha : S.active (z N).2 = ∅ := recovery_trajectory_absorbs_two_card hU cI (sourceClock c)
    have hn : z (N + 1) = (0, (z N).2) := by
      simpa only [Nat.add_zero] using competingClockTrajectory_absorbing S cI (sourceClock c) N ha 0
    have htime : recoveryArrivalTime z (N + 1) = recoveryArrivalTime z N := by
      rw [show recoveryArrivalTime z (N + 1) = recoveryArrivalTime z N + (z (N + 1)).1 by
        simp [recoveryArrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
      rw [hn]
      simp
    have hle : recoveryArrivalTime z (N + 1) ≤ (t : ℝ) := le_of_not_gt (fun h => hex ⟨N, h⟩)
    have hst : s ≤ t := by
      change (s : ℝ) ≤ (t : ℝ)
      rw [hs.1, ← htime]
      exact hle
    exact recovery_eq_of_before_active T hA hU hc hst hs.2.1
      (fun l hl => by
        have he : (recoveryClockSpec U).active
            (competingClockTrajectory (recoveryClockSpec U) cI (sourceClock c) N).2 = ∅ :=
          recovery_trajectory_absorbs_two_card hU cI (sourceClock c)
        rw [he] at hl
        simp at hl) u.1 u.2

private theorem restrict_recoveryOnlyPath {A U : Finset Address}
    (T : Tree) (hU : IsChaseEscapeSubtree T U) (c : Address → ℝ × ℝ) :
    chaseEscapeRestrictPath U
      (ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath .S .I .R T A (fun u => (c u).1)) =
      finiteRecoveryPath A c := by
  have htime (v : Address) :
      chaseEscapeRecoveryTime 0 (fun p => ((c p).1, 0)) v =
        chaseEscapeRecoveryTime 0 c v := by
    induction v using List.reverseRecOn with
    | nil => simp [chaseEscapeRecoveryTime]
    | append_singleton v j ih =>
        rw [recoveryTime_append, recoveryTime_append, ih]
  funext t u
  by_cases hu : u.1 ∈ A
  · simp [chaseEscapeRestrictPath, chaseEscapeRestrictConfig,
      ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath, finiteRecoveryPath,
      ChaseEscapeCTMCAuxRecovery.unitRecoveryTime, htime, hu, hU.2.1 u.1 u.2]
  · simp [chaseEscapeRestrictPath, chaseEscapeRestrictConfig,
      ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath, finiteRecoveryPath, hu]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveCoupling
