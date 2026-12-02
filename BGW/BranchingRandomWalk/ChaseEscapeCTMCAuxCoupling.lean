/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSource
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRates
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSource
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRates
import BGW.Probability.CompetingClocksAuxPrefix

/-!
# Deterministic finite source-clock coupling

Positive source clocks and almost-sure strict residual winners identify the direct competing-clock
trajectory, after `jumpPath`, with finite restrictions of the graphical chase--escape path.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxCoupling

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxRates
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U


private def eventVertex {U : Finset Address} (l : ChaseEscapeClockLabel U) : Address :=
  match l with
  | .inl u => u.1
  | .inr u => u.1

private theorem next_eq_of_eventVertex_ne {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ChaseEscapeClockLabel U) (q : ↥U)
    (hq : q.1 ≠ eventVertex w) :
    (chaseEscapeClockSpec lam hlam U).next c w q = c q := by
  cases w with
  | inl w =>
      have hne : q ≠ w := by
        intro heq
        exact hq (congrArg Subtype.val heq)
      simp [chaseEscapeClockSpec, Function.update, hne]
  | inr w =>
      have hne : q ≠ w := by
        intro heq
        exact hq (congrArg Subtype.val heq)
      simp [chaseEscapeClockSpec, Function.update, hne]

private abbrev arrivalTime {U : Finset Address} (z : ℕ → ℝ × ChaseEscapeFiniteConfig U)
    (n : ℕ) : ℝ := ChaseEscapeCTMCAuxLaw.jumpTime z n

private def MemoryState {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c₀ : ChaseEscapeFiniteConfig U) (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ) : Prop :=
  OrderedConfig U (competingClockMemory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).state ∧
    ∀ l ∉ (competingClockMemory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).used,
      (competingClockMemory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).clocks l = ξ l

private def CoupledAt {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (c₀ : ChaseEscapeFiniteConfig U) (c : Address → ℝ × ℝ)
    (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ) (s : ℝ≥0) : Prop :=
  (s : ℝ) = arrivalTime (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ) n ∧
    (∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 =
      (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).2 u) ∧
    (∀ l ∈ (chaseEscapeClockSpec lam hlam U).active
        (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).2,
      0 < competingClockResidual (chaseEscapeClockSpec lam hlam U) c₀ ξ n l ∧
        (s : ℝ) + competingClockResidual (chaseEscapeClockSpec lam hlam U) c₀ ξ n l =
          sourceEvent A c l) ∧
    MemoryState (lam := lam) (hlam := hlam) c₀ ξ n


private theorem memoryState_zero {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    (ξ : ChaseEscapeClockLabel U → ℝ) :
    MemoryState (lam := lam) (hlam := hlam)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ 0 := by
  exact ⟨ordered_initial T hA hU, fun _ _ => rfl⟩

private theorem memoryState_succ {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c₀ : ChaseEscapeFiniteConfig U) (ξ : ChaseEscapeClockLabel U → ℝ) {n : ℕ}
    (h : MemoryState (lam := lam) (hlam := hlam) c₀ ξ n) :
    MemoryState (lam := lam) (hlam := hlam) c₀ ξ (n + 1) := by
  let S := chaseEscapeClockSpec lam hlam U
  let m := competingClockMemory S c₀ ξ n
  by_cases ha : (S.active m.state).Nonempty
  · let w := competingClockWinner ha (fun l => m.clocks l)
    constructor
    · change OrderedConfig U (competingClockStep S m).2.state
      simpa only [competingClockStep, ha, ↓reduceDIte, w] using ordered_next h.1 w
    · intro l hl
      change l ∉ (competingClockStep S m).2.used at hl
      have hused : (competingClockStep S m).2.used =
          m.used ∪ S.active (S.next m.state w) := by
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
    change MemoryState (lam := lam) (hlam := hlam) c₀ ξ (n + 1)
    change OrderedConfig U (competingClockStep S m).2.state ∧
      ∀ l ∉ (competingClockStep S m).2.used, (competingClockStep S m).2.clocks l = ξ l
    rw [hm]
    exact h

private theorem winner_eq_inl_of_next_I {lam : ℝ} {hlam : 0 < lam}
    {U : Finset Address} (c : ChaseEscapeFiniteConfig U) (w : ChaseEscapeClockLabel U)
    (q : ↥U) (hq : c q = .S)
    (hnext : (chaseEscapeClockSpec lam hlam U).next c w q = .I) : w = .inl q := by
  cases w with
  | inl v =>
      by_cases h : q = v
      · cases h
        rfl
      · rw [next_inl, Function.update_of_ne h, hq] at hnext
        exact ((by decide : ChaseEscapeStatus.S ≠ ChaseEscapeStatus.I) hnext).elim
  | inr v =>
      by_cases h : q = v
      · cases h
        rw [next_inr, Function.update_self] at hnext
        exact ((by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hnext).elim
      · rw [next_inr, Function.update_of_ne h, hq] at hnext
        exact ((by decide : ChaseEscapeStatus.S ≠ ChaseEscapeStatus.I) hnext).elim

private theorem winner_eq_inr_of_next_R {lam : ℝ} {hlam : 0 < lam}
    {U : Finset Address} (c : ChaseEscapeFiniteConfig U) (w : ChaseEscapeClockLabel U)
    (q : ↥U) (hq : c q = .I)
    (hnext : (chaseEscapeClockSpec lam hlam U).next c w q = .R) : w = .inr q := by
  cases w with
  | inl v =>
      by_cases h : q = v
      · cases h
        rw [next_inl, Function.update_self] at hnext
        exact ((by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) hnext).elim
      · rw [next_inl, Function.update_of_ne h, hq] at hnext
        exact ((by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) hnext).elim
  | inr v =>
      by_cases h : q = v
      · cases h
        rfl
      · rw [next_inr, Function.update_of_ne h, hq] at hnext
        exact ((by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) hnext).elim

private theorem sourceEvent_next_of_inactive {lam : ℝ} {hlam : 0 < lam}
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) {c₀ : ChaseEscapeFiniteConfig U}
    (hord : OrderedConfig U c₀) {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {s t : ℝ≥0}
    (hstate : ∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 = c₀ u)
    (w : ChaseEscapeClockLabel U)
    (hw : w ∈ (chaseEscapeClockSpec lam hlam U).active c₀)
    (hweq : (t : ℝ) = sourceEvent A c w) (l : ChaseEscapeClockLabel U)
    (hlnew : l ∈ (chaseEscapeClockSpec lam hlam U).active
      ((chaseEscapeClockSpec lam hlam U).next c₀ w))
    (hlold : l ∉ (chaseEscapeClockSpec lam hlam U).active c₀) :
    sourceEvent A c l = (t : ℝ) + sourceClock c l := by
  cases l with
  | inl q =>
      obtain ⟨hqnext, p, hp, hpnext⟩ :=
        (active_inl_iff _ q).mp hlnew
      have hqS : c₀ q = .S := by
        by_contra hn
        exact (next_ne_s_of_ne_s c₀ w q hn) hqnext
      have hpS : c₀ p = .S := by
        cases hp0 : c₀ p with
        | S => rfl
        | I => exact (hlold ((active_inl_iff c₀ q).mpr ⟨hqS, p, hp, hp0⟩)).elim
        | R =>
            have hr := next_eq_r_of_eq_r c₀ w p hw hp0
            rw [hr] at hpnext
            exact ((by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hpnext).elim
      have hwin := winner_eq_inl_of_next_I c₀ w p hpS hpnext
      have hqnil : q.1 ≠ [] := by
        rw [hwin] at hw hweq
        obtain ⟨_, p', hp', hpI'⟩ := (active_inl_iff c₀ p).mp hw
        intro hnil
        have hpNil : p.1 = [] := by simpa [IsFiniteParent, hnil] using hp
        have hpq : p' = p := Subtype.ext (by
          simpa [IsFiniteParent, hpNil] using hp')
        rw [← hpq, hpI'] at hpS
        exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.S) hpS
      obtain ⟨v, j, huv⟩ : ∃ v j, q.1 = v ++ [j] :=
        ⟨q.1.dropLast, q.1.getLast hqnil, (List.dropLast_append_getLast hqnil).symm⟩
      have hpv : p.1 = v := by simpa [IsFiniteParent, huv] using hp
      have hpqu : p.1 ++ [j] = q.1 := by rw [hpv, ← huv]
      have hsq : chaseEscapeClockPath T A 0 c s q.1 = .S := (hstate q).trans hqS
      have hqA : q.1 ∉ A := source_not_mem_of_S hA hc (hU.2.1 q.1 q.2) hsq
      change chaseEscapeInfectionTime A c q.1 = (t : ℝ) + (c q.1).2
      rw [hwin] at hweq
      change (t : ℝ) = chaseEscapeInfectionTime A c p.1 at hweq
      rw [← hpqu, infectionTime_append]
      have hpA : p.1 ++ [j] ∉ A := by simpa only [hpqu] using hqA
      rw [ite_eq_right hpA]
      linarith
  | inr q =>
      obtain ⟨hqnext, hparent⟩ := (active_inr_iff _ q).mp hlnew
      have hqI : c₀ q = .I := by
        cases hq0 : c₀ q with
        | S =>
            have hwin := winner_eq_inl_of_next_I c₀ w q hq0 hqnext
            rw [hwin] at hw hweq
            obtain ⟨_, p', hp', hpI'⟩ := (active_inl_iff c₀ q).mp hw
            rcases hparent with hnil | ⟨p, hp, hpR⟩
            · have hpq : p' = q := Subtype.ext
                (by simpa [IsFiniteParent, hnil] using hp')
              rw [← hpq, hpI'] at hq0
              exact ((by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.S) hq0).elim
            · have hpp : p' = p := Subtype.ext
                (hp'.trans hp.symm)
              have hne : p ≠ activeVertex (.inl q) := by
                intro hpq
                have hpq' : p' = q := hpp.trans hpq
                rw [← hpq', hpI'] at hq0
                exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.S) hq0
              rw [hwin] at hpR
              rw [next_eq_of_vertex_ne c₀ (.inl q) p hne, ← hpp, hpI'] at hpR
              exact ((by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) hpR).elim
        | I => rfl
        | R =>
            have hr := next_eq_r_of_eq_r c₀ w q hw hq0
            rw [hr] at hqnext
            exact ((by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hqnext).elim
      rcases hparent with hnil | ⟨p, hp, hpR⟩
      · exact (hlold ((active_inr_iff c₀ q).mpr ⟨hqI, Or.inl hnil⟩)).elim
      · have hqnil : q.1 ≠ [] := by
          intro hnil
          have hpq : p = q := Subtype.ext (by simpa [IsFiniteParent, hnil] using hp)
          rw [← hpq, hpR] at hqnext
          exact (by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hqnext
        obtain ⟨p', hp', hpne⟩ := (hord q hqnil).1.resolve_left (by rw [hqI]; decide)
        have hpp : p' = p := Subtype.ext (hp'.trans hp.symm)
        have hpI : c₀ p = .I := by
          cases hp0 : c₀ p with
          | S => exact (hpne (by simpa [hpp] using hp0)).elim
          | I => rfl
          | R => exact (hlold ((active_inr_iff c₀ q).mpr
              ⟨hqI, Or.inr ⟨p, hp, hp0⟩⟩)).elim
        have hwin := winner_eq_inr_of_next_R c₀ w p hpI hpR
        obtain ⟨v, j, huv⟩ : ∃ v j, q.1 = v ++ [j] :=
          ⟨q.1.dropLast, q.1.getLast hqnil, (List.dropLast_append_getLast hqnil).symm⟩
        have hpv : p.1 = v := by simpa [IsFiniteParent, huv] using hp
        have hpqu : p.1 ++ [j] = q.1 := by rw [hpv, ← huv]
        change chaseEscapeRecoveryTime 0 c q.1 = (t : ℝ) + (c q.1).1
        rw [hwin] at hweq
        change (t : ℝ) = chaseEscapeRecoveryTime 0 c p.1 at hweq
        rw [← hpqu, recoveryTime_append]
        linarith

private theorem coupledAt_zero {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) (ξ : ChaseEscapeClockLabel U → ℝ)
    (hξ : ξ = sourceClock c) :
    CoupledAt (A := A) (lam := lam) (hlam := hlam) T
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ 0 0 := by
  subst ξ
  refine ⟨rfl, ?_, ?_, memoryState_zero T hA hU _⟩
  · intro u
    rw [source_initial hA hc (hU.2.1 u.1 u.2), competingClockTrajectory_zero]
    rfl
  · intro l hl
    rw [competingClockResidual_zero]
    constructor
    · exact sourceClock_pos hc l
    · simpa using initial_active_clock T hA hU l hl


private theorem coupledAt_succ {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {ξ : ChaseEscapeClockLabel U → ℝ}
    (hξ : ξ = sourceClock c)
    (hwin : StrictWinners (lam := lam) (hlam := hlam)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ)
    {n : ℕ} {s : ℝ≥0}
    (h : CoupledAt (A := A) (lam := lam) (hlam := hlam) T
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ n s) :
    ∃ t : ℝ≥0, CoupledAt (A := A) (lam := lam) (hlam := hlam) T
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ (n + 1) t := by
  subst ξ
  rcases h with ⟨hs, hstate, hres, hmem⟩
  let S := chaseEscapeClockSpec lam hlam U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let z := competingClockTrajectory S cI (sourceClock c)
  have hstate' : ∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 = (z n).2 u := by
    simpa only [S, cI, z] using hstate
  have hord : OrderedConfig U (z n).2 := by
    simpa only [S, cI, z, competingClockTrajectory_snd] using hmem.1
  by_cases ha : (S.active (z n).2).Nonempty
  · obtain ⟨w, hw, hwmin⟩ := hwin n ha
    let w' : ↥(S.active (z n).2) := ⟨w, hw⟩
    have hwins : (fun j : ↥(S.active (z n).2) =>
        competingClockResidual S cI (sourceClock c) n j) ∈ clockWins w' := by
      intro j hj
      apply hwmin j.1 j.2
      intro hjw
      apply hj
      exact Subtype.ext hjw
    have hstep := competingClockResidual_succ_of_clockWins S cI
      (chaseEscapeClockSpec_initial_fresh U cI) (sourceClock c) n w' hwins
    dsimp only at hstep
    have hstep1 : z (n + 1) = (competingClockResidual S cI (sourceClock c) n w,
        S.next (z n).2 w) := by
      simpa only [z, w'] using hstep.1
    have hstep2 : ∀ l, competingClockResidual S cI (sourceClock c) (n + 1) l =
        if l ∈ S.active (z n).2 ∧ l ∈ S.active (S.next (z n).2 w) then
          competingClockResidual S cI (sourceClock c) n l -
            competingClockResidual S cI (sourceClock c) n w
        else if l ∈ S.active (S.next (z n).2 w) ∨
            l ∉ S.active cI ∪ Finset.univ.biUnion (fun i : Fin (n + 1) =>
              S.active (competingClockPrefix S cI (sourceClock c) (n + 1) i).2) then
          competingClockResidual S cI (sourceClock c) n l else 0 := by
      intro l
      simpa only [z, w'] using hstep.2 l
    have hs' : (s : ℝ) = arrivalTime z n := by
      simpa only [S, cI, z] using hs
    have hresW := hres w hw
    let t : ℝ≥0 := s + ⟨competingClockResidual S cI (sourceClock c) n w,
      hresW.1.le⟩
    have htW : (t : ℝ) = sourceEvent A c w := by
      change (s : ℝ) + competingClockResidual S cI (sourceClock c) n w = _
      exact hresW.2
    have hst : s ≤ t := by
      exact le_add_of_nonneg_right bot_le
    have htime : ∀ l ∈ S.active (z n).2, (t : ℝ) ≤ sourceEvent A c l := by
      intro l hl
      by_cases hlw : l = w
      · cases hlw
        exact htW.le
      · rw [← (hres l hl).2]
        change (s : ℝ) + competingClockResidual S cI (sourceClock c) n w ≤
          (s : ℝ) + competingClockResidual S cI (sourceClock c) n l
        exact add_le_add_right (hwmin l hl hlw).le (s : ℝ)
    have htimeStrict : ∀ l ∈ S.active (z n).2, l ≠ w →
        (t : ℝ) < sourceEvent A c l := by
      intro l hl hlw
      rw [← (hres l hl).2]
      change (s : ℝ) + competingClockResidual S cI (sourceClock c) n w <
        (s : ℝ) + competingClockResidual S cI (sourceClock c) n l
      exact add_lt_add_right (hwmin l hl hlw) (s : ℝ)
    refine ⟨t, ?_, ?_, ?_, memoryState_succ cI (sourceClock c) hmem⟩
    · change (t : ℝ) = arrivalTime z (n + 1)
      rw [show arrivalTime z (n + 1) = arrivalTime z n + (z (n + 1)).1 by
        simp [arrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
      rw [hstep1, ← hs']
      rfl
    · intro u
      change chaseEscapeClockPath T A 0 c t u.1 = (z (n + 1)).2 u
      rw [hstep1]
      exact source_next_at_winner T hA hU hord hc hst hstate' htime w
        htimeStrict hw htW u.1 u.2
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
        have hlw : l ≠ w := by
          intro hlw
          cases hlw
          exact next_w_not_active (z n).2 w hw hlnew
        have hlt := hwmin l hlold hlw
        have hresL := hres l hlold
        constructor
        · exact sub_pos.mpr hlt
        · rw [← hresL.2]
          change (s : ℝ) + competingClockResidual S cI (sourceClock c) n w +
            (competingClockResidual S cI (sourceClock c) n l -
              competingClockResidual S cI (sourceClock c) n w) =
            (s : ℝ) + competingClockResidual S cI (sourceClock c) n l
          ring
      · have hlbranch : ¬(l ∈ S.active (z n).2 ∧ l ∈ S.active (S.next (z n).2 w')) := by
          simp only [hlold, false_and, not_false_eq_true]
        rw [ite_eq_right hlbranch, ite_eq_left (Or.inl hlnew)]
        have hloldMem : l ∉ S.active (competingClockMemory S cI (sourceClock c) n).state := by
          simpa only [competingClockTrajectory_snd, z] using hlold
        let wm : ↥(S.active (competingClockMemory S cI (sourceClock c) n).state) :=
          ⟨w, by simpa only [competingClockTrajectory_snd, z] using hw⟩
        have hlMem : l ∈ S.active (S.next
            (competingClockMemory S cI (sourceClock c) n).state wm) := by
          simpa only [wm, competingClockTrajectory_snd, z] using hlnew
        have hfresh := (chaseEscapeClockSpec_initial_fresh U cI) (sourceClock c) n wm hlMem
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
        · exact (sourceEvent_next_of_inactive T hA hU hord hc hstate' w hw htW l
            hlnew hlold).symm
  · have ha0 : S.active (z n).2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    have hnext : z (n + 1) = (0, (z n).2) := by
      simpa only [S, cI, z, Nat.add_zero] using
        competingClockTrajectory_absorbing S cI (sourceClock c) n ha0 0
    refine ⟨s, ?_, ?_, ?_, memoryState_succ cI (sourceClock c) hmem⟩
    · change (s : ℝ) = arrivalTime z (n + 1)
      rw [show arrivalTime z (n + 1) = arrivalTime z n + (z (n + 1)).1 by
        simp [arrivalTime, ChaseEscapeCTMCAuxLaw.jumpTime, Finset.sum_range_succ]]
      rw [hnext, ← hs]
      simp
    · change ∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 = (z (n + 1)).2 u
      rw [hnext]
      intro u
      exact source_eq_of_before_active T hA hU hord hc le_rfl hstate'
        (fun l hl => (ha ⟨l, hl⟩).elim) u.1 u.2
    · change ∀ l ∈ S.active (z (n + 1)).2,
        0 < competingClockResidual S cI (sourceClock c) (n + 1) l ∧
          (s : ℝ) + competingClockResidual S cI (sourceClock c) (n + 1) l = _
      rw [hnext]
      intro l hl
      exact (ha ⟨l, hl⟩).elim

private theorem coupledAt_exists {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {ξ : ChaseEscapeClockLabel U → ℝ}
    (hξ : ξ = sourceClock c)
    (hwin : StrictWinners (lam := lam) (hlam := hlam)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ) (n : ℕ) :
    ∃ s : ℝ≥0, CoupledAt (A := A) (lam := lam) (hlam := hlam) T
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) c ξ n s := by
  induction n with
  | zero => exact ⟨0, coupledAt_zero T hA hU hc ξ hξ⟩
  | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact coupledAt_succ T hA hU hc hξ hwin hs

private def statusScore : ChaseEscapeStatus → ℕ
  | .S => 0
  | .I => 1
  | .R => 2

private def configScore {U : Finset Address} (c : ChaseEscapeFiniteConfig U) : ℕ :=
  ∑ u, statusScore (c u)

private theorem configScore_le {U : Finset Address} (c : ChaseEscapeFiniteConfig U) :
    configScore c ≤ 2 * U.card := by
  calc
    configScore c ≤ ∑ _u : ↥U, 2 := by
      apply Finset.sum_le_sum
      intro u _
      cases c u <;> simp [statusScore]
    _ = 2 * U.card := by simp [mul_comm]

private theorem configScore_next {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ↥((chaseEscapeClockSpec lam hlam U).active c)) :
    configScore ((chaseEscapeClockSpec lam hlam U).next c w) = configScore c + 1 := by
  classical
  rcases w with ⟨w, hw⟩
  cases w with
  | inl w =>
      have hws : c w = .S := ((active_inl_iff c w).mp hw).1
      rw [next_inl]
      unfold configScore
      have hfun : (fun u : ↥U => statusScore (Function.update c w .I u)) =
          Function.update (fun u : ↥U => statusScore (c u)) w (statusScore .I) := by
        funext u
        by_cases huw : u = w <;> simp [Function.update, huw]
      rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ w)]
      have hsum := Finset.sum_erase_add (s := Finset.univ) (fun u : ↥U => statusScore (c u))
        (Finset.mem_univ w)
      simp only [hws, statusScore] at hsum ⊢
      rw [← hsum]
      simp only [Finset.sdiff_singleton_eq_erase]
      omega
  | inr w =>
      have hwi : c w = .I := ((active_inr_iff c w).mp hw).1
      rw [next_inr]
      unfold configScore
      have hfun : (fun u : ↥U => statusScore (Function.update c w .R u)) =
          Function.update (fun u : ↥U => statusScore (c u)) w (statusScore .R) := by
        funext u
        by_cases huw : u = w <;> simp [Function.update, huw]
      rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ w)]
      have hsum := Finset.sum_erase_add (s := Finset.univ) (fun u : ↥U => statusScore (c u))
        (Finset.mem_univ w)
      simp only [hwi, statusScore] at hsum ⊢
      rw [← hsum]
      simp only [Finset.sdiff_singleton_eq_erase]
      omega

private theorem configScore_lt_of_active {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ↥((chaseEscapeClockSpec lam hlam U).active c)) :
    configScore c < 2 * U.card := by
  have hsum : configScore c < ∑ _u : ↥U, 2 := by
    apply Finset.sum_lt_sum
    · intro u _
      cases c u <;> simp [statusScore]
    rcases w with ⟨w, hw⟩
    cases w with
    | inl w =>
        have hws : c w = .S := ((active_inl_iff c w).mp hw).1
        exact ⟨w, Finset.mem_univ _, by simp [hws, statusScore]⟩
    | inr w =>
        have hwi : c w = .I := ((active_inr_iff c w).mp hw).1
        exact ⟨w, Finset.mem_univ _, by simp [hwi, statusScore]⟩
  exact hsum.trans_eq (by simp [mul_comm])

private theorem active_absorbing {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c₀ : ChaseEscapeFiniteConfig U) (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ)
    (ha : (chaseEscapeClockSpec lam hlam U).active
      (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).2 = ∅) :
    ∀ k : ℕ, competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ
      (n + 1 + k) = (0, (competingClockTrajectory (chaseEscapeClockSpec lam hlam U)
        c₀ ξ n).2) := by
  exact competingClockTrajectory_absorbing _ _ _ _ ha

private theorem trajectory_absorbs_two_card {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (hU : IsChaseEscapeSubtree T U) (c₀ : ChaseEscapeFiniteConfig U)
    (ξ : ChaseEscapeClockLabel U → ℝ) :
    (chaseEscapeClockSpec lam hlam U).active
      (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ
        (2 * U.card)).2 = ∅ := by
  classical
  let S := chaseEscapeClockSpec lam hlam U
  let z := competingClockTrajectory S c₀ ξ
  by_contra hn
  have hne : (S.active (z (2 * U.card)).2).Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
  have hall : ∀ n : ℕ, n < 2 * U.card → (S.active (z n).2).Nonempty := by
    intro n hn
    by_contra h
    have he : S.active (z n).2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hz := active_absorbing c₀ ξ n he (2 * U.card - n - 1)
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
      competingClockTrajectory_snd] using configScore_next m.state w
  have hscore : ∀ n : ℕ, n ≤ 2 * U.card →
      configScore (z n).2 = configScore c₀ + n := by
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
  have hleN := configScore_lt_of_active (lam := lam) (hlam := hlam) (z (2 * U.card)).2
    ⟨hne.choose, hne.choose_spec⟩
  have hUne : 0 < U.card := Finset.card_pos.mpr ⟨[], hU.1⟩
  omega

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxCoupling
