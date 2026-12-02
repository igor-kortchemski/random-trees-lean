/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveSpec
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveSpec

/-!
# Finite recovery-only clock paths

The finite recovery path is initially infected on `A`, stays susceptible outside `A`, and changes
permanently to recovered at its ancestral recovery time. Active recovery clocks determine every
state before the next transition and immediately after a strict winning recovery.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositivePath

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxCoupling
open ChaseEscapeCTMCAuxNonpositiveSpec
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

/-- The recovery-only path on a finite configuration space. -/
private def finiteRecoveryPath {U : Finset Address} (A : Finset Address)
    (c : Address → ℝ × ℝ) : ChaseEscapeFinitePath U :=
  fun t u => if u.1 ∈ A then
    if chaseEscapeRecoveryTime 0 c u.1 ≤ (t : ℝ) then .R else .I else .S

private theorem finiteRecoveryPath_of_not_mem {U : Finset Address} {A : Finset Address}
    (c : Address → ℝ × ℝ) (t : ℝ≥0) (u : ↥U) (hu : u.1 ∉ A) :
    finiteRecoveryPath A c t u = .S := by simp [finiteRecoveryPath, hu]

private theorem finiteRecoveryPath_of_mem {U : Finset Address} {A : Finset Address}
    (c : Address → ℝ × ℝ) (t : ℝ≥0) (u : ↥U) (hu : u.1 ∈ A) :
    finiteRecoveryPath A c t u =
      if chaseEscapeRecoveryTime 0 c u.1 ≤ (t : ℝ) then .R else .I := by
  simp [finiteRecoveryPath, hu]

private theorem recovery_initial {A U : Finset Address}
    (T : Tree) (hU : IsChaseEscapeSubtree T U) {c : Address → ℝ × ℝ}
    (hc : PositiveClocks c) (u : ↥U) : finiteRecoveryPath A c 0 u =
      chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A) u := by
  rw [initial_apply T hU]
  by_cases hu : u.1 ∈ A
  · rw [finiteRecoveryPath_of_mem c 0 u hu]
    simp [hu, not_le_of_gt (recoveryTime_pos hc u.1)]
  · simp [finiteRecoveryPath_of_not_mem c 0 u hu, hu]

private theorem recovery_r_permanent {A U : Finset Address} {c : Address → ℝ × ℝ}
    {s t : ℝ≥0} (hst : s ≤ t) (u : ↥U)
    (hu : finiteRecoveryPath A c s u = .R) : finiteRecoveryPath A c t u = .R := by
  by_cases huA : u.1 ∈ A
  · rw [finiteRecoveryPath_of_mem c s u huA] at hu
    rw [finiteRecoveryPath_of_mem c t u huA]
    have hs : chaseEscapeRecoveryTime 0 c u.1 ≤ (s : ℝ) := by
      by_contra hs
      rw [ite_eq_right hs] at hu
      exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) hu
    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    exact ite_eq_left (hs.trans hst')
  · simp [finiteRecoveryPath_of_not_mem c s u huA] at hu

private theorem recovery_ne_s_of_mem {A U : Finset Address} (c : Address → ℝ × ℝ)
    (t : ℝ≥0) (u : ↥U) (hu : u.1 ∈ A) : finiteRecoveryPath A c t u ≠ .S := by
  rw [finiteRecoveryPath_of_mem c t u hu]
  split_ifs <;> decide

private theorem recovery_eq_of_before_active {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c₀ : ChaseEscapeFiniteConfig U} {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hstate : ∀ u : ↥U, finiteRecoveryPath A c s u = c₀ u)
    (hnext : ∀ l ∈ (recoveryClockSpec U).active c₀,
      (t : ℝ) < ChaseEscapeCTMCAuxSource.sourceEvent A c l) :
    ∀ (u : Address) (hu : u ∈ U), finiteRecoveryPath A c t ⟨u, hu⟩ = c₀ ⟨u, hu⟩ := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
      intro hu
      let q : ↥U := ⟨[], hu⟩
      have hcur := hstate q
      by_cases hqA : q.1 ∈ A
      · cases hq : c₀ q with
        | S =>
            rw [hq] at hcur
            exact (recovery_ne_s_of_mem c s q hqA hcur).elim
        | I =>
            by_cases ht : chaseEscapeRecoveryTime 0 c q.1 ≤ (t : ℝ)
            · exfalso
              have ha : Sum.inr q ∈ (recoveryClockSpec U).active c₀ :=
                (recovery_active_inr_iff c₀ q).mpr ⟨hq, Or.inl rfl⟩
              have hn := hnext (Sum.inr q) ha
              change (t : ℝ) < chaseEscapeRecoveryTime 0 c q.1 at hn
              exact (not_lt_of_ge ht hn).elim
            · rw [finiteRecoveryPath_of_mem c t q hqA, ite_eq_right ht]
        | R =>
            rw [hq] at hcur
            exact recovery_r_permanent hst q hcur
      · have hcurS : c₀ q = .S := by
          rw [finiteRecoveryPath_of_not_mem c s q hqA] at hcur
          exact hcur.symm
        rw [finiteRecoveryPath_of_not_mem c t q hqA, hcurS]
  | append_singleton v j ih =>
      intro hu
      have hvU : v ∈ U := by simpa using hU.2.2 (v ++ [j]) hu
      let p : ↥U := ⟨v, hvU⟩
      let q : ↥U := ⟨v ++ [j], hu⟩
      have hcur := hstate q
      by_cases hqA : q.1 ∈ A
      · cases hq : c₀ q with
        | S =>
            rw [hq] at hcur
            exact (recovery_ne_s_of_mem c s q hqA hcur).elim
        | I =>
            by_cases ht : chaseEscapeRecoveryTime 0 c q.1 ≤ (t : ℝ)
            · exfalso
              have hpA : p.1 ∈ A := by simpa [p, q] using hA.2.2 q.1 hqA
              have hpnotR : c₀ p ≠ .R := by
                intro hpR
                have ha : Sum.inr q ∈ (recoveryClockSpec U).active c₀ :=
                  (recovery_active_inr_iff c₀ q).mpr
                    ⟨hq, Or.inr ⟨p, by simp [IsFiniteParent, p, q], hpR⟩⟩
                have hn := hnext (Sum.inr q) ha
                change (t : ℝ) < chaseEscapeRecoveryTime 0 c q.1 at hn
                exact (not_lt_of_ge ht hn).elim
              have hpI : c₀ p = .I := by
                cases hp : c₀ p with
                | S =>
                    have hpcur := hstate p
                    rw [hp] at hpcur
                    exact (recovery_ne_s_of_mem c s p hpA hpcur).elim
                | I => rfl
                | R => exact (hpnotR hp).elim
              have hpcur := ih hvU
              change finiteRecoveryPath A c t p = c₀ p at hpcur
              rw [hpI, finiteRecoveryPath_of_mem c t p hpA] at hpcur
              have hpt : chaseEscapeRecoveryTime 0 c p.1 < (t : ℝ) := by
                have heq := recoveryTime_append c v j
                change chaseEscapeRecoveryTime 0 c q.1 =
                  chaseEscapeRecoveryTime 0 c p.1 + (c q.1).1 at heq
                have hqpos := (hc q.1).1
                linarith
              rw [ite_eq_left hpt.le] at hpcur
              exact (by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hpcur
            · rw [finiteRecoveryPath_of_mem c t q hqA, ite_eq_right ht]
        | R =>
            rw [hq] at hcur
            exact recovery_r_permanent hst q hcur
      · have hcurS : c₀ q = .S := by
          rw [finiteRecoveryPath_of_not_mem c s q hqA] at hcur
          exact hcur.symm
        rw [finiteRecoveryPath_of_not_mem c t q hqA, hcurS]

private theorem recovery_next_at_winner {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c₀ : ChaseEscapeFiniteConfig U} {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hstate : ∀ u : ↥U, finiteRecoveryPath A c s u = c₀ u)
    (w : ↥U) (hw : Sum.inr w ∈ (recoveryClockSpec U).active c₀)
    (htW : (t : ℝ) = chaseEscapeRecoveryTime 0 c w.1)
    (htimeStrict : ∀ l ∈ (recoveryClockSpec U).active c₀, l ≠ Sum.inr w →
      (t : ℝ) < ChaseEscapeCTMCAuxSource.sourceEvent A c l)
    (u : Address) (hu : u ∈ U) : finiteRecoveryPath A c t ⟨u, hu⟩ =
      (recoveryClockSpec U).next c₀ (Sum.inr w) ⟨u, hu⟩ := by
  have hwI : c₀ w = .I := ((recovery_active_inr_iff c₀ w).mp hw).1
  have hwin : finiteRecoveryPath A c t w = .R := by
    have hwA : w.1 ∈ A := by
      by_contra hwA
      have hww := hstate w
      rw [finiteRecoveryPath_of_not_mem c s w hwA, hwI] at hww
      exact (by decide : ChaseEscapeStatus.S ≠ ChaseEscapeStatus.I) hww
    rw [finiteRecoveryPath_of_mem c t w hwA, htW]
    simp
  have hother : ∀ (x : Address) (hx : x ∈ U), x ≠ w.1 →
      finiteRecoveryPath A c t ⟨x, hx⟩ = c₀ ⟨x, hx⟩ := by
    intro x
    induction x using List.reverseRecOn with
    | nil =>
        intro hx hqw
        let q : ↥U := ⟨[], hx⟩
        have hcur := hstate q
        by_cases hqA : q.1 ∈ A
        · cases hq : c₀ q with
          | S =>
              rw [hq] at hcur
              exact (recovery_ne_s_of_mem c s q hqA hcur).elim
          | I =>
              by_cases ht : chaseEscapeRecoveryTime 0 c q.1 ≤ (t : ℝ)
              · exfalso
                have ha : Sum.inr q ∈ (recoveryClockSpec U).active c₀ :=
                  (recovery_active_inr_iff c₀ q).mpr ⟨hq, Or.inl rfl⟩
                have hne : (Sum.inr q : ChaseEscapeClockLabel U) ≠ Sum.inr w := by
                  intro heq
                  exact hqw (congrArg (fun l : ChaseEscapeClockLabel U =>
                    ChaseEscapeCTMCAuxCoupling.eventVertex l) heq)
                have hn := htimeStrict (Sum.inr q) ha hne
                change (t : ℝ) < chaseEscapeRecoveryTime 0 c q.1 at hn
                exact (not_lt_of_ge ht hn).elim
              · rw [finiteRecoveryPath_of_mem c t q hqA, ite_eq_right ht]
          | R =>
              rw [hq] at hcur
              exact recovery_r_permanent hst q hcur
        · have hqS : c₀ q = .S := by
            rw [finiteRecoveryPath_of_not_mem c s q hqA] at hcur
            exact hcur.symm
          rw [finiteRecoveryPath_of_not_mem c t q hqA, hqS]
    | append_singleton v j ih =>
        intro hx hqw
        let q : ↥U := ⟨v ++ [j], hx⟩
        have hvU : v ∈ U := by simpa using hU.2.2 (v ++ [j]) hx
        let p : ↥U := ⟨v, hvU⟩
        have hcur := hstate q
        by_cases hqA : q.1 ∈ A
        · cases hq : c₀ q with
          | S =>
              rw [hq] at hcur
              exact (recovery_ne_s_of_mem c s q hqA hcur).elim
          | I =>
              by_cases ht : chaseEscapeRecoveryTime 0 c q.1 ≤ (t : ℝ)
              · exfalso
                have hpA : p.1 ∈ A := by simpa [p, q] using hA.2.2 q.1 hqA
                have hpnotR : c₀ p ≠ .R := by
                  intro hpR
                  have ha : Sum.inr q ∈ (recoveryClockSpec U).active c₀ :=
                    (recovery_active_inr_iff c₀ q).mpr
                      ⟨hq, Or.inr ⟨p, by simp [IsFiniteParent, p, q], hpR⟩⟩
                  have hne : (Sum.inr q : ChaseEscapeClockLabel U) ≠ Sum.inr w := by
                    intro heq
                    exact hqw (congrArg (fun l : ChaseEscapeClockLabel U =>
                      ChaseEscapeCTMCAuxCoupling.eventVertex l) heq)
                  have hn := htimeStrict (Sum.inr q) ha hne
                  change (t : ℝ) < chaseEscapeRecoveryTime 0 c q.1 at hn
                  exact (not_lt_of_ge ht hn).elim
                have hpI : c₀ p = .I := by
                  cases hp : c₀ p with
                  | S =>
                      have hpcur := hstate p
                      rw [hp] at hpcur
                      exact (recovery_ne_s_of_mem c s p hpA hpcur).elim
                  | I => rfl
                  | R => exact (hpnotR hp).elim
                have hpw : p.1 ≠ w.1 := by
                  intro hpw
                  have hpweq : p = w := Subtype.ext hpw
                  have heq := recoveryTime_append c v j
                  change chaseEscapeRecoveryTime 0 c q.1 =
                    chaseEscapeRecoveryTime 0 c p.1 + (c q.1).1 at heq
                  rw [hpweq, ← htW] at heq
                  have hqpos := (hc q.1).1
                  linarith
                have hpcur := ih hvU hpw
                rw [hpI, finiteRecoveryPath_of_mem c t p hpA] at hpcur
                have hpt : chaseEscapeRecoveryTime 0 c p.1 < (t : ℝ) := by
                  have heq := recoveryTime_append c v j
                  change chaseEscapeRecoveryTime 0 c q.1 =
                    chaseEscapeRecoveryTime 0 c p.1 + (c q.1).1 at heq
                  have hqpos := (hc q.1).1
                  linarith
                rw [ite_eq_left hpt.le] at hpcur
                exact (by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hpcur
              · rw [finiteRecoveryPath_of_mem c t q hqA, ite_eq_right ht]
          | R =>
              rw [hq] at hcur
              exact recovery_r_permanent hst q hcur
        · have hqS : c₀ q = .S := by
            rw [finiteRecoveryPath_of_not_mem c s q hqA] at hcur
            exact hcur.symm
          rw [finiteRecoveryPath_of_not_mem c t q hqA, hqS]
  let q : ↥U := ⟨u, hu⟩
  by_cases hqw : q = w
  · change finiteRecoveryPath A c t q = (recoveryClockSpec U).next c₀ (Sum.inr w) q
    rw [hqw, hwin]
    simp [recoveryClockSpec]
  · rw [hother u hu (fun h => hqw (Subtype.ext h))]
    change c₀ q = Function.update c₀ w .R q
    rw [Function.update_of_ne hqw]

private theorem recovery_initial_active_clock {A U : Finset Address}
    (T : Tree) (hU : IsChaseEscapeSubtree T U) {c : Address → ℝ × ℝ}
    (l : ChaseEscapeClockLabel U) (hl : l ∈ (recoveryClockSpec U).active
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A))) :
    ChaseEscapeCTMCAuxSource.sourceEvent A c l = sourceClock c l := by
  cases l with
  | inl u => exact (recovery_active_inl _ _ hl).elim
  | inr u =>
      rw [recovery_active_inr_iff] at hl
      have huI := hl.1
      rw [initial_apply T hU] at huI
      rcases hl.2 with hnil | ⟨p, hp, hpc⟩
      · have hu : u = ⟨[], hU.1⟩ := Subtype.ext hnil
        subst u
        simp [sourceClock, sourceEvent, chaseEscapeRecoveryTime]
      · rw [initial_apply T hU] at hpc
        have hne : ¬(if p.1 ∈ A then ChaseEscapeStatus.I else ChaseEscapeStatus.S) =
            ChaseEscapeStatus.R := by split_ifs <;> decide
        exact (hne hpc).elim

private theorem recovery_event_next_of_inactive {A U : Finset Address}
    {c₀ : ChaseEscapeFiniteConfig U} {c : Address → ℝ × ℝ} {t : ℝ≥0}
    (w : ↥U) (hw : Sum.inr w ∈ (recoveryClockSpec U).active c₀)
    (htW : (t : ℝ) = chaseEscapeRecoveryTime 0 c w.1)
    (l : ChaseEscapeClockLabel U)
    (hlnew : l ∈ (recoveryClockSpec U).active
      ((recoveryClockSpec U).next c₀ (Sum.inr w)))
    (hlold : l ∉ (recoveryClockSpec U).active c₀) :
    ChaseEscapeCTMCAuxSource.sourceEvent A c l =
      (t : ℝ) + sourceClock c l := by
  cases l with
  | inl q => exact (recovery_active_inl _ _ hlnew).elim
  | inr q =>
      have hn := (recovery_active_inr_iff _ q).mp hlnew
      have hqne : q ≠ w := by
        intro hqw
        exact recovery_next_w_not_active c₀ (Sum.inr w) hw (hqw ▸ hlnew)
      have hqI : c₀ q = .I := by
        rw [recovery_next_inr, Function.update_of_ne hqne] at hn
        exact hn.1
      rcases hn.2 with hnil | ⟨p, hp, hpR⟩
      · exact (hlold ((recovery_active_inr_iff c₀ q).mpr ⟨hqI, Or.inl hnil⟩)).elim
      · have hpw : p = w := by
          by_contra hpw
          have hpstay : (recoveryClockSpec U).next c₀ (Sum.inr w) p = c₀ p := by
            rw [recovery_next_inr, Function.update_of_ne hpw]
          rw [hpstay] at hpR
          exact hlold ((recovery_active_inr_iff c₀ q).mpr
            ⟨hqI, Or.inr ⟨p, hp, hpR⟩⟩)
        subst p
        have hqnil : q.1 ≠ [] := by
          intro hnil
          have hwq : w = q := Subtype.ext (by simpa [IsFiniteParent, hnil] using hp)
          exact hqne hwq.symm
        obtain ⟨v, j, huv⟩ : ∃ v j, q.1 = v ++ [j] :=
          ⟨q.1.dropLast, q.1.getLast hqnil, (List.dropLast_append_getLast hqnil).symm⟩
        have hwv : w.1 = v := by simpa [IsFiniteParent, huv] using hp
        have hqform : q.1 = w.1 ++ [j] := huv.trans (congrArg (· ++ [j]) hwv.symm)
        change chaseEscapeRecoveryTime 0 c q.1 = (t : ℝ) + (c q.1).1
        rw [hqform, recoveryTime_append, ← htW]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositivePath
