/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxClockSpec
public import BGW.Probability.ExponentialSums
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxClockSpec
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRecovery
import all BGW.Probability.CompetingClocksAuxPrefix

/-!
# Source clocks for the finite chase--escape coupling

Elementary formulas for accumulated source times and initial statuses. These results are stated
pathwise under strictly positive source clocks, with no noncollision assumption.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSource

open Filter MeasureTheory ProbabilityTheory
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private def PositiveClocks (c : Address → ℝ × ℝ) : Prop :=
  ∀ u, 0 < (c u).1 ∧ 0 < (c u).2

private theorem infectionTime_mem (A : Finset Address) (c : Address → ℝ × ℝ)
    {u : Address} (hu : u ∈ A) : chaseEscapeInfectionTime A c u = 0 := by
  induction u using List.reverseRecOn with
  | nil => simp [chaseEscapeInfectionTime]
  | append_singleton v j ih =>
      simp [chaseEscapeInfectionTime, hu]

private theorem infectionTime_append (A : Finset Address) (c : Address → ℝ × ℝ)
    (u : Address) (j : ℕ) : chaseEscapeInfectionTime A c (u ++ [j]) =
      if u ++ [j] ∈ A then 0 else chaseEscapeInfectionTime A c u + (c (u ++ [j])).2 := by
  simp only [chaseEscapeInfectionTime]
  rw [List.reverseRecOn_concat]

private theorem infectionTime_nonneg (A : Finset Address) {c : Address → ℝ × ℝ}
    (hc : PositiveClocks c) (u : Address) : 0 ≤ chaseEscapeInfectionTime A c u := by
  induction u using List.reverseRecOn with
  | nil => simp [chaseEscapeInfectionTime]
  | append_singleton v j ih =>
      rw [infectionTime_append]
      split_ifs
      · exact le_rfl
      · exact add_nonneg ih (hc _).2.le

private theorem infectionTime_pos_of_not_mem (A : Finset Address) (hA : [] ∈ A)
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {u : Address} (hu : u ∉ A) :
    0 < chaseEscapeInfectionTime A c u := by
  induction u using List.reverseRecOn with
  | nil => exact (hu hA).elim
  | append_singleton v j ih =>
      rw [infectionTime_append, ite_eq_right hu]
      exact add_pos_of_nonneg_of_pos (infectionTime_nonneg A hc v) (hc _).2

private theorem recoveryTime_append (c : Address → ℝ × ℝ) (u : Address) (j : ℕ) :
    chaseEscapeRecoveryTime 0 c (u ++ [j]) =
      chaseEscapeRecoveryTime 0 c u + (c (u ++ [j])).1 := by
  have h := ChaseEscapeCTMCAuxRecovery.unitRecoveryTime_append_singleton
    (fun v => (c v).1) u j
  unfold ChaseEscapeCTMCAuxRecovery.unitRecoveryTime at h
  exact h

private theorem recoveryTime_prefix_sum (c : Address → ℝ × ℝ) (u : Address) (j : ℕ) :
    (∑ k : Fin (u.length + 1), (c ((u ++ [j]).take k.1)).1) =
      chaseEscapeRecoveryTime 0 c u := by
  have hsplit : chaseEscapeRecoveryTime 0 c (u ++ [j]) =
      (∑ k : Fin (u.length + 1), (c ((u ++ [j]).take k.1)).1) +
        (c (u ++ [j])).1 := by
    unfold chaseEscapeRecoveryTime
    rw [zero_add, show (u ++ [j]).length = u.length + 1 by simp,
      Fin.sum_univ_castSucc]
    have hlast : (Fin.last (u.length + 1)).1 = (u ++ [j]).length := by simp
    rw [hlast, List.take_length]
    have hsum : (∑ i : Fin (u.length + 1),
        (c ((u ++ [j]).take i.castSucc.1)).1) =
        ∑ k : Fin (u.length + 1), (c ((u ++ [j]).take k.1)).1 := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.castSucc.1 ≤ u.length := Nat.lt_succ_iff.mp i.2
      rw [List.take_append_of_le_length hi,
        List.take_append_of_le_length (Nat.le_of_lt_succ i.2)]
      rfl
    rw [hsum]
  rw [recoveryTime_append] at hsplit
  exact add_right_cancel hsplit.symm

private theorem recoveryTime_pos {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    (u : Address) : 0 < chaseEscapeRecoveryTime 0 c u := by
  unfold chaseEscapeRecoveryTime
  rw [zero_add]
  exact Finset.sum_pos (fun k _ => (hc (u.take k.1)).1) Finset.univ_nonempty

private theorem recoveryTime_nonneg {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    (u : Address) : 0 ≤ chaseEscapeRecoveryTime 0 c u := (recoveryTime_pos hc u).le

private theorem initial_prefix_mem {A : Finset Address}
    (hA : IsChaseEscapeInitialConfiguration T A) {u : Address} (hu : u ∈ A)
    (k : ℕ) : u.take k ∈ A := by
  apply ChaseEscapeCTMCAuxLaw.mem_of_prefix_of_dropLast hA.2.2 hu
  exact ⟨u.drop k, List.take_append_drop k u⟩

private theorem survives_initial {A : Finset Address}
    (hA : IsChaseEscapeInitialConfiguration T A) {c : Address → ℝ × ℝ}
    {u : Address} (hu : u ∈ A) (hPu : Present T u) : chaseEscapeSurvives T A 0 c u := by
  refine ⟨hPu, fun k hk => Or.inl (initial_prefix_mem hA hu k)⟩

private theorem infection_le_recovery_of_survives {A : Finset Address}
    {c : Address → ℝ × ℝ} (hc : PositiveClocks c) {u : Address}
    (hu : chaseEscapeSurvives T A 0 c u) :
    chaseEscapeInfectionTime A c u ≤ chaseEscapeRecoveryTime 0 c u := by
  have hg := hu.2 u.length (by simp)
  simp only [List.take_length] at hg
  have hRecovery : chaseEscapeRecoveryTime 0 c u =
      (∑ k : Fin u.length, (c (u.take k.1)).1) + (c u).1 := by
    unfold chaseEscapeRecoveryTime
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hRecovery]
  rcases hg with huA | hg
  · rw [infectionTime_mem A c huA]
    exact add_nonneg (Finset.sum_nonneg fun k _ => (hc _).1.le) (hc u).1.le
  · linarith [(hc u).1]

private theorem source_ne_s_iff {A : Finset Address} {c : Address → ℝ × ℝ}
    (hc : PositiveClocks c) (t : ℝ≥0) (u : Address) :
    chaseEscapeClockPath T A 0 c t u ≠ ChaseEscapeStatus.S ↔
      chaseEscapeSurvives T A 0 c u ∧ chaseEscapeInfectionTime A c u ≤ (t : ℝ) := by
  by_cases hs : chaseEscapeSurvives T A 0 c u
  · have hIR := infection_le_recovery_of_survives hc hs
    by_cases ht : (t : ℝ) < chaseEscapeRecoveryTime 0 c u
    · simp [chaseEscapeClockPath, hs, ht]
    · have hIt : chaseEscapeInfectionTime A c u ≤ (t : ℝ) := by linarith
      simp [chaseEscapeClockPath, hs, ht, hIt]
  · simp [chaseEscapeClockPath, hs]

private theorem source_mono_nonS {A : Finset Address} {c : Address → ℝ × ℝ}
    (hc : PositiveClocks c) {s t : ℝ≥0} (hst : s ≤ t) (u : Address)
    (hs : chaseEscapeClockPath T A 0 c s u ≠ ChaseEscapeStatus.S) :
    chaseEscapeClockPath T A 0 c t u ≠ ChaseEscapeStatus.S := by
  rw [source_ne_s_iff hc] at hs ⊢
  exact ⟨hs.1, hs.2.trans (by exact_mod_cast hst)⟩

private theorem source_r_permanent {A : Finset Address} (c : Address → ℝ × ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (u : Address)
    (hs : chaseEscapeClockPath T A 0 c s u = ChaseEscapeStatus.R) :
    chaseEscapeClockPath T A 0 c t u = ChaseEscapeStatus.R := by
  have hsurv : chaseEscapeSurvives T A 0 c u := by
    by_contra h
    simp [chaseEscapeClockPath, h] at hs
  have hneg : ¬(s : ℝ) < chaseEscapeRecoveryTime 0 c u := by
    intro h
    by_cases hI : chaseEscapeInfectionTime A c u ≤ (s : ℝ) <;>
      simp [chaseEscapeClockPath, hsurv, h, hI] at hs
  have ht : ¬(t : ℝ) < chaseEscapeRecoveryTime 0 c u := by
    exact fun h => hneg (lt_of_le_of_lt (by exact_mod_cast hst) h)
  simp [chaseEscapeClockPath, hsurv, ht]

private theorem source_initial {A : Finset Address}
    (hA : IsChaseEscapeInitialConfiguration T A) {c : Address → ℝ × ℝ}
    (hc : PositiveClocks c) {u : Address} (hu : Present T u) :
    chaseEscapeClockPath T A 0 c 0 u =
      chaseEscapeInitialConfig T A u := by
  simp only [chaseEscapeInitialConfig, hu, ↓reduceIte]
  by_cases huA : u ∈ A
  · rw [ite_eq_left huA]
    have hs : chaseEscapeSurvives T A 0 c u := survives_initial (c := c) hA huA hu
    have hI := infectionTime_mem A c huA
    have hR := recoveryTime_pos hc u
    simp [chaseEscapeClockPath, hs, hI, hR]
  · rw [ite_eq_right huA]
    have hI := infectionTime_pos_of_not_mem A hA.1 hc huA
    have hR := recoveryTime_pos hc u
    have hIneg : ¬chaseEscapeInfectionTime A c u ≤ 0 := not_le_of_gt hI
    simp [chaseEscapeClockPath, hIneg, hR]


private theorem source_i_iff {A : Finset Address} {c : Address → ℝ × ℝ}
    (t : ℝ≥0) (u : Address) : chaseEscapeClockPath T A 0 c t u = ChaseEscapeStatus.I ↔
      chaseEscapeSurvives T A 0 c u ∧ chaseEscapeInfectionTime A c u ≤ (t : ℝ) ∧
        (t : ℝ) < chaseEscapeRecoveryTime 0 c u := by
  by_cases hs : chaseEscapeSurvives T A 0 c u <;>
    by_cases ht : (t : ℝ) < chaseEscapeRecoveryTime 0 c u <;>
      by_cases hI : chaseEscapeInfectionTime A c u ≤ (t : ℝ) <;>
        simp [chaseEscapeClockPath, hs, ht, hI]

private theorem source_r_iff {A : Finset Address} {c : Address → ℝ × ℝ}
    (t : ℝ≥0) (u : Address) :
    chaseEscapeClockPath T A 0 c t u = ChaseEscapeStatus.R ↔
      chaseEscapeSurvives T A 0 c u ∧ chaseEscapeRecoveryTime 0 c u ≤ (t : ℝ) := by
  constructor
  · intro h
    have hs : chaseEscapeSurvives T A 0 c u := by
      by_contra hn
      simp [chaseEscapeClockPath, hn] at h
    refine ⟨hs, not_lt.mp ?_⟩
    intro ht
    by_cases hI : chaseEscapeInfectionTime A c u ≤ (t : ℝ) <;>
      simp [chaseEscapeClockPath, hs, ht, hI] at h
  · rintro ⟨hs, ht⟩
    have hRt : ¬(t : ℝ) < chaseEscapeRecoveryTime 0 c u := not_lt_of_ge ht
    simp [chaseEscapeClockPath, hs, hRt]

private theorem source_s_iff {A : Finset Address} {c : Address → ℝ × ℝ}
    (hc : PositiveClocks c) (t : ℝ≥0) (u : Address) :
    chaseEscapeClockPath T A 0 c t u = ChaseEscapeStatus.S ↔
      ¬chaseEscapeSurvives T A 0 c u ∨ (t : ℝ) < chaseEscapeInfectionTime A c u := by
  by_cases hs : chaseEscapeSurvives T A 0 c u
  · by_cases hI : chaseEscapeInfectionTime A c u ≤ (t : ℝ)
    · have hne : chaseEscapeClockPath T A 0 c t u ≠ ChaseEscapeStatus.S :=
        (source_ne_s_iff hc t u).mpr ⟨hs, hI⟩
      simp [hne, hs, hI]
    · have hpath : chaseEscapeClockPath T A 0 c t u = ChaseEscapeStatus.S := by
        by_cases ht : (t : ℝ) < chaseEscapeRecoveryTime 0 c u
        · simp [chaseEscapeClockPath, hs, ht, hI]
        · exact (hI ((infection_le_recovery_of_survives hc hs).trans (not_lt.mp ht))).elim
      simp [hpath, lt_of_not_ge hI]
  · have hpath : chaseEscapeClockPath T A 0 c t u = ChaseEscapeStatus.S := by
      simp [chaseEscapeClockPath, hs]
    simp [hpath, hs]

private theorem source_not_mem_of_S {A : Finset Address}
    (hA : IsChaseEscapeInitialConfiguration T A) {c : Address → ℝ × ℝ}
    (hc : PositiveClocks c) {t : ℝ≥0} {u : Address} (hu : Present T u)
    (hs : chaseEscapeClockPath T A 0 c t u = ChaseEscapeStatus.S) : u ∉ A := by
  intro huA
  have h0 : chaseEscapeClockPath T A 0 c 0 u = ChaseEscapeStatus.I := by
    rw [source_initial hA hc hu]
    simp [chaseEscapeInitialConfig, hu, huA]
  have hne : chaseEscapeClockPath T A 0 c 0 u ≠ ChaseEscapeStatus.S := by
    rw [h0]
    decide
  exact (by simpa [hs] using source_mono_nonS (T := T) hc (show 0 ≤ t from bot_le) u hne)

private theorem infectionTime_parent_le {A : Finset Address} {c : Address → ℝ × ℝ}
    (hA : ∀ u ∈ A, u.dropLast ∈ A) (hc : PositiveClocks c)
    (u : Address) (j : ℕ) : chaseEscapeInfectionTime A c u ≤
      chaseEscapeInfectionTime A c (u ++ [j]) := by
  rw [infectionTime_append]
  split_ifs with h
  · have huA : u ∈ A := by
      have hp := hA (u ++ [j]) h
      simpa using hp
    rw [infectionTime_mem A c huA]
  · exact le_add_of_nonneg_right (hc _).2.le

private theorem source_parent_nonS {A : Finset Address} {c : Address → ℝ × ℝ}
    (hA : IsChaseEscapeInitialConfiguration T A) (hc : PositiveClocks c)
    {t : ℝ≥0} {u : Address} {j : ℕ}
    (hs : chaseEscapeClockPath T A 0 c t (u ++ [j]) ≠ ChaseEscapeStatus.S) :
    chaseEscapeClockPath T A 0 c t u ≠ ChaseEscapeStatus.S := by
  rw [source_ne_s_iff hc] at hs ⊢
  refine ⟨by simpa using ChaseEscapeCTMCAuxRecovery.survives_dropLast hs.1, ?_⟩
  exact (infectionTime_parent_le hA.2.2 hc u j).trans hs.2

private theorem gate_append {A : Finset Address} (c : Address → ℝ × ℝ)
    (u : Address) (j : ℕ) (h : chaseEscapeSurvives T A 0 c (u ++ [j]))
    (huA : u ++ [j] ∉ A) :
    chaseEscapeInfectionTime A c (u ++ [j]) ≤ chaseEscapeRecoveryTime 0 c u := by
  have hg := h.2 (u ++ [j]).length (by simp)
  simp only [List.take_length] at hg
  have hg' : chaseEscapeInfectionTime A c (u ++ [j]) ≤
      ∑ k : Fin (u ++ [j]).length, (c ((u ++ [j]).take k.1)).1 := by
    simpa using hg.resolve_left huA
  have hsum : (∑ k : Fin (u ++ [j]).length, (c ((u ++ [j]).take k.1)).1) =
      chaseEscapeRecoveryTime 0 c u := by
    rw [show (u ++ [j]).length = u.length + 1 by simp]
    exact recoveryTime_prefix_sum c u j
  rwa [hsum] at hg'


private def StrictWinners {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c₀ : ChaseEscapeFiniteConfig U) (ξ : ChaseEscapeClockLabel U → ℝ) : Prop :=
  ∀ n : ℕ, ((chaseEscapeClockSpec lam hlam U).active
      (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).2).Nonempty →
    ∃ w : ChaseEscapeClockLabel U,
      w ∈ (chaseEscapeClockSpec lam hlam U).active
        (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).2 ∧
      ∀ j : ChaseEscapeClockLabel U,
        j ∈ (chaseEscapeClockSpec lam hlam U).active
          (competingClockTrajectory (chaseEscapeClockSpec lam hlam U) c₀ ξ n).2 →
        j ≠ w → competingClockResidual (chaseEscapeClockSpec lam hlam U) c₀ ξ n w <
          competingClockResidual (chaseEscapeClockSpec lam hlam U) c₀ ξ n j

private def GoodTrajectory {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c₀ : ChaseEscapeFiniteConfig U) (ξ : ChaseEscapeClockLabel U → ℝ) : Prop :=
  (∀ l, 0 < ξ l) ∧ StrictWinners (lam := lam) (hlam := hlam) c₀ ξ

private theorem ae_goodTrajectory {lam : ℝ} {hlam : 0 < lam}
    {A U : Finset Address} (T : Tree) :
    ∀ᵐ ξ ∂competingClockSourceLaw (chaseEscapeClockSpec lam hlam U),
      GoodTrajectory (lam := lam) (hlam := hlam)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ := by
  let S := chaseEscapeClockSpec lam hlam U
  let c₀ := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let _ : ∀ l : ChaseEscapeClockLabel U,
      IsProbabilityMeasure (expMeasure (S.rate l)) := fun l =>
    isProbabilityMeasure_expMeasure (S.rate_pos l)
  have hpos : ∀ᵐ ξ ∂competingClockSourceLaw S, ∀ l, 0 < ξ l := by
    refine ae_forall_pos_of_exponential _
      (fun (l : ChaseEscapeClockLabel U) (ξ : ChaseEscapeClockLabel U → ℝ) => ξ l)
      S.rate (fun l => measurable_pi_apply l) ?_
    intro l
    exact (measurePreserving_eval (μ := fun l => expMeasure (S.rate l)) l).map_eq
  have hwin : ∀ n : ℕ, ∀ᵐ ξ ∂competingClockSourceLaw S,
      ((chaseEscapeClockSpec lam hlam U).active
        (competingClockTrajectory S c₀ ξ n).2).Nonempty →
        ∃ w : ChaseEscapeClockLabel U,
          w ∈ (chaseEscapeClockSpec lam hlam U).active
            (competingClockTrajectory S c₀ ξ n).2 ∧
          ∀ j, j ∈ (chaseEscapeClockSpec lam hlam U).active
            (competingClockTrajectory S c₀ ξ n).2 →
            j ≠ w → competingClockResidual S c₀ ξ n w <
              competingClockResidual S c₀ ξ n j := by
    intro n
    filter_upwards [ae_competingClockPrefix_residual_has_winner S c₀ n
      (competingClockPrefix_compProd_residualLaw S c₀
        (chaseEscapeClockSpec_initial_fresh U c₀) n)] with ξ hξ hne
    exact hξ.resolve_left (not_not_intro hne)
  filter_upwards [hpos, ae_all_iff.mpr hwin] with ξ hξ hwinξ
  change (∀ l, 0 < ξ l) ∧ StrictWinners (lam := lam) (hlam := hlam) c₀ ξ
  exact ⟨hξ, hwinξ⟩

private def sourceEvent (A : Finset Address) (c : Address → ℝ × ℝ) {U : Finset Address}
    (l : ChaseEscapeClockLabel U) : ℝ :=
  match l with
  | .inl u => chaseEscapeInfectionTime A c u.1
  | .inr u => chaseEscapeRecoveryTime 0 c u.1

private def sourceClock (c : Address → ℝ × ℝ) {U : Finset Address}
    (l : ChaseEscapeClockLabel U) : ℝ :=
  match l with
  | .inl u => (c u.1).2
  | .inr u => (c u.1).1

private theorem sourceClock_pos {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {U : Finset Address} (l : ChaseEscapeClockLabel U) : 0 < sourceClock c l := by
  cases l with
  | inl u => exact (hc u.1).2
  | inr u => exact (hc u.1).1

private theorem initial_active_clock {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    {c : Address → ℝ × ℝ}
    (l : ChaseEscapeClockLabel U)
    (hl : l ∈ (chaseEscapeClockSpec lam hlam U).active
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A))) :
    sourceClock c l = sourceEvent A c l := by
  cases l with
  | inl u =>
      rw [active_inl_iff] at hl
      have huS := hl.1
      rw [initial_apply T hU] at huS
      have huA : u.1 ∉ A := by simpa using huS
      obtain ⟨p, hp, hpc⟩ := hl.2
      rw [initial_apply T hU] at hpc
      have hpA : p.1 ∈ A := by simpa using hpc
      obtain ⟨v, j, huv⟩ : ∃ v j, u.1 = v ++ [j] := by
        have hnil : u.1 ≠ [] := by
          intro hnil
          rw [hnil] at huA
          exact huA hA.1
        exact ⟨u.1.dropLast, u.1.getLast hnil, (List.dropLast_append_getLast hnil).symm⟩
      have hpv : p.1 = v := by simpa [IsFiniteParent, huv] using hp
      have hvA : v ∈ A := by simpa [hpv] using hpA
      change (c u.1).2 = chaseEscapeInfectionTime A c u.1
      have hnot : v ++ [j] ∉ A := by simpa [← huv] using huA
      rw [huv, infectionTime_append, ite_eq_right hnot, infectionTime_mem A c hvA]
      simp
  | inr u =>
      rw [active_inr_iff] at hl
      have huI := hl.1
      rw [initial_apply T hU] at huI
      have huA : u.1 ∈ A := by simpa using huI
      rcases hl.2 with hnil | ⟨p, hp, hpc⟩
      · have hu : u = ⟨[], hU.1⟩ := Subtype.ext hnil
        subst u
        simp [sourceClock, sourceEvent, chaseEscapeRecoveryTime]
      · rw [initial_apply T hU] at hpc
        have : ¬ (if p.1 ∈ A then ChaseEscapeStatus.I else ChaseEscapeStatus.S) =
            ChaseEscapeStatus.R := by split_ifs <;> decide
        exact (this hpc).elim


private theorem source_eq_of_before_active {lam : ℝ} {hlam : 0 < lam}
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) {c₀ : ChaseEscapeFiniteConfig U}
    (hord : OrderedConfig U c₀) {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hstate : ∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 = c₀ u)
    (hnext : ∀ l ∈ (chaseEscapeClockSpec lam hlam U).active c₀,
      (t : ℝ) < sourceEvent A c l) :
    ∀ (u : Address) (hu : u ∈ U), chaseEscapeClockPath T A 0 c t u = c₀ ⟨u, hu⟩ := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
      intro hu
      let q : ↥U := ⟨[], hu⟩
      have hcur : chaseEscapeClockPath T A 0 c s [] = c₀ q := hstate q
      cases hq : c₀ q with
      | S =>
          have hroot : chaseEscapeClockPath T A 0 c 0 [] = ChaseEscapeStatus.I := by
            rw [source_initial hA hc (hU.2.1 [] hu)]
            simp [chaseEscapeInitialConfig, hU.2.1 [] hu, hA.1]
          have hn0 : chaseEscapeClockPath T A 0 c 0 [] ≠ ChaseEscapeStatus.S := by
            rw [hroot]
            decide
          have hnS := source_mono_nonS (T := T) hc (show 0 ≤ s from bot_le) [] hn0
          rw [hcur, hq] at hnS
          exact (hnS rfl).elim
      | I =>
          cases ht : chaseEscapeClockPath T A 0 c t [] with
          | S =>
              have hnS : chaseEscapeClockPath T A 0 c s [] ≠ ChaseEscapeStatus.S := by
                rw [hcur, hq]
                decide
              exact (source_mono_nonS (T := T) hc hst [] hnS ht).elim
          | I => rfl
          | R =>
              have hR := (source_r_iff t []).mp ht
              have ha : Sum.inr q ∈ (chaseEscapeClockSpec lam hlam U).active c₀ :=
                (active_inr_iff c₀ q).mpr ⟨hq, Or.inl rfl⟩
              exact (by
                have hn := hnext (Sum.inr q) ha
                exact (not_lt_of_ge hR.2 hn).elim)
      | R =>
          apply source_r_permanent c hst []
          rw [hcur, hq]
  | append_singleton v j ih =>
      intro hu
      have hvU : v ∈ U := by
        have hp := hU.2.2 (v ++ [j]) hu
        simpa using hp
      let p : ↥U := ⟨v, hvU⟩
      let q : ↥U := ⟨v ++ [j], hu⟩
      have hcur : chaseEscapeClockPath T A 0 c s (v ++ [j]) = c₀ q := hstate q
      have hpcur : chaseEscapeClockPath T A 0 c s v = c₀ p := hstate p
      have hnonnil : (q : Address) ≠ [] := by simp [q]
      cases hq : c₀ q with
      | S =>
          have hcurS : chaseEscapeClockPath T A 0 c s (v ++ [j]) = ChaseEscapeStatus.S := by
            rw [hcur, hq]
          have hnotA : v ++ [j] ∉ A :=
            source_not_mem_of_S hA hc (hU.2.1 _ hu) hcurS
          cases ht : chaseEscapeClockPath T A 0 c t (v ++ [j]) with
          | S => rfl
          | I | R =>
              have hnS : chaseEscapeClockPath T A 0 c t (v ++ [j]) ≠
                  ChaseEscapeStatus.S := by rw [ht]; decide
              have hpTime := (source_ne_s_iff hc t (v ++ [j])).mp hnS
              have hsI : (s : ℝ) < chaseEscapeInfectionTime A c (v ++ [j]) := by
                by_contra hn
                have hle : chaseEscapeInfectionTime A c (v ++ [j]) ≤ (s : ℝ) :=
                  le_of_not_gt hn
                have hn0 := (source_ne_s_iff hc s (v ++ [j])).mpr ⟨hpTime.1, hle⟩
                exact hn0 hcurS
              have hpNonS := source_parent_nonS (T := T) hA hc hnS
              cases hp : c₀ p with
              | S =>
                  have hi := ih hvU
                  rw [hp] at hi
                  exact (hpNonS hi).elim
              | I =>
                  have ha : Sum.inl q ∈ (chaseEscapeClockSpec lam hlam U).active c₀ :=
                    (active_inl_iff c₀ q).mpr ⟨hq, p, by simp [IsFiniteParent, p, q], hp⟩
                  have hn := hnext (Sum.inl q) ha
                  exact (not_lt_of_ge hpTime.2 hn).elim
              | R =>
                  have hpR0 : chaseEscapeClockPath T A 0 c s v = ChaseEscapeStatus.R := by
                    rw [hpcur, hp]
                  have hpR : chaseEscapeRecoveryTime 0 c v ≤ (s : ℝ) :=
                    ((source_r_iff s v).mp hpR0).2
                  have hgate := gate_append c v j hpTime.1 hnotA
                  linarith
      | I =>
          have hcurNe : chaseEscapeClockPath T A 0 c s (v ++ [j]) ≠
              ChaseEscapeStatus.S := by rw [hcur, hq]; decide
          cases ht : chaseEscapeClockPath T A 0 c t (v ++ [j]) with
          | S => exact (source_mono_nonS (T := T) hc hst _ hcurNe ht).elim
          | I => rfl
          | R =>
              have hR := (source_r_iff t (v ++ [j])).mp ht
              obtain ⟨p', hp', hpNe⟩ := (hord q hnonnil).1.resolve_left (by rw [hq]; decide)
              have hpp : p' = p := Subtype.ext (by simpa [IsFiniteParent, p, q] using hp')
              have hpNe' : c₀ p ≠ ChaseEscapeStatus.S := by simpa [hpp] using hpNe
              cases hp : c₀ p with
              | S => exact (hpNe' hp).elim
              | I =>
                  have hi := ih hvU
                  rw [hp] at hi
                  have hpI := (source_i_iff t v).mp hi
                  rw [recoveryTime_append] at hR
                  have hclock := (hc (v ++ [j])).1
                  linarith
              | R =>
                  have ha : Sum.inr q ∈ (chaseEscapeClockSpec lam hlam U).active c₀ :=
                    (active_inr_iff c₀ q).mpr ⟨hq, Or.inr ⟨p,
                      by simp [IsFiniteParent, p, q], hp⟩⟩
                  have hn := hnext (Sum.inr q) ha
                  exact (not_lt_of_ge hR.2 hn).elim
      | R =>
          apply source_r_permanent c hst (v ++ [j])
          rw [hcur, hq]


private theorem survives_append_of_parent {A : Finset Address} (c : Address → ℝ × ℝ)
    (u : Address) (j : ℕ) (hp : chaseEscapeSurvives T A 0 c u)
    (hP : Present T (u ++ [j]))
    (hgate : u ++ [j] ∈ A ∨ chaseEscapeInfectionTime A c (u ++ [j]) ≤
      chaseEscapeRecoveryTime 0 c u) : chaseEscapeSurvives T A 0 c (u ++ [j]) := by
  refine ⟨hP, fun k hk => ?_⟩
  by_cases hkEq : k = (u ++ [j]).length
  · subst k
    rw [List.take_length]
    unfold chaseEscapeSurvivalGate
    have hsum : (∑ k : Fin (u ++ [j]).length, (c ((u ++ [j]).take k.1)).1) =
        chaseEscapeRecoveryTime 0 c u := by
      rw [show (u ++ [j]).length = u.length + 1 by simp]
      exact recoveryTime_prefix_sum c u j
    rw [hsum]
    simpa using hgate
  · have hkl : k < (u ++ [j]).length + 1 := Finset.mem_range.mp hk
    have hku : k ≤ u.length := by
      have hklt : k < (u ++ [j]).length :=
        lt_of_le_of_ne (Nat.le_of_lt_succ hkl) hkEq
      have hklt' : k < u.length + 1 := by simpa using hklt
      omega
    have htake : (u ++ [j]).take k = u.take k := List.take_append_of_le_length hku
    rw [htake]
    exact hp.2 k (Finset.mem_range.mpr (by simp; omega))


private def activeVertex {U : Finset Address} (l : ChaseEscapeClockLabel U) : ↥U :=
  match l with
  | .inl u => u
  | .inr u => u

private theorem next_eq_of_vertex_ne {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ChaseEscapeClockLabel U) (q : ↥U)
    (hq : q ≠ activeVertex w) :
    (chaseEscapeClockSpec lam hlam U).next c w q = c q := by
  cases w with
  | inl w =>
      change Function.update c w .I q = c q
      exact Function.update_of_ne hq _ _
  | inr w =>
      change Function.update c w .R q = c q
      exact Function.update_of_ne hq _ _

private theorem winner_eq_inl {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    {c : ChaseEscapeFiniteConfig U} {w : ChaseEscapeClockLabel U}
    (hw : w ∈ (chaseEscapeClockSpec lam hlam U).active c) {p : ↥U}
    (hpw : p = activeVertex w) (hp : c p = .S) : w = .inl p := by
  cases w with
  | inl q =>
      change p = q at hpw
      cases hpw
      rfl
  | inr q =>
      change p = q at hpw
      cases hpw
      have hi := ((active_inr_iff c p).mp hw).1
      rw [hp] at hi
      exfalso
      exact (by decide : ChaseEscapeStatus.S ≠ ChaseEscapeStatus.I) hi

private theorem winner_eq_inr {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    {c : ChaseEscapeFiniteConfig U} {w : ChaseEscapeClockLabel U}
    (hw : w ∈ (chaseEscapeClockSpec lam hlam U).active c) {p : ↥U}
    (hpw : p = activeVertex w) (hp : c p = .I) : w = .inr p := by
  cases w with
  | inl q =>
      change p = q at hpw
      cases hpw
      have hs := ((active_inl_iff c p).mp hw).1
      rw [hp] at hs
      exfalso
      exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.S) hs
  | inr q =>
      change p = q at hpw
      cases hpw
      rfl

private theorem recoveryTime_ge_of_source_state {lam : ℝ} {hlam : 0 < lam}
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) {c₀ : ChaseEscapeFiniteConfig U}
    (hord : OrderedConfig U c₀) {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {s t : ℝ≥0}
    (hstate : ∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 = c₀ u)
    (hnext : ∀ l ∈ (chaseEscapeClockSpec lam hlam U).active c₀,
      (t : ℝ) ≤ sourceEvent A c l)
    {u : Address} (hu : u ∈ U) (hui : c₀ ⟨u, hu⟩ = .I) :
    (t : ℝ) ≤ chaseEscapeRecoveryTime 0 c u := by
  have hsI : chaseEscapeClockPath T A 0 c s u = .I := (hstate ⟨u, hu⟩).trans hui
  obtain ⟨hsurv, _, hsrec⟩ := (source_i_iff s u).mp hsI
  by_contra hn
  have hrec : chaseEscapeRecoveryTime 0 c u < (t : ℝ) := lt_of_not_ge hn
  let r : ℝ≥0 := ⟨(chaseEscapeRecoveryTime 0 c u + (t : ℝ)) / 2,
    div_nonneg (add_nonneg (recoveryTime_nonneg hc u) t.coe_nonneg) (by norm_num)⟩
  have hrs : s ≤ r := by
    change (s : ℝ) ≤ (chaseEscapeRecoveryTime 0 c u + (t : ℝ)) / 2
    linarith
  have hrt : (r : ℝ) < (t : ℝ) := by
    change (chaseEscapeRecoveryTime 0 c u + (t : ℝ)) / 2 < (t : ℝ)
    linarith
  have hbefore := source_eq_of_before_active T hA hU hord hc hrs hstate
    (fun l hl => hrt.trans_le (hnext l hl)) u hu
  have hrR : chaseEscapeClockPath T A 0 c r u = .R :=
    (source_r_iff r u).mpr ⟨hsurv, by
      change chaseEscapeRecoveryTime 0 c u ≤
        (chaseEscapeRecoveryTime 0 c u + (t : ℝ)) / 2
      linarith⟩
  rw [hbefore, hui] at hrR
  exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) hrR

private theorem source_at_winner {lam : ℝ} {hlam : 0 < lam}
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) {c₀ : ChaseEscapeFiniteConfig U}
    (hord : OrderedConfig U c₀) {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {s t : ℝ≥0}
    (hstate : ∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 = c₀ u)
    (hnext : ∀ l ∈ (chaseEscapeClockSpec lam hlam U).active c₀,
      (t : ℝ) ≤ sourceEvent A c l)
    (w : ChaseEscapeClockLabel U)
    (hw : w ∈ (chaseEscapeClockSpec lam hlam U).active c₀)
    (hweq : (t : ℝ) = sourceEvent A c w) :
    chaseEscapeClockPath T A 0 c t (activeVertex w).1 =
      (chaseEscapeClockSpec lam hlam U).next c₀ w (activeVertex w) := by
  cases w with
  | inl q =>
      change chaseEscapeClockPath T A 0 c t q.1 = Function.update c₀ q .I q
      rw [Function.update_self]
      obtain ⟨hqS, p, hp, hpI⟩ := (active_inl_iff c₀ q).mp hw
      have hqnil : q.1 ≠ [] := by
        intro hnil
        have hpq : p = q := Subtype.ext (by simpa [IsFiniteParent, hnil] using hp)
        rw [← hpq, hpI] at hqS
        exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.S) hqS
      obtain ⟨v, j, huv⟩ : ∃ v j, q.1 = v ++ [j] :=
        ⟨q.1.dropLast, q.1.getLast hqnil, (List.dropLast_append_getLast hqnil).symm⟩
      have hpv : p.1 = v := by simpa [IsFiniteParent, huv] using hp
      have hsq : chaseEscapeClockPath T A 0 c s q.1 = .S := (hstate q).trans hqS
      have hsp : chaseEscapeClockPath T A 0 c s p.1 = .I := (hstate p).trans hpI
      have hqA : q.1 ∉ A := source_not_mem_of_S hA hc (hU.2.1 q.1 q.2) hsq
      have hpsurv := ((source_i_iff s p.1).mp hsp).1
      have hprec : (t : ℝ) ≤ chaseEscapeRecoveryTime 0 c p.1 :=
        recoveryTime_ge_of_source_state T hA hU hord hc hstate hnext (u := p.1) p.2 hpI
      have hinf : chaseEscapeInfectionTime A c q.1 = (t : ℝ) := hweq.symm
      have hpqu : p.1 ++ [j] = q.1 := by rw [hpv, ← huv]
      have hinf' : chaseEscapeInfectionTime A c (p.1 ++ [j]) = (t : ℝ) := by
        simpa only [hpqu] using hinf
      have hP : Present T (p.1 ++ [j]) := by
        simpa only [hpqu] using hU.2.1 q.1 q.2
      have hqsurv : chaseEscapeSurvives T A 0 c q.1 := by
        have hs := survives_append_of_parent c p.1 j hpsurv hP
          (Or.inr (hinf'.le.trans hprec))
        simpa only [hpqu] using hs
      have hqrec : (t : ℝ) < chaseEscapeRecoveryTime 0 c q.1 := by
        have hcq : 0 < (c (p.1 ++ [j])).1 := by
          simpa only [hpqu] using (hc q.1).1
        have hr : (t : ℝ) < chaseEscapeRecoveryTime 0 c (p.1 ++ [j]) := by
          rw [recoveryTime_append]
          linarith
        simpa only [hpqu] using hr
      exact (source_i_iff t q.1).mpr ⟨hqsurv, hinf.le, hqrec⟩
  | inr q =>
      change chaseEscapeClockPath T A 0 c t q.1 = Function.update c₀ q .R q
      rw [Function.update_self]
      have hqI := ((active_inr_iff c₀ q).mp hw).1
      have hsq : chaseEscapeClockPath T A 0 c s q.1 = .I := (hstate q).trans hqI
      have hqsurv := ((source_i_iff s q.1).mp hsq).1
      exact (source_r_iff t q.1).mpr ⟨hqsurv, hweq.ge⟩

private theorem source_next_at_winner {lam : ℝ} {hlam : 0 < lam}
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) {c₀ : ChaseEscapeFiniteConfig U}
    (hord : OrderedConfig U c₀) {c : Address → ℝ × ℝ} (hc : PositiveClocks c)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hstate : ∀ u : ↥U, chaseEscapeClockPath T A 0 c s u.1 = c₀ u)
    (hnext : ∀ l ∈ (chaseEscapeClockSpec lam hlam U).active c₀,
      (t : ℝ) ≤ sourceEvent A c l)
    (w : ChaseEscapeClockLabel U)
    (hstrict : ∀ l ∈ (chaseEscapeClockSpec lam hlam U).active c₀,
      l ≠ w → (t : ℝ) < sourceEvent A c l)
    (hw : w ∈ (chaseEscapeClockSpec lam hlam U).active c₀)
    (hweq : (t : ℝ) = sourceEvent A c w)
    (u : Address) (hu : u ∈ U) :
    chaseEscapeClockPath T A 0 c t u =
      (chaseEscapeClockSpec lam hlam U).next c₀ w ⟨u, hu⟩ := by
  by_cases huw : (⟨u, hu⟩ : ↥U) = activeVertex w
  · change chaseEscapeClockPath T A 0 c t (⟨u, hu⟩ : ↥U).1 =
      (chaseEscapeClockSpec lam hlam U).next c₀ w ⟨u, hu⟩
    rw [huw]
    exact source_at_winner T hA hU hord hc hstate hnext w hw hweq
  · rw [next_eq_of_vertex_ne c₀ w ⟨u, hu⟩ huw]
    revert huw
    induction u using List.reverseRecOn with
    | nil =>
        intro huw
        let q : ↥U := ⟨[], hu⟩
        have hcur : chaseEscapeClockPath T A 0 c s [] = c₀ q := hstate q
        cases hq : c₀ q with
        | S =>
            have hroot : chaseEscapeClockPath T A 0 c 0 [] = .I := by
              rw [source_initial hA hc (hU.2.1 [] hu)]
              simp [chaseEscapeInitialConfig, hU.2.1 [] hu, hA.1]
            have hnS := source_mono_nonS (T := T) hc (show 0 ≤ s from bot_le) []
              (by rw [hroot]; decide)
            rw [hcur, hq] at hnS
            exact (hnS rfl).elim
        | I =>
            cases ht : chaseEscapeClockPath T A 0 c t [] with
            | S =>
                have hnS : chaseEscapeClockPath T A 0 c s [] ≠ .S := by
                  rw [hcur, hq]
                  decide
                exact (source_mono_nonS (T := T) hc hst [] hnS ht).elim
            | I => rfl
            | R =>
                have hR := (source_r_iff t []).mp ht
                have ha : Sum.inr q ∈ (chaseEscapeClockSpec lam hlam U).active c₀ :=
                  (active_inr_iff c₀ q).mpr ⟨hq, Or.inl rfl⟩
                have hqw : (Sum.inr q : ChaseEscapeClockLabel U) ≠ w := by
                  intro heq
                  cases heq
                  exact huw rfl
                exact (not_lt_of_ge hR.2 (hstrict _ ha hqw)).elim
        | R => exact source_r_permanent c hst [] (by rw [hcur, hq])
    | append_singleton v j ih =>
        intro huw
        have hvU : v ∈ U := by simpa using hU.2.2 (v ++ [j]) hu
        let p : ↥U := ⟨v, hvU⟩
        let q : ↥U := ⟨v ++ [j], hu⟩
        have hcur : chaseEscapeClockPath T A 0 c s (v ++ [j]) = c₀ q := hstate q
        have hpcur : chaseEscapeClockPath T A 0 c s v = c₀ p := hstate p
        have hnonnil : (q : Address) ≠ [] := by simp [q]
        cases hq : c₀ q with
        | S =>
            have hcurS : chaseEscapeClockPath T A 0 c s (v ++ [j]) = .S := by
              rw [hcur, hq]
            have hnotA : v ++ [j] ∉ A :=
              source_not_mem_of_S hA hc (hU.2.1 _ hu) hcurS
            cases ht : chaseEscapeClockPath T A 0 c t (v ++ [j]) with
            | S => rfl
            | I | R =>
                have hnS : chaseEscapeClockPath T A 0 c t (v ++ [j]) ≠ .S := by
                  rw [ht]
                  decide
                have hpTime := (source_ne_s_iff hc t (v ++ [j])).mp hnS
                have hsI : (s : ℝ) < chaseEscapeInfectionTime A c (v ++ [j]) := by
                  by_contra hn
                  have hle : chaseEscapeInfectionTime A c (v ++ [j]) ≤ (s : ℝ) :=
                    le_of_not_gt hn
                  have hn0 := (source_ne_s_iff hc s (v ++ [j])).mpr ⟨hpTime.1, hle⟩
                  exact hn0 hcurS
                have hpNonS := source_parent_nonS (T := T) hA hc hnS
                cases hp : c₀ p with
                | S =>
                    by_cases hpw : p = activeVertex w
                    · have hwin := winner_eq_inl hw hpw hp
                      rw [hwin] at hweq
                      change (t : ℝ) = chaseEscapeInfectionTime A c v at hweq
                      rw [infectionTime_append, ite_eq_right hnotA] at hpTime
                      have hcq := (hc (v ++ [j])).2
                      linarith
                    · have hi := ih hvU hpw
                      rw [hp] at hi
                      exact (hpNonS hi).elim
                | I =>
                    have ha : Sum.inl q ∈ (chaseEscapeClockSpec lam hlam U).active c₀ :=
                      (active_inl_iff c₀ q).mpr ⟨hq, p,
                        by simp [IsFiniteParent, p, q], hp⟩
                    have hqw : (Sum.inl q : ChaseEscapeClockLabel U) ≠ w := by
                      intro heq
                      cases heq
                      exact huw rfl
                    exact (not_lt_of_ge hpTime.2 (hstrict _ ha hqw)).elim
                | R =>
                    have hpR0 : chaseEscapeClockPath T A 0 c s v = .R := by
                      rw [hpcur, hp]
                    have hpR : chaseEscapeRecoveryTime 0 c v ≤ (s : ℝ) :=
                      ((source_r_iff s v).mp hpR0).2
                    have hgate := gate_append c v j hpTime.1 hnotA
                    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
                    linarith [hpTime.2]
        | I =>
            have hcurNe : chaseEscapeClockPath T A 0 c s (v ++ [j]) ≠ .S := by
              rw [hcur, hq]
              decide
            cases ht : chaseEscapeClockPath T A 0 c t (v ++ [j]) with
            | S => exact (source_mono_nonS (T := T) hc hst _ hcurNe ht).elim
            | I => rfl
            | R =>
                have hR := (source_r_iff t (v ++ [j])).mp ht
                obtain ⟨p', hp', hpNe⟩ := (hord q hnonnil).1.resolve_left
                  (by rw [hq]; decide)
                have hpp : p' = p := Subtype.ext
                  (by simpa [IsFiniteParent, p, q] using hp')
                have hpNe' : c₀ p ≠ .S := by simpa [hpp] using hpNe
                cases hp : c₀ p with
                | S => exact (hpNe' hp).elim
                | I =>
                    rw [recoveryTime_append] at hR
                    have hcq := (hc (v ++ [j])).1
                    by_cases hpw : p = activeVertex w
                    · have hwin := winner_eq_inr hw hpw hp
                      rw [hwin] at hweq
                      change (t : ℝ) = chaseEscapeRecoveryTime 0 c v at hweq
                      linarith
                    · have hi := ih hvU hpw
                      rw [hp] at hi
                      have hpI := (source_i_iff t v).mp hi
                      linarith
                | R =>
                    have ha : Sum.inr q ∈ (chaseEscapeClockSpec lam hlam U).active c₀ :=
                      (active_inr_iff c₀ q).mpr ⟨hq, Or.inr ⟨p,
                        by simp [IsFiniteParent, p, q], hp⟩⟩
                    have hqw : (Sum.inr q : ChaseEscapeClockLabel U) ≠ w := by
                      intro heq
                      cases heq
                      exact huw rfl
                    exact (not_lt_of_ge hR.2 (hstrict _ ha hqw)).elim
        | R => exact source_r_permanent c hst (v ++ [j]) (by rw [hcur, hq])

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSource
