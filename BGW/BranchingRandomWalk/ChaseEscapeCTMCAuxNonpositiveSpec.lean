/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxCoupling
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxCoupling

/-!
# Recovery-only competing clocks

In the nonpositive-rate branch, infection labels never run. Recovery labels and their exponential
laws are inherited from the positive-rate specification with unit infection rate.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveSpec

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxCoupling
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

/-- The finite clock specification with every infection clock disabled. -/
private def recoveryClockSpec (U : Finset Address) :
    CompetingClockSpec (ChaseEscapeFiniteConfig U) (ChaseEscapeClockLabel U) where
  rate _ := 1
  rate_pos _ := zero_lt_one
  active c := Finset.univ.filter fun l =>
    match l with
    | .inl _ => False
    | .inr u => c u = .I ∧ (u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R)
  next c l :=
    match l with
    | .inl u => Function.update c u .I
    | .inr u => Function.update c u .R

private theorem recovery_active_inl {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    (u : ↥U) : Sum.inl u ∉ (recoveryClockSpec U).active c := by
  simp [recoveryClockSpec]

private theorem recovery_active_inr_iff {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    (u : ↥U) : Sum.inr u ∈ (recoveryClockSpec U).active c ↔
    c u = .I ∧ (u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R) := by
  simp [recoveryClockSpec]

private theorem recovery_active_subset {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) : (recoveryClockSpec U).active c ⊆
      (chaseEscapeClockSpec 1 zero_lt_one U).active c := by
  intro l hl
  cases l with
  | inl u => exact (recovery_active_inl c u hl).elim
  | inr u =>
      rw [recovery_active_inr_iff] at hl
      exact (active_inr_iff c u).mpr hl

private theorem recovery_next_inr {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    (u : ↥U) : (recoveryClockSpec U).next c (.inr u) = Function.update c u .R := rfl

private theorem recovery_ordered_next {U : Finset Address} {c : ChaseEscapeFiniteConfig U}
    (hc : OrderedConfig U c) (w : ↥((recoveryClockSpec U).active c)) :
    OrderedConfig U ((recoveryClockSpec U).next c w) := by
  let w' : ↥((chaseEscapeClockSpec 1 zero_lt_one U).active c) :=
    ⟨w.1, recovery_active_subset c w.2⟩
  have heq : (recoveryClockSpec U).next c w =
      (chaseEscapeClockSpec 1 zero_lt_one U).next c w' := by
    cases w.1 <;> rfl
  rw [heq]
  exact ordered_next hc w'

/-- The used-set invariant for the recovery-only specification. -/
private def RecoveryFreshInvariant (U : Finset Address) (c : ChaseEscapeFiniteConfig U)
    (used : Finset (ChaseEscapeClockLabel U)) : Prop :=
  ∀ u : ↥U, Sum.inr u ∈ used → c u ≠ .S ∧
    (c u = .R ∨ u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R)

private theorem recovery_freshInvariant_initial {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) :
    RecoveryFreshInvariant U c ((recoveryClockSpec U).active c) := by
  intro u hu
  rw [recovery_active_inr_iff] at hu
  exact ⟨by simp [hu.1], Or.inr hu.2⟩

private theorem recovery_next_ne_s {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    (w : ChaseEscapeClockLabel U) (u : ↥U) (hu : c u ≠ .S) :
    (recoveryClockSpec U).next c w u ≠ .S := by
  cases w with
  | inl w =>
      by_cases h : w = u
      · subst w; simp [recoveryClockSpec]
      · simp [recoveryClockSpec, Function.update, Ne.symm h, hu]
  | inr w =>
      by_cases h : w = u
      · subst w; simp [recoveryClockSpec]
      · simp [recoveryClockSpec, Function.update, Ne.symm h, hu]

private theorem recovery_next_eq_r {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    (w : ChaseEscapeClockLabel U) (u : ↥U) (hw : w ∈ (recoveryClockSpec U).active c)
    (hu : c u = .R) : (recoveryClockSpec U).next c w u = .R := by
  cases w with
  | inl w => exact (recovery_active_inl c w hw).elim
  | inr w =>
      by_cases h : w = u
      · subst w; simp [recoveryClockSpec]
      · simp [recoveryClockSpec, Function.update, Ne.symm h, hu]

private theorem recovery_freshInvariant_next {U : Finset Address}
    {c : ChaseEscapeFiniteConfig U} {used : Finset (ChaseEscapeClockLabel U)}
    (h : RecoveryFreshInvariant U c used) (w : ↥((recoveryClockSpec U).active c)) :
    RecoveryFreshInvariant U ((recoveryClockSpec U).next c w)
      (used ∪ (recoveryClockSpec U).active ((recoveryClockSpec U).next c w)) := by
  classical
  let c' := (recoveryClockSpec U).next c w
  intro u hu
  rw [Finset.mem_union] at hu
  rcases hu with hu | hu
  · obtain ⟨hus, huR⟩ := h u hu
    refine ⟨recovery_next_ne_s c w u hus, ?_⟩
    rcases huR with huR | huR | ⟨p, hp, hpc⟩
    · exact Or.inl (recovery_next_eq_r c w u w.2 huR)
    · exact Or.inr (Or.inl huR)
    · exact Or.inr (Or.inr ⟨p, hp, recovery_next_eq_r c w p w.2 hpc⟩)
  · have ha : c' u = .I ∧ (u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c' p = .R) := by
      simpa [c', recovery_active_inr_iff] using hu
    exact ⟨by change c' u ≠ .S; rw [ha.1]; decide, Or.inr ha.2⟩

private theorem recovery_next_w_not_active {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ChaseEscapeClockLabel U)
    (hw : w ∈ (recoveryClockSpec U).active c) :
    w ∉ (recoveryClockSpec U).active ((recoveryClockSpec U).next c w) := by
  cases w with
  | inl u => exact recovery_active_inl _ _
  | inr u =>
      have h := (recovery_active_inr_iff c u).mp hw
      simp [recoveryClockSpec]

private theorem recoveryClockSpec_fresh {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (h : RecoveryFreshInvariant U c
      ((recoveryClockSpec U).active c)) : (recoveryClockSpec U).Fresh c := by
  classical
  apply (recoveryClockSpec U).fresh_of_invariant c (RecoveryFreshInvariant U)
  · exact h
  · intro c used hc w
    exact recovery_freshInvariant_next hc w
  · intro c used hc w l hl
    by_cases hlc : l ∈ (recoveryClockSpec U).active c
    · have hlw : l ≠ w := by
        intro heq
        subst l
        exact recovery_next_w_not_active c w w.2 hl
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlw, hlc⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_compl.mpr
      intro hu
      rw [Finset.mem_union] at hu
      rcases hu with hu | hu
      · cases l with
        | inl u => exact (recovery_active_inl _ _ hl).elim
        | inr u =>
            have hn := (recovery_active_inr_iff _ u).mp hl
            obtain ⟨hu0, huR⟩ := hc u hu
            have hui : c u = .I := by
              cases hval : c u with
              | S => exact (hu0 hval).elim
              | I => rfl
              | R =>
                  exfalso
                  have hnext := recovery_next_eq_r c w u w.2 hval
                  rw [hnext] at hn
                  exact (by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hn.1
            have hro : u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R := by
              rcases huR with huR | huR | hparent
              · exfalso
                rw [hui] at huR
                exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) huR
              · exact Or.inl huR
              · obtain ⟨p, hp, hpc⟩ := hparent
                exact Or.inr ⟨p, hp, hpc⟩
            apply hlc
            exact (recovery_active_inr_iff c u).mpr ⟨hui, hro⟩
      · exact (hlc hu).elim

private theorem recoveryClockSpec_initial_fresh (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : (recoveryClockSpec U).Fresh c :=
  recoveryClockSpec_fresh c (recovery_freshInvariant_initial c)

private theorem recovery_orderedTrajectory {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ) :
    OrderedConfig U ((competingClockTrajectory (recoveryClockSpec U)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ n).2) := by
  let S := recoveryClockSpec U
  let c₀ := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  have hm : ∀ n : ℕ, OrderedConfig U (competingClockMemory S c₀ ξ n).state := by
    intro n
    induction n with
    | zero => exact ordered_initial T hA hU
    | succ n ih =>
        change OrderedConfig U (competingClockStep S (competingClockMemory S c₀ ξ n)).2.state
        unfold competingClockStep
        split_ifs with hactive
        · exact recovery_ordered_next ih (competingClockWinner hactive
            (fun l => (competingClockMemory S c₀ ξ n).clocks l))
        · exact ih
  change OrderedConfig U (competingClockTrajectory S c₀ ξ n).2
  rw [competingClockTrajectory_snd]
  exact hm n

private def RecoveryStrictWinners {U : Finset Address} (c₀ : ChaseEscapeFiniteConfig U)
    (ξ : ChaseEscapeClockLabel U → ℝ) : Prop :=
  ∀ n : ℕ, ((recoveryClockSpec U).active
    (competingClockTrajectory (recoveryClockSpec U) c₀ ξ n).2).Nonempty →
    ∃ w : ChaseEscapeClockLabel U, w ∈ (recoveryClockSpec U).active
      (competingClockTrajectory (recoveryClockSpec U) c₀ ξ n).2 ∧
      ∀ j : ChaseEscapeClockLabel U, j ∈ (recoveryClockSpec U).active
        (competingClockTrajectory (recoveryClockSpec U) c₀ ξ n).2 → j ≠ w →
        competingClockResidual (recoveryClockSpec U) c₀ ξ n w <
          competingClockResidual (recoveryClockSpec U) c₀ ξ n j

private def RecoveryGoodTrajectory {U : Finset Address} (c₀ : ChaseEscapeFiniteConfig U)
    (ξ : ChaseEscapeClockLabel U → ℝ) : Prop :=
  (∀ l, 0 < ξ l) ∧ RecoveryStrictWinners c₀ ξ

private theorem ae_recoveryGoodTrajectory {A U : Finset Address} (T : Tree) :
    ∀ᵐ ξ ∂competingClockSourceLaw (recoveryClockSpec U),
      RecoveryGoodTrajectory (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ := by
  let S := recoveryClockSpec U
  let c₀ := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  let _ : ∀ l : ChaseEscapeClockLabel U, IsProbabilityMeasure (expMeasure (S.rate l)) :=
    fun l => isProbabilityMeasure_expMeasure (S.rate_pos l)
  have hpos : ∀ᵐ ξ ∂competingClockSourceLaw S, ∀ l, 0 < ξ l := by
    refine ae_forall_pos_of_exponential _ (fun (l : ChaseEscapeClockLabel U)
      (ξ : ChaseEscapeClockLabel U → ℝ) => ξ l) S.rate
      (fun l => measurable_pi_apply l) ?_
    intro l
    exact (measurePreserving_eval (μ := fun l => expMeasure (S.rate l)) l).map_eq
  have hwin : ∀ n : ℕ, ∀ᵐ ξ ∂competingClockSourceLaw S,
      (S.active (competingClockTrajectory S c₀ ξ n).2).Nonempty →
      ∃ w : ChaseEscapeClockLabel U, w ∈ S.active (competingClockTrajectory S c₀ ξ n).2 ∧
        ∀ j, j ∈ S.active (competingClockTrajectory S c₀ ξ n).2 → j ≠ w →
          competingClockResidual S c₀ ξ n w < competingClockResidual S c₀ ξ n j := by
    intro n
    filter_upwards [ae_competingClockPrefix_residual_has_winner S c₀ n
      (competingClockPrefix_compProd_residualLaw S c₀
        (recoveryClockSpec_initial_fresh U c₀) n)] with ξ hξ hne
    exact hξ.resolve_left (not_not_intro hne)
  filter_upwards [hpos, ae_all_iff.mpr hwin] with ξ hξ hwinξ
  exact ⟨hξ, hwinξ⟩

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxNonpositiveSpec
