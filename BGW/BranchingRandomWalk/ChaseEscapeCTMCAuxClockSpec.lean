/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFoundation
public import BGW.Probability.CompetingClocks
import all BGW.Probability.CompetingClocksAuxCore
public import Mathlib.Data.List.Lex

/-!
# Finite competing-clock specification for chase--escape

The graphical representation uses one infection clock and one recovery clock at each vertex of a
finite rooted subtree. Only an infected parent can start an infection clock, and only a recovered
parent (or the external parent of the root) can start a recovery clock. On reachable states these
are exactly the public neighbour rates.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxClockSpec

open Filter MeasureTheory ProbabilityTheory
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open scoped BigOperators Classical ENNReal NNReal Topology

/-- Infection and recovery labels on a finite vertex set. -/
private abbrev ChaseEscapeClockLabel (U : Finset Address) := ↥U ⊕ ↥U

@[instance_reducible]
private noncomputable def chaseEscapeClockLabelLinearOrder (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := by
  let code : ChaseEscapeClockLabel U → Bool ×ₗ Address := fun l =>
    match l with
    | .inl u => toLex (false, u.1)
    | .inr u => toLex (true, u.1)
  apply LinearOrder.lift' code
  intro a b hab
  have hbool := congrArg (fun z : Bool ×ₗ Address => (ofLex z).1) hab
  have haddr := congrArg (fun z : Bool ×ₗ Address => (ofLex z).2) hab
  cases a with
  | inl a =>
      cases b with
      | inl b =>
          have : a = b := Subtype.ext haddr
          subst b
          rfl
      | inr b => simp [code] at hbool
  | inr a =>
      cases b with
      | inl b => simp [code] at hbool
      | inr b =>
          have : a = b := Subtype.ext haddr
          subst b
          rfl

@[instance_reducible]
private noncomputable def chaseEscapeClockLabelDecEq (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) :=
  let _ := chaseEscapeClockLabelLinearOrder U
  LinearOrder.toDecidableEq

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

/-- The parent test inside a finite ancestor-closed vertex set. -/
private def IsFiniteParent (u p : Address) : Prop := p = u.dropLast

/-- The two-clock finite specification. -/
private def chaseEscapeClockSpec (lam : ℝ) (hlam : 0 < lam) (U : Finset Address) :
    CompetingClockSpec (ChaseEscapeFiniteConfig U) (ChaseEscapeClockLabel U) where
  rate
    | .inl _ => lam
    | .inr _ => 1
  rate_pos l := by cases l <;> simp [hlam]
  active c := Finset.univ.filter fun l =>
    match l with
    | .inl u => c u = .S ∧ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .I
    | .inr u => c u = .I ∧ (u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R)
  next c l :=
    match l with
    | .inl u => Function.update c u .I
    | .inr u => Function.update c u .R


private theorem active_inl_iff {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (u : ↥U) :
    Sum.inl u ∈ (chaseEscapeClockSpec lam hlam U).active c ↔
      c u = .S ∧ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .I := by
  simp [chaseEscapeClockSpec]

private theorem active_inr_iff {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (u : ↥U) :
    Sum.inr u ∈ (chaseEscapeClockSpec lam hlam U).active c ↔
      c u = .I ∧ (u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R) := by
  simp [chaseEscapeClockSpec]

private theorem next_inl {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (u : ↥U) :
    (chaseEscapeClockSpec lam hlam U).next c (.inl u) = Function.update c u .I := rfl

private theorem next_inr {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (u : ↥U) :
    (chaseEscapeClockSpec lam hlam U).next c (.inr u) = Function.update c u .R := rfl

/-- Reachable configurations are ordered down every parent--child edge. -/
private def OrderedConfig (U : Finset Address) (c : ChaseEscapeFiniteConfig U) : Prop :=
  ∀ u : ↥U, u.1 ≠ [] →
    ((c u = .S) ∨ (∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p ≠ .S)) ∧
      (c u ≠ .R ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R)

private theorem next_ne_s_of_ne_s {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (l : ChaseEscapeClockLabel U) (u : ↥U)
    (hu : c u ≠ .S) : (chaseEscapeClockSpec lam hlam U).next c l u ≠ .S := by
  cases l with
  | inl w =>
      by_cases h : w = u
      · subst w; simp [chaseEscapeClockSpec]
      · simp [chaseEscapeClockSpec, Function.update, Ne.symm h, hu]
  | inr w =>
      by_cases h : w = u
      · subst w; simp [chaseEscapeClockSpec]
      · simp [chaseEscapeClockSpec, Function.update, Ne.symm h, hu]

private theorem next_eq_r_of_eq_r {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (l : ChaseEscapeClockLabel U) (u : ↥U)
    (hl : l ∈ (chaseEscapeClockSpec lam hlam U).active c)
    (hu : c u = .R) : (chaseEscapeClockSpec lam hlam U).next c l u = .R := by
  cases l with
  | inl w =>
      by_cases h : w = u
      · subst w
        have hws : c u = .S ∧ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .I := by
          simpa [chaseEscapeClockSpec] using hl
        rw [hws.1] at hu
        exfalso
        exact (by decide : ChaseEscapeStatus.S ≠ ChaseEscapeStatus.R) hu
      · simp [chaseEscapeClockSpec, Function.update, Ne.symm h, hu]
  | inr w =>
      by_cases h : w = u
      · subst w; simp [chaseEscapeClockSpec]
      · simp [chaseEscapeClockSpec, Function.update, Ne.symm h, hu]

private theorem initial_apply {A U : Finset Address} (T : Tree) (hU : IsChaseEscapeSubtree T U)
    (u : ↥U) : chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A) u =
      if u.1 ∈ A then .I else .S := by
  simp [chaseEscapeRestrictConfig, chaseEscapeInitialConfig, hU.2.1 u.1 u.2]

private theorem ordered_initial {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U) :
    OrderedConfig U (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) := by
  classical
  intro u hu
  rw [initial_apply T hU]
  split_ifs with huA
  · have hp : u.1.dropLast ∈ U := hU.2.2 u.1 u.2
    have hpA : u.1.dropLast ∈ A := hA.2.2 u.1 huA
    have hpP : Present T u.1.dropLast := hU.2.1 _ hp
    constructor
    · let p : ↥U := ⟨u.1.dropLast, hp⟩
      refine Or.inr ⟨p, rfl, ?_⟩
      have hpconfig : chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A) p = .I := by
        rw [initial_apply T hU]
        exact ite_eq_left hpA
      rw [hpconfig]
      decide
    · simp
  · simp

private theorem ordered_next {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    {c : ChaseEscapeFiniteConfig U} (hc : OrderedConfig U c)
    (w : ↥((chaseEscapeClockSpec lam hlam U).active c)) :
    OrderedConfig U ((chaseEscapeClockSpec lam hlam U).next c w) := by
  classical
  intro u hu
  have hu0 := hc u hu
  rcases w with ⟨w, hw⟩
  cases w with
  | inl w =>
      have hw' : c w = .S ∧ ∃ p : ↥U, IsFiniteParent w.1 p.1 ∧ c p = .I := by
        simpa [chaseEscapeClockSpec] using hw
      by_cases huw : u = w
      · subst u
        obtain ⟨p, hp, hpc⟩ := hw'.2
        constructor
        · exact Or.inr ⟨p, hp, next_ne_s_of_ne_s c (.inl w) p (by simp [hpc])⟩
        · exact Or.inl (by simp [chaseEscapeClockSpec])
      · have hstay : (chaseEscapeClockSpec lam hlam U).next c (.inl w) u = c u := by
          simp [chaseEscapeClockSpec, huw]
        constructor
        · rcases hu0.1 with hus | ⟨p, hp, hpc⟩
          · exact Or.inl (by rwa [hstay])
          · exact Or.inr ⟨p, hp, next_ne_s_of_ne_s c (.inl w) p hpc⟩
        · rcases hu0.2 with hur | ⟨p, hp, hpc⟩
          · exact Or.inl (by rwa [hstay])
          · exact Or.inr ⟨p, hp, next_eq_r_of_eq_r c (.inl w) p hw hpc⟩
  | inr w =>
      have hw' : c w = .I ∧ (w.1 = [] ∨
          ∃ p : ↥U, IsFiniteParent w.1 p.1 ∧ c p = .R) := by
        simpa [chaseEscapeClockSpec] using hw
      by_cases huw : u = w
      · subst u
        obtain ⟨p, hp, hpc⟩ := hw'.2.resolve_left hu
        have hpR : (chaseEscapeClockSpec lam hlam U).next c (.inr w) p = .R :=
          next_eq_r_of_eq_r c (.inr w) p hw hpc
        exact ⟨Or.inr ⟨p, hp, by rw [hpR]; decide⟩, Or.inr ⟨p, hp, hpR⟩⟩
      · have hstay : (chaseEscapeClockSpec lam hlam U).next c (.inr w) u = c u := by
          simp [chaseEscapeClockSpec, huw]
        constructor
        · rcases hu0.1 with hus | ⟨p, hp, hpc⟩
          · exact Or.inl (by rwa [hstay])
          · exact Or.inr ⟨p, hp, next_ne_s_of_ne_s c (.inr w) p hpc⟩
        · rcases hu0.2 with hur | ⟨p, hp, hpc⟩
          · exact Or.inl (by rwa [hstay])
          · exact Or.inr ⟨p, hp, next_eq_r_of_eq_r c (.inr w) p hw hpc⟩

/-- The used-set invariant proving that neither kind of clock can be reactivated. -/
private def FreshInvariant (U : Finset Address) (c : ChaseEscapeFiniteConfig U)
    (used : Finset (ChaseEscapeClockLabel U)) : Prop :=
  (∀ u p : ↥U, IsFiniteParent u.1 p.1 →
      Sum.inl u ∈ used → c p ≠ .S) ∧
    ∀ u : ↥U, Sum.inr u ∈ used → c u ≠ .S ∧
      (c u = .R ∨ u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R)

private theorem freshInvariant_initial {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) :
    FreshInvariant U c ((chaseEscapeClockSpec lam hlam U).active c) := by
  classical
  constructor
  · intro u p hp hu
    have h : c u = .S ∧ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .I := by
      simpa [chaseEscapeClockSpec] using hu
    obtain ⟨q, hq, hqc⟩ := h.2
    have hpq : p = q := Subtype.ext (hp.trans hq.symm)
    change c p ≠ .S
    rw [hpq, hqc]
    decide
  · intro u hu
    have h : c u = .I ∧ (u.1 = [] ∨
        ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c p = .R) := by
      simpa [chaseEscapeClockSpec] using hu
    exact ⟨by simp [h.1], Or.inr h.2⟩

private theorem freshInvariant_next {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    {c : ChaseEscapeFiniteConfig U} {used : Finset (ChaseEscapeClockLabel U)}
    (h : FreshInvariant U c used) (w : ↥((chaseEscapeClockSpec lam hlam U).active c)) :
    FreshInvariant U ((chaseEscapeClockSpec lam hlam U).next c w)
      (used ∪ (chaseEscapeClockSpec lam hlam U).active
        ((chaseEscapeClockSpec lam hlam U).next c w)) := by
  classical
  let c' := (chaseEscapeClockSpec lam hlam U).next c w
  constructor
  · intro u p hp hu
    rw [Finset.mem_union] at hu
    rcases hu with hu | hu
    · exact next_ne_s_of_ne_s c (w : ChaseEscapeClockLabel U) p (h.1 u p hp hu)
    · have ha : c' u = .S ∧ ∃ q : ↥U, IsFiniteParent u.1 q.1 ∧ c' q = .I := by
        change (chaseEscapeClockSpec lam hlam U).next c w u = .S ∧
          ∃ q : ↥U, IsFiniteParent u.1 q.1 ∧
            (chaseEscapeClockSpec lam hlam U).next c w q = .I
        simpa [chaseEscapeClockSpec] using hu
      obtain ⟨q, hq, hqc⟩ := ha.2
      have hpq : p = q := Subtype.ext (hp.trans hq.symm)
      change c' p ≠ .S
      rw [hpq, hqc]
      decide
  · intro u hu
    rw [Finset.mem_union] at hu
    rcases hu with hu | hu
    · obtain ⟨hus, huR⟩ := h.2 u hu
      refine ⟨next_ne_s_of_ne_s c (w : ChaseEscapeClockLabel U) u hus, ?_⟩
      rcases huR with huR | huR | ⟨p, hp, hpc⟩
      · exact Or.inl (next_eq_r_of_eq_r c (w : ChaseEscapeClockLabel U) u w.2 huR)
      · exact Or.inr (Or.inl huR)
      · exact Or.inr (Or.inr ⟨p, hp, next_eq_r_of_eq_r c
          (w : ChaseEscapeClockLabel U) p w.2 hpc⟩)
    · have ha : c' u = .I ∧ (u.1 = [] ∨
          ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧ c' p = .R) := by
        change (chaseEscapeClockSpec lam hlam U).next c w u = .I ∧
          (u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧
            (chaseEscapeClockSpec lam hlam U).next c w p = .R)
        simpa [chaseEscapeClockSpec] using hu
      exact ⟨by change c' u ≠ .S; rw [ha.1]; decide, Or.inr ha.2⟩

private theorem next_w_not_active {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (w : ChaseEscapeClockLabel U)
    (hw : w ∈ (chaseEscapeClockSpec lam hlam U).active c) :
    w ∉ (chaseEscapeClockSpec lam hlam U).active
      ((chaseEscapeClockSpec lam hlam U).next c w) := by
  cases w with
  | inl w =>
      have h : c w = .S ∧ ∃ p : ↥U, IsFiniteParent w.1 p.1 ∧ c p = .I := by
        simpa [chaseEscapeClockSpec] using hw
      simp [chaseEscapeClockSpec]
  | inr w =>
      have h : c w = .I ∧ (w.1 = [] ∨
          ∃ p : ↥U, IsFiniteParent w.1 p.1 ∧ c p = .R) := by
        simpa [chaseEscapeClockSpec] using hw
      simp [chaseEscapeClockSpec]

private theorem chaseEscapeClockSpec_fresh {lam : ℝ} {hlam : 0 < lam} {U : Finset Address}
    (c : ChaseEscapeFiniteConfig U) (h : FreshInvariant U c
      ((chaseEscapeClockSpec lam hlam U).active c)) :
    (chaseEscapeClockSpec lam hlam U).Fresh c := by
  classical
  apply (chaseEscapeClockSpec lam hlam U).fresh_of_invariant c (FreshInvariant U)
  · exact h
  · intro c used hc w
    exact freshInvariant_next hc w
  · intro c used hc w l hl
    by_cases hlc : l ∈ (chaseEscapeClockSpec lam hlam U).active c
    · have hlw : l ≠ w := by
        intro heq
        subst l
        exact next_w_not_active c w w.2 hl
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlw, hlc⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_compl.mpr
      intro hu
      rw [Finset.mem_union] at hu
      rcases hu with hu | hu
      · cases l with
        | inl u =>
            have hn : (chaseEscapeClockSpec lam hlam U).next c w u = .S ∧
                ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧
                  (chaseEscapeClockSpec lam hlam U).next c w p = .I := by
              simpa [chaseEscapeClockSpec] using hl
            obtain ⟨p, hp, hpc⟩ := hn.2
            have hpc0 := hc.1 u p hp hu
            have hu0 : c u = .S := by
              by_contra hu0
              exact (next_ne_s_of_ne_s c (w : ChaseEscapeClockLabel U) u hu0) hn.1
            have hpI : c p = .I := by
              cases hval : c p with
              | S => exact (hpc0 hval).elim
              | I => rfl
              | R => exact (by
                  exfalso
                  have hnext : (chaseEscapeClockSpec lam hlam U).next c
                      (w : ChaseEscapeClockLabel U) p = .R :=
                    next_eq_r_of_eq_r c (w : ChaseEscapeClockLabel U) p w.2 hval
                  rw [hnext] at hpc
                  exact (by decide : ChaseEscapeStatus.R ≠ ChaseEscapeStatus.I) hpc)
            apply hlc
            simp only [chaseEscapeClockSpec, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hu0, p, hp, hpI⟩
        | inr u =>
            have hn : (chaseEscapeClockSpec lam hlam U).next c w u = .I ∧
                (u.1 = [] ∨ ∃ p : ↥U, IsFiniteParent u.1 p.1 ∧
                  (chaseEscapeClockSpec lam hlam U).next c w p = .R) := by
              simpa [chaseEscapeClockSpec] using hl
            obtain ⟨hu0, huR⟩ := hc.2 u hu
            have hui : c u = .I := by
              cases hval : c u with
              | S => exact (hu0 hval).elim
              | I => rfl
              | R =>
                  exfalso
                  have hnext : (chaseEscapeClockSpec lam hlam U).next c
                      (w : ChaseEscapeClockLabel U) u = .R :=
                    next_eq_r_of_eq_r c (w : ChaseEscapeClockLabel U) u w.2 hval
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
            simp only [chaseEscapeClockSpec, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hui, hro⟩
      · exact (hlc hu).elim


private theorem chaseEscapeClockSpec_initial_fresh {lam : ℝ} {hlam : 0 < lam}
    (U : Finset Address) (c : ChaseEscapeFiniteConfig U) :
    (chaseEscapeClockSpec lam hlam U).Fresh c :=
  chaseEscapeClockSpec_fresh c (freshInvariant_initial c)

private theorem orderedTrajectory {lam : ℝ} {hlam : 0 < lam} {A U : Finset Address}
    (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U)
    (ξ : ChaseEscapeClockLabel U → ℝ) (n : ℕ) :
    OrderedConfig U ((competingClockTrajectory (chaseEscapeClockSpec lam hlam U)
      (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) ξ n).2) := by
  let S := chaseEscapeClockSpec lam hlam U
  let c₀ := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  have hm : ∀ n : ℕ, OrderedConfig U (competingClockMemory S c₀ ξ n).state := by
    intro n
    induction n with
    | zero => exact ordered_initial T hA hU
    | succ n ih =>
        change OrderedConfig U (competingClockStep S (competingClockMemory S c₀ ξ n)).2.state
        unfold competingClockStep
        split_ifs with hactive
        · exact ordered_next ih (competingClockWinner hactive
            (fun l => (competingClockMemory S c₀ ξ n).clocks l))
        · exact ih
  change OrderedConfig U (competingClockTrajectory S c₀ ξ n).2
  rw [competingClockTrajectory_snd]
  exact hm n

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxClockSpec
