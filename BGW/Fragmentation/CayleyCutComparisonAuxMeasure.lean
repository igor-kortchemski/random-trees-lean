/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Measurability of counts of finite families of events. -/

namespace BGW.Fragmentation.CayleyCutComparisonAux

open MeasureTheory

/-- The number of indices whose measurable event occurs is measurable. -/
public theorem measurable_natCard {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (p : ι → Ω → Prop) (hp : ∀ i, Measurable (p i)) :
    Measurable fun ω => Nat.card {i // p i ω} := by
  classical
  have heq : (fun ω => Nat.card {i // p i ω}) =
      fun ω => ∑ i, if p i ω then 1 else 0 := by
    funext ω
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hp i).setOf measurable_const measurable_const

/-- Measurable sections over a countable discrete first coordinate are jointly measurable. -/
public theorem measurable_of_countable_sections {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSpace γ] (f : α × β → γ)
    (hf : ∀ a, Measurable (fun b => f (a, b))) : Measurable f := by
  intro s h
  have hs : f ⁻¹' s = ⋃ a : α, {a} ×ˢ {b | f (a, b) ∈ s} := by
    ext p
    rcases p with ⟨a, b⟩
    simp
  rw [hs]
  exact MeasurableSet.iUnion fun a =>
    (measurableSet_singleton a).prod (hf a h)

/-- A product of discrete measurable spaces is discrete when one factor is countable. -/
public theorem measurable_of_countable_discrete_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [MeasurableSpace γ] (f : α × β → γ) :
    Measurable f :=
  measurable_of_countable_sections f fun _ => .of_discrete

/-- A countable relation with measurable fibers and almost surely unique witnesses admits
a measurable selection. -/
public theorem measurableSelect_of_ae_existsUnique {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Countable α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : Ω → α → Prop)
    (hp : ∀ a, MeasurableSet {ω | p ω a}) (h : ∀ᵐ ω ∂μ, ∃! a, p ω a) :
    ∃ select : Ω → α, Measurable select ∧ ∀ᵐ ω ∂μ, p ω (select ω) := by
  classical
  obtain ⟨_, ωw⟩ := h.exists
  let fallback := ωw.exists.choose
  let select (ω : Ω) := if hw : ∃! a, p ω a then hw.exists.choose else fallback
  have huniq (a : α) : MeasurableSet {ω | p ω a ∧ ∀ b, p ω b → b = a} := by
    refine (hp a).inter ?_
    change MeasurableSet {ω | ∀ b, p ω b → b = a}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun b => by
      by_cases hba : b = a
      · simp [hba]
      · have hb : MeasurableSet {ω | ¬p ω b} := (hp b).compl
        simpa only [hba, imp_false] using hb
  have he : MeasurableSet {ω | ∃! a, p ω a} := by
    change MeasurableSet {ω | ∃ a, p ω a ∧ ∀ b, p ω b → b = a}
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion huniq
  have hfiber (a : α) : MeasurableSet (select ⁻¹' {a}) := by
    have hh : select ⁻¹' {a} =
        {ω | p ω a ∧ ∀ b, p ω b → b = a} ∪ {ω | ¬ (∃! b, p ω b) ∧ fallback = a} := by
      ext ω
      change select ω = a ↔
        (p ω a ∧ ∀ b, p ω b → b = a) ∨ (¬ (∃! b, p ω b) ∧ fallback = a)
      by_cases hw : ∃! b, p ω b
      · simp only [select, dite_eq_left hw, hw, not_true_eq_false, false_and, or_false]
        have hchoose := hw.exists.choose_spec
        obtain ⟨b, hb, hu⟩ := hw
        exact ⟨fun hca => ⟨hca ▸ hchoose, fun c hc => (hu c hc).trans
          ((hu _ hchoose).symm.trans hca)⟩, fun ha => ha.2 _ hchoose⟩
      · simp only [select, dite_eq_right hw, hw, not_false_eq_true, true_and]
        exact ⟨Or.inr, fun h => h.elim (fun ha => (hw ⟨a, ha.1, ha.2⟩).elim) id⟩
    rw [hh]
    exact (huniq a).union (he.compl.inter (measurable_const (a := fallback = a)).setOf)
  refine ⟨select, ?_, ?_⟩
  · intro s _
    have hs : select ⁻¹' s = ⋃ a : s, select ⁻¹' {(a : α)} := by
      ext ω
      simp
    rw [hs]
    exact MeasurableSet.iUnion (fun a => hfiber a)
  · filter_upwards [h] with ω hw
    change p ω (if hw' : ∃! a, p ω a then hw'.exists.choose else fallback)
    rw [dite_eq_left hw]
    exact hw.exists.choose_spec

/-- The matrix formed by measurable root counts and pair counts is measurable. -/
public theorem measurable_countMatrix {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (root : Fin k → Ω → ℝ) (pair : Fin k → Fin k → Ω → ℝ)
    (same : Fin k → Fin k → Ω → Prop) [∀ a b, DecidablePred (same a b)]
    (hroot : ∀ a, Measurable (root a)) (hpair : ∀ a b, Measurable (pair a b))
    (hsame : ∀ a b, Measurable (same a b)) :
    Measurable (fun ω => (fun i j => if i = j then 0 else
      Fin.cases (Fin.cases 0 (fun b => root b ω) j)
        (fun a => Fin.cases (root a ω) (fun b => if same a b ω then 0 else pair a b ω) j) i :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  apply Measurable.fun_ite_const measurable_const
  refine Fin.cases ?_ (fun a => ?_) i
  · exact Fin.cases measurable_const hroot j
  · refine Fin.cases (hroot a) (fun b => ?_) j
    exact Measurable.ite (hsame a b).setOf measurable_const (hpair a b)

end BGW.Fragmentation.CayleyCutComparisonAux
