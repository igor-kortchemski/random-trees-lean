/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.List
import BGW.BranchingRandomWalk.CriticalBinaryField

/-!
# Measurable addressed reproduction

Countable coordinate selection and sorted finite sets give the measurable readdressing.
-/

public section

noncomputable section

open MeasureTheory
open BGW.LocallyFinite

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- Coordinate selection uses the discrete measurable space of addresses. -/
local instance : MeasurableSpace Address := ⊤

/-- Finite child enumerations use the discrete measurable space of address lists. -/
local instance : MeasurableSpace (List Address) := ⊤

local instance : MeasurableSingletonClass Address :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

local instance : MeasurableSingletonClass (List Address) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- A measurable address can be substituted into measurable sections. -/
private theorem measurable_address_select {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {a : Ω → Address} {f : Address → Ω → E}
    (ha : Measurable a) (hf : ∀ u, Measurable (f u)) :
    Measurable fun ω => f (a ω) ω :=
  (measurable_from_prod_countable_right (f := fun p => f p.1 p.2) hf).comp
    (ha.prodMk measurable_id)

open scoped Classical in
/-- Listing a finite set, with an empty list for infinite sets, is measurable. -/
private theorem measurable_sorted_addresses :
    Measurable (fun S : Set Address =>
      if h : S.Finite then h.toFinset.sort (· ≤ ·) else []) := by
  classical
  apply measurable_of_measurable_on_compl_countable {S : Set Address | S.Finite}
    Set.Countable.ofPred_finite
  convert (measurable_const (a := ([] : List Address))) using 1
  funext S
  exact dite_eq_right S.property

/-- The addressed fold is obtained by finitely many measurable address selections. -/
private theorem measurable_address_fold {Ω : Type*} [MeasurableSpace Ω]
    (children : Ω → Address → List Address)
    (hm : ∀ a, Measurable (fun ω => children ω a)) (u : Address) :
    Measurable (fun ω => u.foldl (fun a j => (children ω a).getD (j - 1) []) []) := by
  induction u using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton u j ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (measurable_of_countable (fun l : List Address => l.getD (j - 1) [])).comp
        (measurable_address_select ih hm)

/-- The finite-litter constructor is measurable when the count and candidate ages are measurable. -/
theorem measurable_ofActive_count {Ω : Type*} [MeasurableSpace Ω]
    {k : Ω → ℕ} {a : Ω → ℕ → ℝ}
    (hk : Measurable k) (ha : ∀ i, Measurable (fun ω => a ω i)) :
    Measurable fun ω => ofActive (k ω) (fun i => a ω i) := by
  refine hk.prodMk (Measurable.of_eval fun i => ?_)
  exact (ha i).ite (measurableSet_lt measurable_const hk) measurable_const

/-- Characteristics obtained as real sums over measurable age crossings are measurable. -/
theorem measurable_crossing_sum {Ω : Type*} [MeasurableSpace Ω]
    (child : Ω → Set Address) (age : Address → Ω → ℝ)
    (weight : Address → Ω × ℝ → ℝ)
    (hc : Measurable child) (ha : ∀ v, Measurable (age v))
    (hw : ∀ v, Measurable (weight v)) :
    Measurable (fun p : Ω × ℝ => if 0 ≤ p.2 then ∑' v : Address,
      {v | v ∈ child p.1 ∧ p.2 < age v p.1}.indicator (fun v => weight v p) v else 0) := by
  classical
  apply Measurable.ite (measurableSet_le measurable_const measurable_snd) _ measurable_const
  apply Measurable.tsum
  intro v
  exact (hw v).indicator
    ((hc.mem v).setOf.preimage measurable_fst |>.inter
      (measurableSet_lt measurable_snd ((ha v).comp measurable_fst)))

open scoped Classical in
/-- Switching at presence and evaluating measurable sections on the raw field or the filler. -/
private theorem measurable_selected_section {E : Type*} [MeasurableSpace E]
    {u : Address} {rawTree : ReproductionField → Tree}
    {addr : ReproductionField → Address} {f : Address → ReproductionField × ℝ → E}
    (ht : Measurable rawTree) (ha : Measurable addr) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      if Present (rawTree p.1.1) u then f (addr p.1.1) (p.1.1, p.2)
      else f [] (p.1.2 u, p.2)) := by
  classical
  have hm : Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      p.1.1) := measurable_fst.comp measurable_fst
  exact (measurable_address_select (ha.comp hm)
    (fun a => (hf a).comp (hm.prodMk measurable_snd))).ite
      ((measurableSet_present u).preimage (ht.comp hm))
      ((hf []).comp (((measurable_pi_apply u).comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))

/-- Strict lower exits from a fixed prefix make a measurable random set. -/
theorem measurable_ladderChildren (u : Address) :
    Measurable (fun ω : ReproductionField =>
      {v : Address | u <+: v ∧ u.length < v.length ∧ Present (tree ω) v ∧
        (∀ k, u.length ≤ k → k < v.length →
          position 0 ω u ≤ position 0 ω (v.take k)) ∧
        position 0 ω v < position 0 ω u}) := by
  apply Measurable.of_mem
  intro v
  apply measurableSet_setOfPred.mp
  have hp := (measurableSet_present v).preimage measurable_tree
  have hpre : MeasurableSet {ω : ReproductionField |
      ∀ k, u.length ≤ k → k < v.length → position 0 ω u ≤ position 0 ω (v.take k)} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun k => .iInter fun _ => .iInter fun _ =>
      measurableSet_le (measurable_position 0 u) (measurable_position 0 (v.take k))
  have hlast := measurableSet_lt (measurable_position 0 v) (measurable_position 0 u)
  change MeasurableSet {ω : ReproductionField | u <+: v ∧ u.length < v.length ∧
    Present (tree ω) v ∧
      (∀ k, u.length ≤ k → k < v.length → position 0 ω u ≤ position 0 ω (v.take k)) ∧
      position 0 ω v < position 0 ω u}
  exact
    (MeasurableSet.const (u <+: v)).inter
      ((MeasurableSet.const (u.length < v.length)).inter (hp.inter (hpre.inter hlast)))

/-- The candidate age of an old vertex is a measurable difference of positions. -/
theorem measurable_ladderAge (u v : Address) :
    Measurable (fun ω : ReproductionField => -(criticalBinaryTilt * position 0 ω v) -
      -(criticalBinaryTilt * position 0 ω u)) :=
  ((measurable_const.mul (measurable_position 0 v)).neg).sub
    ((measurable_const.mul (measurable_position 0 u)).neg)

open scoped Classical in
/-- The fold-based readdressing produces measurable selected data. -/
private theorem measurable_addressed_data {E : Type*} [MeasurableSpace E]
    (children : ReproductionField → Address → List Address)
    (r : Address → ReproductionField → Reproduction)
    (f : Address → ReproductionField × ℝ → E)
    (hc : ∀ a, Measurable (fun ω => children ω a))
    (hr : ∀ a, Measurable (r a)) (hf : ∀ a, Measurable (f a)) (u : Address) :
    Measurable (fun p : (ReproductionField × (Address → ReproductionField)) × ℝ =>
      let addr := fun ω (v : Address) =>
        v.foldl (fun a j => (children ω a).getD (j - 1) []) []
      if Present (tree (fun v => r (addr p.1.1 v) p.1.1)) u then
        f (addr p.1.1 u) (p.1.1, p.2)
      else f [] (p.1.2 u, p.2)) := by
  exact measurable_selected_section
    (measurable_tree.comp (Measurable.of_eval fun v =>
      measurable_address_select (measurable_address_fold children hc v) hr))
    (measurable_address_fold children hc u) hf

/-- Sorted children and the corresponding ages give a measurable litter. -/
private theorem measurable_sorted_litter {Ω : Type*} [MeasurableSpace Ω]
    {children : Ω → List Address} (hc : Measurable children)
    (age : Address → Ω → ℝ) (ha : ∀ v, Measurable (age v)) :
    Measurable (fun ω => ofActive (children ω).length
      (fun i => age ((children ω).get i) ω)) := by
  convert measurable_ofActive_count
    ((measurable_of_countable List.length).comp hc)
    (a := fun ω i => age ((children ω).getD i []) ω)
    (fun i => measurable_address_select
      ((measurable_of_countable (fun l : List Address => l.getD i [])).comp hc) ha) using 1
  funext ω
  congr 1
  funext i
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

/-- The strict lower exits from a prefix, before any readdressing. -/
@[expose] def ladderChildren (ω : ReproductionField) (u : Address) : Set Address :=
  {v : Address | u <+: v ∧ u.length < v.length ∧ Present (tree ω) v ∧
    (∀ k, u.length ≤ k → k < v.length → position 0 ω u ≤ position 0 ω (v.take k)) ∧
    position 0 ω v < position 0 ω u}

/-- The tilt-one elapsed age along an edge between successive lower exits. -/
@[expose] def ladderAge (u v : Address) (ω : ReproductionField) : ℝ :=
  -(criticalBinaryTilt * position 0 ω v) - -(criticalBinaryTilt * position 0 ω u)

open scoped Classical in
/-- Sorted strict lower exits, using the empty list at an infinite litter. -/
@[expose] def ladderChildrenList (ω : ReproductionField) (u : Address) : List Address :=
  if h : (ladderChildren ω u).Finite then h.toFinset.sort (· ≤ ·) else []

/-- Tilt-one reproduction at an original address. -/
@[expose] def ladderReproduction (u : Address) (ω : ReproductionField) : Reproduction :=
  let c := ladderChildrenList ω u
  ofActive c.length (fun i => ladderAge u (c.get i) ω)

private theorem measurable_ladderChildrenList (a : Address) :
    Measurable (fun ω => ladderChildrenList ω a) :=
  measurable_sorted_addresses.comp (measurable_ladderChildren a)

/-- Raw strict-exit reproduction is measurable at every original address. -/
theorem measurable_ladderReproduction (a : Address) : Measurable (ladderReproduction a) :=
  measurable_sorted_litter (measurable_ladderChildrenList a) _ (measurable_ladderAge a)

open scoped Classical in
/-- Select addressed data from the represented vertex or the root of the corresponding filler. -/
@[expose] def selectedLadderData {E : Type*} (f : Address → ReproductionField × ℝ → E)
    (u : Address) (p : (ReproductionField × (Address → ReproductionField)) × ℝ) : E :=
  let addr := fun ω (v : Address) =>
    v.foldl (fun a j => (ladderChildrenList ω a).getD (j - 1) []) []
  if Present (tree (fun v => ladderReproduction (addr p.1.1 v) p.1.1)) u then
    f (addr p.1.1 u) (p.1.1, p.2)
  else f [] (p.1.2 u, p.2)

/-- The addressed selection preserves measurability of the local data. -/
theorem measurable_selectedLadderData {E : Type*} [MeasurableSpace E]
    (f : Address → ReproductionField × ℝ → E)
    (hf : ∀ a, Measurable (f a)) (u : Address) :
    Measurable (selectedLadderData f u) :=
  measurable_addressed_data ladderChildrenList ladderReproduction f
    measurable_ladderChildrenList measurable_ladderReproduction hf u

open scoped Classical in
/-- Sum local contributions from strict lower exits that have yet to occur. At nonnegative age,
the real `tsum` has the zero default when its summand is not summable. -/
@[expose] def ladderCrossingSum (f : Address → Address → ReproductionField × ℝ → ℝ)
    (a : Address) (p : ReproductionField × ℝ) : ℝ :=
  if 0 ≤ p.2 then ∑' v : Address,
    {v | v ∈ ladderChildren p.1 a ∧ p.2 < ladderAge a v p.1}.indicator (fun v => f a v p) v
  else 0

/-- Measurability of the addressed characteristic constructed by crossing sums. -/
theorem measurable_ladderCrossingSum (f : Address → Address → ReproductionField × ℝ → ℝ)
    (hf : ∀ a v, Measurable (f a v)) (u : Address) :
    Measurable (selectedLadderData (ladderCrossingSum f) u) :=
  measurable_selectedLadderData _ (fun a =>
    measurable_crossing_sum _ _ _ (measurable_ladderChildren a) (measurable_ladderAge a) (hf a)) u

/-- The selected reproduction is measurable at every address, including absent addresses. -/
theorem measurable_selectedLadderReproduction (u : Address) :
    Measurable (fun ω : ReproductionField × (Address → ReproductionField) =>
      selectedLadderData (fun a p => ladderReproduction a p.1) u (ω, 0)) :=
  (measurable_selectedLadderData _ (fun a =>
    (measurable_ladderReproduction a).comp measurable_fst) u).comp
    (measurable_id.prodMk measurable_const)

private theorem measurable_path_of_eval {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ → ℝ}
    (hf : Measurable (fun p : Ω × ℝ => f p.1 p.2)) : Measurable f :=
  Measurable.of_eval fun t => hf.comp (measurable_id.prodMk (measurable_const (a := t)))

/-- Joint data with measurable coordinate evaluations and measurable reproduction. -/
theorem measurable_joint_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {r : Ω → Reproduction} {f g h : Ω → ℝ → ℝ} (hr : Measurable r)
    (hf : Measurable (fun p : Ω × ℝ => f p.1 p.2))
    (hg : Measurable (fun p : Ω × ℝ => g p.1 p.2))
    (hh : Measurable (fun p : Ω × ℝ => h p.1 p.2)) :
    Measurable (fun ω => (r ω, f ω, g ω, h ω)) :=
  hr.prodMk ((measurable_path_of_eval hf).prodMk
    ((measurable_path_of_eval hg).prodMk (measurable_path_of_eval hh)))

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
