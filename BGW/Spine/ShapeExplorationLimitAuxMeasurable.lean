/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Spine.ShapeExploration
import all BGW.Spine.OneEnded
import all BGW.Spine.ExplorationAvoidanceAuxMeasurable

/-!
# Borel measurability of greedy exploration

Real-valued previous-label bounds are represented by addresses. Finite relational chains are
then countable data, so the greedy reachability and step graphs are Borel.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped Topology unitInterval

namespace BGW.Spine

private abbrev CodedState := Option Address × Address

private def decodeBound (x : EdgeMarkedTree ℝ) (b : Option Address) : Option ℝ :=
  b.map fun u => x.2 u

private def decodeState (x : EdgeMarkedTree ℝ) (s : CodedState) : Option ℝ × Address :=
  (decodeBound x s.1, s.2)

private def decodedEligible (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent x.1 v w ∧ ∀ r, b = some r →
    if increasing then r < edgeLabel x v w else edgeLabel x v w < r

private def decodedCandidate (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option ℝ) (v w : Address) : Prop :=
  decodedEligible increasing x b v w ∧ ∀ z, decodedEligible increasing x b v z →
    if increasing then edgeLabel x v w ≤ edgeLabel x v z else edgeLabel x v z ≤ edgeLabel x v w

private def decodedTransition (increasing : Bool) (x : EdgeMarkedTree ℝ) :
    (Option ℝ × Address) → (Option ℝ × Address) → Prop :=
  fun s t => (∃! w, decodedCandidate increasing x s.1 s.2 w) ∧
      decodedCandidate increasing x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)

private def decodedReaches (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (v w : Address) : Prop :=
  ∃ b : Option ℝ,
    Relation.ReflTransGen (decodedTransition increasing x) (none, v) (b, w) ∧
    Present x.1 w ∧ ∀ z, ¬decodedEligible increasing x b w z

private def edgeAddress (u v : Address) : Address :=
  if u ≠ [] ∧ v = u.dropLast then u else v

private def codedEligible (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option Address) (v w : Address) : Prop :=
  decodedEligible increasing x (decodeBound x b) v w

private def codedCandidate (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option Address) (v w : Address) : Prop :=
  decodedCandidate increasing x (decodeBound x b) v w

private def codedTransition (increasing : Bool) (x : EdgeMarkedTree ℝ) :
    CodedState → CodedState → Prop :=
  fun s t => (∃! w, codedCandidate increasing x s.1 s.2 w) ∧
      codedCandidate increasing x s.1 s.2 t.2 ∧
    t.1 = some (edgeAddress s.2 t.2)

private def codedReaches (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (v w : Address) : Prop :=
  ∃ b : Option Address,
    Relation.ReflTransGen (codedTransition increasing x) (none, v) (b, w) ∧
    Present x.1 w ∧ ∀ z, ¬codedEligible increasing x b w z

private def chainTo (r : CodedState → CodedState → Prop) (a : CodedState) :
    List CodedState → CodedState → Prop
  | [], b => a = b
  | c :: l, b => r a c ∧ chainTo r c l b

private theorem reflTransGen_iff_chainTo {r : CodedState → CodedState → Prop}
    {a b : CodedState} : Relation.ReflTransGen r a b ↔ ∃ l, chainTo r a l b := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head hstep _ ih =>
        obtain ⟨l, hl⟩ := ih
        exact ⟨_ :: l, hstep, hl⟩
  · rintro ⟨l, hl⟩
    induction l generalizing a with
    | nil => exact (show a = b from hl) ▸ Relation.ReflTransGen.refl
    | cons c l ih => exact (Relation.ReflTransGen.single hl.1).trans (ih hl.2)

private theorem edgeLabel_eq_mark_edgeAddress {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeLabel x u v = x.2 (edgeAddress u v) := by
  rw [edgeLabel, ite_eq_left h, edgeAddress]
  by_cases h' : u ≠ [] ∧ v = u.dropLast <;> simp [h']

private theorem original_transition_of_coded {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {s t : CodedState} (h : codedTransition increasing x s t) :
    decodedTransition increasing x (decodeState x s) (decodeState x t) := by
  refine ⟨h.1, h.2.1, ?_⟩
  change t.1.map (fun u => x.2 u) = some (edgeLabel x s.2 t.2)
  rw [h.2.2, Option.map_some, edgeLabel_eq_mark_edgeAddress h.2.1.1.1]

private theorem codedTransition_of_original {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {s : CodedState} {t : Option ℝ × Address}
    (h : decodedTransition increasing x (decodeState x s) t) :
    codedTransition increasing x s (some (edgeAddress s.2 t.2), t.2) := by
  refine ⟨h.1, h.2.1, ?_⟩
  rfl

private theorem original_chain_of_coded {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {s t : CodedState} (h : Relation.ReflTransGen (codedTransition increasing x) s t) :
    Relation.ReflTransGen (decodedTransition increasing x)
      (decodeState x s) (decodeState x t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (original_transition_of_coded hstep)

private theorem exists_coded_chain {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {s : CodedState} {t : Option ℝ × Address}
    (h : Relation.ReflTransGen (decodedTransition increasing x) (decodeState x s) t) :
    ∃ z, decodeState x z = t ∧ Relation.ReflTransGen (codedTransition increasing x) s z := by
  induction h with
  | refl => exact ⟨s, rfl, .refl⟩
  | @tail b c hab hstep ih =>
      obtain ⟨z, hz, hchain⟩ := ih
      rw [← hz] at hstep
      let d : CodedState := (some (edgeAddress z.2 c.2), c.2)
      have hdstep : codedTransition increasing x z d := codedTransition_of_original hstep
      refine ⟨d, ?_, hchain.tail hdstep⟩
      apply Prod.ext
      · change some (x.2 (edgeAddress z.2 c.2)) = c.1
        have hb : c.1 = some (edgeLabel x z.2 c.2) := hstep.2.2
        rw [hb]
        exact congrArg some (edgeLabel_eq_mark_edgeAddress hstep.2.1.1.1).symm
      · rfl

private theorem decodedReaches_iff_coded (increasing : Bool)
    (x : EdgeMarkedTree ℝ) (v w : Address) :
    decodedReaches increasing x v w ↔ codedReaches increasing x v w := by
  constructor
  · rintro ⟨b, hchain, hp, hno⟩
    obtain ⟨⟨c, u⟩, hu, hc⟩ := exists_coded_chain
      (s := ((none, v) : CodedState)) hchain
    have huw : u = w := congrArg Prod.snd hu
    subst u
    refine ⟨c, hc, hp, ?_⟩
    have hub : decodeBound x c = b := congrArg Prod.fst hu
    simpa only [codedEligible, hub] using hno
  · rintro ⟨b, hchain, hp, hno⟩
    exact ⟨decodeBound x b, original_chain_of_coded hchain, hp, hno⟩

private theorem measurableSet_treeAdjacent (u v : Address) :
    MeasurableSet {x : EdgeMarkedTree ℝ | TreeAdjacent x.1 u v} := by
  have hp (w : Address) : MeasurableSet {x : EdgeMarkedTree ℝ | Present x.1 w} :=
    (measurableSet_present w).preimage measurable_fst
  unfold TreeAdjacent
  measurability

private theorem measurable_edgeLabel (u v : Address) :
    Measurable (fun x : EdgeMarkedTree ℝ => edgeLabel x u v) := by
  classical
  unfold edgeLabel
  apply Measurable.ite (measurableSet_treeAdjacent u v)
  · by_cases h : u ≠ [] ∧ v = u.dropLast <;> simp only [h, ↓reduceIte] <;> fun_prop
  · exact measurable_const

private theorem measurableSet_codedEligible (increasing : Bool)
    (b : Option Address) (v w : Address) :
    MeasurableSet {x : EdgeMarkedTree ℝ | codedEligible increasing x b v w} := by
  have he := measurable_edgeLabel v w
  have ht := measurableSet_treeAdjacent v w
  cases b with
  | none =>
      have heq : {x : EdgeMarkedTree ℝ | codedEligible increasing x none v w} =
          {x | TreeAdjacent x.1 v w} := by
        ext x
        simp [codedEligible, decodedEligible, decodeBound]
      rw [heq]
      exact ht
  | some a =>
      cases increasing <;>
        simp [codedEligible, decodedEligible, decodeBound] <;>
        measurability

private theorem measurableSet_codedCandidate (increasing : Bool)
    (b : Option Address) (v w : Address) :
    MeasurableSet {x : EdgeMarkedTree ℝ | codedCandidate increasing x b v w} := by
  have he (z : Address) := measurableSet_codedEligible increasing b v z
  have hl (z : Address) := measurable_edgeLabel v z
  unfold codedCandidate decodedCandidate
  apply (he w).inter
  rw [show (fun x : EdgeMarkedTree ℝ => ∀ z,
      decodedEligible increasing x (decodeBound x b) v z →
        if increasing then edgeLabel x v w ≤ edgeLabel x v z
          else edgeLabel x v z ≤ edgeLabel x v w) =
      ⋂ z, {x : EdgeMarkedTree ℝ |
        decodedEligible increasing x (decodeBound x b) v z →
          if increasing then edgeLabel x v w ≤ edgeLabel x v z
            else edgeLabel x v z ≤ edgeLabel x v w} by
        apply Set.ext
        intro x
        constructor
        · intro h
          apply Set.mem_iInter.mpr
          intro z
          exact h z
        · intro h z
          exact Set.mem_iInter.mp h z]
  apply MeasurableSet.iInter
  intro z
  exact (he z).imp (by cases increasing <;> exact measurableSet_le (hl _) (hl _))

private theorem measurableSet_existsUnique {r : EdgeMarkedTree ℝ → Address → Prop}
    (hr : ∀ w, MeasurableSet {x | r x w}) : MeasurableSet {x | ∃! w, r x w} := by
  unfold ExistsUnique
  measurability

private theorem measurableSet_codedTransition (increasing : Bool) (s t : CodedState) :
    MeasurableSet {x : EdgeMarkedTree ℝ | codedTransition increasing x s t} := by
  have hu := measurableSet_existsUnique
    (r := fun x w => codedCandidate increasing x s.1 s.2 w)
    (measurableSet_codedCandidate increasing s.1 s.2)
  have ht := measurableSet_codedCandidate increasing s.1 s.2 t.2
  unfold codedTransition
  measurability

private theorem measurableSet_chainTo (increasing : Bool) (l : List CodedState)
    (a b : CodedState) : MeasurableSet {x : EdgeMarkedTree ℝ |
      chainTo (codedTransition increasing x) a l b} := by
  induction l generalizing a with
  | nil => exact MeasurableSet.const _
  | cons c l ih =>
      exact (measurableSet_codedTransition increasing a c).inter (ih c)

private theorem measurableSet_codedReaches (increasing : Bool) (v w : Address) :
    MeasurableSet {x : EdgeMarkedTree ℝ | codedReaches increasing x v w} := by
  unfold codedReaches
  simp_rw [reflTransGen_iff_chainTo]
  have hc (b : Option Address) (l : List CodedState) :=
    measurableSet_chainTo increasing l (none, v) (b, w)
  have he (b : Option Address) := measurableSet_codedEligible increasing b w
  have hp := (measurableSet_present w).preimage
    (measurable_fst : Measurable (Prod.fst : EdgeMarkedTree ℝ → Tree))
  measurability

local instance : MeasurableSpace Address := ⊤
local instance (α : Type*) : MeasurableSpace (Option α) := ⊤

private theorem measurableSet_findReaches (v w : Address) :
    MeasurableSet {x : EdgeMarkedTree ℝ | FindReaches x v w} := by
  apply (measurableSet_codedReaches true v w).congr
  ext x
  change codedReaches true x v w ↔ FindReaches x v w
  rw [findReaches_iff]
  exact (decodedReaches_iff_coded true x v w).symm

private theorem measurableSet_ofindReaches (v w : Address) :
    MeasurableSet {x : EdgeMarkedTree ℝ | OFindReaches x v w} := by
  apply (measurableSet_codedReaches false v w).congr
  ext x
  change codedReaches false x v w ↔ OFindReaches x v w
  rw [ofindReaches_iff]
  exact (decodedReaches_iff_coded false x v w).symm

private theorem measurable_findStep (v : Address) : Measurable (fun x => findStep x v) := by
  apply measurable_to_countable'
  intro w
  change MeasurableSet {x : EdgeMarkedTree ℝ | findStep x v = w}
  have hr (z : Address) := measurableSet_findReaches v z
  have hu := measurableSet_existsUnique hr
  have heq : {x : EdgeMarkedTree ℝ | findStep x v = w} =
      {x | (∃! z, FindReaches x v z) ∧ FindReaches x v w} ∪
        {x | ¬(∃! z, FindReaches x v z) ∧ w = v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx
      by_cases h : ∃! z, FindReaches x v z
      · exact Or.inl ⟨h, hx ▸ findStep_spec h⟩
      · exact Or.inr ⟨h, hx.symm.trans (findStep_eq_self h)⟩
    · rintro (⟨h, hw⟩ | ⟨h, rfl⟩)
      · exact findStep_eq h hw
      · exact findStep_eq_self h
  rw [heq]
  exact (hu.inter (hr w)).union (hu.compl.inter (MeasurableSet.const _))

private theorem measurable_ofindStep (v : Address) : Measurable (fun x => ofindStep x v) := by
  apply measurable_to_countable'
  intro w
  change MeasurableSet {x : EdgeMarkedTree ℝ | ofindStep x v = w}
  have hr (z : Address) := measurableSet_ofindReaches v z
  have hu := measurableSet_existsUnique hr
  have heq : {x : EdgeMarkedTree ℝ | ofindStep x v = w} =
      {x | (∃! z, OFindReaches x v z) ∧ OFindReaches x v w} ∪
        {x | ¬(∃! z, OFindReaches x v z) ∧ w = v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx
      by_cases h : ∃! z, OFindReaches x v z
      · exact Or.inl ⟨h, hx ▸ ofindStep_spec h⟩
      · exact Or.inr ⟨h, hx.symm.trans (ofindStep_eq_self h)⟩
    · rintro (⟨h, hw⟩ | ⟨h, rfl⟩)
      · exact ofindStep_eq h hw
      · exact ofindStep_eq_self h
  rw [heq]
  exact (hu.inter (hr w)).union (hu.compl.inter (MeasurableSet.const _))

private theorem measurable_optionMap {β γ : Type*} [Countable β] [Countable γ]
    (f : β → γ) : Measurable (Option.map f) := by
  apply measurable_to_countable'
  intro z
  exact (Set.to_countable _).measurableSet

private theorem measurable_listFind (l : List ℕ) (f : EdgeMarkedTree ℝ → ℕ → Bool)
    (hf : ∀ i, Measurable (fun x => f x i)) :
    Measurable (fun x => l.find? (f x)) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
      have hfun : (fun x => (i :: l).find? (f x)) =
          fun x => if f x i then some i else l.find? (f x) := by
        funext x
        cases h : f x i <;> simp [h]
      rw [hfun]
      exact Measurable.ite (hf i (measurableSet_singleton true)) measurable_const ih

private theorem measurable_findStep_uncurried :
    Measurable (fun p : EdgeMarkedTree ℝ × Address => findStep p.1 p.2) :=
  measurable_from_prod_countable_left measurable_findStep

private theorem measurable_ofindStep_uncurried :
    Measurable (fun p : EdgeMarkedTree ℝ × Address => ofindStep p.1 p.2) :=
  measurable_from_prod_countable_left measurable_ofindStep

private theorem measurable_findIterate (i : ℕ) (v : Address) :
    Measurable (fun x => (findStep x)^[i] v) := by
  induction i generalizing v with
  | zero => exact measurable_const
  | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact measurable_findStep_uncurried.comp (measurable_id.prodMk (ih v))

private theorem measurable_ofindIterate (i : ℕ) (v : Address) :
    Measurable (fun x => (ofindStep x)^[i] v) := by
  induction i generalizing v with
  | zero => exact measurable_const
  | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact measurable_ofindStep_uncurried.comp (measurable_id.prodMk (ih v))

private theorem measurable_decide_eq {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq β]
    (f : EdgeMarkedTree ℝ → β) (hf : Measurable f) (b : β) :
    Measurable (fun x => decide (f x = b)) := by
  classical
  have h : Measurable (fun x => if f x = b then (true : Bool) else false) :=
    Measurable.ite (hf (measurableSet_singleton b)) measurable_const measurable_const
  convert h using 1
  ext x
  by_cases hx : f x = b <;> simp [hx]

private theorem measurable_findLabel (k : ℕ) (u : Address) :
    Measurable (fun x => findLabel k x u) := by
  unfold findLabel
  simpa [Option.map_eq_bind, Function.comp_def] using
    (measurable_optionMap (fun i : ℤ => i + 1)).comp
      ((measurable_optionMap (fun i : ℕ => (i : ℤ))).comp
        (measurable_listFind (List.range k) _ fun i =>
          measurable_decide_eq _ (measurable_findIterate i []) u))

private theorem measurable_ofindLabel (k : ℕ) (u : Address) :
    Measurable (fun x => ofindLabel k x u) := by
  unfold ofindLabel
  simpa [Option.map_eq_bind, Function.comp_def] using
    (measurable_optionMap (fun i : ℤ => -i)).comp
      ((measurable_optionMap (fun i : ℕ => (i : ℤ))).comp
        (measurable_listFind (List.range (k + 1)) _ fun i =>
          measurable_decide_eq _ (measurable_ofindIterate (i + 1) []) u))

private theorem measurable_optionOrElse :
    Measurable (fun p : VertexLabel × VertexLabel =>
      Option.orElse (show Option ℤ from p.1) (fun _ => show Option ℤ from p.2)) := by
  apply measurable_to_countable'
  intro z
  exact (Set.to_countable _).measurableSet

private theorem measurable_findOFindLabel (k k' : ℕ) (u : Address) :
    Measurable (fun x => findOFindLabel k k' x u) := by
  exact measurable_optionOrElse.comp ((measurable_findLabel k u).prodMk
    (measurable_ofindLabel k' u))

private theorem measurable_findLabelInfty (u : Address) :
    Measurable (fun x => findLabelInfty x u) := by
  classical
  let A := {x : EdgeMarkedTree ℝ | ∃ i, (findStep x)^[i] [] = u}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ i, {x : EdgeMarkedTree ℝ | (findStep x)^[i] [] = u} by ext; simp [A]]
    exact MeasurableSet.iUnion fun i => measurable_findIterate i [] (measurableSet_singleton u)
  unfold findLabelInfty
  apply Measurable.dite (s := {x : EdgeMarkedTree ℝ | ∃ i, (findStep x)^[i] [] = u})
    (f := fun x : {x : EdgeMarkedTree ℝ // ∃ i, (findStep x)^[i] [] = u} =>
      (some ((Nat.find x.property : ℤ) + 1) : Option ℤ)) ?_ measurable_const hA
  have hm : Measurable (fun x : A => Nat.find x.property) := by
    apply measurable_find (fun x => x.property)
    intro i
    exact (measurable_findIterate i []).comp measurable_subtype_coe (measurableSet_singleton u)
  exact (measurable_of_countable (β := Option ℤ) fun n : ℕ => some (n + 1)).comp hm

private theorem measurable_ofindLabelInfty (u : Address) :
    Measurable (fun x => ofindLabelInfty x u) := by
  classical
  let A := {x : EdgeMarkedTree ℝ | ∃ i, (ofindStep x)^[i + 1] [] = u}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ i, {x : EdgeMarkedTree ℝ | (ofindStep x)^[i + 1] [] = u} by
      ext; simp [A]]
    exact MeasurableSet.iUnion fun i =>
      measurable_ofindIterate (i + 1) [] (measurableSet_singleton u)
  unfold ofindLabelInfty
  apply Measurable.dite
    (s := {x : EdgeMarkedTree ℝ | ∃ i, (ofindStep x)^[i + 1] [] = u})
    (f := fun x : {x : EdgeMarkedTree ℝ // ∃ i, (ofindStep x)^[i + 1] [] = u} =>
      some (-(Nat.find x.property : ℤ))) ?_ measurable_const hA
  have hm : Measurable (fun x : A => Nat.find x.property) := by
    apply measurable_find (fun x => x.property)
    intro i
    exact (measurable_ofindIterate (i + 1) []).comp measurable_subtype_coe
      (measurableSet_singleton u)
  exact (measurable_of_countable (β := Option ℤ) fun n : ℕ => some (-(n : ℤ))).comp hm

private theorem measurable_findOFindLabelInfty (u : Address) :
    Measurable (fun x => findOFindLabelInfty x u) := by
  exact measurable_optionOrElse.comp ((measurable_findLabelInfty u).prodMk
    (measurable_ofindLabelInfty u))

private theorem measurable_pointedEVShape {label : EdgeMarkedTree ℝ → Address → VertexLabel}
    (hlabel : ∀ u, Measurable (fun x => label x u)) :
    Measurable (fun x => pointedEVShape (label x) x) := by
  have hbody : @Measurable (EdgeMarkedTree ℝ)
      (PointedEdgeMarkedTree (ℝ × VertexLabel)) _ _ (fun x : EdgeMarkedTree ℝ =>
      pointedShape (x.1, fun u => (x.2 u,
        if u = [] then (none : VertexLabel) else label x u))) := by
    apply (measurable_pointedShape (α := ℝ × VertexLabel)).comp
    apply Measurable.prodMk measurable_fst
    exact measurable_pi_iff.mpr fun u => ((measurable_pi_apply u).comp measurable_snd).prodMk
      (Measurable.ite (MeasurableSet.const _) measurable_const (hlabel u))
  exact pointedEVMeasurableEquiv.measurable_invFun.comp ((hlabel []).prodMk hbody)

private theorem measurable_descend_pointed {F : PointedEdgeMarkedTree ℝ → PointedEVTree}
    (h : Measurable (F ∘ pointedShape)) : Measurable F := by
  have heq := (continuous_pointedShape (α := ℝ)).measurable.map_measurableSpace_eq
    (f := pointedShape) Quotient.mk_surjective
  intro s hs
  rw [← heq]
  exact h hs

private theorem measurableSet_pointed_descend {B : PointedEdgeMarkedTree ℝ → Prop}
    (h : MeasurableSet {x : EdgeMarkedTree ℝ | B (pointedShape x)}) :
    MeasurableSet {q | B q} := by
  have heq := (continuous_pointedShape (α := ℝ)).measurable.map_measurableSpace_eq
    (f := pointedShape) Quotient.mk_surjective
  rw [← heq]
  exact h

private theorem measurableSet_rawGenuineLabelsDistinct_aux :
    MeasurableSet {x : EdgeMarkedTree ℝ | GenuineLabelsDistinct x} := by
  have hp (u : Address) : MeasurableSet {x : EdgeMarkedTree ℝ | Present x.1 u} :=
    (measurableSet_present u).preimage measurable_fst
  unfold GenuineLabelsDistinct
  measurability

private theorem measurableSet_pointedLimitGood :
    MeasurableSet {q : PointedEdgeMarkedTree ℝ |
      PointedOneEnded q ∧ PointedNoInfiniteIncreasingPath q ∧
        PointedNoInfiniteDecreasingPath q ∧ pointedGenuineLabelsDistinct q} := by
  apply measurableSet_pointed_descend
  have hone := (measurableSet_oneEnded.preimage
    (measurable_fst : Measurable (Prod.fst : EdgeMarkedTree ℝ → Tree)))
  have hall := hone.inter (measurableSet_noInfiniteIncreasingPath.inter
    (measurableSet_noInfiniteDecreasingPath.inter
      measurableSet_rawGenuineLabelsDistinct_aux))
  apply hall.congr
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    pointedOneEnded_shape, pointedNoInfiniteIncreasingPath_shape,
    pointedNoInfiniteDecreasingPath_shape, pointedGenuineLabelsDistinct_shape]

private theorem measurable_pointedFindOFind_aux (k k' : ℕ) :
    Measurable (pointedFindOFind k k') := by
  apply measurable_descend_pointed
  simpa only [Function.comp_def, pointedFindOFind_shape] using
    measurable_pointedEVShape (label := fun x => findOFindLabel k k' x)
      (measurable_findOFindLabel k k')

private theorem measurable_pointedFindOFindInfty_aux :
    Measurable pointedFindOFindInfty := by
  apply measurable_descend_pointed
  simpa only [Function.comp_def, pointedFindOFindInfty_shape] using
    measurable_pointedEVShape (label := fun x => findOFindLabelInfty x)
      measurable_findOFindLabelInfty

end BGW.Spine

end
