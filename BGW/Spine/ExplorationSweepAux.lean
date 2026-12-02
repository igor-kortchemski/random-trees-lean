/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Spine.ExplorationCore
import all BGW.Spine.ExplorationCycleTreeAux
import Mathlib.Data.Finset.Sort

/-!
# Ordered edge sweeps and greedy exploration

Private proof that applying all edge transpositions in increasing label order executes the
finite greedy Find chain. Decreasing order gives OFind. A processed-prefix invariant keeps
track of the preceding edge label and terminal eligibility.
-/

@[expose] public section

noncomputable section

open Filter Set
open BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine

private def sweepSwap (u v : Address) : Address :=
  if v = u then v.dropLast else if v = u.dropLast then u else v

private def sweepStep {x : EdgeMarkedTree ℝ} (u : {u : Address // Present x.1 u})
    (s : Option ℝ × Address) : Option ℝ × Address :=
  if s.2 = u.1 ∨ s.2 = u.1.dropLast then (some (x.2 u.1), sweepSwap u.1 s.2) else s

private def sweepState {x : EdgeMarkedTree ℝ}
    (l : List {u : Address // Present x.1 u}) (s : Option ℝ × Address) :
    Option ℝ × Address :=
  l.foldl (fun s u => sweepStep u s) s

private def sweepOrder (inc : Bool) {x : EdgeMarkedTree ℝ}
    (u v : {u : Address // Present x.1 u}) : Prop :=
  if inc then x.2 u.1 < x.2 v.1 else x.2 v.1 < x.2 u.1

private def sweepEdgeAddress (u v : Address) : Address :=
  if u ≠ [] ∧ v = u.dropLast then u else v

private theorem sweepEdgeAddress_ne_nil {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : sweepEdgeAddress u v ≠ [] := by
  unfold sweepEdgeAddress
  split_ifs with hh
  · exact hh.1
  · rcases h.2.2 with huv | hvu
    · exact (hh ⟨huv.1, huv.2.symm⟩).elim
    · exact hvu.1

private theorem sweepEdgeAddress_present {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : Present x.1 (sweepEdgeAddress u v) := by
  unfold sweepEdgeAddress
  split_ifs
  · exact h.1
  · exact h.2.1

private def sweepEdgeVertex {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : {u : Address // Present x.1 u} :=
  ⟨sweepEdgeAddress u v, sweepEdgeAddress_present h⟩

private theorem sweepEdgeLabel {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeLabel x u v = x.2 (sweepEdgeAddress u v) := by
  by_cases huv : u ≠ [] ∧ v = u.dropLast
  · rw [sweepEdgeAddress, ite_eq_left huv]
    exact edgeLabel_eq_mark_left h huv.1 huv.2
  · rw [sweepEdgeAddress, ite_eq_right huv]
    rcases h.2.2 with huv' | hvu
    · exact (huv ⟨huv'.1, huv'.2.symm⟩).elim
    · exact edgeLabel_eq_mark_right h hvu.1 hvu.2.symm

private theorem sweepSwap_spec {x : EdgeMarkedTree ℝ}
    {u : {u : Address // Present x.1 u}} {v : Address}
    (hne : u.1 ≠ []) (hv : Present x.1 v) (h : v = u.1 ∨ v = u.1.dropLast) :
    TreeAdjacent x.1 v (sweepSwap u.1 v) ∧ edgeLabel x v (sweepSwap u.1 v) = x.2 u.1 := by
  rcases h with rfl | rfl
  · simp only [sweepSwap]
    have hadj : TreeAdjacent x.1 u.1 u.1.dropLast :=
      ⟨u.2, pointed_present_dropLast u.2, Or.inl ⟨hne, rfl⟩⟩
    exact ⟨hadj, edgeLabel_eq_mark_left hadj hne rfl⟩
  · have hne' : ¬u.1.dropLast = u.1 := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_dropLast] at hlen
      have hpos := List.length_pos_iff.mpr hne
      omega
    simp only [sweepSwap, ite_eq_right hne']
    have hadj : TreeAdjacent x.1 u.1.dropLast u.1 :=
      ⟨pointed_present_dropLast u.2, u.2, Or.inr ⟨hne, rfl⟩⟩
    exact ⟨hadj, edgeLabel_eq_mark_right hadj hne rfl⟩

private theorem sweepPresent_swap {x : EdgeMarkedTree ℝ}
    {u : {u : Address // Present x.1 u}} {v : Address} (hv : Present x.1 v) :
    Present x.1 (sweepSwap u.1 v) := by
  unfold sweepSwap
  split_ifs
  · exact pointed_present_dropLast hv
  · exact u.2
  · exact hv

private theorem sweepNotEligible_of_order {inc : Bool} {x : EdgeMarkedTree ℝ}
    {q head : {u : Address // Present x.1 u}} {v w : Address}
    (hadj : TreeAdjacent x.1 v w) (hq : sweepEdgeVertex hadj = q)
    (hord : sweepOrder inc q head) :
    ¬explorationEligible inc x (some (x.2 head.1)) v w := by
  intro he
  have hlt := he.2 (x.2 head.1) rfl
  rw [sweepEdgeLabel hadj, show sweepEdgeAddress v w = q.1 from congrArg Subtype.val hq] at hlt
  cases inc <;> simp only [sweepOrder, Bool.false_eq_true, ↓reduceIte] at hord hlt
  · exact (lt_asymm hord hlt)
  · exact (lt_asymm hlt hord)

private theorem sweepCandidate_le_of_order {inc : Bool} {x : EdgeMarkedTree ℝ}
    {q head : {u : Address // Present x.1 u}} {v w : Address}
    (hadj : TreeAdjacent x.1 v w) (hq : sweepEdgeVertex hadj = q)
    (hord : sweepOrder inc head q) :
    if inc then x.2 head.1 ≤ edgeLabel x v w else edgeLabel x v w ≤ x.2 head.1 := by
  rw [sweepEdgeLabel hadj, show sweepEdgeAddress v w = q.1 from congrArg Subtype.val hq]
  cases inc <;> simp only [sweepOrder, Bool.false_eq_true, ↓reduceIte] at hord ⊢
  · exact hord.le
  · exact hord.le

private theorem sweepApply_of_edgeVertex_eq {x : EdgeMarkedTree ℝ}
    {u v : Address} (h : TreeAdjacent x.1 u v)
    (head : {u : Address // Present x.1 u})
    (hq : sweepEdgeVertex h = head) : u = head.1 ∨ u = head.1.dropLast := by
  rcases h.2.2 with huv | hvu
  · have hleft : sweepEdgeAddress u v = u := by
      unfold sweepEdgeAddress
      exact ite_eq_left ⟨huv.1, huv.2.symm⟩
    have heq : u = head.1 := hleft ▸ congrArg Subtype.val hq
    exact Or.inl heq
  · have hright : sweepEdgeAddress u v = v := by
      unfold sweepEdgeAddress
      exact ite_eq_right (by
        intro hn
        rcases hn with ⟨hne, hdrop⟩
        have hl := congrArg List.length hdrop
        have hp := congrArg List.length hvu.2
        simp only [List.length_dropLast] at hl hp
        have hu0 := List.length_pos_iff.mpr hne
        have hv0 := List.length_pos_iff.mpr hvu.1
        omega)
    have heq : v = head.1 := hright ▸ congrArg Subtype.val hq
    exact Or.inr (heq ▸ hvu.2.symm)

private theorem treePerm_append {x : EdgeMarkedTree ℝ}
    (l₁ l₂ : List {u : Address // Present x.1 u}) :
    treePerm (l₁ ++ l₂) = treePerm l₁ * treePerm l₂ := by
  simp only [treePerm, List.map_append, List.prod_append]

private theorem treePerm_single_apply {x : EdgeMarkedTree ℝ}
    (u v : {u : Address // Present x.1 u}) :
    (treePerm [u] v).1 = sweepSwap u.1 v.1 := by
  change (Equiv.swap u (treeParent u) v).1 = sweepSwap u.1 v.1
  rw [Equiv.swap_apply_def]
  by_cases hv : v = u
  · rw [ite_eq_left hv]
    subst v
    simp [sweepSwap, treeParent]
  · rw [ite_eq_right hv]
    by_cases hp : v = treeParent u
    · rw [ite_eq_left hp]
      have hraw : v.1 = u.1.dropLast := congrArg Subtype.val hp
      have hvraw : v.1 ≠ u.1 := fun h => hv (Subtype.ext h)
      simp only [sweepSwap, ite_eq_right hvraw, ite_eq_left hraw]
    · rw [ite_eq_right hp]
      have hraw : v.1 ≠ u.1.dropLast := fun h => hp (Subtype.ext h)
      have hvraw : v.1 ≠ u.1 := fun h => hv (Subtype.ext h)
      simp [sweepSwap, hraw, hvraw]

private theorem treePerm_reverse_apply {x : EdgeMarkedTree ℝ}
    (l : List {u : Address // Present x.1 u})
    (v : {u : Address // Present x.1 u}) :
    (treePerm l.reverse v).1 = l.foldl (fun w u => sweepSwap u.1 w) v.1 := by
  induction l generalizing v with
  | nil => rfl
  | cons u l ih =>
    rw [List.reverse_cons, treePerm_append, Equiv.Perm.mul_apply, List.foldl_cons]
    rw [ih, treePerm_single_apply]

private theorem sweepState_address {x : EdgeMarkedTree ℝ}
    (l : List {u : Address // Present x.1 u}) (s : Option ℝ × Address) :
    (sweepState l s).2 = l.foldl (fun w u => sweepSwap u.1 w) s.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons u l ih =>
    simp only [List.foldl_cons]
    change (sweepState l (sweepStep u s)).2 = _
    rw [ih]
    unfold sweepStep
    split_ifs with h
    · rfl
    · simp only [sweepSwap, ite_eq_right (not_or.mp h).1, ite_eq_right (not_or.mp h).2]

private theorem sweep_chain {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) (before l : List {u : Address // Present x.1 u})
    (hp : List.Pairwise (sweepOrder inc) (before ++ l))
    (hcomplete : ∀ u, u.1 ≠ [] → u ∈ before ++ l)
    (s : Option ℝ × Address) (hspresent : Present x.1 s.2)
    (hbound : s.1 = none ∨ ∃ u ∈ before, s.1 = some (x.2 u.1))
    (hbefore : ∀ (z : Address) (hadj : TreeAdjacent x.1 s.2 z),
      sweepEdgeVertex hadj ∈ before → ¬explorationEligible inc x s.1 s.2 z)
    (hne : ∀ u ∈ before ++ l, u.1 ≠ []) :
    Relation.ReflTransGen (explorationTransition inc x) s (sweepState l s) ∧
      ∀ (z : Address),
        ¬explorationEligible inc x (sweepState l s).1 (sweepState l s).2 z := by
  induction l generalizing before s with
  | nil =>
    simp only [sweepState, List.foldl_nil]
    refine ⟨Relation.ReflTransGen.refl, fun z he => ?_⟩
    have hadj := he.1
    exact hbefore z hadj (by
      simpa only [List.append_nil] using
        hcomplete (sweepEdgeVertex hadj) (sweepEdgeAddress_ne_nil hadj)) he
  | cons u l ih =>
    have hp' : List.Pairwise (sweepOrder inc) ((before ++ [u]) ++ l) := by
      simpa [List.append_assoc] using hp
    have hcomplete' : ∀ v, v.1 ≠ [] → v ∈ (before ++ [u]) ++ l := by
      simpa [List.append_assoc] using hcomplete
    have hne' : ∀ v ∈ (before ++ [u]) ++ l, v.1 ≠ [] := by
      simpa [List.append_assoc] using hne
    have hparts := List.pairwise_append.mp hp
    have htail : List.Pairwise (sweepOrder inc) (u :: l) := hparts.2.1
    have hcross : ∀ v ∈ before, sweepOrder inc v u := by
      intro v hv
      exact hparts.2.2 v hv u (by simp)
    have hsuffix : ∀ v ∈ l, sweepOrder inc u v := by
      intro v hv
      exact List.rel_of_pairwise_cons htail hv
    have hunext : u.1 ≠ [] := hne u (by simp)
    by_cases happ : s.2 = u.1 ∨ s.2 = u.1.dropLast
    · have hspec := sweepSwap_spec (x := x) hunext hspresent happ
      have hnextpresent : Present x.1 (sweepStep u s).2 := by
        unfold sweepStep
        rw [ite_eq_left happ]
        exact sweepPresent_swap hspresent
      have hnextbound : (sweepStep u s).1 = none ∨
          ∃ v ∈ before ++ [u], (sweepStep u s).1 = some (x.2 v.1) := by
        refine Or.inr ⟨u, by simp, ?_⟩
        unfold sweepStep
        rw [ite_eq_left happ]
      have hnextbefore : ∀ (z : Address) (hadj : TreeAdjacent x.1 (sweepStep u s).2 z),
          sweepEdgeVertex hadj ∈ before ++ [u] →
          ¬explorationEligible inc x (sweepStep u s).1 (sweepStep u s).2 z := by
        intro z hadj hq he
        have hadj' : TreeAdjacent x.1 (sweepSwap u.1 s.2) z := by
          simpa [sweepStep, happ] using hadj
        have hqv : sweepEdgeVertex hadj = sweepEdgeVertex hadj' :=
          Subtype.ext (congrArg (fun w => sweepEdgeAddress w z) (by simp [sweepStep, happ]))
        rcases List.mem_append.mp hq with hq | hq
        · have hord : sweepOrder inc (sweepEdgeVertex hadj') u := by
            rw [← hqv]
            exact hcross _ hq
          have he' : explorationEligible inc x (some (x.2 u.1)) (sweepSwap u.1 s.2) z := by
            simpa [sweepStep, happ] using he
          exact sweepNotEligible_of_order hadj' rfl hord he'
        · have hu : sweepEdgeVertex hadj = u := by simpa using hq
          have hqu : sweepEdgeVertex hadj' = u := hqv ▸ hu
          have hraw : sweepEdgeAddress (sweepSwap u.1 s.2) z = u.1 :=
            congrArg Subtype.val hqu
          have heRaw : explorationEligible inc x (some (x.2 u.1)) (sweepSwap u.1 s.2) z := by
            simpa [sweepStep, happ] using he
          have he' := heRaw.2 (x.2 u.1) rfl
          rw [sweepEdgeLabel hadj', hraw] at he'
          cases inc <;> simp at he'
      obtain ⟨hrec, hterm⟩ := ih (before ++ [u]) hp' hcomplete' (sweepStep u s)
        hnextpresent hnextbound hnextbefore hne'
      refine ⟨?_, hterm⟩
      have hstart : explorationTransition inc x s (sweepStep u s) := by
        have helig : explorationEligible inc x s.1 s.2 (sweepSwap u.1 s.2) := by
          refine ⟨hspec.1, fun r hr => ?_⟩
          rw [hspec.2]
          rcases hbound with hb | ⟨q, hq, hsb⟩
          · rw [hb] at hr
            contradiction
          · have hrq : r = x.2 q.1 := (Option.some.inj (hsb.symm.trans hr)).symm
            subst r
            have hord := hcross q hq
            cases inc <;> simpa [sweepOrder] using hord
        have hcand : explorationCandidate inc x s.1 s.2 (sweepSwap u.1 s.2) := by
          refine ⟨helig, fun z hz => ?_⟩
          have hq := hcomplete (sweepEdgeVertex hz.1) (sweepEdgeAddress_ne_nil hz.1)
          rcases List.mem_append.mp hq with hq | hq
          · exact (hbefore z hz.1 hq hz).elim
          · rcases List.mem_cons.mp hq with hq | hq
            · have heq : sweepEdgeAddress s.2 z = u.1 := congrArg Subtype.val hq
              rw [sweepEdgeLabel hz.1, heq, hspec.2]
              cases inc <;> simp
            · rw [hspec.2]
              exact sweepCandidate_le_of_order (inc := inc) (q := sweepEdgeVertex hz.1)
                (head := u) hz.1 rfl (hsuffix _ hq)
        unfold sweepStep
        rw [ite_eq_left happ]
        refine ⟨⟨sweepSwap u.1 s.2, hcand, ?_⟩, hcand, ?_⟩
        · intro z hz
          exact explorationCandidate_eq_of_genuineLabelsDistinct hdistinct hz hcand
        · exact congrArg some hspec.2.symm
      exact Relation.ReflTransGen.head hstart hrec
    · have hstep : sweepStep u s = s := ite_eq_right happ
      have hrec := ih (before ++ [u]) hp' hcomplete' s hspresent
        (by
          rcases hbound with hb | ⟨q, hq, hsb⟩
          · exact Or.inl hb
          · exact Or.inr ⟨q, by simp [hq], hsb⟩)
        (by
          intro z hadj hq he
          rcases List.mem_append.mp hq with hq | hq
          · exact hbefore z hadj hq he
          · have hu : sweepEdgeVertex hadj = u := by simpa using hq
            exact happ (sweepApply_of_edgeVertex_eq hadj u hu))
        hne'
      simpa only [sweepState, List.foldl_cons, hstep] using hrec

private theorem reach_present_of_sweep {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address} {s : Option ℝ × Address}
    (hchain : Relation.ReflTransGen (explorationTransition inc x) (none, v) s)
    (hv : Present x.1 v) : Present x.1 s.2 := by
  rcases hchain.cases_tail with heq | ⟨a, hchain, hlast⟩
  · cases heq
    exact hv
  · exact hlast.2.1.1.1.2.1

private theorem sweep_reaches {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) (l : List {u : Address // Present x.1 u})
    (hp : List.Pairwise (sweepOrder inc) l)
    (hcomplete : ∀ u, u.1 ≠ [] → u ∈ l) (hne : ∀ u ∈ l, u.1 ≠ [])
    (v : {u : Address // Present x.1 u}) :
    explorationReaches inc x v.1 (treePerm l.reverse v).1 := by
  let s0 : Option ℝ × Address := (none, v.1)
  let sf := sweepState l s0
  have hbefore : ∀ (z : Address) (hadj : TreeAdjacent x.1 s0.2 z),
      sweepEdgeVertex hadj ∈ [] → ¬explorationEligible inc x s0.1 s0.2 z := by
    simp
  obtain ⟨hc, ht⟩ := sweep_chain hdistinct [] l (by simpa using hp)
    (by simpa using hcomplete) s0 v.2 (Or.inl rfl) hbefore (by simpa using hne)
  have hpre : Present x.1 sf.2 := reach_present_of_sweep hc v.2
  have haddr : sf.2 = (treePerm l.reverse v).1 := by
    exact (sweepState_address l s0).trans (treePerm_reverse_apply l v).symm
  have hpre' : Present x.1 (treePerm l.reverse v).1 := haddr ▸ hpre
  refine ⟨sf.1, ?_, hpre', ?_⟩
  · have hsf : sweepState l s0 = (sf.1, (treePerm l.reverse v).1) :=
      Prod.ext rfl haddr
    rw [hsf] at hc
    exact hc
  · intro z helig
    have he' : explorationEligible inc x sf.1 sf.2 z := by
      rw [haddr]
      exact helig
    exact ht z he'

private theorem sweep_findStep {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) (l : List {u : Address // Present x.1 u})
    (hp : List.Pairwise (sweepOrder true) l)
    (hcomplete : ∀ u, u.1 ≠ [] → u ∈ l) (hne : ∀ u ∈ l, u.1 ≠ [])
    (v : {u : Address // Present x.1 u}) :
    findStep x v.1 = (treePerm l.reverse v).1 := by
  apply findStep_eq (existsUnique_findReaches_of_genuineLabelsDistinct hdistinct
    ⟨treePerm l.reverse v |>.1, sweep_reaches hdistinct l hp hcomplete hne v⟩)
  exact sweep_reaches hdistinct l hp hcomplete hne v

private theorem sweep_ofindStep {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) (l : List {u : Address // Present x.1 u})
    (hp : List.Pairwise (sweepOrder false) l)
    (hcomplete : ∀ u, u.1 ≠ [] → u ∈ l) (hne : ∀ u ∈ l, u.1 ≠ [])
    (v : {u : Address // Present x.1 u}) :
    ofindStep x v.1 = (treePerm l.reverse v).1 := by
  apply ofindStep_eq (existsUnique_ofindReaches_of_genuineLabelsDistinct hdistinct
    ⟨treePerm l.reverse v |>.1, sweep_reaches (inc := false) hdistinct l hp hcomplete hne v⟩)
  exact sweep_reaches (inc := false) hdistinct l hp hcomplete hne v

end BGW.Spine

end
