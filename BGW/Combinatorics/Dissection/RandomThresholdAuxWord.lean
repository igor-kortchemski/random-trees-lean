/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.SurvivalBridges
import BGW.LocallyFinite.Normalization
import BGW.LocallyFinite.FiniteTreeEvent

/-!
# Ancestral-word masses for the random-threshold estimate

A spinal word specifies both an address and the degrees along it. Summing out the
off-path subtrees gives the product of the offspring masses of the specified degrees.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
open BGW.LocallyFinite BGW.StableTrees.LeafConditioning

namespace BGW.Combinatorics.Dissection.RandomThresholdAux

private abbrev AncestralStep := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}

private def childIndex (s : AncestralStep) : Fin s.1.1 :=
  ⟨s.1.2 - 1, by have := s.2; omega⟩

private def realizes : {h : ℕ} → (Fin h → AncestralStep) → PlaneTree → Prop
  | 0, _, _ => True
  | h + 1, w, t =>
    ∃ f : Fin (w 0).1.1 → PlaneTree,
      t = .node (List.ofFn f) ∧ realizes (fun i : Fin h => w i.succ) (f (childIndex (w 0)))

private theorem realizes_node {h k : ℕ} (w : Fin (h + 1) → AncestralStep)
    (f : Fin k → PlaneTree) :
    realizes w (.node (List.ofFn f)) ↔
      ∃ e : (w 0).1.1 = k,
        realizes (fun i : Fin h => w i.succ) (f (Fin.cast e (childIndex (w 0)))) := by
  constructor
  · rintro ⟨g, hg, hw⟩
    have e := congrArg PlaneTree.rootDegree hg.symm
    simp only [PlaneTree.rootDegree_node, List.length_ofFn] at e
    subst k
    have hfg : f = g := List.ofFn_injective (by
      simpa only [PlaneTree.children_node] using congrArg PlaneTree.children hg)
    exact ⟨rfl, hfg.symm ▸ hw⟩
  · rintro ⟨e, hw⟩
    subst k
    exact ⟨f, rfl, hw⟩

private def treeTupleEquiv : (Σ k : ℕ, Fin k → PlaneTree) ≃ PlaneTree :=
  List.equivSigmaTuple.symm.trans
    { toFun := PlaneTree.node
      invFun := PlaneTree.children
      left_inv := PlaneTree.children_node
      right_inv := fun t => by cases t; rw [PlaneTree.children_node] }

private theorem tsum_prod_children {α : Type*} :
    ∀ (k : ℕ) (g : Fin k → α → ℝ≥0∞),
      (∑' f : Fin k → α, ∏ i, g i (f i)) = ∏ i, ∑' b, g i b
  | 0, g => by simp
  | k + 1, g => by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => α).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left]
    rw [tsum_prod_children k (fun i => g i.succ), ENNReal.tsum_mul_right]

private theorem tsum_select_child {α : Type*} {k : ℕ} (j : Fin k) (a : α → ℝ≥0∞)
    (ha : ∑' x, a x = 1) (P : α → Prop) :
    (∑' f : Fin k → α, if P (f j) then ∏ i, a (f i) else 0) =
      ∑' x, if P x then a x else 0 := by
  classical
  let g : Fin k → α → ℝ≥0∞ := fun i x => if i = j ∧ ¬ P x then 0 else a x
  calc
    _ = ∑' f : Fin k → α, ∏ i, g i (f i) := by
      apply tsum_congr
      intro f
      by_cases hp : P (f j)
      · rw [ite_eq_left hp]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = j <;> simp [g, hi, hp]
      · rw [ite_eq_right hp, Finset.prod_eq_zero (Finset.mem_univ j)]
        simp [g, hp]
    _ = _ := by
      rw [tsum_prod_children, Finset.prod_eq_single j]
      · apply tsum_congr
        intro x
        by_cases hp : P x <;> simp [g, hp]
      · intro i _ hi
        simpa [g, hi] using ha
      · simp

private theorem tsum_realizes (p : ℕ → ℝ≥0∞) (hp : ∑' t, PlaneTree.weight p t = 1) :
    ∀ {h : ℕ} (w : Fin h → AncestralStep),
      (∑' t : PlaneTree, if realizes w t then PlaneTree.weight p t else 0) =
        ∏ i, p (w i).1.1 := by
  classical
  intro h
  induction h with
  | zero =>
    intro w
    simpa [realizes] using hp
  | succ h ih =>
    intro w
    let k := (w 0).1.1
    rw [← treeTupleEquiv.tsum_eq, ENNReal.tsum_sigma', tsum_eq_single k]
    · let v : Fin h → AncestralStep := fun i => w i.succ
      have he (f : Fin k → PlaneTree) :
          realizes w (.node (List.ofFn f)) ↔ realizes v (f (childIndex (w 0))) := by
        rw [realizes_node]
        exact ⟨fun ⟨_, hf⟩ => hf, fun hf => ⟨rfl, hf⟩⟩
      change (∑' f : Fin k → PlaneTree,
        if realizes w (.node (List.ofFn f)) then PlaneTree.weight p (.node (List.ofFn f))
        else 0) = _
      simp_rw [he, PlaneTree.weight_node_ofFn, ← mul_ite_zero]
      rw [ENNReal.tsum_mul_left, tsum_select_child _ _ hp, ih, Fin.prod_univ_succ]

    · intro l hl
      refine (tsum_congr fun f => ?_).trans tsum_zero
      have hn : ¬ realizes w (.node (List.ofFn f)) := by
        rw [realizes_node]
        exact fun ⟨e, _⟩ => hl e.symm
      exact ite_eq_right hn

private theorem finiteTreeEvent_mass (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (P : PlaneTree → Prop) :
    bienaymeLaw μ (finiteTreeEvent P) =
      ∑' t : PlaneTree, if P t then PlaneTree.weight (fun k => μ {k}) t else 0 := by
  classical
  have he : finiteTreeEvent P = ⋃ t : {t : PlaneTree // P t}, {t.1.toLocallyFinite} := by
    ext T
    simp only [finiteTreeEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht, hp⟩ => ⟨⟨t, hp⟩, ht.symm⟩,
      fun ⟨t, ht⟩ => ⟨t, ht.symm, t.2⟩⟩
  rw [he, measure_iUnion]
  · let S : Set PlaneTree := {t | P t}
    let f := PlaneTree.weight (fun k => μ {k})
    calc
      _ = ∑' t : S, f t := tsum_congr fun t => bienaymeLaw_toLocallyFinite μ t.1
      _ = ∑' t : PlaneTree, S.indicator f t := tsum_subtype S f
      _ = _ := tsum_congr fun t => by
        simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, f]
  · intro t s hts
    apply Set.disjoint_singleton.2
    exact fun h => hts (Subtype.ext (PlaneTree.toLocallyFinite_injective h))
  · exact fun _ => measurableSet_singleton _

private theorem ancestralWord_product (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    {h : ℕ} (w : Fin h → AncestralStep) :
    bienaymeLaw μ.toMeasure (finiteTreeEvent (realizes w)) =
      ∏ i, μ (w i).1.1 := by
  have hn : μ.toMeasure {1} ≠ 1 := by
    simp [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1), hμ1]
  have hp := tsum_weight_eq_one μ.toMeasure hmean.le hn
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hp
  rw [finiteTreeEvent_mass]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact tsum_realizes μ hp w

end BGW.Combinatorics.Dissection.RandomThresholdAux
