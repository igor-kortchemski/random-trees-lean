/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Combinatorics.Dissection.RandomThresholdAuxWord
import BGW.Combinatorics.Dissection.Exploration
import BGW.Combinatorics.Dissection.DualTree

/-!
# Ancestral words and finite exploration heights

The address encoded by an ancestral word is the list of its zero-based child indices.
After planting, the word describes all strict ancestors below the extra root.
-/

open BGW.PlaneTree
open scoped BigOperators Classical

namespace BGW.Combinatorics.Dissection.RandomThresholdAux

private theorem exists_unplanted_address {t : PlaneTree} {u : List ℕ}
    (hu : t.plant.IsVertex u) (hne : u ≠ []) :
    ∃ v, u = 0 :: v ∧ t.IsVertex v := by
  cases u with
  | nil => exact (hne rfl).elim
  | cons j v =>
    cases j with
    | zero =>
      refine ⟨v, rfl, ?_⟩
      simpa [IsVertex, PlaneTree.plant, fringe?_node_cons] using hu
    | succ j =>
      simp [IsVertex, PlaneTree.plant] at hu

private def wordAddress {h : ℕ} (w : Fin h → AncestralStep) : List ℕ :=
  List.ofFn fun i => (w i).1.2 - 1

private theorem wordAddress_succ {h : ℕ} (w : Fin (h + 1) → AncestralStep) :
    wordAddress w = ((w 0).1.2 - 1) :: wordAddress (fun i : Fin h => w i.succ) :=
  List.ofFn_succ

private theorem exists_realizes_address {t : PlaneTree} {u : List ℕ} (hu : t.IsVertex u) :
    ∃ w : Fin u.length → AncestralStep, wordAddress w = u ∧ realizes w t := by
  induction u generalizing t with
  | nil =>
    exact ⟨Fin.elim0, List.ofFn_zero, trivial⟩
  | cons j u ih =>
    cases t with
    | node ts =>
      unfold IsVertex at hu
      simp only [fringe?_node_cons] at hu
      cases hj : ts[j]? with
      | none => simp [hj] at hu
      | some s =>
        have hs : s.IsVertex u := by simpa [IsVertex, hj] using hu
        obtain ⟨tail, haddr, htail⟩ := ih hs
        obtain ⟨hj', hjs⟩ := List.getElem?_eq_some_iff.mp hj
        let head : AncestralStep := ⟨(ts.length, j + 1), by omega⟩
        refine ⟨Fin.cons head tail, ?_, ?_⟩
        · rw [wordAddress_succ]
          simp [head, haddr]
        · simp only [realizes, Fin.cons_zero, Fin.cons_succ]
          refine ⟨ts.get, congrArg PlaneTree.node (List.ofFn_get ts).symm, ?_⟩
          change realizes tail ts[j]
          rwa [hjs]

private theorem lookup_wordChild (s : AncestralStep) (f : Fin s.1.1 → PlaneTree) :
    (List.ofFn f)[s.1.2 - 1]? = some (f (childIndex s)) := by
  rw [List.getElem?_eq_getElem (by
    rw [List.length_ofFn]
    exact (childIndex s).2)]
  simp [childIndex]

private theorem realized_degree {h : ℕ} {w : Fin h → AncestralStep} {t : PlaneTree}
    (hw : realizes w t) (i : Fin h) :
    t.degreeAt ((wordAddress w).take i) = (w i).1.1 := by
  induction h generalizing t with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    obtain ⟨f, rfl, ht⟩ := hw
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [PlaneTree.degreeAt]
    · rw [wordAddress_succ]
      have hf := lookup_wordChild (w 0) f
      simp only [Fin.val_succ, List.take_succ_cons, PlaneTree.degreeAt, fringe?_node_cons, hf,
        Option.bind_some]
      exact ih ht j

private theorem realizes_isVertex {h : ℕ} {w : Fin h → AncestralStep} {t : PlaneTree}
    (hw : realizes w t) : t.IsVertex (wordAddress w) := by
  induction h generalizing t with
  | zero => simp [wordAddress]
  | succ h ih =>
    obtain ⟨f, rfl, ht⟩ := hw
    rw [wordAddress_succ, IsVertex, fringe?_node_cons]
    have hf := lookup_wordChild (w 0) f
    rw [hf, Option.bind_some]
    exact ih ht

private theorem realizes_of_address_degree {h : ℕ} {w : Fin h → AncestralStep} {t : PlaneTree}
    (hv : t.IsVertex (wordAddress w))
    (hd : ∀ i : Fin h, t.degreeAt ((wordAddress w).take i) = (w i).1.1) :
    realizes w t := by
  induction h generalizing t with
  | zero => trivial
  | succ h ih =>
    cases t with
    | node ts =>
      have hlen : ts.length = (w 0).1.1 := by
        simpa [PlaneTree.degreeAt] using hd 0
      let f : Fin (w 0).1.1 → PlaneTree := fun j => ts.get (Fin.cast hlen.symm j)
      have hts : List.ofFn f = ts := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i _ _
          simp [f]
      rw [← hts] at hv hd ⊢
      have hf := lookup_wordChild (w 0) f
      rw [wordAddress_succ, IsVertex, fringe?_node_cons, hf, Option.bind_some] at hv
      refine ⟨f, rfl, ih hv (fun i => ?_)⟩
      simpa only [wordAddress_succ, Fin.val_succ, List.take_succ_cons, PlaneTree.degreeAt,
        fringe?_node_cons, hf, Option.bind_some] using hd i.succ

private theorem card_ancestralWord {h : ℕ} (w : Fin h → AncestralStep) (t : PlaneTree) :
    Nat.card {u : t.Vertex // u.1 = wordAddress w ∧
      ∀ i : Fin h, t.degreeAt (u.1.take i) = (w i).1.1} = if realizes w t then 1 else 0 := by
  by_cases ht : realizes w t
  · rw [ite_eq_left ht, Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨wordAddress w, realizes_isVertex ht⟩, rfl, realized_degree ht⟩,
      fun u => ?_⟩
    exact Subtype.ext (Subtype.ext u.2.1)
  · rw [ite_eq_right ht]
    let _ : IsEmpty {u : t.Vertex // u.1 = wordAddress w ∧
        ∀ i : Fin h, t.degreeAt (u.1.take i) = (w i).1.1} := ⟨fun u => by
      apply ht
      exact realizes_of_address_degree (u.2.1 ▸ u.1.2) (u.2.1 ▸ u.2.2)⟩
    simp

private theorem plant_exploration_eq {h : ℕ} {w : Fin h → AncestralStep}
    {t : PlaneTree} (hw : realizes w t) (steps : ℕ → AncestralStep)
    (hs : ∀ i : Fin h, steps i = w i) :
    explorationHeight t.plant (0 :: wordAddress w) =
      explorationSum (fun i => (steps i).1.2 - 1) (fun i => (steps i).1.1 - (steps i).1.2) h := by
  have hlen : (wordAddress w).length = h := List.length_ofFn
  rw [explorationHeight_of_length_pos _ (by simp), List.length_cons, hlen, Nat.add_sub_cancel]
  have hdata (i : ℕ) (hi : i < h) :
      ancestralData t.plant (0 :: wordAddress w) i =
        ((steps i).1.2 - 1, (steps i).1.1 - (steps i).1.2) := by
    have he := hs ⟨i, hi⟩
    rw [ancestralData, ite_eq_left (by simp [hlen, hi])]
    have hget : (0 :: wordAddress w).getD (i + 1) 0 = (w ⟨i, hi⟩).1.2 - 1 := by
      simp [wordAddress, List.getD_eq_getElem?_getD, hi]
    have hdegree : t.plant.degreeAt ((0 :: wordAddress w).take (i + 1)) =
        (w ⟨i, hi⟩).1.1 := by
      simpa [PlaneTree.degreeAt, PlaneTree.plant, fringe?_node_cons] using
        realized_degree hw ⟨i, hi⟩
    rw [he, hget, hdegree]
    congr 1
    have := (w ⟨i, hi⟩).2
    omega
  have hrun (i : ℕ) (hi : i ≤ h) :
      explorationRun (fun j => (ancestralData t.plant (0 :: wordAddress w) j).1)
        (fun j => (ancestralData t.plant (0 :: wordAddress w) j).2) i =
      explorationRun (fun j => (steps j).1.2 - 1) (fun j => (steps j).1.1 - (steps j).1.2) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [explorationRun_succ, explorationRun_succ, ih (by omega), hdata i (by omega)]
  unfold explorationSum
  apply Finset.sum_congr rfl
  intro i hi
  rw [hrun i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)]

end BGW.Combinatorics.Dissection.RandomThresholdAux
