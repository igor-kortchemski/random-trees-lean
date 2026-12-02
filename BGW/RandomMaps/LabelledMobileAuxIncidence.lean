/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Fin.Rotate
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# Counting the vertices of an incidence graph

A connected graph whose edges are covered by an indexed family of incidences has
at most one more vertex than the size of the family.
-/

noncomputable section
namespace BGW.RandomMaps

private def indexedIncidenceGraph {I W B : Type*} (w : I → W) (b : I → B) :
    SimpleGraph (W ⊕ B) where
  Adj x y := ∃ i, (x = Sum.inl (w i) ∧ y = Sum.inr (b i)) ∨
                  (y = Sum.inl (w i) ∧ x = Sum.inr (b i))
  symm := by
    constructor
    rintro x y ⟨i, h | h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩
  loopless := by
    constructor
    rintro x ⟨i, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    all_goals
      have he := hx.symm.trans hy
      cases he

private theorem indexedIncidenceGraph_adj {I W B : Type*} (w : I → W) (b : I → B) (i : I) :
    (indexedIncidenceGraph w b).Adj (Sum.inl (w i)) (Sum.inr (b i)) :=
  ⟨i, Or.inl ⟨rfl, rfl⟩⟩

private def indexedIncidenceEdge {I W B : Type*} (w : I → W) (b : I → B) (i : I) :
    (indexedIncidenceGraph w b).edgeSet :=
  ⟨s(Sum.inl (w i), Sum.inr (b i)), indexedIncidenceGraph_adj w b i⟩

private theorem indexedIncidenceEdge_surjective {I W B : Type*} (w : I → W) (b : I → B) :
    Function.Surjective (indexedIncidenceEdge w b) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (indexedIncidenceGraph w b).Adj x y at he
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
    · exact ⟨i, rfl⟩
    · exact ⟨i, Subtype.ext Sym2.eq_swap⟩

private theorem card_of_connected_indexedIncidenceGraph {I W B : Type*}
    [Finite I] [Finite W] [Finite B] (w : I → W) (b : I → B)
    (h : (indexedIncidenceGraph w b).Connected) :
    Nat.card W + Nat.card B ≤ Nat.card I + 1 := by
  rw [← Nat.card_sum]
  have he := Nat.card_le_card_of_surjective _ (indexedIncidenceEdge_surjective w b)
  exact h.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right he 1)

private theorem indexedIncidenceGraph_connected_of_rotation {N : ℕ} {W B : Type*}
    (hN : 0 < N) (w : Fin N → W) (b : Fin N → B)
    (hw : Function.Surjective w) (hb : Function.Surjective b)
    (β : Equiv.Perm (Fin N)) (hbβ : ∀ i, b (β i) = b i)
    (hwβ : ∀ i, w (finRotate N (β i)) = w i) :
    (indexedIncidenceGraph w b).Connected := by
  let G := indexedIncidenceGraph w b
  let z : Fin N := ⟨0, hN⟩
  have hstep (i : Fin N) : G.Reachable (Sum.inl (w i)) (Sum.inl (w (finRotate N i))) := by
    let j := β.symm i
    have hji : β j = i := β.apply_symm_apply i
    have he := (indexedIncidenceGraph_adj w b i).reachable
    have he' := (indexedIncidenceGraph_adj w b j).symm.reachable
    rw [← hbβ j, hji] at he'
    rw [← hwβ j, hji] at he'
    exact he.trans he'
  have hwalk (k : ℕ) : G.Reachable (Sum.inl (w z)) (Sum.inl (w ((finRotate N)^[k] z))) := by
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  have hall (i : Fin N) : G.Reachable (Sum.inl (w z)) (Sum.inl (w i)) := by
    have he : finCycle i z = i := by
      apply Fin.ext
      change (0 + i.1) % N = i.1
      simp [Nat.mod_eq_of_lt i.2]
    rw [← he]
    simpa only [finCycle_eq_finRotate_iterate] using hwalk i.1
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl (w z), ?_⟩
  rintro (u | v)
  · obtain ⟨i, rfl⟩ := hw u
    exact hall i
  · obtain ⟨i, rfl⟩ := hb v
    exact (hall i).trans (indexedIncidenceGraph_adj w b i).reachable

end BGW.RandomMaps
