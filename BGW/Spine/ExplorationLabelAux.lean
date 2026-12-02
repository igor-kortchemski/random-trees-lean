/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.ExplorationCore
import all BGW.Spine.ExplorationCrossingAux

/-!
# Stability of finite exploration labels

A first visit is retained by each larger budget. The forward and reverse budgets
cannot overlap when their combined length is at most the finite cycle length.
-/

noncomputable section

open BGW BGW.LocallyFinite

namespace BGW.Spine

private theorem findRange_prefix {k l : ℕ} (h : k ≤ l) : List.range k <+: List.range l := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (by rw [List.range_succ]; exact List.prefix_append _ _)

private theorem findRange_some_mono {p : ℕ → Bool} {k l i : ℕ} (hkl : k ≤ l)
    (hi : (List.range k).find? p = some i) : (List.range l).find? p = some i :=
  (findRange_prefix hkl).find?_eq_some hi

private theorem findRange_infty {P : ℕ → Prop} [DecidablePred P]
    (h : ∃ i, P i) {k : ℕ} (hk : Nat.find h < k) :
    (List.range k).find? (fun i => decide (P i)) = some (Nat.find h) := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨by simp [Nat.find_spec h], Nat.find h, by simpa using hk, by simp, ?_⟩
  intro j hj
  simp [Nat.find_min h hj]

private theorem findOFindLabel_eventually_budget (x : EdgeMarkedTree ℝ) {u : Address}
    (h : (∃ z, findLabelInfty x u = some z ∧ ofindLabelInfty x u = none) ∨
      (∃ z, findLabelInfty x u = none ∧ ofindLabelInfty x u = some z)) :
    ∃ K, ∀ k k', K ≤ k → K ≤ k' →
      findOFindLabel k k' x u = findOFindLabelInfty x u ∧
      findOFindLabel k k' x u ≠ none := by
  classical
  by_cases hf : ∃ i, (findStep x)^[i] [] = u
  · refine ⟨Nat.find hf + 1, fun k k' hk _ => ?_⟩
    have he := findRange_infty hf (k := k) (by omega)
    simp [findOFindLabel, findOFindLabelInfty, findLabel, findLabelInfty, hf, he]
  · have ho : ∃ i, (ofindStep x)^[i + 1] [] = u := by
      rcases h with ⟨z, hz, _⟩ | ⟨z, _, hz⟩
      · simp [findLabelInfty, hf] at hz
      · by_contra hnone
        rw [ofindLabelInfty, dite_eq_right hnone] at hz
        cases hz
    refine ⟨Nat.find ho, fun k k' _ hk' => ?_⟩
    have he := findRange_infty ho (k := k' + 1) (by omega)
    have hnone : (List.range k).find? (fun i => (findStep x)^[i] [] = u) = none := by
      apply List.find?_eq_none.mpr
      intro i _ hi
      exact hf ⟨i, of_decide_eq_true hi⟩
    unfold findOFindLabel findOFindLabelInfty findLabel ofindLabel findLabelInfty ofindLabelInfty
    rw [dite_eq_right hf, dite_eq_left ho, hnone, he]
    simp

private theorem findOFindLabel_mono_of_some {x : EdgeMarkedTree ℝ} {u : Address}
    (hfin : FiniteVertices x.1) (hd : GenuineLabelsDistinct x) {K K' k k' : ℕ}
    (hK : K ≤ k) (hK' : K' ≤ k') (hbudget : k + k' + 1 ≤ vertexCount x.1)
    (h : findOFindLabel K K' x u ≠ none) :
    findOFindLabel k k' x u = findOFindLabel K K' x u := by
  classical
  let f : ℕ → Bool := fun i => (findStep x)^[i] [] = u
  let g : ℕ → Bool := fun i => (ofindStep x)^[i + 1] [] = u
  unfold findOFindLabel findLabel ofindLabel at h ⊢
  change (((List.range k).find? f).map (fun i => (i : ℤ) + 1) <|>
      ((List.range (k' + 1)).find? g).map (fun j => -(j : ℤ))) =
    (((List.range K).find? f).map (fun i => (i : ℤ) + 1) <|>
      ((List.range (K' + 1)).find? g).map (fun j => -(j : ℤ)))
  change (((List.range K).find? f).map (fun i => (i : ℤ) + 1) <|>
    ((List.range (K' + 1)).find? g).map (fun j => -(j : ℤ))) ≠ none at h
  cases eF : (List.range K).find? f with
  | some i => simp [findRange_some_mono hK eF]
  | none =>
    cases eG : (List.range (K' + 1)).find? g with
    | none =>
      exact (h (by simp [eF, eG])).elim
    | some j =>
      have hj : j < K' + 1 := List.mem_range.mp (List.mem_of_find?_eq_some eG)
      have hjtest : g j := List.find?_some (p := g) eG
      have hj' : (ofindStep x)^[j + 1] [] = u := of_decide_eq_true hjtest
      have hnone : (List.range k).find? f = none := by
        apply List.find?_eq_none.mpr
        intro i hi hp
        have hi' := List.mem_range.mp hi
        have hi_eq : (findStep x)^[i] [] = u := of_decide_eq_true hp
        exact finite_find_ofind_ne hfin hd i j (by omega) (hi_eq.trans hj'.symm)
      simp [hnone, findRange_some_mono (Nat.succ_le_succ hK') eG]

end BGW.Spine

end
