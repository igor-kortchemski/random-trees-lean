/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract

/-!
# Finite indicator-sum bounds

These elementary bounds support the envelope estimates for the addressed critical ladder.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

open BGW.LocallyFinite

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- A finite nonnegative indicator sum is bounded by a uniform bound times the cardinal. -/
theorem tsum_indicator_bounds {ι : Type*} {A : Set ι} {f : ι → ℝ} {B : ℝ}
    (hA : A.Finite) (hf : ∀ x ∈ A, 0 ≤ f x) (hfB : ∀ x ∈ A, f x ≤ B) :
    0 ≤ ∑' x, A.indicator f x ∧
      ∑' x, A.indicator f x ≤ B * (A.encard : ℝ≥0∞).toReal := by
  classical
  have hsum : ∑' x, A.indicator f x = ∑ x ∈ hA.toFinset, f x := by
    rw [sum_eq_tsum_indicator, hA.coe_toFinset]
  have hcard : (A.encard : ℝ≥0∞).toReal = (hA.toFinset.card : ℝ) := by
    rw [hA.encard_eq_coe_toFinset_card]
    simp
  rw [hsum, hcard]
  constructor
  · exact Finset.sum_nonneg fun x hx => hf x (by simpa using hx)
  · calc
      ∑ x ∈ hA.toFinset, f x ≤ ∑ _x ∈ hA.toFinset, B :=
        Finset.sum_le_sum fun x hx => hfB x (by simpa using hx)
      _ = B * (hA.toFinset.card : ℝ) := by simp [mul_comm]


/-- The same bound using the cardinal of a finite set containing the indicator support. -/
theorem tsum_indicator_le_of_subset {ι : Type*} {A S : Set ι} {f : ι → ℝ} {B : ℝ}
    (hS : S.Finite) (hAS : A ⊆ S) (hB : 0 ≤ B)
    (hf : ∀ x ∈ A, 0 ≤ f x) (hfB : ∀ x ∈ A, f x ≤ B) :
    ∑' x, A.indicator f x ≤ B * (S.encard : ℝ≥0∞).toReal := by
  have hA : A.Finite := hS.subset hAS
  calc
    ∑' x, A.indicator f x ≤ B * (A.encard : ℝ≥0∞).toReal :=
      (tsum_indicator_bounds hA hf hfB).2
    _ ≤ B * (S.encard : ℝ≥0∞).toReal := by
      have hc : (A.encard : ℝ≥0∞) ≤ (S.encard : ℝ≥0∞) := by
        exact_mod_cast Set.encard_le_encard hAS
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (by simp [hS.encard_eq_coe_toFinset_card]) hc) hB


/-- Uniform bounds on the crossing terms give a bound on the entire age envelope. -/
theorem crossing_envelope_le {S : Set Address} (hS : S.Finite) (age : Address → ℝ)
    (f : ℝ → Address → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ x v, v ∈ S → x < age v → 0 ≤ f x v)
    (h1 : ∀ x v, v ∈ S → x < age v → f x v ≤ B) :
    (⨆ x : ℝ, ENNReal.ofReal (if 0 ≤ x then
      ∑' v : Address, {v | v ∈ S ∧ x < age v}.indicator (f x) v else 0)) ≤
        ENNReal.ofReal (B * (hS.toFinset.card : ℝ)) := by
  classical
  apply iSup_le
  intro x
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    let A := {v | v ∈ S ∧ x < age v}
    have hAS : A ⊆ S := fun _ h => h.1
    have h := tsum_indicator_le_of_subset hS hAS hB
      (fun v hv => h0 x v hv.1 hv.2) (fun v hv => h1 x v hv.1 hv.2)
    simpa [A, hS.encard_eq_coe_toFinset_card] using h
  · rw [ite_eq_right hx]
    exact mul_nonneg hB (Nat.cast_nonneg _)

/-- Pruned trees agree when the reproduction fields agree on the first tree's present vertices. -/
theorem tree_eq_of_eq_on_present (r s : ReproductionField)
    (h : ∀ u, Present (_root_.BGW.BranchingRandomWalk.tree r) u → r u = s u) :
    _root_.BGW.BranchingRandomWalk.tree r = _root_.BGW.BranchingRandomWalk.tree s := by
  apply Subtype.ext
  funext u
  induction u generalizing r s with
  | nil =>
      change (r []).1 = (s []).1
      exact congrArg Prod.fst (h [] (present_nil _))
  | cons j u ih =>
      have hr : r [] = s [] := h [] (present_nil _)
      have hc : (r []).1 = (s []).1 := congrArg Prod.fst hr
      by_cases hj : 1 ≤ j ∧ j ≤ (r []).1
      · have hjs : 1 ≤ j ∧ j ≤ (s []).1 := by simpa only [← hc] using hj
        change pruneRaw (fun u => (r u).1) (j :: u) = pruneRaw (fun u => (s u).1) (j :: u)
        simp only [pruneRaw, hc, ite_eq_left hjs]
        apply ih
        intro v hv
        apply h
        rw [present_cons, _root_.BGW.BranchingRandomWalk.degree_tree,
          _root_.BGW.BranchingRandomWalk.child_tree_eq r hj]
        exact ⟨hj.1, hj.2, hv⟩
      · have hjs : ¬(1 ≤ j ∧ j ≤ (s []).1) := by simpa only [← hc] using hj
        change pruneRaw (fun u => (r u).1) (j :: u) = pruneRaw (fun u => (s u).1) (j :: u)
        simp only [pruneRaw, hc, ite_eq_right hjs]

/-- Positions at present vertices agree under the same field agreement premise. -/
theorem position_eq_of_eq_on_present (r s : ReproductionField)
    (h : ∀ u, Present (_root_.BGW.BranchingRandomWalk.tree r) u → r u = s u)
    (x : ℝ) {u : Address} (hu : Present (_root_.BGW.BranchingRandomWalk.tree r) u) :
    _root_.BGW.BranchingRandomWalk.position x r u =
      _root_.BGW.BranchingRandomWalk.position x s u := by
  induction u generalizing r s x with
  | nil => rfl
  | cons j u ih =>
      have hr : r [] = s [] := h [] (present_nil _)
      have hj : 1 ≤ j ∧ j ≤ (r []).1 := by
        exact ⟨hu.1, by simpa only [_root_.BGW.BranchingRandomWalk.degree_tree] using hu.2.1⟩
      rw [_root_.BGW.BranchingRandomWalk.position_cons,
        _root_.BGW.BranchingRandomWalk.position_cons, hr]
      apply ih
      · intro v hv
        apply h
        rw [present_cons, _root_.BGW.BranchingRandomWalk.degree_tree,
          _root_.BGW.BranchingRandomWalk.child_tree_eq r hj]
        exact ⟨hj.1, hj.2, hv⟩
      · rw [← _root_.BGW.BranchingRandomWalk.child_tree_eq r hj]
        exact hu.2.2

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
