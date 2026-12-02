/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable

/-!
# Private generation reconstruction for critical binary spinal changes

These implementation lemmas reconstruct presence and positions through depth `n` from the
active observations of depths strictly below `n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalGenerationAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalGenerationAddressMeasurableSingletonClass :
  MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

open scoped Classical in
private def binarySpinalGenerationRestriction (n : ℕ) (ω : ReproductionField) :
    Address → Reproduction ⊕ Unit :=
  fun u => if Present (tree ω) u ∧ u.length < n then
    Sum.inl (restrictActive (ω u)) else Sum.inr ()

private theorem binarySpinal_generationRestriction_cons (n j : ℕ) (ω : ReproductionField)
    (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    (fun v => binarySpinalGenerationRestriction (n + 1) ω (j :: v)) =
      binarySpinalGenerationRestriction n (subfield ω j) := by
  funext v
  have hp : Present (tree ω) (j :: v) ↔ Present (tree (subfield ω j)) v := by
    rw [present_cons, child_tree_eq ω hj]
    simp [hj, degree_tree]
  unfold binarySpinalGenerationRestriction
  rw [propext hp]
  simp only [List.length_cons, subfield]
  by_cases hpv : Present (tree (subfield ω j)) v
  · simp only [hpv, true_and]
    by_cases hlen : v.length + 1 < n + 1
    · have hlen' : v.length < n := by omega
      simp [hlen, hlen']
    · have hlen' : ¬v.length < n := by omega
      simp [hlen, hlen']
  · simp [hpv]

private theorem binarySpinal_observedPresent_generation (n : ℕ) (u : Address)
    (hu : u.length ≤ n) (ω : ReproductionField) :
    binarySpinalObservedPresent (binarySpinalGenerationRestriction n ω) u ↔ Present (tree ω) u := by
  induction u generalizing n ω with
  | nil => simp [binarySpinalObservedPresent]
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
          · have hlen : u.length ≤ n := by simp only [List.length_cons] at hu; omega
            rw [present_cons, child_tree_eq ω hj, binarySpinalObservedPresent,
              binarySpinal_generationRestriction_cons n j ω hj, ih n hlen (subfield ω j)]
            simp [binarySpinalGenerationRestriction, hj, degree_tree, binarySpinalObservationValue,
              restrictActive_count]
          · by_cases hj1 : 1 ≤ j
            · have hjn : ¬j ≤ (ω []).1 := fun h => hj ⟨hj1, h⟩
              simp [binarySpinalObservedPresent, binarySpinalGenerationRestriction, binarySpinalObservationValue,
                hj1, hjn, restrictActive_count, present_cons, degree_tree]
            · simp [binarySpinalObservedPresent, binarySpinalGenerationRestriction, hj1, present_cons,
                degree_tree]

private theorem binarySpinal_observedPosition_generation (n : ℕ) (u : Address)
    (hu : u.length ≤ n) (x : ℝ) (ω : ReproductionField) (hp : Present (tree ω) u) :
    binarySpinalObservedPosition x (binarySpinalGenerationRestriction n ω) u = position x ω u := by
  induction u generalizing x n ω with
  | nil => rfl
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          have hj : 1 ≤ j ∧ j ≤ (ω []).1 := by
            have hjfull := (present_cons (tree ω) j u).mp hp
            exact ⟨hjfull.1, by simpa only [degree_tree] using hjfull.2.1⟩
          have hchild : Present (tree (subfield ω j)) u := by
            rw [← child_tree_eq ω hj]
            exact ((present_cons (tree ω) j u).mp hp).2.2
          have hlen : u.length ≤ n := by simp only [List.length_cons] at hu; omega
          have hjlt : j - 1 < (ω []).1 := by omega
          rw [position_cons, binarySpinalObservedPosition,
            binarySpinal_generationRestriction_cons n j ω hj, ih n hlen _ _ hchild]
          simp [binarySpinalGenerationRestriction, binarySpinalObservationValue,
            restrictActive_displacement, hjlt]

private theorem measurable_binarySpinalGenerationRestriction (n : ℕ) :
    Measurable (binarySpinalGenerationRestriction n) := by
  apply Measurable.of_eval
  intro u
  have hp : MeasurableSet {ω : ReproductionField | Present (tree ω) u} :=
    (measurableSet_present u).preimage measurable_tree
  have hcond : MeasurableSet {ω : ReproductionField |
      Present (tree ω) u ∧ u.length < n} := by
    by_cases hu : u.length < n <;> simp [hu, hp]
  exact Measurable.ite hcond
    (measurable_inl.comp (measurable_restrictActive.comp (measurable_pi_apply u)))
    measurable_const

end BGW.BranchingRandomWalk
