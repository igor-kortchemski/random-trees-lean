/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw

/-!
# Private finite-cylinder uniqueness for chase--escape

A product-path law is determined by rooted finite restrictions and absent-coordinate support.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxProjective

open Filter MeasureTheory ProbabilityTheory
open BGW.LocallyFinite
open scoped Classical NNReal

private def restrictPath {σ : Type*} (U : Finset Address)
    (X : ℝ≥0 → Address → σ) : ℝ≥0 → ↥U → σ := fun t u => X t u.1

private theorem restrictPath_measurable {σ : Type*} [MeasurableSpace σ] (U : Finset Address) :
    Measurable (restrictPath (σ := σ) U) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro u
  exact (measurable_pi_apply u.1).comp (measurable_pi_apply t)

private theorem path_law_unique {σ : Type*} [MeasurableSpace σ] (T : Tree) (s : σ)
    {μ ν : Measure (ℝ≥0 → Address → σ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrestrict : ∀ U : Finset Address,
      ([] ∈ U ∧ (∀ u ∈ U, Present T u) ∧ ∀ u ∈ U, u.dropLast ∈ U) →
        μ.map (restrictPath U) = ν.map (restrictPath U))
    (hμ : ∀ (t : ℝ≥0) (u : Address), ¬Present T u → ∀ᵐ X ∂μ, X t u = s)
    (hν : ∀ (t : ℝ≥0) (u : Address), ¬Present T u → ∀ᵐ X ∂ν, X t u = s) :
    μ = ν := by
  let E := (MeasurableEquiv.curry ℝ≥0 Address σ).symm
  have hEq : μ.map E = ν.map E := by
    apply ChaseEscapeCTMCAux.measure_ext_of_map_finiteCylinderRestrict
      (ι := ℝ≥0 × Address) (γ := σ) (μ := μ.map E) (ν := ν.map E)
    intro F
    rw [Measure.map_map (ChaseEscapeCTMCAux.measurable_finiteCylinderRestrict F) E.measurable,
      Measure.map_map (ChaseEscapeCTMCAux.measurable_finiteCylinderRestrict F) E.measurable]
    simp only [E, MeasurableEquiv.coe_curry_symm, Function.comp_def]
    let P := {i : ↥F // Present T i.val.snd}
    obtain ⟨U, hU, hmem⟩ := BGW.BranchingRandomWalk.timeVertices_do_finally_contain T
      (fun i : P ⊕ Unit => Sum.elim (fun j => j.val.val.snd) (fun _ => []) i) (fun i => by
        cases i with
        | inl j => exact j.2
        | inr _ => trivial)
    let e : (ℝ≥0 → ↥U → σ) → (↥F → σ) := fun X i =>
      if h : Present T i.val.snd then
        X i.val.fst ⟨i.val.snd, hmem (Sum.inl (⟨i, h⟩ : P) : P ⊕ Unit)⟩ else s
    have he : Measurable e := by
      apply Measurable.of_eval
      intro i
      dsimp [e]
      split_ifs <;> fun_prop
    have hcomp (ρ : Measure (ℝ≥0 → Address → σ))
        (hρ : ∀ (t : ℝ≥0) (u : Address), ¬Present T u → ∀ᵐ X ∂ρ, X t u = s) :
        (fun X : ℝ≥0 → Address → σ => ChaseEscapeCTMCAux.finiteCylinderRestrict F
          (Function.uncurry X)) =ᵐ[ρ] e ∘ restrictPath U := by
      have hi (i : ↥F) : ∀ᵐ X ∂ρ,
          (ChaseEscapeCTMCAux.finiteCylinderRestrict F (Function.uncurry X)) i =
            (e (restrictPath U X)) i := by
        by_cases hi : Present T i.val.snd
        · exact Filter.Eventually.of_forall fun X => by
            simp [Function.uncurry, e, hi, restrictPath,
              ChaseEscapeCTMCAux.finiteCylinderRestrict]
        · filter_upwards [hρ i.val.fst i.val.snd hi] with X hX
          simp [Function.uncurry, e, hi, hX, ChaseEscapeCTMCAux.finiteCylinderRestrict]
      filter_upwards [ae_all_iff.mpr hi] with X hX
      funext i
      exact hX i
    calc
      μ.map (fun X : ℝ≥0 → Address → σ => ChaseEscapeCTMCAux.finiteCylinderRestrict F
        (Function.uncurry X)) = μ.map (e ∘ restrictPath U) := Measure.map_congr (hcomp μ hμ)
      _ = (μ.map (restrictPath U)).map e :=
        (Measure.map_map he (restrictPath_measurable U)).symm
      _ = (ν.map (restrictPath U)).map e := by rw [hrestrict U hU]
      _ = ν.map (e ∘ restrictPath U) := Measure.map_map he (restrictPath_measurable U)
      _ = ν.map (fun X : ℝ≥0 → Address → σ => ChaseEscapeCTMCAux.finiteCylinderRestrict F
        (Function.uncurry X)) := (Measure.map_congr (hcomp ν hν)).symm
  have hback := congrArg (fun ρ : Measure (ℝ≥0 × Address → σ) => ρ.map E.symm) hEq
  have hEid : E.symm ∘ E = id := by
    funext X
    exact E.symm_apply_apply X
  simpa only [Measure.map_map E.symm.measurable E.measurable, hEid, Measure.map_id] using hback


private theorem path_law_unique_of_superset {σ : Type*} [MeasurableSpace σ] (T : Tree) (s : σ)
    (A : Finset Address) (hA : ([] ∈ A ∧ (∀ u ∈ A, Present T u) ∧
      ∀ u ∈ A, u.dropLast ∈ A)) {μ ν : Measure (ℝ≥0 → Address → σ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrestrict : ∀ U : Finset Address,
      ([] ∈ U ∧ (∀ u ∈ U, Present T u) ∧ ∀ u ∈ U, u.dropLast ∈ U) → A ⊆ U →
        μ.map (restrictPath U) = ν.map (restrictPath U))
    (hμ : ∀ (t : ℝ≥0) (u : Address), ¬Present T u → ∀ᵐ X ∂μ, X t u = s)
    (hν : ∀ (t : ℝ≥0) (u : Address), ¬Present T u → ∀ᵐ X ∂ν, X t u = s) :
    μ = ν := by
  apply path_law_unique T s _ hμ hν
  intro U hU
  let W := A ∪ U
  have hW : ([] ∈ W ∧ (∀ u ∈ W, Present T u) ∧ ∀ u ∈ W, u.dropLast ∈ W) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [W, hU.1]
    · intro u hu
      simp only [W, Finset.mem_union] at hu
      exact hu.elim (hA.2.1 u) (hU.2.1 u)
    · intro u hu
      simp only [W, Finset.mem_union] at hu ⊢
      exact hu.elim (fun h => Or.inl (hA.2.2 u h)) (fun h => Or.inr (hU.2.2 u h))
  have hUW : U ⊆ W := by simp [W]
  let f : (ℝ≥0 → ↥W → σ) → (ℝ≥0 → ↥U → σ) := fun X t u =>
    X t ⟨u.1, hUW u.2⟩
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro u
    exact (measurable_pi_apply (⟨u.1, hUW u.2⟩ : ↥W)).comp (measurable_pi_apply t)
  calc
    μ.map (restrictPath U) = (μ.map (restrictPath W)).map f := by
      rw [Measure.map_map hf (restrictPath_measurable W)]
      rfl
    _ = (ν.map (restrictPath W)).map f := by rw [hrestrict W hW (by simp [W])]
    _ = ν.map (restrictPath U) := by
      rw [Measure.map_map hf (restrictPath_measurable W)]
      rfl

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxProjective
