/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Private finite-product reindexing for competing clocks

This module assembles the nonwinning active coordinates and the coordinates outside an active set,
inserting a deterministic zero at the winner. The result is a finite product law with one Dirac
coordinate.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability.CompetingClocksAux

open MeasureTheory

/-- The indices other than the winner, split into active nonwinners and inactive labels. -/
private def remainingIndexEquiv {L : Type*} [DecidableEq L]
    (A : Finset L) (w : ↥A) :
    ({j : ↥A // j ≠ w} ⊕ {j : L // j ∉ A}) ≃ {j : L // j ≠ (w : L)} where
  toFun
    | Sum.inl j => ⟨j, fun h => j.property (Subtype.ext h)⟩
    | Sum.inr j => ⟨j, fun h => j.property (h ▸ w.property)⟩
  invFun j :=
    if hj : (j : L) ∈ A then Sum.inl ⟨⟨j, hj⟩,
      fun h => j.property (congrArg Subtype.val h)⟩ else Sum.inr ⟨j, hj⟩
  left_inv x := by
    cases x with
    | inl j => simp
    | inr j => simp [j.property]
  right_inv j := by
    by_cases hj : (j : L) ∈ A
    · simp [hj]
    · simp [hj]

/-- Assemble a full vector, assigning zero to the distinguished winner. -/
private def assembleRemaining {L : Type*} [DecidableEq L]
    (A : Finset L) (w : ↥A)
    (z : ({j : ↥A // j ≠ w} → ℝ) × ({j : L // j ∉ A} → ℝ)) : L → ℝ :=
  fun l => if hlw : l = (w : L) then 0 else if hlA : l ∈ A then
    z.1 ⟨⟨l, hlA⟩, fun h => hlw (congrArg Subtype.val h)⟩ else z.2 ⟨l, hlA⟩

/-- The assembled independent coordinates form the full product, with a Dirac zero at the winner. -/
private theorem map_assembleRemaining {L : Type*} [Fintype L] [DecidableEq L]
    (A : Finset L) (w : ↥A) (μ : L → Measure ℝ)
    [∀ l, IsProbabilityMeasure (μ l)] :
    ((Measure.pi (fun j : {j : ↥A // j ≠ w} => μ j)).prod
      (Measure.pi (fun j : {j : L // j ∉ A} => μ j))).map (assembleRemaining A w) =
      Measure.pi (Function.update μ (w : L) (Measure.dirac 0)) := by
  let J := {j : ↥A // j ≠ w} ⊕ {j : L // j ∉ A}
  let K := {j : L // j ≠ (w : L)}
  let e : J ≃ K := remainingIndexEquiv A w
  let eSum : (({j : ↥A // j ≠ w} → ℝ) × ({j : L // j ∉ A} → ℝ)) ≃ᵐ (J → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : J => ℝ) |>.symm
  let eNe : (J → ℝ) ≃ᵐ (K → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e
  let assembleNe : (({j : ↥A // j ≠ w} → ℝ) ×
      ({j : L // j ∉ A} → ℝ)) → (K → ℝ) :=
    eNe ∘ eSum
  have hNe : ((Measure.pi (fun j : {j : ↥A // j ≠ w} => μ j)).prod
      (Measure.pi (fun j : {j : L // j ∉ A} => μ j))).map assembleNe =
      Measure.pi (fun j : K => μ j) := by
    calc
      _ = (((Measure.pi (fun j : {j : ↥A // j ≠ w} => μ j)).prod
          (Measure.pi (fun j : {j : L // j ∉ A} => μ j))).map eSum).map eNe := by
        rw [Measure.map_map eNe.measurable eSum.measurable]
      _ = (Measure.pi (fun j : J => μ (e j : L))).map eNe := by
        congr 1
        simpa [eSum, e, remainingIndexEquiv] using
          (measurePreserving_sumPiEquivProdPi_symm
            (fun j : J => μ (e j : L))).map_eq
      _ = _ := (measurePreserving_piCongrLeft
        (fun j : K => μ (j : L)) e).map_eq
  let μ' := Function.update μ (w : L) (Measure.dirac 0)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ)
    (fun l => l = (w : L))
  let eEval : (({j : L // j = (w : L)} → ℝ) × (K → ℝ)) ≃ᵐ (ℝ × (K → ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique _) (MeasurableEquiv.refl _)
  let eFull : (L → ℝ) ≃ᵐ (ℝ × (K → ℝ)) := eSplit.trans eEval
  let _ : ∀ l, IsProbabilityMeasure (μ' l) := by
    intro l
    by_cases hl : l = (w : L)
    · subst l
      simp only [μ', Function.update_self]
      infer_instance
    · simp only [μ', Function.update_of_ne hl]
      infer_instance
  have hEval : (Measure.pi (fun j : {j : L // j = (w : L)} => μ' j)).map
      (MeasurableEquiv.piUnique _) = Measure.dirac 0 := by
    have h := (measurePreserving_piUnique
      (fun j : {j : L // j = (w : L)} => μ' j)).map_eq
    have hdefault : (default : {j : L // j = (w : L)}) = ⟨w, rfl⟩ :=
      Subsingleton.elim _ _
    simpa [μ', hdefault] using h
  have hμ'K : (fun j : K => μ' j) = (fun j : K => μ j) := by
    funext j
    simp [μ', Function.update_of_ne j.property]
  have hFull : MeasurePreserving eFull (Measure.pi μ')
      ((Measure.dirac 0).prod (Measure.pi (fun j : K => μ j))) := by
    refine ⟨eFull.measurable, ?_⟩
    calc
      (Measure.pi μ').map eFull = ((Measure.pi μ').map eSplit).map eEval := by
        rw [Measure.map_map eEval.measurable eSplit.measurable]
        rfl
      _ = ((Measure.pi (fun j : {j : L // j = (w : L)} => μ' j)).prod
          (Measure.pi (fun j : K => μ j))).map eEval := by
        rw [(measurePreserving_piEquivPiSubtypeProd μ' (fun l => l = (w : L))).map_eq,
          hμ'K]
        apply congrArg (Measure.map eEval)
        apply congrArg₂ Measure.prod <;> congr 1
        apply Subsingleton.elim
      _ = ((Measure.pi (fun j : {j : L // j = (w : L)} => μ' j)).map
          (MeasurableEquiv.piUnique _)).prod ((Measure.pi (fun j : K => μ j)).map id) := by
        change ((Measure.pi (fun j : {j : L // j = (w : L)} => μ' j)).prod
          (Measure.pi (fun j : K => μ j))).map
            (Prod.map (MeasurableEquiv.piUnique _) id) = _
        exact (Measure.map_prod_map _ _
          (MeasurableEquiv.piUnique _).measurable measurable_id).symm
      _ = _ := by
        rw [hEval, Measure.map_id]
  calc
    _ = (((Measure.pi (fun j : {j : ↥A // j ≠ w} => μ j)).prod
        (Measure.pi (fun j : {j : L // j ∉ A} => μ j))).map assembleNe).map
          (fun v => eFull.symm (0, v)) := by
      have hout : Measurable (fun v : K → ℝ => eFull.symm (0, v)) :=
        eFull.symm.measurable.comp measurable_prodMk_left
      have hin : Measurable assembleNe := eNe.measurable.comp eSum.measurable
      rw [Measure.map_map hout hin]
      congr 1
      funext z l
      by_cases hlw : l = (w : L)
      · subst l
        simp [eFull, eSplit, eEval, MeasurableEquiv.prodCongr, Equiv.prodCongr,
          assembleRemaining]
      · by_cases hlA : l ∈ A
        · simp [eFull, eSplit, eEval, MeasurableEquiv.prodCongr, Equiv.prodCongr,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, assembleNe, eNe, eSum, e,
            remainingIndexEquiv, assembleRemaining, hlw, hlA]
          rfl
        · simp [eFull, eSplit, eEval, MeasurableEquiv.prodCongr, Equiv.prodCongr,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, assembleNe, eNe, eSum, e,
            remainingIndexEquiv, assembleRemaining, hlw, hlA]
          rfl
    _ = ((Measure.dirac 0).prod (Measure.pi (fun j : K => μ j))).map eFull.symm := by
      rw [hNe, Measure.dirac_prod, Measure.map_map eFull.symm.measurable measurable_prodMk_left]
      rfl
    _ = _ := hFull.symm.map_eq

end BGW.Probability.CompetingClocksAux
