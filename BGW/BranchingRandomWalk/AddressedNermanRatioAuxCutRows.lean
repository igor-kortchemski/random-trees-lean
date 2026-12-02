/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCutBorelCantelli
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCutConditional

/-!
# Independent rows on the cells of a random cut

An injection selecting some frontier addresses preserves the product law. A countable
intersection then combines bounds proved separately on finite cut cells.
-/

public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- Select and group the fresh daughter arrays for a finite set of distinct frontier roots. -/
theorem map_selectDaughterArrays {D A : Type*} [MeasurableSpace A]
    (Q : Measure A) [IsProbabilityMeasure Q] (n : ℕ) (e : Fin n ↪ D) :
    (Measure.infinitePi fun _ : D × Address => Q).map
      (fun x (i : Fin n) (a : Address) => x (e i, a)) =
        Measure.pi fun _ : Fin n => Measure.infinitePi fun _ : Address => Q := by
  let j (p : Fin n × Address) : D × Address := (e p.1, p.2)
  have hj : Function.Injective j := fun p p' h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun x : D × Address => x.2) h)
  have hjm : Measurable (fun (x : D × Address → A) (i : Fin n × Address) => x (j i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  let curry := MeasurableEquiv.curry (Fin n) Address A
  change (Measure.infinitePi fun _ : D × Address => Q).map
    (curry ∘ fun x i => x (j i)) = _
  rw [← Measure.map_map curry.measurable hjm, Measure.map_infinitePi_infinitePi_of_inj hj]
  exact (Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Address) => Q)).trans
    (Measure.infinitePi_eq_pi (fun _ : Fin n => Measure.infinitePi fun _ : Address => Q))

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
variable [IsProbabilityMeasure M.law]

/-- A bound for the daughter law on every realized finite cut cell gives a bound for the
conditional probability on the random cut. -/
theorem ae_cutCondExp_le_of_finite_cells (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (t : ℝ) (hpos : M.PositiveBirths)
    (hfin : ∀ᵐ ω ∂M.law, M.totalBirths t ω ≠ ⊤)
    {B : Set Ω} (hB : MeasurableSet B) (q : Ω → ℝ)
    (hcell : ∀ ω, (∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) →
      M.totalBirths t ω ≠ ⊤ →
      let P := bornBy M t ω
      let D := comingGeneration M t ω
      let X := fun (u : Address) (η : Ω) => (M.reproduction u η, χ η u)
      let past := fun (η : Ω) (u : P) => X u η
      let daughters := fun (η : Ω) (p : D × Address) => X (p.1.val ++ p.2) η
      ∃ A : Set ((P → Reproduction × (ℝ → ℝ)) × (D × Address → Reproduction × (ℝ → ℝ))),
        MeasurableSet A ∧ ∀ η, (fun u => M.reproduction u η) ∈ cutCell t P D →
          (η ∈ B ↔ (past η, daughters η) ∈ A) ∧
          ((Measure.infinitePi fun _ : D × Address => M.law.map (X []))
              (Prod.mk (past η) ⁻¹' A)).toReal ≤ q η) :
    ∀ᵐ η ∂M.law, (M.law[B.indicator (1 : Ω → ℝ) |
      (cutFiltration (fun _ => 0) M (fun u η => χ η u)
        ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1) t]) η ≤ q η := by
  let F := cutFiltration (fun _ => (0 : ℝ)) M (fun u η => χ η u)
    ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1
  let Good (η : Ω) := (∀ u i, i < (M.reproduction u η).1 → 0 < (M.reproduction u η).2 i) ∧
    M.totalBirths t η ≠ ⊤
  let E (P D : Finset Address) := {η : Ω |
    (fun u => M.reproduction u η) ∈ cutCell t (P : Set Address) (D : Set Address)}
  let h (η : Ω) := (M.law[B.indicator (1 : Ω → ℝ) | F t]) η ≤ q η
  have hcell' (P D : Finset Address) : ∀ᵐ η ∂M.law, Good η → η ∈ E P D → h η := by
    by_cases he : ∃ ω ∈ E P D, Good ω
    · obtain ⟨ω, hω, hposω, hfinω⟩ := he
      obtain ⟨A, hA, hfact⟩ := hcell ω hposω hfinω
      have hp : bornBy M t ω = (P : Set Address) :=
        (cutPast_eq_bornBy M t ω hposω).symm.trans hω.1
      have hd : comingGeneration M t ω = (D : Set Address) :=
        (cutFrontier_eq_comingGeneration M t ω hposω).symm.trans hω.2
      have his := cutCell_condExp_indicator M χ hχ t hposω hB A hA
        (fun η hη => (hfact η hη).1)
      filter_upwards [his] with η hη _ hE
      have hmem : (fun u => M.reproduction u η) ∈
          cutCell t (bornBy M t ω) (comingGeneration M t ω) := by rw [hp, hd]; exact hE
      exact (hη hmem).le.trans (hfact η hmem).2
    · exact ae_of_all _ fun η hη hE => (he ⟨η, hE, hη⟩).elim
  have hall := ae_all_iff.2 fun P => ae_all_iff.2 fun D => hcell' P D
  filter_upwards [hall, (positiveBirths_iff M).mp hpos, hfin] with η hη hp hf
  obtain ⟨P, D, hE⟩ := exists_finite_cutCell M t η hf hp
  exact hη P D ⟨hp, hf⟩ hE

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
