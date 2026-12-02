/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopLawAuxCore
public import BGW.RandomMaps.ScoopLawAuxFreeBase
public import Mathlib.Probability.ConditionalProbability
import all BGW.RandomMaps.ScoopLawAuxPartition
import all BGW.RandomMaps.ScoopLawAuxCell

/-! Exact-cell and at-least-cell transport through filling fibres. -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- Discrete measurable structure on maps of [KortchemskiRichier2020]. -/
local instance optionalBoundaryMapTransportMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤
/-- Borel measurable structure on Gromov–Hausdorff space. -/
local instance ghTransportMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

/-- **Degenerate tail mixture.** At zero or infinite tail mass, the normalized conditional scoop
law and its exact-cell mixture both vanish. -/
theorem map_scoopGH_cond_atLeastPerimeterEvent_eq_mixture_of_tailMass_eq_zero_or_top
    (q : ℕ → ℝ≥0) (k : ℕ)
    (hTail : mapBoltzmannMeasure q (atLeastPerimeterEvent k) = 0 ∨
      mapBoltzmannMeasure q (atLeastPerimeterEvent k) = ∞) :
    Measure.map scoopGH ((mapBoltzmannMeasure q)[|atLeastPerimeterEvent k]) =
      (mapBoltzmannMeasure q (atLeastPerimeterEvent k))⁻¹ •
        Measure.sum (fun j : {j : ℕ // k ≤ j ∧
          mapBoltzmannMeasure q (perimeterEvent j) ≠ 0} =>
          mapBoltzmannMeasure q (perimeterEvent j.1) •
            Measure.map scoopGH ((mapBoltzmannMeasure q)[|perimeterEvent j.1])) := by
  rcases hTail with hTail | hTail
  · have hrestrict : (mapBoltzmannMeasure q).restrict (atLeastPerimeterEvent k) = 0 := by
      exact Measure.restrict_eq_zero.mpr hTail
    let _ : IsEmpty {j : ℕ // k ≤ j ∧
        mapBoltzmannMeasure q (perimeterEvent j) ≠ 0} := by
      constructor
      intro j
      apply j.2.2
      apply measure_mono_null ?_ hTail
      intro M hM
      cases M with
      | none =>
        rw [none_mem_perimeterEvent] at hM
        rw [none_mem_atLeastPerimeterEvent]
        omega
      | some N => simp only [some_mem_perimeterEvent] at hM
                  simp only [some_mem_atLeastPerimeterEvent]
                  omega
    simp [ProbabilityTheory.cond, hTail, hrestrict]
  · simp [ProbabilityTheory.cond, hTail]

/-- **General tail mixture.** The normalized conditional scoop law is the normalized sum of its
nonnull exact-cell pushforwards. The zero cell is included, and null cells are omitted. The equality
also holds at zero or infinite tail mass, where both sides vanish; its probability-mixture
interpretation requires positive finite tail mass. -/
theorem map_scoopGH_cond_atLeastPerimeterEvent_eq_mixture
    (q : ℕ → ℝ≥0) (k : ℕ) :
    Measure.map scoopGH ((mapBoltzmannMeasure q)[|atLeastPerimeterEvent k]) =
      (mapBoltzmannMeasure q (atLeastPerimeterEvent k))⁻¹ •
        Measure.sum (fun j : {j : ℕ // k ≤ j ∧
          mapBoltzmannMeasure q (perimeterEvent j) ≠ 0} =>
          mapBoltzmannMeasure q (perimeterEvent j.1) •
            Measure.map scoopGH ((mapBoltzmannMeasure q)[|perimeterEvent j.1])) := by
  let μ := mapBoltzmannMeasure q
  by_cases hTop : μ (atLeastPerimeterEvent k) = ∞
  · exact map_scoopGH_cond_atLeastPerimeterEvent_eq_mixture_of_tailMass_eq_zero_or_top
      q k (Or.inr hTop)
  have hPart := map_tail_ae_union μ k (boltzmann_ae_even q)
  ext S hS
  rw [ProbabilityTheory.cond, Measure.map_smul _ measurable_scoopGH.aemeasurable,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, Measure.sum_apply _ hS,
    map_restrict_apply_partition μ hPart
      (fun i j hij => map_cells_disjoint (Subtype.val_injective.ne hij)) (fun _ => by trivial)
      measurable_scoopGH hS]
  congr 1
  let f : {j : ℕ // k ≤ j} → ℝ≥0∞ :=
    fun j => Measure.map scoopGH (μ.restrict (perimeterEvent j.1)) S
  let I := {j : {j : ℕ // k ≤ j} | μ (perimeterEvent j.1) ≠ 0}
  let e : I ≃ {j : ℕ // k ≤ j ∧ μ (perimeterEvent j) ≠ 0} :=
    ⟨fun j => ⟨j.1.1, j.1.2, j.2⟩, fun j => ⟨⟨j.1, j.2.1⟩, j.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc
    (∑' j, f j) = ∑' j : I, f j.1 := by
      rw [tsum_subtype]
      apply tsum_congr
      intro j
      by_cases hj : j ∈ I
      · rw [Set.indicator_of_mem hj]
      · rw [Set.indicator_of_notMem hj]
        have hz : μ (perimeterEvent j.1) = 0 := not_ne_iff.mp hj
        simp [f, Measure.restrict_eq_zero.mpr hz]
    _ = ∑' j : {j : ℕ // k ≤ j ∧ μ (perimeterEvent j) ≠ 0},
          Measure.map scoopGH (μ.restrict (perimeterEvent j.1)) S :=
      e.tsum_eq (fun j => Measure.map scoopGH (μ.restrict (perimeterEvent j.1)) S)
    _ = _ := by
      apply tsum_congr
      intro j
      rw [cell_mass_smul_map_cond μ _ measurable_scoopGH
        (measure_ne_top_of_subset (map_cell_subset_tail j.2.1) hTop)]

/-- **Ric17 Corollary 3.7: normalized exact-cell conditioning.** On a perimeter cell of
positive mass, conditioning the Boltzmann measure and pushing forward by `scoopGH` gives the
contracted looptree of a `BGW_ν` tree conditioned to have size `2 * k + 1`. -/
theorem scoopPerimeterLaw (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) (k : ℕ)
    (hMap : mapBoltzmannMeasure q (perimeterEvent k) ≠ 0) :
    Measure.map scoopGH ((mapBoltzmannMeasure q)[|perimeterEvent k]) =
      Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure)[|
          BGW.LocallyFinite.sizeEvent (2 * k + 1)]) := by
  let μ := mapBoltzmannMeasure q
  let ν := BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
  have hExact : ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      Measure.map scoopGH (μ.restrict (perimeterEvent k)) =
        c • Measure.map (contractedGH ∘ finiteTreeOrLeaf)
          (ν.restrict (BGW.LocallyFinite.sizeEvent (2 * k + 1))) := by
    cases k with
    | zero =>
      exact ⟨(R.a : ℝ≥0∞)⁻¹, ENNReal.inv_ne_top.mpr
          (ENNReal.coe_ne_zero.mpr R.a_pos.ne'),
        map_exact_restrict_eq_zero μ (by simp [μ]) q R⟩
    | succ k =>
      refine ⟨(q (k + 1) : ℝ≥0∞) * ((R.a : ℝ≥0∞)⁻¹ * (R.ρ : ℝ≥0∞)⁻¹ ^ (2 * (k + 1))),
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr R.a_pos.ne'))
          (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr
            (ENNReal.coe_ne_zero.mpr R.ρ_pos.ne')))), ?_⟩
      exact map_exact_restrict_eq_pos μ (fun M => (mapWeight q M : ℝ≥0∞))
        (fun S => ScoopLaw.mapBoltzmannMeasure_apply_tsum q S (by trivial))
        q R (Nat.succ_pos k) (q (k + 1) : ℝ≥0∞) (boltzmann_weight_on_cell q (k + 1))
  obtain ⟨c, hc, hExact⟩ := hExact
  have hTop : μ (perimeterEvent k) ≠ ∞ := by
    have hm := congrArg (fun m : Measure GHSpace => m Set.univ) hExact
    simp only [Measure.smul_apply, smul_eq_mul, map_restrict_mass _ _ measurable_scoopGH,
      map_restrict_mass _ _ measurable_contractedGH_finiteTreeOrLeaf] at hm
    rw [hm]
    exact ENNReal.mul_ne_top hc (measure_ne_top ν _)
  exact map_cond_of_restrict_eq μ ν _ _ c measurable_scoopGH
    measurable_contractedGH_finiteTreeOrLeaf hExact hMap hTop

end BGW.RandomMaps

end
