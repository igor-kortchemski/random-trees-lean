/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopLawAuxTransport
import all BGW.RandomMaps.ScoopLawAuxPartition

/-! Ordinary tail transport with exact-cell compatibility. -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- Discrete measurable structure on maps of [KortchemskiRichier2020]. -/
local instance optionalBoundaryMapTailMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤
/-- Borel measurable structure on Gromov–Hausdorff space. -/
local instance ghTailMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

/-- **At-least perimeter transport with label compatibility.** The additional hypothesis requires
one finite positive `κ` such that every exact map mass `M j` equals `κ` times the BGW mass `P j`
of size `2*j+1`. At zero this includes `1 = M 0 = κ * a`. -/
theorem scoopAtLeastPerimeterLaw (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) (k : ℕ)
    (κ : ℝ≥0) (hκ : 0 < κ)
    (hCompatibility : ∀ j : ℕ,
      mapBoltzmannMeasure q (perimeterEvent j) =
        (κ : ℝ≥0∞) * BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
          (BGW.LocallyFinite.sizeEvent (2 * j + 1)))
    (hMap : mapBoltzmannMeasure q (atLeastPerimeterEvent k) ≠ 0)
    (hMapTop : mapBoltzmannMeasure q (atLeastPerimeterEvent k) ≠ ∞)
    (hTree : BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
      (BGW.StableTrees.Attraction.sizeGeEvent (2 * k + 1)) ≠ 0) :
    Measure.map scoopGH ((mapBoltzmannMeasure q)[|atLeastPerimeterEvent k]) =
      Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        (BGW.StableTrees.DiscreteForest.tailTreeLaw R.ν (2 * k + 1)).toMeasure := by
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hκ.ne'
  let μ := mapBoltzmannMeasure q
  let ν := BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
  let g := contractedGH ∘ finiteTreeOrLeaf
  have hCell (j : ℕ) (hj : k ≤ j) :
      Measure.map scoopGH (μ.restrict (perimeterEvent j)) =
        (κ : ℝ≥0∞) • Measure.map g
          (ν.restrict (BGW.LocallyFinite.sizeEvent (2 * j + 1))) := by
    let A := perimeterEvent j
    let B := BGW.LocallyFinite.sizeEvent (2 * j + 1)
    have hMT := measure_ne_top_of_subset (map_cell_subset_tail hj) hMapTop
    by_cases hM : μ A = 0
    · have hT : ν B = 0 :=
        (mul_eq_zero.mp ((hCompatibility j).symm.trans hM)).resolve_left hκ0
      change Measure.map scoopGH (μ.restrict A) = (κ : ℝ≥0∞) • Measure.map g (ν.restrict B)
      rw [Measure.restrict_eq_zero.mpr hM, Measure.restrict_eq_zero.mpr hT,
        Measure.map_zero, Measure.map_zero, smul_zero]
    · rw [← cell_mass_smul_map_cond μ A measurable_scoopGH hMT,
        scoopPerimeterLaw q R j hM, hCompatibility j, ← smul_smul]
      exact congrArg ((κ : ℝ≥0∞) • ·)
        (cell_mass_smul_map_cond ν B measurable_contractedGH_finiteTreeOrLeaf (measure_ne_top ν B))
  have hTail := map_tail_restrict_eq (boltzmann_ae_even q) R k (κ : ℝ≥0∞)
    measurable_scoopGH measurable_contractedGH_finiteTreeOrLeaf hCell
  rw [BGW.StableTrees.DiscreteForest.tailTreeLaw_toMeasure R.ν _ hTree]
  exact map_cond_of_restrict_eq μ ν _ _ (κ : ℝ≥0∞) measurable_scoopGH
    measurable_contractedGH_finiteTreeOrLeaf hTail hMap hMapTop


end BGW.RandomMaps

end
