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

/-! Normalization and tail transport for Richier's free-perimeter law. -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- Discrete measurable structure on maps of [KortchemskiRichier2020]. -/
local instance optionalBoundaryMapFreeMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤
/-- Borel measurable structure on Gromov–Hausdorff space. -/
local instance ghFreeMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

private theorem cond_singleton_eq_dirac {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (a : α)
    (h0 : μ {a} ≠ 0) (hTop : μ {a} ≠ ∞) : μ[|{a}] = Measure.dirac a := by
  rw [ProbabilityTheory.cond, Measure.restrict_singleton, smul_smul,
    ENNReal.inv_mul_cancel h0 hTop, one_smul]

/-- At the Ric17 tilt, the free-perimeter partition function is `a⁻¹`. Together with `R.a_pos`,
this lets an ordinary-import consumer construct free-perimeter admissibility. -/
theorem ric17FreePerimeterPartition_eq_inv (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (R : Ric17ScoopIdentification q) (hr : r = R.ρ ^ 2) :
    ric17FreePerimeterPartition q r = (R.a : ℝ≥0∞)⁻¹ := by
  have hMap : atLeastPerimeterEvent 0 = Set.univ := by
    ext M
    cases M <;> simp
  have hTree : BGW.StableTrees.Attraction.sizeGeEvent (2 * 0 + 1) = Set.univ := by
    ext T
    simp only [Set.mem_univ, iff_true]
    by_cases hT : BGW.LocallyFinite.FiniteVertices T
    · obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff T).mpr hT
      exact (BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t _).mpr t.size_pos
    · exact Or.inl hT
  have hm := congrArg (fun m : Measure GHSpace => m Set.univ)
    (free_raw_tail_restrict_eq q r R hr 0)
  simp only [Measure.smul_apply, smul_eq_mul, map_restrict_mass _ _ measurable_scoopGH,
    map_restrict_mass _ _ measurable_contractedGH_finiteTreeOrLeaf, hMap, hTree,
    measure_univ, mul_one] at hm
  simpa [ric17FreePerimeterMeasure, ric17FreePerimeterPartition] using hm

/-- **Richier's free-perimeter law** [Richier2017]: inner-face weights are tilted by
`r^(perimeter/2)`, the root face is unweighted, and the total mass is normalized by `F(r)`. The
admissibility witness `_h` remains in the public dependent type so callers supply the
normalizability proof used by the probability and transport API, although this formula is
domain-independent. -/
@[nolint unusedArguments]
def ric17FreePerimeterLaw (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (_h : Ric17FreePerimeterAdmissibility q r) : Measure OptionalBoundaryMap :=
  (ric17FreePerimeterPartition q r)⁻¹ • ric17FreePerimeterMeasure q r

/-- Richier's normalized free-perimeter law is a probability measure under admissibility. -/
theorem ric17FreePerimeterLaw_isProbabilityMeasure (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (h : Ric17FreePerimeterAdmissibility q r) :
    IsProbabilityMeasure (ric17FreePerimeterLaw q r h) := by
  have hZ : ric17FreePerimeterMeasure q r Set.univ = ric17FreePerimeterPartition q r := by
    simp [ric17FreePerimeterMeasure, ric17FreePerimeterPartition]
  constructor
  rw [ric17FreePerimeterLaw, Measure.smul_apply, hZ, smul_eq_mul,
    ENNReal.inv_mul_cancel h.partition_pos.ne' h.partition_ne_top]

/-- On a cell with positive finite mass under both laws, conditioning Richier's free-perimeter
law on perimeter `2*k` gives the existing exact-cell Boltzmann law: the omitted external-face
factor and perimeter tilt are constant on the cell. The hypotheses exclude null all-face cells,
as occurs for positive free-perimeter cells when the root-face weight vanishes. -/
theorem ric17FreePerimeterLaw_cond_perimeterEvent (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (h : Ric17FreePerimeterAdmissibility q r) (k : ℕ)
    (hFree : ric17FreePerimeterLaw q r h (perimeterEvent k) ≠ 0)
    (hFreeTop : ric17FreePerimeterLaw q r h (perimeterEvent k) ≠ ∞)
    (hMap : mapBoltzmannMeasure q (perimeterEvent k) ≠ 0)
    (hMapTop : mapBoltzmannMeasure q (perimeterEvent k) ≠ ∞) :
    (ric17FreePerimeterLaw q r h)[|perimeterEvent k] =
      (mapBoltzmannMeasure q)[|perimeterEvent k] := by
  cases k with
  | zero =>
    rw [perimeterEvent_zero] at hFree hFreeTop hMap hMapTop ⊢
    rw [cond_singleton_eq_dirac _ _ hFree hFreeTop, cond_singleton_eq_dirac _ _ hMap hMapTop]
  | succ k =>
    let j := k + 1
    let A := perimeterEvent j
    let μ := ric17FreePerimeterLaw q r h
    let ν := mapBoltzmannMeasure q
    let z : ℝ≥0∞ := (ric17FreePerimeterPartition q r)⁻¹
    have hq : (q j : ℝ≥0∞) ≠ 0 := by
      intro hq
      apply hMap
      rw [mapPerimeterMass_eq q (Nat.succ_pos k), show (q (k + 1) : ℝ≥0∞) = 0 from hq,
        zero_mul]
    have hFactor : (q j : ℝ≥0∞)⁻¹ * (q j : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel hq ENNReal.coe_ne_top
    let c : ℝ≥0∞ := z * (r : ℝ≥0∞) ^ j * (q j : ℝ≥0∞)⁻¹
    have hRestrict : μ.restrict A = c • ν.restrict A := by
      ext S hS
      change (z • ric17FreePerimeterMeasure q r).restrict A S = c • ν.restrict A S
      rw [Measure.restrict_smul, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.restrict_apply hS, Measure.restrict_apply hS,
        ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
        ScoopLaw.mapBoltzmannMeasure_apply_tsum _ _ (by trivial), ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro M
      by_cases hM : M ∈ S ∩ A
      · rw [ite_eq_left hM, ite_eq_left hM]
        cases M with
        | none =>
          have hj := (none_mem_perimeterEvent j).mp hM.2
          omega
        | some M =>
          have hp := (some_mem_perimeterEvent j M).mp hM.2
          rw [boltzmann_weight_on_cell q j M hM.2]
          simp only [ric17FreePerimeterWeight, hp, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
            ScoopLaw.fillingWeight_eq_scoopEquiv_weight, c, mul_assoc]
          rw [← mul_assoc ((q j : ℝ≥0∞)⁻¹), hFactor, one_mul]
      · simp [hM]
    have hMaps : Measure.map id (μ.restrict A) = c • Measure.map id (ν.restrict A) := by
      simpa only [Measure.map_id] using hRestrict
    simpa only [Measure.map_id] using
      map_cond_of_restrict_eq μ ν A A c measurable_id measurable_id hMaps hFree hFreeTop

/-- Under the Ric17 identification and `r = ρ²`, each exact map-cell probability is exactly the
BGW probability of size `2*k+1`; no additional label-compatibility hypothesis is needed. -/
theorem ric17FreePerimeterLaw_perimeterEvent_eq_bienaymeSize (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (h : Ric17FreePerimeterAdmissibility q r) (R : Ric17ScoopIdentification q)
    (hr : r = R.ρ ^ 2) (k : ℕ) :
    ric17FreePerimeterLaw q r h (perimeterEvent k) =
      BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
        (BGW.LocallyFinite.sizeEvent (2 * k + 1)) := by
  have hm := congrArg (fun m : Measure GHSpace => m Set.univ)
    (free_raw_exact_restrict_eq q r R hr k)
  simp only [Measure.smul_apply, smul_eq_mul, map_restrict_mass _ _ measurable_scoopGH,
    map_restrict_mass _ _ measurable_contractedGH_finiteTreeOrLeaf] at hm
  rw [ric17FreePerimeterLaw, Measure.smul_apply, smul_eq_mul, hm,
    ric17FreePerimeterPartition_eq_inv q r R hr, inv_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr R.a_pos.ne') ENNReal.coe_ne_top, one_mul]

/-- **Free-perimeter tail transport at the Ric17 tilt.** [Richier2017] Conditioned
on a positive-mass perimeter tail, the scoop is the contracted looptree of a `BGW_ν` tree
conditioned to have at least `2*k+1` vertices. The exact-cell probabilities already agree with the
BGW size probabilities, so no `hCompatibility` hypothesis is needed.
This theorem concerns the free-perimeter measure of [Richier2017]. The all-face Boltzmann
law of [KortchemskiRichier2020] is outside its scope.
-/
theorem ric17ScoopAtLeastPerimeterLaw (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (h : Ric17FreePerimeterAdmissibility q r) (R : Ric17ScoopIdentification q)
    (hr : r = R.ρ ^ 2) (k : ℕ)
    (hMap : ric17FreePerimeterLaw q r h (atLeastPerimeterEvent k) ≠ 0) :
    Measure.map scoopGH ((ric17FreePerimeterLaw q r h)[|atLeastPerimeterEvent k]) =
      Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        (BGW.StableTrees.DiscreteForest.tailTreeLaw R.ν (2 * k + 1)).toMeasure := by
  let μ := ric17FreePerimeterLaw q r h
  let ν := BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
  let A := atLeastPerimeterEvent k
  let B := BGW.StableTrees.Attraction.sizeGeEvent (2 * k + 1)
  have hRestrict : Measure.map scoopGH (μ.restrict A) =
      Measure.map (contractedGH ∘ finiteTreeOrLeaf) (ν.restrict B) := by
    dsimp only [μ]
    rw [ric17FreePerimeterLaw, Measure.restrict_smul,
      Measure.map_smul _ measurable_scoopGH.aemeasurable, free_raw_tail_restrict_eq q r R hr k,
      ric17FreePerimeterPartition_eq_inv q r R hr, inv_inv, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr R.a_pos.ne') ENNReal.coe_ne_top, one_smul]
  have hm := congrArg (fun m : Measure GHSpace => m Set.univ) hRestrict
  simp only [map_restrict_mass _ _ measurable_scoopGH,
    map_restrict_mass _ _ measurable_contractedGH_finiteTreeOrLeaf] at hm
  have hTree : ν B ≠ 0 := hm ▸ hMap
  rw [BGW.StableTrees.DiscreteForest.tailTreeLaw_toMeasure R.ν _ hTree,
    ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.map_smul _ measurable_scoopGH.aemeasurable,
    Measure.map_smul _ measurable_contractedGH_finiteTreeOrLeaf.aemeasurable]
  change (μ A)⁻¹ • _ = (ν B)⁻¹ • _
  rw [hm, hRestrict]


end BGW.RandomMaps

end
