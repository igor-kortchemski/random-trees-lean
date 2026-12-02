/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.IndexOne.BergerWindow
import BGW.LocallyFinite.MaximumDeletionTV
import BGW.LocallyFinite.DeletedMaximumDensity
import BGWTest.CriticalLogTailFixture

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Narrow external checks for the deleted-residual public interface, including zero-index
center conventions, floor boundary cases, and promoted owner declarations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators BGWTest.CriticalLogTailFixture
open BGW.StableTrees BGW.StableTrees.IndexOne BGW.StableTrees.Attraction
open BGW.LocallyFinite
open BGW.Probability.WordStatistics
open BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGWTest.CriticalLogTailFixture

example (ν : Measure ℤ) (a : ℕ → ℝ) : deletedResidualCentre ν a 0 = 0 := by
  unfold deletedResidualCentre truncCentering
  norm_num

example (ν : Measure ℤ) (a : ℕ → ℝ) : deletedResidualAtom ν a 0 = -1 := by
  unfold deletedResidualAtom deletedResidualCentre truncCentering
  norm_num

example : ⌊(-10.2 : ℝ)⌋ = -11 := by norm_num
example : ⌊(-10 : ℝ)⌋ = -10 := by norm_num

example (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) :
    deletedResidualAtom ν a n + deletedResidualCentre ν a n = -1 :=
  deletedResidualAtom_add_centre ν a n

example (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi fun _ : Fin n => translatedStepLaw ν 0).real
        {y | ∑ i, y i ∈ Set.Ioc (-2) (-1)} =
      (Measure.pi fun _ : Fin n => ν).real {y | ∑ i, y i = -1} :=
  pi_sum_deletedResidualWindow ν n

example (μ : Measure ℕ) :
    translatedStepLaw (incrementLaw μ) 0 = centeredIncrementLaw μ 0 :=
  translatedStepLaw_incrementLaw μ 0


example (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ)
    (hB : truncCentering ν a n = -10.2) :
    deletedResidualCentre ν a n = -11 ∧ deletedResidualAtom ν a n = 10 := by
  have hq : deletedResidualCentre ν a n = -11 := by
    norm_num [deletedResidualCentre, hB]
  exact ⟨hq, by norm_num [deletedResidualAtom, hq]⟩

example (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ)
    (hB : truncCentering ν a n = -10.2) :
    ((translatedStepLaw ν 0) (Set.Ioc (9 : ℝ) 10)).toReal = (ν {10}).toReal := by
  have hq : deletedResidualCentre ν a n = -11 := by
    norm_num [deletedResidualCentre, hB]
  have hz : deletedResidualAtom ν a n = 10 := by
    norm_num [deletedResidualAtom, hq]
  have h := deletedResidual_referenceWindow ν a n
  norm_num [hq, hz] at h
  exact h

example (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ)
    (hB : truncCentering ν a n = -10) :
    deletedResidualCentre ν a n = -10 ∧ deletedResidualAtom ν a n = 9 := by
  have hq : deletedResidualCentre ν a n = -10 := by
    norm_num [deletedResidualCentre, hB]
  exact ⟨hq, by norm_num [deletedResidualAtom, hq]⟩

example (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ)
    (hB : truncCentering ν a n = -10) :
    ((translatedStepLaw ν 0) (Set.Ioc (8 : ℝ) 9)).toReal = (ν {9}).toReal := by
  have hq : deletedResidualCentre ν a n = -10 := by
    norm_num [deletedResidualCentre, hB]
  have hz : deletedResidualAtom ν a n = 9 := by
    norm_num [deletedResidualAtom, hq]
  have h := deletedResidual_referenceWindow ν a n
  norm_num [hq, hz] at h
  exact h

example (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ)
    (hB : truncCentering ν a n = -10.2) :
    ((translatedStepLaw ν 0) (Set.Ioc (17 / 2 : ℝ) (19 / 2))).toReal = (ν {9}).toReal := by
  have hq : deletedResidualCentre ν a n = -11 := by
    norm_num [deletedResidualCentre, hB]
  have h := deletedResidual_shiftedWindow ν a n (1 / 2)
  norm_num [hq] at h
  have hz : deletedResidualAtom ν a n + (-1 : ℤ) = 9 := by
    norm_num [deletedResidualAtom, hq]
  rw [hz] at h
  exact h

namespace BGWTest.DeletedResidualNarrow

open BGW.Analysis.RegularVariation
open scoped ENNReal

noncomputable section

private def emptyCounts : Fin 0 → ℕ := fun i => Fin.elim0 i

private def zeroTwo : Fin 2 → ℕ := fun _ => 0

private def tiedFirst : Fin 2 → ℕ := ![1, 0]

private def tiedSecond : Fin 2 → ℕ := ![0, 1]

private theorem pi_countBridges_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : Fin 1 => μ) (BGW.countBridges 1) = μ {0} := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℕ)
  have hset : BGW.countBridges 1 = e ⁻¹' {0} := by
    ext ω
    change (∑ i, ω i) + 1 = 1 ↔ ω 0 = 0
    simp
  rw [hset, ← Measure.map_apply e.measurable (measurableSet_singleton 0)]
  exact congrArg (fun ν : Measure ℕ => ν {0})
    (MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 => μ)).map_eq

private theorem empty_residual_atom (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 1).map (deletedIncrements 1))
        {fun j => (emptyCounts j : ℤ) - 1} = μ {0} / μ {0} := by
  have h := deletedIncrements_succ_law_atom_of_sum μ emptyCounts 0
    (fun j => Fin.elim0 j) (by simp)
  rw [pi_countBridges_one] at h
  simpa [emptyCounts] using h

example :
    ((bridgeCountsLaw criticalMeasure 1).map (deletedIncrements 1))
        {fun j => (emptyCounts j : ℤ) - 1} = 1 := by
  rw [empty_residual_atom]
  exact ENNReal.div_self criticalMeasure_zero_ne_zero (measure_ne_top _ _)

private theorem critical_size_three_formula :
    ((bridgeCountsLaw criticalMeasure 3).map (deletedIncrements 3))
        {fun j => (zeroTwo j : ℤ) - 1} =
      3 * criticalMeasure {2} * (criticalMeasure {0} * criticalMeasure {0}) /
        Measure.pi (fun _ : Fin 3 => criticalMeasure) (BGW.countBridges 3) := by
  have h := deletedIncrements_succ_law_atom criticalMeasure zeroTwo (by decide) (by decide)
  simpa [zeroTwo, Fin.prod_univ_two, pow_two] using h

example :
    0 < ((bridgeCountsLaw criticalMeasure 3).map (deletedIncrements 3))
        {fun j => (zeroTwo j : ℤ) - 1} := by
  rw [critical_size_three_formula]
  apply ENNReal.div_pos
  · exact mul_ne_zero (mul_ne_zero (by norm_num) criticalMeasure_two_ne_zero)
      (mul_ne_zero criticalMeasure_zero_ne_zero criticalMeasure_zero_ne_zero)
  · exact measure_ne_top _ _

private theorem tiedFirst_formula (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 3).map (deletedIncrements 3))
        {fun j => (tiedFirst j : ℤ) - 1} =
      (μ {1} * (μ {1} * μ {0})) /
        Measure.pi (fun _ : Fin 3 => μ) (BGW.countBridges 3) := by
  have h := deletedIncrements_succ_law_atom_of_le μ tiedFirst 1 (by decide) (by decide)
  simpa [tiedFirst, Fin.prod_univ_two] using h

private theorem tiedSecond_formula (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((bridgeCountsLaw μ 3).map (deletedIncrements 3))
        {fun j => (tiedSecond j : ℤ) - 1} =
      (2 * (μ {1} * (μ {1} * μ {0}))) /
        Measure.pi (fun _ : Fin 3 => μ) (BGW.countBridges 3) := by
  have h := deletedIncrements_succ_law_atom_of_le μ tiedSecond 1 (by decide) (by decide)
  simpa [tiedSecond, Fin.prod_univ_two, mul_assoc, mul_comm, mul_left_comm] using h

example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} ≠ 0) (hμ1 : μ {1} ≠ 0)
    (hD : Measure.pi (fun _ : Fin 3 => μ) (BGW.countBridges 3) ≠ 0) :
    ((bridgeCountsLaw μ 3).map (deletedIncrements 3))
        {fun j => (tiedFirst j : ℤ) - 1} ≠
      ((bridgeCountsLaw μ 3).map (deletedIncrements 3))
        {fun j => (tiedSecond j : ℤ) - 1} := by
  rw [tiedFirst_formula, tiedSecond_formula]
  intro heq
  have hDtop : Measure.pi (fun _ : Fin 3 => μ) (BGW.countBridges 3) ≠ ⊤ := measure_ne_top _ _
  have h := (ENNReal.div_eq_div_iff hD hDtop hD hDtop).mp heq
  have hN : μ {1} * (μ {1} * μ {0}) = 2 * (μ {1} * (μ {1} * μ {0})) :=
    (ENNReal.mul_right_inj hD hDtop).mp h
  have hN0 : μ {1} * (μ {1} * μ {0}) ≠ 0 :=
    mul_ne_zero hμ1 (mul_ne_zero hμ1 hμ0)
  have hNtop : μ {1} * (μ {1} * μ {0}) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have hone : (1 : ℝ≥0∞) = 2 := by
    apply (ENNReal.mul_right_inj hN0 hNtop).mp
    calc
      μ {1} * (μ {1} * μ {0}) * 1 = μ {1} * (μ {1} * μ {0}) := mul_one _
      _ = 2 * (μ {1} * (μ {1} * μ {0})) := hN
      _ = μ {1} * (μ {1} * μ {0}) * 2 := mul_comm _ _
  norm_num at hone

example : deletedMaximumWord [3, 1, 0, 0] = [0, -1, -1] := by decide

example : deletedMaximumWord [0, 3, 1, 0] = [-1, 0, -1] := by decide

example : rotateAfterFirstMax [3, 1, 0, 0] = [3, 0, 0, 1] := by decide

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    bridgeCountsLaw μ 4 {countRotationEquiv 4 ![3, 1, 0, 0]} =
      bridgeCountsLaw μ 4 {![3, 1, 0, 0]} :=
  bridgeCountsLaw_atom_rotation μ _

private noncomputable abbrev criticalA : ℕ → ℝ :=
  tailQuantile (incrementLaw criticalMeasure)

private noncomputable abbrev criticalCentre (n : ℕ) : ℤ :=
  deletedResidualCentre (incrementLaw criticalMeasure) criticalA n

private noncomputable abbrev criticalAtom (n : ℕ) : ℤ :=
  deletedResidualAtom (incrementLaw criticalMeasure) criticalA n

/-- All four centered hypotheses at the concrete critical log-tail fixture. -/
private theorem criticalFourPremises :
    (∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
      |((Measure.pi fun _ : Fin n => translatedStepLaw (incrementLaw criticalMeasure) 0)
          {y | ∑ i, y i ∈ Set.Ioc (-2) (-1)}).toReal /
        ((n : ℝ) * ((translatedStepLaw (incrementLaw criticalMeasure) 0)
          (Set.Ioc (-2 - (criticalCentre n : ℝ))
            (-2 - (criticalCentre n : ℝ) + 1))).toReal) - 1| ≤ τ) ∧
    (∀ τ : ℝ, 0 < τ → ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ((Measure.pi fun _ : Fin (n - 1) => translatedStepLaw (incrementLaw criticalMeasure) 0)
        {r | A * criticalA n < |∑ i, r i -
          (criticalCentre n : ℝ)|}).toReal ≤ τ) ∧
    (∀ A : ℝ, 0 < A → ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      |y| ≤ A * criticalA n →
        1 - ((translatedStepLaw (incrementLaw criticalMeasure) 0)
            (Set.Ioc ((-2 - (criticalCentre n : ℝ)) - y)
              ((-2 - (criticalCentre n : ℝ)) - y + 1))).toReal /
          ((translatedStepLaw (incrementLaw criticalMeasure) 0)
            (Set.Ioc (-2 - (criticalCentre n : ℝ))
              (-2 - (criticalCentre n : ℝ) + 1))).toReal ≤ τ) ∧
    (∀ K τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ((translatedStepLaw (incrementLaw criticalMeasure) 0)
        (Set.Ioi ((criticalAtom n : ℝ) - 1 -
          K * criticalA n))).toReal ≤ τ) := by
  let _ : IsProbabilityMeasure (incrementLaw criticalMeasure) := by
    unfold incrementLaw
    infer_instance
  exact ⟨centered_h26_of_berger criticalIsIndexOneStepLaw
      (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
      criticalLogScale_slowlyVarying criticalLocalModel criticalNorming criticalMeanZero,
    indexOne_deletedResidual_htight criticalIsIndexOneStepLaw criticalNorming,
    indexOne_deletedResidual_h32 criticalIsIndexOneStepLaw
      (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
      criticalLogScale_slowlyVarying criticalLocalModel criticalNorming criticalMeanZero,
    indexOne_deletedResidual_htail criticalIsIndexOneStepLaw
      (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
      criticalLogScale_slowlyVarying criticalLocalModel criticalNorming criticalMeanZero⟩

example : ∀ᶠ n : ℕ in atTop, n ≠ 0 →
    tvDist (((Measure.pi fun _ : Fin n =>
        translatedStepLaw (incrementLaw criticalMeasure) 0)[|
      {y | ∑ i, y i ∈ Set.Ioc (-2) (-1)}]).map (alSwapDrop n))
      (Measure.pi fun _ : Fin (n - 1) =>
        translatedStepLaw (incrementLaw criticalMeasure) 0) ≤ 1 / 2 := by
  let _ : IsProbabilityMeasure (incrementLaw criticalMeasure) := by
    unfold incrementLaw
    infer_instance
  apply indexOne_deletedResidual_tv criticalIsIndexOneStepLaw
    (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalLocalModel criticalNorming criticalMeanZero
  norm_num

example : ∀ᶠ n : ℕ in atTop, n ≠ 0 →
    tvDist ((bridgeCountsLaw criticalMeasure n).map (deletedIncrements n))
      (Measure.pi fun _ : Fin (n - 1) => incrementLaw criticalMeasure) ≤ 1 / 2 := by
  let _ : IsProbabilityMeasure (incrementLaw criticalMeasure) := by
    unfold incrementLaw
    infer_instance
  apply cauchyBridge_deletedMaximum_tv criticalIsIndexOneStepLaw
    (fun _ hx => criticalLogScale_pos hx) criticalLogScale_measurable
    criticalLogScale_slowlyVarying criticalLocalModel criticalNorming criticalMeanZero
  norm_num

end

end BGWTest.DeletedResidualNarrow
