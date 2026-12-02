/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.BergerWindow
public import BGW.LocallyFinite.MaximumDeletionTV
public import BGWTest.IndexOneArmendarizLoulakisNarrow
public import BGWTest.IndexOneConcentrationNarrow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Narrow consumer for Berger's translated-window estimate -/

@[expose] public section

namespace BGWTest.IndexOneBergerWindowNarrow

open MeasureTheory Filter ProbabilityTheory BGW.Analysis.RegularVariation
open BGW.StableTrees BGW.StableTrees.IndexOne BGW.StableTrees.Attraction
open BGW.LocallyFinite (centeredIncrementLaw offspringMean)
open scoped BigOperators Topology

noncomputable section

example : ⌊(5 / 2 : ℝ) - (1 / 3 : ℝ) * (3 : ℕ)⌋ + 1 - ⌊(7 / 5 : ℝ)⌋ = 1 := by
  norm_num [Int.floor_eq_iff]

example : (1 : ℝ) + 1 / 3 - 1 - 5 / 2 = -13 / 6 ∧
    (5 / 2 : ℝ) + (-13 / 6 : ℝ) = 1 / 3 ∧
    (3 : ℝ) ∈ Set.Ioc (5 / 2) (5 / 2 + 1) ∧
    ((1 : ℤ) : ℝ) + 1 / 3 ∈
      Set.Ioc (5 / 2 + (-13 / 6)) (5 / 2 + (-13 / 6) + 1) ∧
    (((1 : ℤ) + ⌊(7 / 5 : ℝ)⌋ : ℤ) : ℝ) + 1 / 3 * 3 = 3 := by
  norm_num [Int.floor_eq_iff, Set.mem_Ioc]

example : ⌊(2 : ℝ) - 0 * (3 : ℕ)⌋ + 1 - ⌊(0 : ℝ)⌋ = 3 := by
  norm_num [Int.floor_eq_iff]

example : (3 : ℝ) + 0 - 1 - 2 = 0 ∧
    (3 : ℝ) ∈ Set.Ioc 2 (2 + 1) ∧
    ((3 : ℤ) : ℝ) + 0 ∈ Set.Ioc (2 + 0) (2 + 0 + 1) ∧
    (((3 : ℤ) + ⌊(0 : ℝ)⌋ : ℤ) : ℝ) + 0 * 3 = 3 := by
  norm_num [Int.floor_eq_iff, Set.mem_Ioc]

example : ∃ N : ℕ, 1 ≤ N ∧
    let ν := stepLaw indexOneWitness
    let γ := -∫ z, (z : ℝ) ∂ν
    0 < (N : ℝ) * (translatedStepLaw ν γ).real (Set.Ioc (N : ℝ) ((N : ℝ) + 1)) ∧
    0 < (Measure.pi fun _ : Fin N => translatedStepLaw ν γ).real
      {y : Fin N → ℝ | ∑ i, y i ∈ Set.Ioc (N : ℝ) ((N : ℝ) + 1)} ∧
    |(Measure.pi fun _ : Fin N => translatedStepLaw ν γ).real
        {y : Fin N → ℝ | ∑ i, y i ∈ Set.Ioc (N : ℝ) ((N : ℝ) + 1)} /
      ((N : ℝ) * (translatedStepLaw ν γ).real (Set.Ioc (N : ℝ) ((N : ℝ) + 1))) - 1| ≤ 1 / 2 := by
  obtain ⟨hν, hpos, hLmeas, hLsv, hlocal, hminus, ha⟩ :=
    BGWTest.IndexOneConcentrationNarrow.indexOneWitness_bergerLocalLimit_hypotheses
  let ν := stepLaw indexOneWitness
  let γ := -∫ z, (z : ℝ) ∂ν
  have hmean : (∫ z, (z : ℝ) ∂ν) = -γ := by simp [γ]
  have h26 := cauchyAL_h26 hν hpos hLmeas hLsv hlocal hminus ha hmean
    1 zero_lt_one (1 / 2) (by norm_num)
  have hwindow := cauchyAL_window_eventually_pos hlocal γ zero_lt_one
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧
      0 < (N : ℝ) * (translatedStepLaw ν γ).real (Set.Ioc (N : ℝ) ((N : ℝ) + 1)) ∧
      0 < (Measure.pi fun _ : Fin N => translatedStepLaw ν γ).real
        {y : Fin N → ℝ | ∑ i, y i ∈ Set.Ioc (N : ℝ) ((N : ℝ) + 1)} ∧
      |(Measure.pi fun _ : Fin N => translatedStepLaw ν γ).real
          {y : Fin N → ℝ | ∑ i, y i ∈ Set.Ioc (N : ℝ) ((N : ℝ) + 1)} /
        ((N : ℝ) * (translatedStepLaw ν γ).real
          (Set.Ioc (N : ℝ) ((N : ℝ) + 1))) - 1| ≤ 1 / 2 := by
    filter_upwards [h26, hwindow, eventually_ge_atTop 1] with N hN hW hN1
    have hx : 1 * (N : ℝ) ≤ (N : ℝ) := by simp
    have hNpos : 0 < (N : ℝ) := by positivity
    have hWpos := hW (N : ℝ) hx
    have hD : 0 < (N : ℝ) * (translatedStepLaw ν γ).real (Set.Ioc (N : ℝ) ((N : ℝ) + 1)) :=
      mul_pos hNpos hWpos
    have hbound := hN (N : ℝ) hx
    have hratio : 1 / 2 ≤ (Measure.pi fun _ : Fin N => translatedStepLaw ν γ).real
        {y : Fin N → ℝ | ∑ i, y i ∈ Set.Ioc (N : ℝ) ((N : ℝ) + 1)} /
        ((N : ℝ) * (translatedStepLaw ν γ).real (Set.Ioc (N : ℝ) ((N : ℝ) + 1))) := by
      have hh := (abs_le.mp hbound).1
      linarith
    have hP : 0 < (Measure.pi fun _ : Fin N => translatedStepLaw ν γ).real
        {y : Fin N → ℝ | ∑ i, y i ∈ Set.Ioc (N : ℝ) ((N : ℝ) + 1)} := by
      have hh := (le_div_iff₀ hD).mp hratio
      nlinarith
    exact ⟨hN1, hD, hP, hbound⟩
  obtain ⟨N, hN1, hD, hP, hbound⟩ := hev.exists
  exact ⟨N, hN1, hD, hP, hbound⟩

example {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1}) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {γ : ℝ} (hmean : (∫ z, (z : ℝ) ∂ν) = -γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
      MeasureTheory.tvDist
        (((Measure.pi (fun _ : Fin n => translatedStepLaw ν γ))[|{y |
          ∑ i, y i ∈ Set.Ioc x (x + 1)}]).map
            (BGW.Probability.OneLargeJump.ArmendarizLoulakis.alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => translatedStepLaw ν γ) ≤ τ := by
  have h26 := cauchyAL_h26 hν hpos hLmeas hLsv hlocal hminus ha hmean ε hε
  exact cauchyAdapters_al_composition hν hpos hLmeas hLsv hlocal ha hmean hε h26

example {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsub : offspringMean μ < 1)
    (hν : IsIndexOneStepLaw (BGW.Probability.WordStatistics.incrementLaw μ))
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ =>
      (BGW.Probability.WordStatistics.incrementLaw μ).real {z : ℤ | z = (n : ℤ)} /
        (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < (BGW.Probability.WordStatistics.incrementLaw μ).real {-1})
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      (BGW.Probability.WordStatistics.incrementLaw μ).real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ τ : ℝ, 0 < τ →
      ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
        |(Measure.pi fun _ : Fin n => centeredIncrementLaw μ
            (1 - (offspringMean μ).toReal)).real {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
          ((n : ℝ) * (centeredIncrementLaw μ (1 - (offspringMean μ).toReal)).real
            (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  let _ : IsProbabilityMeasure (BGW.Probability.WordStatistics.incrementLaw μ) := by
    unfold BGW.Probability.WordStatistics.incrementLaw
    infer_instance
  have hmean := integral_incrementLaw_of_subcritical hsub
  have h26 := cauchyAL_h26 hν hpos hLmeas hLsv hlocal hminus ha hmean
  simpa only [BGW.LocallyFinite.translatedStepLaw_incrementLaw] using h26

example (f : BoundedContinuousFunction ℝ ℝ) :
    0 < dilutedGamma / 2 ∧ dilutedGamma / 2 < dilutedGamma ∧
    (∀ᶠ n : ℕ in atTop,
      dilutedGamma / 2 * (n : ℝ) ≤ dilutedGamma * (n : ℝ) - 2) ∧
    translatedStepLaw (BGW.Probability.WordStatistics.incrementLaw dilutedWitness.toMeasure)
      dilutedGamma = centeredIncrementLaw dilutedWitness.toMeasure dilutedGamma ∧
    (∫ z, (z : ℝ) ∂BGW.Probability.WordStatistics.incrementLaw dilutedWitness.toMeasure) =
      -dilutedGamma := by
  have hd := cauchyAdapters_diluted_subcritical f
  have hε : 0 < dilutedGamma / 2 := half_pos dilutedGamma_pos
  have hεγ : dilutedGamma / 2 < dilutedGamma := half_lt_self dilutedGamma_pos
  exact ⟨hε, hεγ, cauchyAdapters_eventually_linear_sep hεγ, hd.2.2.2.1, hd.2.2.2.2.1⟩

end

end BGWTest.IndexOneBergerWindowNarrow
