/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.StableTrees.LeafConditioning.GeneralA.Asymptotic
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Narrow general-mark asymptotics consumer

An infinite marking-set adapter and a concrete offspring law satisfying the hypotheses of both the
leaf and general-mark finite-variance asymptotics.
-/

@[expose] public section

namespace BGWTest.GeneralAAsymptoticsNarrow

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk
open scoped ENNReal Topology

/-- The set of even offspring numbers, including zero. -/
private def evenDegrees : Set ℕ := {k | Even k}

/-- The finite-variance asymptotics for the infinite marking set of even degrees. -/
private theorem thm81_finiteVariance_evenDegrees {μ : PMF ℕ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (hvar : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    (∀ n : ℕ, ¬ ((arithFactor μ evenDegrees : ℤ) ∣ (n : ℤ) - 1) →
        bienaymeLaw μ.toMeasure {T | zetaA evenDegrees T = n} = 0) ∧
    Tendsto (fun j : ℕ =>
        ((arithFactor μ evenDegrees * j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
          zetaAProb μ evenDegrees (arithFactor μ evenDegrees * j + 1))
      atTop
      (𝓝 ((arithFactor μ evenDegrees : ℝ) *
        Real.sqrt (2 * (μ.toMeasure evenDegrees).toReal) /
        (2 * Real.sqrt (Probability.RandomWalk.variance (stepLaw μ)) * Real.sqrt Real.pi))) := by
  have hA : μ.toMeasure evenDegrees ≠ 0 := by
    intro hzero
    have h0 : μ.toMeasure {0} = 0 := measure_mono_null
      (Set.singleton_subset_iff.mpr (show 0 ∈ evenDegrees by simp [evenDegrees])) hzero
    have hμ0 := hc.apply_zero_ne_zero hne
    exact hμ0 (by simpa only [
      PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using h0)
  have hDA : ∃ a, StableDomain μ 2 a := ⟨_, Scalar.stableDomain_of_finiteVariance hc hne
    (Attraction.memLp_offspring_of_integrable_sq hvar)⟩
  have hgeneral := GeneralAInf.BlockLocal.thm81_corrected_general hc hne hDA hA
  exact ⟨hgeneral.1, (GeneralAInf.Asymptotic.thm81_corrected_general_finiteVariance_iff
    hc hne hDA hvar hA).2.1 hgeneral.2⟩

example : ({k : ℕ | Even k} : Set ℕ) = evenDegrees := rfl

example {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hvar : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    (∀ n : ℕ, ¬ ((arithFactor μ evenDegrees : ℤ) ∣ (n : ℤ) - 1) →
        bienaymeLaw μ.toMeasure {T | zetaA evenDegrees T = n} = 0) ∧
    Tendsto (fun j : ℕ =>
        ((arithFactor μ evenDegrees * j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
          zetaAProb μ evenDegrees (arithFactor μ evenDegrees * j + 1))
      atTop
      (𝓝 ((arithFactor μ evenDegrees : ℝ) *
        Real.sqrt (2 * (μ.toMeasure evenDegrees).toReal) /
        (2 * Real.sqrt (Probability.RandomWalk.variance (stepLaw μ)) * Real.sqrt Real.pi))) :=
  thm81_finiteVariance_evenDegrees hc hne hvar

/-- Satisfiability for the concrete critical law with atoms `1/4, 1/2, 1/4` at `0, 1, 2`. -/
example : ∃ μ : PMF ℕ,
    μ 0 = 1 / 4 ∧ μ 1 = 1 / 2 ∧ μ 2 = 1 / 4 ∧
    IsCritical μ ∧ Aperiodic μ ∧ μ 1 ≠ 1 ∧
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) ∧
    arithFactor μ {0} = 1 ∧ arithFactor μ evenDegrees = 2 := by
  let f : ℕ → ℝ≥0∞ := fun k => if k = 0 then 1 / 4 else if k = 1 then 1 / 2 else
    if k = 2 then 1 / 4 else 0
  have hf : ∀ k : ℕ, k ∉ ({0, 1, 2} : Finset ℕ) → f k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [f, hk.1, hk.2.1, hk.2.2]
  let μ : PMF ℕ := PMF.ofFinset f {0, 1, 2} (by
    norm_num [f]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
    norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]) hf
  have hk_cases {k : ℕ} (hk : μ k ≠ 0) : k = 0 ∨ k = 1 ∨ k = 2 := by
    by_contra h
    have hk0 : k ≠ 0 := fun hk0 => h (Or.inl hk0)
    have hk1 : k ≠ 1 := fun hk1 => h (Or.inr (Or.inl hk1))
    have hk2 : k ≠ 2 := fun hk2 => h (Or.inr (Or.inr hk2))
    have hk' : μ k = 0 := by
      exact hf k (by simp [hk0, hk1, hk2])
    exact hk hk'
  have hmoment : (2 : ℝ≥0∞)⁻¹ + 2 * (4 : ℝ≥0∞)⁻¹ = 1 := by
    have hcast := congrArg ENNReal.ofReal
      (show ((2 : ℝ)⁻¹ + 2 * (4 : ℝ)⁻¹ = 1) by norm_num)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)] at hcast
    simpa using hcast
  have hc : IsCritical μ := by
    change ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · norm_num [μ, f]
      exact hmoment
    · intro k hk
      have hk' : μ k = 0 := by exact hf k hk
      simp [hk']
  have hne : μ 1 ≠ 1 := by norm_num [μ, f]
  have hap : Aperiodic μ := by
    have h1 : (1 : ℤ) ∈ AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) :=
      AddSubgroup.subset_closure ⟨1, by norm_num [μ, f], by norm_num⟩
    have hle : AddSubgroup.zmultiples (1 : ℤ) ≤
        AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) := by
      rw [AddSubgroup.zmultiples_le]
      exact h1
    rw [Int.zmultiples_one] at hle
    exact top_unique hle
  have hvar : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) := by
    apply (integrable_const (1 : ℝ)).mono (by fun_prop)
    rw [stepLaw, ae_map_iff (measurable_of_countable _).aemeasurable
      (MeasurableSet.of_discrete), ae_iff_of_countable]
    intro k hk
    have hk' : μ k ≠ 0 := by simpa only [
      PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)] using hk
    rcases hk_cases hk' with rfl | rfl | rfl <;> norm_num [Real.norm_eq_abs]
  have hleaf : arithFactor μ {0} = 1 := by
    rw [LeafMass.Arithmetic.arithFactor_zero_eq_setGcd hc hne]
    apply Nat.dvd_one.mp
    apply Nat.setGcd_dvd_of_mem
    norm_num [μ, f]
  have heven : arithFactor μ evenDegrees = 2 := by
    apply (GeneralA.Arithmetic.arithFactor_isGreatest hc hne evenDegrees).unique
    constructor
    · refine ⟨by norm_num, ?_⟩
      rintro s ⟨k, hk, ⟨hkA, rfl⟩ | ⟨hkA, rfl⟩⟩
      all_goals rcases hk_cases hk with rfl | rfl | rfl
      all_goals norm_num [evenDegrees] at hkA
      all_goals norm_num
    · intro e he
      have hd : (e : ℤ) ∣ (2 : ℤ) := he.2 (2 : ℤ)
        ⟨2, by norm_num [μ, f], Or.inl ⟨by norm_num [evenDegrees], rfl⟩⟩
      exact Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)
  exact ⟨μ, by norm_num [μ, f], by norm_num [μ, f], by norm_num [μ, f],
    hc, hap, hne, hvar, hleaf, heven⟩

end BGWTest.GeneralAAsymptoticsNarrow
