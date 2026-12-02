/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ForestMaximum
public import BGW.LocallyFinite.ForestHeight
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Narrow checks for finite maxima and growing forests

This consumer checks the zero-component and strict-threshold boundary cases, then verifies the
forest application for the offspring law supported on zero and one with equal masses.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BGW.Probability

/-- At zero samples, the all-below event is the whole sample space. -/
example (h : ℕ) : allBelow 0 h = Set.univ := by
  ext x
  simp [mem_allBelow]

/-- At zero samples, the all-below event has mass one, including at threshold zero. -/
example (q : PMF ℕ) (h : ℕ) : finiteIidLaw q 0 (allBelow 0 h) = 1 := by
  rw [allBelow_mass]
  simp

/-- A positive number of samples cannot all lie strictly below threshold zero. -/
example {m : ℕ} (hm : 0 < m) : allBelow m 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact Nat.not_lt_zero _ ((mem_allBelow m 0 x).mp hx ⟨0, hm⟩)

/-- At threshold zero, a positive number of samples has all-below mass zero. -/
example (q : PMF ℕ) {m : ℕ} (hm : 0 < m) : finiteIidLaw q m (allBelow m 0) = 0 := by
  rw [allBelow_mass]
  simp [upperTail, Nat.ne_of_gt hm]

/-- At threshold zero, some sample reaches the threshold with real mass one. -/
example (q : PMF ℕ) {m : ℕ} (hm : 0 < m) :
    (finiteIidLaw q m (allBelow m 0)ᶜ).toReal = 1 := by
  rw [someAbove_mass_toReal]
  simp [upperTail, Nat.ne_of_gt hm]

end BGW.Probability

namespace BGW.LocallyFinite

/-- The offspring law with masses `1/2` at zero and one, used only by the narrow test
consumer. -/
private noncomputable def zeroOneOffspring : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

private theorem zeroOneOffspring_zero : zeroOneOffspring 0 = 1 / 2 := by
  simp [zeroOneOffspring, PMF.map_apply, tsum_fintype]

private theorem zeroOneOffspring_one : zeroOneOffspring 1 = 1 / 2 := by
  simp [zeroOneOffspring, PMF.map_apply, tsum_fintype]

private theorem zeroOneOffspring_of_ne_zero_ne_one {k : ℕ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    zeroOneOffspring k = 0 := by
  simp [zeroOneOffspring, PMF.map_apply, tsum_fintype, hk0, hk1]

private theorem realGF_zeroOneOffspring (s : ℝ) :
    BGW.StableTrees.Survival.realGF zeroOneOffspring s = 1 / 2 + (1 / 2) * s := by
  rw [BGW.StableTrees.Survival.realGF]
  rw [tsum_eq_sum (s := {0, 1}) (fun k hk => ?_)]
  · simp [zeroOneOffspring_zero, zeroOneOffspring_one]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [zeroOneOffspring_of_ne_zero_ne_one hk.1 hk.2]
    simp

private theorem zeroOneOffspring_survival (n : ℕ) :
    BGW.StableTrees.Survival.survivalProb zeroOneOffspring n = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [BGW.StableTrees.Survival.survivalProb_zero]
  | succ n ih =>
    rw [BGW.StableTrees.Survival.survivalProb_succ, ih, realGF_zeroOneOffspring]
    ring

private theorem zeroOneOffspring_tendsto_zero :
    Tendsto (BGW.StableTrees.Survival.survivalProb zeroOneOffspring) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ =>
    BGW.StableTrees.Survival.survivalProb zeroOneOffspring n) atTop (𝓝 0)
  simp_rw [zeroOneOffspring_survival]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem zeroOneOffspring_components_tendsto_atTop :
    Tendsto
      (fun n : ℕ =>
        ⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb zeroOneOffspring n)⁻¹)⌋₊)
      atTop atTop := by
  have hpos (n : ℕ) : 0 < BGW.StableTrees.Survival.survivalProb zeroOneOffspring n := by
    rw [zeroOneOffspring_survival]
    positivity
  have hright : Tendsto (BGW.StableTrees.Survival.survivalProb zeroOneOffspring) atTop
      (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨zeroOneOffspring_tendsto_zero, Eventually.of_forall hpos⟩
  exact tendsto_nat_floor_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.comp hright))

/-- Narrow nondegenerate consumer: derive the survival formula from `survivalProb_succ`, deduce its
limit, apply `forestBelow_tendsto_one_of_survivalProb_tendsto_zero`, and check that the selected
number of components grows without bound. -/
private theorem zeroOneOffspring_acceptance :
    (∀ n : ℕ,
      BGW.StableTrees.Survival.survivalProb zeroOneOffspring n = (1 / 2 : ℝ) ^ n) ∧
    Tendsto (BGW.StableTrees.Survival.survivalProb zeroOneOffspring) atTop (𝓝 0) ∧
    Tendsto
      (fun n : ℕ =>
        (forestLaw zeroOneOffspring.toMeasure
          ⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb zeroOneOffspring n)⁻¹)⌋₊
          (forestBelow
            ⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb zeroOneOffspring n)⁻¹)⌋₊ n)).toReal)
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ =>
        ⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb zeroOneOffspring n)⁻¹)⌋₊)
      atTop atTop := by
  exact ⟨zeroOneOffspring_survival, zeroOneOffspring_tendsto_zero,
    forestBelow_tendsto_one_of_survivalProb_tendsto_zero zeroOneOffspring
      zeroOneOffspring_tendsto_zero, zeroOneOffspring_components_tendsto_atTop⟩

end BGW.LocallyFinite
