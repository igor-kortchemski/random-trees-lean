/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableBridgeAt
public import BGW.StableTrees.BrownianIdentification
import BGW.StableTrees.StableBridgeAtAuxPrefix
import BGW.StableTrees.StableBridgeAtAuxOpen
import BGW.StableTrees.StableBridgeAtAuxClose
import BGW.StableTrees.StableBridgeAtAuxPinning
import BGW.StableTrees.StableBridgeAtAuxReversal
import BGW.ContinuumTrees.BridgeConvergence.CriticalDrift
import BGW.StableTrees.Attraction.Norming
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Narrow consumer of arbitrary-endpoint stable bridges

These examples exercise zero recovery, nonzero pinning, weighted strict prefixes,
characterization, uniqueness and probability-measure side conditions at explicit indices.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

/-! Ordinary consumers cannot resolve any formerly public auxiliary declaration. -/
section PrivateAuxiliaryExports

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixWeight`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixWeight

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixLaw`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixLaw

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixWeight_nonneg`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixWeight_nonneg

/--
error: Unknown identifier `StableBridgeAt.measurable_bridgePrefixWeight`
-/
#guard_msgs in
#check StableBridgeAt.measurable_bridgePrefixWeight

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixWeight_le`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixWeight_le

/--
error: Unknown identifier `StableBridgeAt.bridgePrefix_mass_one`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefix_mass_one

/--
error: Unknown identifier `StableBridgeAt.isProbabilityMeasure_bridgePrefixLaw`
-/
#guard_msgs in
#check StableBridgeAt.isProbabilityMeasure_bridgePrefixLaw

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixLaw_unique`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixLaw_unique

/--
error: Unknown identifier `StableBridgeAt.bridgePrefix_consistent`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefix_consistent

/--
error: Unknown identifier `StableBridgeAt.bridgePrefix_family`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefix_family

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixProb`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixProb

/--
error: Unknown identifier `StableBridgeAt.coe_bridgePrefixProb`
-/
#guard_msgs in
#check StableBridgeAt.coe_bridgePrefixProb

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixProb_compatible`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixProb_compatible

/--
error: Unknown identifier `StableBridgeAt.exists_unique_bridgeOpenLaw`
-/
#guard_msgs in
#check StableBridgeAt.exists_unique_bridgeOpenLaw

/--
error: Unknown identifier `StableBridgeAt.bridgeOpenLaw`
-/
#guard_msgs in
#check StableBridgeAt.bridgeOpenLaw

/--
error: Unknown identifier `StableBridgeAt.map_coord_bridgeOpenLaw`
-/
#guard_msgs in
#check StableBridgeAt.map_coord_bridgeOpenLaw

/--
error: Unknown identifier `StableBridgeAt.eq_bridgeOpenLaw`
-/
#guard_msgs in
#check StableBridgeAt.eq_bridgeOpenLaw

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixLaw_absolutelyContinuous`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixLaw_absolutelyContinuous

/--
error: Unknown identifier `StableBridgeAt.bridgePrefixLaw_ae_zero`
-/
#guard_msgs in
#check StableBridgeAt.bridgePrefixLaw_ae_zero

/--
error: Unknown identifier `StableBridgeAt.map_reverseIncrements_bridgePrefixLaw`
-/
#guard_msgs in
#check StableBridgeAt.map_reverseIncrements_bridgePrefixLaw

/--
error: Unknown identifier `StableBridgeAt.map_reverseIncrements_bridgePrefixLaw_strict`
-/
#guard_msgs in
#check StableBridgeAt.map_reverseIncrements_bridgePrefixLaw_strict

/--
error: Unknown identifier `StableBridgeAt.map_prefix_bridgeOpen`
-/
#guard_msgs in
#check StableBridgeAt.map_prefix_bridgeOpen

/--
error: Unknown identifier `StableBridgeAt.map_endpoint_bridgePrefixLaw`
-/
#guard_msgs in
#check StableBridgeAt.map_endpoint_bridgePrefixLaw

/--
error: Unknown identifier `StableBridgeAt.BridgeOpen.terminalLimitAt`
-/
#guard_msgs in
#check StableBridgeAt.BridgeOpen.terminalLimitAt

/--
error: Unknown identifier `StableBridgeAt.BridgeOpen.measurableSet_terminalLimitAt`
-/
#guard_msgs in
#check StableBridgeAt.BridgeOpen.measurableSet_terminalLimitAt

/--
error: Unknown identifier `StableBridgeAt.isCadlag_closeFun`
-/
#guard_msgs in
#check StableBridgeAt.isCadlag_closeFun

/--
error: Unknown identifier `StableBridgeAt.closeBridge`
-/
#guard_msgs in
#check StableBridgeAt.closeBridge

/--
error: Unknown identifier `StableBridgeAt.measurable_closeBridge`
-/
#guard_msgs in
#check StableBridgeAt.measurable_closeBridge

/--
error: Unknown identifier `StableBridgeAt.restrict_closeBridge`
-/
#guard_msgs in
#check StableBridgeAt.restrict_closeBridge

/--
error: Unknown identifier `StableBridgeAt.closedOpenLaw`
-/
#guard_msgs in
#check StableBridgeAt.closedOpenLaw

/--
error: Unknown identifier `StableBridgeAt.bridgeOpen_ae_terminal_limit`
-/
#guard_msgs in
#check StableBridgeAt.bridgeOpen_ae_terminal_limit

/--
error: Unknown identifier `StableBridgeAt.bridgeOpenLaw_ae_terminal_limit`
-/
#guard_msgs in
#check StableBridgeAt.bridgeOpenLaw_ae_terminal_limit

end PrivateAuxiliaryExports

example : stableBridgeAtLaw (3 / 2 : ℝ) 0 = stableBridgeLaw (3 / 2 : ℝ) := by
  exact stableBridgeAtLaw_zero _

example : stableBridgeAtLaw 3 0 = stableBridgeLaw 3 := by
  exact stableBridgeAtLaw_zero _

example {θ a : ℝ} (ha : 0 ≤ a) (P : Measure (D a ℝ)) :
    bridgePrefixLawAt θ 0 a ha P = bridgePrefixLaw θ a ha P := by simp

example {θ a : ℝ} (ha : 0 ≤ a) (f : D a ℝ) :
    bridgePrefixWeightAt θ 0 a ha f = bridgePrefixWeight θ a ha f := by simp

example : ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw 2 1 : Measure (D 1 ℝ)),
    f ⟨1, zero_le_one, le_rfl⟩ = 1 := by
  filter_upwards [stableBridgeAtLaw_endpoints (by norm_num) 1] with f hf
  exact hf.2.1

example : ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw 2 1 : Measure (D 1 ℝ)),
    Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 1 := by
  filter_upwards [stableBridgeAtLaw_endpoints (by norm_num) 1] with f hf
  exact hf.2.2

example :
    (stableBridgeAtLaw 2 1 : Measure (D 1 ℝ)).map
        (restrict (E := ℝ) (show (1 / 2 : ℝ) ≤ 1 by norm_num)) =
      bridgePrefixLawAt 2 1 (1 / 2) (by norm_num)
        (stableProcessLaw 2 (1 / 2) : Measure (D (1 / 2) ℝ)) := by
  exact map_restrict_stableBridgeAtLaw (by norm_num) 1 (by norm_num) (by norm_num)

example {f : D (1 / 2 : ℝ) ℝ}
    (hf : f ⟨1 / 2, by norm_num, le_rfl⟩ = 0) :
    bridgePrefixWeightAt 2 1 (1 / 2) (by norm_num) f =
      Real.sqrt 2 * Real.exp (-1 / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [bridgePrefixWeightAt, hf]
  norm_num only [sub_zero]
  rw [BrownianIdentification.stableDensityAt_two (by norm_num),
    BrownianIdentification.stableDensity_two]
  have hsplit : Real.sqrt (4 * Real.pi) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
    rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [BGW.ContinuumTrees.BrownianD.variance, NNReal.sq_sqrt,
    Real.toNNReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [gaussianPDFReal, hsplit, hsqrt.ne', Real.sqrt_ne_zero']
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hexp : Real.exp (-(1 / 2 : ℝ)) =
      Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [hπ, h2, Real.exp_ne_zero]

example : stableBridgeAtLaw 2 1 ≠ stableBridgeLaw 2 := by
  intro heq
  have hAt := stableBridgeAtLaw_endpoints (show 1 < (2 : ℝ) ∧ 2 ≤ 2 by norm_num) 1
  have hZero := stableBridgeLaw_endpoints (show 1 < (2 : ℝ) ∧ 2 ≤ 2 by norm_num)
  rw [← heq] at hZero
  obtain ⟨f, hfAt, hfZero⟩ := (hAt.and hZero).exists
  have : (1 : ℝ) = 0 := hfAt.2.1.symm.trans hfZero.2.1
  norm_num at this

example : stableBridgeAtLaw 2 1 = stableBridgeAtLaw 2 1 := by
  apply (eq_stableBridgeAtLaw_iff (by norm_num) 1).2
  have hchar := (eq_stableBridgeAtLaw_iff (by norm_num) 1
    (Q := stableBridgeAtLaw 2 1)).1 rfl
  have _hprefix := hchar.1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
  exact hchar

example : ∃ Q : ProbabilityMeasure (D 1 ℝ),
    (∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
      (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
        bridgePrefixLawAt 2 1 a ha.le (stableProcessLaw 2 a : Measure (D a ℝ))) ∧
      Q = stableBridgeAtLaw 2 1 := by
  obtain ⟨Q, hQ, _hUnique⟩ := existsUnique_stableBridgeAtLaw (θ := 2) (by norm_num) 1
  have hnojump : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      f ⟨1, zero_le_one, le_rfl⟩ = Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ := by
    filter_upwards [hQ.2] with f hf
    exact hf.1.trans hf.2.symm
  exact ⟨Q, hQ.1, stableBridgeAtLaw_unique (by norm_num) 1 hQ.1 hnojump⟩

example : IsProbabilityMeasure (bridgePrefixLawAt 2 1 (1 / 2) (by norm_num)
    (stableProcessLaw 2 (1 / 2) : Measure (D (1 / 2) ℝ))) := by
  let _ := isProbabilityMeasure_bridgePrefixLawAt (θ := 2) (a := 1 / 2) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (isStableLevyLaw_stableProcessLaw (by norm_num) (by norm_num))
  infer_instance

example :
    (bridgePrefixLawAt 2 1 (3 / 4) (by norm_num)
        (stableProcessLaw 2 (3 / 4) : Measure (D (3 / 4) ℝ))).map
      (restrict (E := ℝ) (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)) =
    bridgePrefixLawAt 2 1 (1 / 2) (by norm_num)
      (stableProcessLaw 2 (1 / 2) : Measure (D (1 / 2) ℝ)) := by
  exact bridgePrefixAt_consistent (θ := 2) (a := 1 / 2) (b := 3 / 4) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isStableLevyLaw_stableProcessLaw (by norm_num) (by norm_num))
    (isStableLevyLaw_stableProcessLaw (by norm_num) (by norm_num))

end BGW.StableTrees

/-! ### Critical drift -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk
open BGW.StableTrees (stableBridgeAtLaw stableBridgeLaw stableProcessLaw stableDensityAt)
open BGW.ContinuumTrees.BrownianD (bridgeD)
open BGW.StableTrees.Attraction

example : centeredStableBridgeLaw 2 1 = bridgeD (NNReal.sqrt 2) :=
  centeredStableBridgeLaw_two 1

example : ∀ᵐ f : D 1 ℝ ∂(centeredStableBridgeLaw 2 1 : Measure (D 1 ℝ)),
    f ⟨1, zero_le_one, le_rfl⟩ = 0 ∧ Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 0 := by
  filter_upwards [ae_endpoints_centeredStableBridgeLaw (by norm_num) 1] with f hf
  exact hf.2

example : ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw 2 1 : Measure (D 1 ℝ)),
    f ⟨1, zero_le_one, le_rfl⟩ = 1 := by
  filter_upwards [BGW.StableTrees.stableBridgeAtLaw_endpoints (by norm_num) 1] with f hf
  exact hf.2.1

example : stablePrefixDensityAt 2 1 (1 / 2 : ℝ≥0) =
    gaussianPrefixDensity (Real.sqrt 2) 1 (1 / 2 : ℝ≥0) :=
  stablePrefixDensityAt_two 1 (by norm_num)

example : centeredStableBridgeLaw 2 0 = stableBridgeLaw 2 := centeredStableBridgeLaw_zero 2

example : centeredStableBridgeLaw 2 0 = bridgeD (NNReal.sqrt 2) := by
  rw [centeredStableBridgeLaw_zero,
    BGW.StableTrees.BrownianIdentification.stableBridgeLaw_two]

example : centeredStableBridgeLaw 2 0 = bridgeD (NNReal.sqrt 2) :=
  centeredStableBridgeLaw_two 0

private noncomputable def w₄ : ℕ → ℝ≥0 := fun k => ((k + 1 : ℝ≥0) ^ 4)⁻¹

private theorem w₄_pos (k : ℕ) : 0 < w₄ k := by
  unfold w₄
  positivity

private theorem w₄_ne (k : ℕ) : w₄ k ≠ 0 := (w₄_pos k).ne'

private theorem w₄_tilt (k : ℕ) : WeightedBridge.tilt w₄ 1 1 k = w₄ k := by
  simp [WeightedBridge.tilt]

private theorem tilt_w₄ : WeightedBridge.tilt w₄ 1 1 = w₄ := by
  funext k
  exact w₄_tilt k

private theorem hq0₄ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1) ≠ 0 := by
  rw [WeightedBridge.stepTotalMass, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  exact ⟨0, by simp [w₄_tilt, w₄_ne]⟩

private theorem summable_w₄_real : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 4)⁻¹) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 4)⁻¹) 1).2
    (Real.summable_nat_pow_inv.mpr (by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem hqtop₄ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1) ≠ ∞ := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_coe_ne_top_iff_summable]
  apply NNReal.summable_coe.mp
  simpa [w₄_tilt, w₄] using summable_w₄_real

private noncomputable def ν₄ : PMF ℕ := normalizedTiltAt w₄ 1 hq0₄ hqtop₄

private theorem ν₄_atom (k : ℕ) :
    (ν₄ k).toReal = (w₄ k : ℝ) /
      (WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1)).toReal := by
  simp only [ν₄, normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    ENNReal.toReal_div, ENNReal.coe_toReal, w₄_tilt]

private theorem ν₄_pos (k : ℕ) : 0 < (ν₄ k).toReal := by
  rw [ν₄_atom]
  exact div_pos (by exact_mod_cast w₄_pos k)
    (ENNReal.toReal_pos hq0₄ hqtop₄)

private theorem ν₄_ne (k : ℕ) : ν₄ k ≠ 0 := by
  intro h
  have hz : (ν₄ k).toReal = 0 := by rw [h]; rfl
  exact (ne_of_gt (ν₄_pos k)) hz

private theorem span₄ : HasSpan (stepIntegerMeasure ν₄) 1 := by
  refine ⟨one_pos, ⟨0, Eventually.of_forall fun z => by simp⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have hatom (k : ℕ) : (d : ℤ) ∣ (k : ℤ) - b := by
    by_contra hnot
    have hnull : stepIntegerMeasure ν₄ {z : ℤ | ¬ (d : ℤ) ∣ z - b} = 0 := ae_iff.mp hb
    have hsub : ({(k : ℤ)} : Set ℤ) ⊆ {z : ℤ | ¬ (d : ℤ) ∣ z - b} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hnot
    have h0 := measure_mono_null hsub hnull
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)] at h0
    have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by
      ext j
      simp
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h0
    exact (ν₄_ne k) h0
  have h1 := hatom 1
  have h2 := hatom 2
  have h12 : (d : ℤ) ∣ 1 := by simpa using dvd_sub h2 h1
  exact_mod_cast h12

private theorem integrable_sq₄ : Integrable (fun z : ℤ => (z : ℝ) ^ 2)
    (stepIntegerMeasure ν₄) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable]
  rw [← Measure.sum_smul_dirac ν₄.toMeasure]
  simp_rw [ν₄.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  apply integrable_sum_dirac (fun k => PMF.apply_ne_top ν₄ k)
  have hbase : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2
      (Real.summable_nat_pow_inv.mpr (by norm_num))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hscaled := hbase.mul_left
    ((WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1)).toReal)⁻¹
  apply hscaled.of_nonneg_of_le (fun k => by positivity)
  intro k
  rw [ν₄_atom, tilt_w₄, w₄]
  simp only [Function.comp_apply, Int.cast_natCast, norm_pow, Real.norm_natCast]
  push_cast
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hK : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hq0₄ hqtop₄).ne'
  have hs : (k : ℝ) ^ 2 ≤ (k + 1 : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hle : (k : ℝ) ^ 2 / (k + 1 : ℝ) ^ 4 ≤ 1 / (k + 1 : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ((k : ℝ) + 1))]
  change ((k + 1 : ℝ) ^ 4)⁻¹ /
      (WeightedBridge.stepTotalMass w₄).toReal * (k : ℝ) ^ 2 ≤
    ((WeightedBridge.stepTotalMass w₄).toReal)⁻¹ * ((k + 1 : ℝ) ^ 2)⁻¹
  calc
    ((k + 1 : ℝ) ^ 4)⁻¹ / (WeightedBridge.stepTotalMass w₄).toReal * (k : ℝ) ^ 2 =
        ((k : ℝ) ^ 2 / (k + 1 : ℝ) ^ 4) *
          ((WeightedBridge.stepTotalMass w₄).toReal)⁻¹ := by
      field_simp
    _ ≤ (1 / (k + 1 : ℝ) ^ 2) * ((WeightedBridge.stepTotalMass w₄).toReal)⁻¹ :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ((WeightedBridge.stepTotalMass w₄).toReal)⁻¹ * ((k + 1 : ℝ) ^ 2)⁻¹ := by ring

private theorem integrable₄ : Integrable (fun z : ℤ => (z : ℝ))
    (stepIntegerMeasure ν₄) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν₄) := by
    unfold stepIntegerMeasure
    infer_instance
  have hm : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure ν₄) :=
    (memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).2 integrable_sq₄
  exact hm.integrable (by norm_num)

private theorem mean_eq₄ : stepMean ν₄ = RandomWalk.mean (stepIntegerMeasure ν₄) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν₄) := by
    unfold stepIntegerMeasure
    infer_instance
  have hs := integrable₄
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable] at hs
  rw [← Measure.sum_smul_dirac ν₄.toMeasure] at hs
  exact stepMean_eq_randomWalkMean_of_summable ν₄ (by
    simpa only [Function.comp_apply, id_eq, Int.cast_natCast, Real.norm_natCast, mul_comm,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hs.summable_of_dirac)

private theorem radius₄ : ((1 : ℝ≥0) : ℝ≥0∞) =
    (FormalMultilinearSeries.ofScalars ℂ (fun k => (w₄ k : ℂ))).radius := by
  have hb : Tendsto (fun n : ℕ => ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def, add_assoc,
      show (1 + 1 : ℝ) = 2 by norm_num] using h
  have hr := (hb.inv₀ one_ne_zero).pow 4
  have hradius := FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto (E := ℂ)
    (c := fun k => (w₄ k : ℂ)) (r := 1) one_ne_zero (by
      convert hr using 1
      · funext n
        simp only [w₄, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        push_cast
        field_simp
        ring
      · norm_num)
  exact hradius.symm

private noncomputable def r₄ : ℕ → ℝ := norming (stepIntegerMeasure ν₄) 2
private noncomputable def m₄ : ℝ := stepMean ν₄
private noncomputable def x₄ : ℕ → ℕ := fun n => ⌊(n : ℝ) * m₄ + r₄ n⌋₊

private theorem r₄_eq (n : ℕ) :
    r₄ n = Real.sqrt (RandomWalk.variance (stepIntegerMeasure ν₄)) *
    Real.sqrt ((n : ℝ) / 2) := norming_of_integrable_sq integrable_sq₄ 2 n

private theorem r₄_zero : r₄ 0 = 0 := by simp [r₄_eq]

private theorem hattMean₄ : IsStableAttracted (stepIntegerMeasure ν₄) 2
    (RandomWalk.mean (stepIntegerMeasure ν₄)) r₄ := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν₄) := by
    unfold stepIntegerMeasure
    infer_instance
  have hvar : 0 < RandomWalk.variance (stepIntegerMeasure ν₄) := by
    by_contra hv
    have hz : RandomWalk.variance (stepIntegerMeasure ν₄) = 0 :=
      le_antisymm (le_of_not_gt hv) (integral_nonneg fun z => sq_nonneg _)
    have hm : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure ν₄) :=
      (memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).2 integrable_sq₄
    have hvar' : Var[(fun z : ℤ => (z : ℝ)); stepIntegerMeasure ν₄] = 0 := by
      rw [variance_eq_integral hm.aemeasurable]
      exact hz
    have hae := ae_eq_integral_of_variance_eq_zero hm hvar'
    obtain ⟨z₀, hz₀⟩ := hae.exists
    have hlat : IsLatticeLaw (stepIntegerMeasure ν₄) := by
      refine ⟨z₀, 2, by norm_num, ?_⟩
      filter_upwards [hae] with z hz'
      have hzz : z = z₀ := by
        have hz₀' : (z₀ : ℝ) = RandomWalk.mean (stepIntegerMeasure ν₄) := hz₀
        exact_mod_cast hz'.trans hz₀'.symm
      subst z
      simp
    obtain ⟨b, d, hd, hbd⟩ := hlat
    have hone : d ∣ 1 := span₄.2.2 d ⟨b, hbd⟩
    exact (not_le_of_gt hd) (Nat.le_of_dvd (by omega) hone)
  exact CanonicalAttraction.isStableAttracted_of_finiteVariance integrable₄ integrable_sq₄ hvar

private theorem hatt₄ : IsStableAttracted (stepIntegerMeasure ν₄) 2 m₄ r₄ := by
  rw [m₄, mean_eq₄]
  exact hattMean₄

private theorem hmono₄ : Monotone r₄ := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν₄) := by
    unfold stepIntegerMeasure
    infer_instance
  have hstep : stepIntegerMeasure ν₄ {z : ℤ | z < -1} = 0 := by
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet]
    have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < -1} = ∅ := by
      ext k
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    rw [he, measure_empty]
  exact (BGW.StableTrees.Attraction.Norming.locallimit_ii
    (stepIntegerMeasure ν₄) hstep integrable₄ ⟨r₄, hattMean₄⟩).1

private theorem hrTop₄ : Tendsto r₄ atTop atTop := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν₄) := by
    unfold stepIntegerMeasure
    infer_instance
  exact BGW.StableTrees.Attraction.TransformConvergence.tendsto_atTop _ hattMean₄

private theorem x₄_zero : x₄ 0 = 0 := by simp [x₄, r₄_zero]

private theorem hpos₄ : ∀ n, 0 < WeightedBridge.normalizer w₄ n (x₄ n) := by
  classical
  intro n
  rw [pos_iff_ne_zero, ne_eq, WeightedBridge.normalizer_eq_zero_iff]
  push Not
  cases n with
  | zero =>
      let p : WeightedBridge.Bridge 0 (x₄ 0) := ⟨Fin.elim0, by simp [x₄_zero]⟩
      refine ⟨p, ?_⟩
      simp [WeightedBridge.weight]
  | succ n =>
      let p : Fin (n + 1) → ℕ := fun i => if i = 0 then x₄ (n + 1) else 0
      have hp : ∑ i, p i = x₄ (n + 1) := by
        rw [Fin.sum_univ_succ]
        simp [p]
      let q : WeightedBridge.Bridge (n + 1) (x₄ (n + 1)) := ⟨p, hp⟩
      refine ⟨q, ?_⟩
      unfold WeightedBridge.weight
      exact Finset.prod_ne_zero_iff.mpr fun i _ => w₄_ne _

private theorem hx₄ : Tendsto (fun n => ((x₄ n : ℝ) - n * m₄) / r₄ n) atTop (𝓝 1) := by
  let e : ℕ → ℝ := fun n => (x₄ n : ℝ) - ((n : ℝ) * m₄ + r₄ n)
  have he (n : ℕ) : |e n| ≤ 1 := by
    dsimp only [e, x₄]
    rw [abs_le]
    exact ⟨by linarith [Nat.sub_one_lt_floor ((n : ℝ) * m₄ + r₄ n)],
      by linarith [Nat.floor_le (show 0 ≤ (n : ℝ) * m₄ + r₄ n by
        have hm : 0 ≤ m₄ := by
          unfold m₄ stepMean
          positivity
        have hr : 0 ≤ r₄ n := by rw [r₄_eq]; positivity
        positivity)]⟩
  have heTop : Tendsto (fun n => e n / r₄ n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => |(r₄ n)⁻¹|)
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_inv]
      simpa only [one_div] using
        (div_le_div_of_nonneg_right (he n) (abs_nonneg (r₄ n)))
    · simpa only [one_div, one_mul, abs_zero] using
        (hrTop₄.const_div_atTop (1 : ℝ)).abs
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add heTop
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hrTop₄.eventually_gt_atTop 0] with n hn
  dsimp only [e]
  field_simp
  ring

private theorem limit₄ :
    Tendsto (fun n => weightedMovingBridgeLaw w₄ x₄ r₄ n (hpos₄ n)) atTop
    (𝓝 (bridgeD (NNReal.sqrt 2))) := by
  rw [← centeredStableBridgeLaw_two]
  exact criticalDriftWeightedBridge_tendsto_of_integrable_sq w₄ 1 zero_lt_one hq0₄ hqtop₄
    radius₄ integrable_sq₄ span₄ x₄ hx₄ hpos₄

private theorem generalLimit₄ :
    Tendsto (fun n => weightedMovingBridgeLaw w₄ x₄ r₄ n (hpos₄ n))
    atTop (𝓝 (bridgeD (NNReal.sqrt 2))) := by
  rw [← centeredStableBridgeLaw_two]
  exact criticalDriftWeightedBridge_tendsto w₄ 1 zero_lt_one hq0₄ hqtop₄ radius₄
    integrable₄
    span₄ hmono₄ hatt₄ x₄ hx₄ hpos₄

example : Tendsto (fun n => weightedMovingBridgeLaw w₄ x₄ r₄ n (hpos₄ n)) atTop
    (𝓝 (bridgeD (NNReal.sqrt 2))) := limit₄

example : Tendsto (fun n => weightedMovingBridgeLaw w₄ x₄ r₄ n (hpos₄ n)) atTop
    (𝓝 (bridgeD (NNReal.sqrt 2))) := generalLimit₄

end BGW.Probability.BridgeConvergence
