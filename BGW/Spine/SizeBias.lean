/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SurvivalBridges
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Size-biased degrees and spinal steps

This module constructs the size-biased offspring law and the joint law of a degree and a
one-based distinguished child.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open BGW BGW.LocallyFinite
open scoped ENNReal BigOperators

namespace BGW.Spine

/-- The size-biased offspring PMF for finite positive mean. The probability-measure instance
fixes the intended domain (size-biasing a probability law); the formula itself does not use it. -/
@[nolint unusedArguments]
noncomputable def sizeBiased (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : PMF ℕ :=
  PMF.normalize (fun k : ℕ => (k : ℝ≥0∞) * μ {k})
    (by simpa only [offspringMean, lintegral_countable'] using hm0)
    (by simpa only [offspringMean, lintegral_countable'] using hmfin)

/-- Atom of the size-biased offspring law. -/
@[simp] theorem sizeBiased_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (k : ℕ) :
    sizeBiased μ hm0 hmfin k = ((k : ℝ≥0∞) * μ {k}) / offspringMean μ := by
  rw [sizeBiased, PMF.normalize_apply]
  simp only [offspringMean, lintegral_countable', div_eq_mul_inv]

/-- A size-biased offspring degree is never zero. -/
theorem sizeBiased_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    sizeBiased μ hm0 hmfin 0 = 0 := by
  simp

/-- A positive offspring degree and a valid one-based distinguished child. -/
abbrev SpineStep := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}

/-- Unnormalized mass of a spinal step; the `k` valid children of degree `k` supply the degree
factor in the size-biased marginal. -/
private noncomputable def spineStepWeight (μ : Measure ℕ) : SpineStep → ℝ≥0∞ :=
  fun p => μ {p.1.1}

/-- An equivalence between valid one-based steps and degrees with a zero-based child index. -/
private def spineStepEquiv : SpineStep ≃ Σ k : ℕ, Fin k where
  toFun p := ⟨p.1.1, ⟨p.1.2 - 1, by omega⟩⟩
  invFun p := ⟨(p.1, p.2.1 + 1), by omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Nat.sub_add_cancel p.2.1
  right_inv := by
    rintro ⟨k, j⟩
    apply Sigma.ext rfl
    simp

/-- The total spinal-step weight is the offspring mean, as an identity in `ℝ≥0∞` with no
positivity or finiteness hypothesis (both sides may be `0` or `⊤`); it discharges the
`PMF.normalize` side conditions for `spineStepLaw`. -/
private theorem tsum_spineStepWeight (μ : Measure ℕ) :
    ∑' p : SpineStep, spineStepWeight μ p = offspringMean μ := by
  rw [← spineStepEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  change (∑' a : ℕ, ∑' _ : Fin a, μ {a}) = _
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [offspringMean, lintegral_countable']

/-- Joint law of a size-biased degree and a uniform valid distinguished child. The
probability-measure instance fixes the intended domain (size-biasing a probability law); the
formula itself does not use it. -/
@[no_expose, nolint unusedArguments]
noncomputable def spineStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : PMF SpineStep :=
  PMF.normalize (spineStepWeight μ)
    (by rw [tsum_spineStepWeight]; exact hm0)
    (by rw [tsum_spineStepWeight]; exact hmfin)

/-- Atom of the joint degree/child law. -/
@[simp] theorem spineStepLaw_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (p : SpineStep) :
    spineStepLaw μ hm0 hmfin p = μ {p.1.1} / offspringMean μ := by
  rw [spineStepLaw, PMF.normalize_apply, tsum_spineStepWeight, div_eq_mul_inv]
  rfl

/-- Unconditional atom for a proposed degree/child pair. Invalid pairs and null degrees both give
zero, without any nonzero-degree or nonzero-atom premise. -/
theorem spineStepLaw_toMeasure_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (k j : ℕ) :
    (spineStepLaw μ hm0 hmfin).toMeasure {p | p.1.1 = k ∧ p.1.2 = j} =
      if 1 ≤ j ∧ j ≤ k then μ {k} / offspringMean μ else 0 := by
  by_cases h : 1 ≤ j ∧ j ≤ k
  · have hset : {p : SpineStep | p.1.1 = k ∧ p.1.2 = j} = {⟨(k, j), h⟩} := by
      ext p
      simp only [Set.mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hk, hj⟩
        apply Subtype.ext
        apply Prod.ext <;> simpa
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [h]
  · have hset : {p : SpineStep | p.1.1 = k ∧ p.1.2 = j} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hk, hj⟩
      apply h
      simpa [hk, hj] using p.2
    rw [hset]
    simp [h]

/-- The degree marginal of the spinal-step law is the size-biased offspring law. -/
theorem spineStepLaw_map_fst (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (spineStepLaw μ hm0 hmfin).map (fun p => p.1.1) = sizeBiased μ hm0 hmfin := by
  ext k
  rw [PMF.map_apply]
  simp only [spineStepLaw_apply]
  rw [← spineStepEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  simp only [spineStepEquiv]
  simp [tsum_fintype, sizeBiased_apply, div_eq_mul_inv, mul_assoc]

/-- Conditional on degree `k ≥ 1`, with `μ {k} ≠ 0`, the distinguished child is uniform on
`1, …, k`. The formula also records zero mass outside that range. Here
`P{p | p.1.1 = k} = k * μ {k} / m ∈ (0,∞)`, so `cond` is genuine conditioning, and
`p ↦ p.1.2` is measurable, so `Measure.map` is not a junk value. -/
theorem spineStepLaw_cond_snd (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) (hμk : μ {k} ≠ 0) (j : ℕ) :
    ((ProbabilityTheory.cond (spineStepLaw μ hm0 hmfin).toMeasure
      {p | p.1.1 = k}).map (fun p => p.1.2)) {j} =
        if 1 ≤ j ∧ j ≤ k then (k : ℝ≥0∞)⁻¹ else 0 := by
  have hdeg : (spineStepLaw μ hm0 hmfin).toMeasure {p | p.1.1 = k} =
      (k : ℝ≥0∞) * μ {k} / offspringMean μ := by
    have h := congrArg (fun q : PMF ℕ => q.toMeasure {k}) (spineStepLaw_map_fst μ hm0 hmfin)
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (measurableSet_singleton k),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), sizeBiased_apply] at h
    exact h
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j),
    ProbabilityTheory.cond_apply ((Set.to_countable _).measurableSet)]
  have hinter : {p : SpineStep | p.1.1 = k} ∩ (fun p => p.1.2) ⁻¹' {j} =
      {p | p.1.1 = k ∧ p.1.2 = j} := by
    ext p
    simp
  rw [hinter, hdeg, spineStepLaw_toMeasure_apply]
  by_cases h : 1 ≤ j ∧ j ≤ k
  · simp only [h, true_and, ↓reduceIte]
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hkfin : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have hdiv : (k : ℝ≥0∞) * μ {k} / offspringMean μ =
        (k : ℝ≥0∞) * (μ {k} / offspringMean μ) := by
      simp only [div_eq_mul_inv]
      ac_rfl
    rw [hdiv, ENNReal.mul_inv (Or.inl hk0) (Or.inl hkfin)]
    calc
      _ = (k : ℝ≥0∞)⁻¹ *
          ((μ {k} / offspringMean μ)⁻¹ * (μ {k} / offspringMean μ)) := by ac_rfl
      _ = (k : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_mul_cancel (ENNReal.div_ne_zero.mpr ⟨hμk, hmfin⟩)
          (ENNReal.div_ne_top (measure_ne_top μ {k}) hm0), mul_one]
  · simp only [h, ↓reduceIte, mul_zero]

end BGW.Spine
