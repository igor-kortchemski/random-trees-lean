/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WeightedBridge.Positions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability

/-!
# Conditioned iid weighted bridges

This module realizes finite weighted bridges by conditioning independent steps drawn from a
normalized weight sequence. It identifies both increment and cumulative-position laws, including
their invariance under positive exponential tilting. When the bridge normalizer vanishes, the
conditioned measure is the zero measure.

Reference key [KM23]: arXiv:2101.01682; its Lemma 3.1(i) is the source of the two tilting
invariance laws below.
-/

@[expose] public section

namespace BGW.Probability.WeightedBridge

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ProbabilityTheory

/-- The total extended-nonnegative mass of a one-step weight sequence. -/
noncomputable def stepTotalMass (v : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' k, (v k : ℝ≥0∞)

/-- The probability law on natural-valued steps proportional to `v`, defined under explicit
nonzero finite-total-mass hypotheses. -/
noncomputable def normalizedStepLaw (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) : PMF ℕ :=
  PMF.normalize (fun k => (v k : ℝ≥0∞)) hv0 hvtop

/-- A step sampled from `normalizedStepLaw` has mass its weight divided by the total step mass.
-/
@[simp]
theorem normalizedStepLaw_apply (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (k : ℕ) :
    normalizedStepLaw v hv0 hvtop k = (v k : ℝ≥0∞) / stepTotalMass v := by
  change _ = (v k : ℝ≥0∞) * (stepTotalMass v)⁻¹
  rfl

/-- The law of `n` independent steps with common normalized weight law `v`. -/
noncomputable def iidStepMeasure (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n : ℕ) :
    Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n => (normalizedStepLaw v hv0 hvtop).toMeasure

/-- The endpoint event for a length-`n` natural-valued increment vector. -/
def sumEvent (n m : ℕ) : Set (Fin n → ℕ) :=
  {x | ∑ i, x i = m}

/-- The finite iid product measure conditioned on the sum of its coordinates being `m`; Mathlib's
conditioning makes this the zero measure when the event has zero mass. -/
noncomputable def conditionedIidMeasure (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ) :
    Measure (Fin n → ℕ) :=
  (iidStepMeasure v hv0 hvtop n)[|sumEvent n m]

private theorem iidStepMeasure_singleton (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n : ℕ)
    (x : Fin n → ℕ) :
    iidStepMeasure v hv0 hvtop n {x} =
      ∏ i, (v (x i) : ℝ≥0∞) / stepTotalMass v := by
  rw [iidStepMeasure, Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    normalizedStepLaw_apply]

/-- The probability that the sum of `n` normalized iid steps is `m` equals the finite weighted
bridge normalizer divided by the `n`-th power of the total step mass. -/
theorem iidStepMeasure_sumEvent (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ) :
    iidStepMeasure v hv0 hvtop n (sumEvent n m) =
      (normalizer v n m : ℝ≥0∞) / stepTotalMass v ^ n := by
  classical
  have hmeas : MeasurableSet (sumEvent n m) := (Set.to_countable _).measurableSet
  let _ : Fintype (sumEvent n m) := by
    change Fintype (Bridge n m)
    infer_instance
  rw [← Measure.tsum_indicator_apply_singleton _ _ hmeas]
  simp_rw [iidStepMeasure_singleton]
  rw [← tsum_subtype (sumEvent n m), tsum_fintype]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  rw [← Finset.sum_mul]
  change (∑ p : Bridge n m, ∏ i, (v (p.val i) : ℝ≥0∞)) *
    (stepTotalMass v ^ n)⁻¹ = _
  rw [normalizer, ENNReal.ofNNReal_finsetSum]
  apply congrArg (fun t : ℝ≥0∞ => t * (stepTotalMass v ^ n)⁻¹)
  apply Finset.sum_congr rfl
  intro p _
  simp only [weight, ENNReal.ofNNReal_finsetProd]

/-- Whenever the weighted bridge normalizer is positive, conditioning the finite iid product on
its endpoint gives a probability measure. -/
theorem isProbabilityMeasure_conditionedIidMeasure (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ)
    (h : 0 < normalizer v n m) :
    IsProbabilityMeasure (conditionedIidMeasure v hv0 hvtop n m) := by
  let _ : IsProbabilityMeasure (iidStepMeasure v hv0 hvtop n) := by
    rw [iidStepMeasure]
    infer_instance
  apply cond_isProbabilityMeasure
  rw [iidStepMeasure_sumEvent]
  exact ENNReal.div_ne_zero.mpr
    ⟨ENNReal.coe_ne_zero.mpr h.ne', ENNReal.pow_ne_top hvtop⟩

/-- If no positively weighted bridge has the requested length and endpoint, the conditioned iid
measure is zero rather than a probability law on an impossible event. This forward elimination
form complements the bidirectional rewriting rule `conditionedIidMeasure_eq_zero_iff`. -/
theorem conditionedIidMeasure_eq_zero (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ)
    (h : normalizer v n m = 0) :
    conditionedIidMeasure v hv0 hvtop n m = 0 := by
  apply cond_eq_zero_of_meas_eq_zero
  rw [iidStepMeasure_sumEvent, h]
  simp

/-- Under the normalizability hypotheses, the conditioned iid measure is zero exactly when the
weighted bridge normalizer is zero. -/
theorem conditionedIidMeasure_eq_zero_iff (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ) :
    conditionedIidMeasure v hv0 hvtop n m = 0 ↔ normalizer v n m = 0 := by
  let _ : IsProbabilityMeasure (iidStepMeasure v hv0 hvtop n) := by
    rw [iidStepMeasure]
    infer_instance
  have hfin : iidStepMeasure v hv0 hvtop n (sumEvent n m) ≠ ∞ := measure_ne_top _ _
  rw [conditionedIidMeasure, cond_eq_zero]
  simp only [hfin, false_or]
  rw [iidStepMeasure_sumEvent]
  simp [ENNReal.div_eq_zero_iff, ENNReal.pow_ne_top hvtop]

/-- Conditioning an empty iid increment vector on sum zero gives the point mass at the unique
empty vector. -/
theorem conditionedIidMeasure_empty (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) :
    conditionedIidMeasure v hv0 hvtop 0 0 =
      Measure.dirac (Fin.elim0 : Fin 0 → ℕ) := by
  let _ : IsProbabilityMeasure (iidStepMeasure v hv0 hvtop 0) := by
    rw [iidStepMeasure]
    infer_instance
  have hset : sumEvent 0 0 = Set.univ := by
    ext x
    simp [sumEvent]
  rw [conditionedIidMeasure, hset, cond_univ, iidStepMeasure]
  exact Measure.pi_of_empty _

/-- The cumulative position path of an arbitrary length-`n` increment vector. Unlike `position`,
this function does not require a bundled bridge; `position_eq_partialSums` connects the two. -/
def partialSums (n : ℕ) (x : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  fun k => ∑ i : Fin n with i.val < k.val, x i

/-- The position path of a bridge is its cumulative-sum increment path. -/
theorem position_eq_partialSums {n m : ℕ} (p : Bridge n m) :
    position p = partialSums n p.val := by
  rfl

/-- Every cumulative position path starts at zero. -/
theorem partialSums_zero (n : ℕ) (x : Fin n → ℕ) :
    partialSums n x 0 = 0 := by
  simp [partialSums]

/-- On the endpoint event, every cumulative position path ends at the prescribed endpoint. -/
theorem partialSums_last_of_mem {n m : ℕ} {x : Fin n → ℕ}
    (hx : x ∈ sumEvent n m) :
    partialSums n x (Fin.last n) = m := by
  change ∑ i, x i = m at hx
  simpa [partialSums] using hx

private theorem measurable_partialSums (n : ℕ) : Measurable (partialSums n) :=
  measurable_of_countable _

private theorem map_val_law_apply_of_mem (v : ℕ → ℝ≥0) (n m : ℕ)
    (h : 0 < normalizer v n m) (x : Fin n → ℕ) (hx : x ∈ sumEvent n m) :
    ((law v n m h).map (fun p : Bridge n m => p.val)) x =
      ((weight v ⟨x, hx⟩ / normalizer v n m : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  let p : Bridge n m := ⟨x, hx⟩
  rw [Finset.sum_eq_single p]
  · simpa only [p, ↓reduceIte] using law_apply v n m h ⟨x, hx⟩
  · intro q _ hqp
    have hne : x ≠ q.val := by
      intro heq
      apply hqp
      exact Subtype.ext heq.symm
    simp [hne]
  · simp

private theorem map_val_law_apply_of_not_mem (v : ℕ → ℝ≥0) (n m : ℕ)
    (h : 0 < normalizer v n m) (x : Fin n → ℕ) (hx : x ∉ sumEvent n m) :
    ((law v n m h).map (fun p : Bridge n m => p.val)) x = 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  apply Finset.sum_eq_zero
  intro q _
  have hne : x ≠ q.val := by
    intro heq
    apply hx
    change ∑ i, x i = m
    rw [heq]
    exact q.property
  simp [hne]

private theorem conditionedIidMeasure_singleton_of_mem (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ)
    (h : 0 < normalizer v n m) (x : Fin n → ℕ) (hx : x ∈ sumEvent n m) :
    conditionedIidMeasure v hv0 hvtop n m {x} =
      ((weight v ⟨x, hx⟩ / normalizer v n m : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hprod : (∏ i, (v (x i) : ℝ≥0∞) / stepTotalMass v) =
      (weight v ⟨x, hx⟩ : ℝ≥0∞) / stepTotalMass v ^ n := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
    apply congrArg (fun t : ℝ≥0∞ => t * (stepTotalMass v ^ n)⁻¹)
    simp only [weight, ENNReal.ofNNReal_finsetProd]
  rw [conditionedIidMeasure, cond_apply' (measurableSet_singleton x),
    Set.inter_singleton_of_mem hx, iidStepMeasure_singleton, iidStepMeasure_sumEvent,
    hprod, ENNReal.coe_div h.ne', ENNReal.inv_div]
  · simp only [ENNReal.div_eq_inv_mul]
    calc
      ((normalizer v n m : ℝ≥0∞)⁻¹ * stepTotalMass v ^ n) *
          ((stepTotalMass v ^ n)⁻¹ * (weight v ⟨x, hx⟩ : ℝ≥0∞)) =
          (normalizer v n m : ℝ≥0∞)⁻¹ *
            (stepTotalMass v ^ n * (stepTotalMass v ^ n)⁻¹) *
            (weight v ⟨x, hx⟩ : ℝ≥0∞) := by ac_rfl
      _ = (normalizer v n m : ℝ≥0∞)⁻¹ * (weight v ⟨x, hx⟩ : ℝ≥0∞) := by
        rw [ENNReal.mul_inv_cancel (pow_ne_zero n hv0) (ENNReal.pow_ne_top hvtop), mul_one]
  · exact Or.inl (ENNReal.pow_ne_top hvtop)
  · exact Or.inr (ENNReal.coe_ne_zero.mpr h.ne')

private theorem conditionedIidMeasure_singleton_of_not_mem (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ)
    (x : Fin n → ℕ) (hx : x ∉ sumEvent n m) :
    conditionedIidMeasure v hv0 hvtop n m {x} = 0 := by
  rw [conditionedIidMeasure, cond_apply' (measurableSet_singleton x),
    Set.inter_singleton_eq_empty.mpr hx]
  simp

/-- The weighted increment law, mapped from the bridge subtype to ambient increment
vectors, is exactly the normalized iid product law conditioned on the endpoint sum. -/
theorem map_val_law_toMeasure_eq_conditionedIidMeasure (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ)
    (h : 0 < normalizer v n m) :
    ((law v n m h).map (fun p : Bridge n m => p.val)).toMeasure =
      conditionedIidMeasure v hv0 hvtop n m := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  by_cases hx : x ∈ sumEvent n m
  · rw [map_val_law_apply_of_mem v n m h x hx,
      conditionedIidMeasure_singleton_of_mem v hv0 hvtop n m h x hx]
  · rw [map_val_law_apply_of_not_mem v n m h x hx,
      conditionedIidMeasure_singleton_of_not_mem v hv0 hvtop n m x hx]

/-- The weighted position law is exactly the cumulative-sum pushforward of the normalized
iid product law conditioned on the endpoint sum. -/
theorem positionLaw_toMeasure_eq_map_conditionedIidMeasure (v : ℕ → ℝ≥0)
    (hv0 : stepTotalMass v ≠ 0) (hvtop : stepTotalMass v ≠ ∞) (n m : ℕ)
    (h : 0 < normalizer v n m) :
    (positionLaw v n m h).toMeasure =
      (conditionedIidMeasure v hv0 hvtop n m).map (partialSums n) := by
  let _ : MeasurableSpace (Bridge n m) := ⊤
  calc
    (positionLaw v n m h).toMeasure = (law v n m h).toMeasure.map (position) :=
      (PMF.toMeasure_map _ _ (measurable_of_countable _)).symm
    _ = (((law v n m h).map (fun p : Bridge n m => p.val)).toMeasure).map
        (partialSums n) := by
      rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
        Measure.map_map (measurable_partialSums n) (measurable_of_countable _)]
      congr 1
    _ = (conditionedIidMeasure v hv0 hvtop n m).map (partialSums n) := by
      rw [map_val_law_toMeasure_eq_conditionedIidMeasure v hv0 hvtop n m h]

/-- [KM23], Lemma 3.1(i), increment form, tilt invariance after conditioning: the left side uses the
untilted weights `w`, while the right side uses the tilted iid law `tilt w a b`, conditioned on
its sum. The tilt's normalizability is given by the explicit hypotheses `h0` and `htop`. -/
theorem map_val_law_toMeasure_eq_conditionedIidMeasure_tilt (w : ℕ → ℝ≥0)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (h0 : stepTotalMass (tilt w a b) ≠ 0) (htop : stepTotalMass (tilt w a b) ≠ ∞)
    (n m : ℕ) (h : 0 < normalizer w n m) :
    ((law w n m h).map (fun p : Bridge n m => p.val)).toMeasure =
      conditionedIidMeasure (tilt w a b) h0 htop n m := by
  have ht : 0 < normalizer (tilt w a b) n m := (normalizer_tilt_pos_iff w ha hb n m).2 h
  calc
    ((law w n m h).map (fun p : Bridge n m => p.val)).toMeasure =
        ((law (tilt w a b) n m ht).map (fun p : Bridge n m => p.val)).toMeasure := by
      rw [law_tilt w ha hb n m h]
    _ = conditionedIidMeasure (tilt w a b) h0 htop n m :=
      map_val_law_toMeasure_eq_conditionedIidMeasure (tilt w a b) h0 htop n m ht

/-- [KM23], Lemma 3.1(i), position form, tilt invariance after conditioning: the left side uses the
untilted weights `w`, while the right side uses the tilted iid law `tilt w a b`, conditioned on
its sum and mapped by cumulative sums. The tilt's normalizability is given by the explicit
hypotheses `h0` and `htop`. -/
theorem positionLaw_toMeasure_eq_map_conditionedIidMeasure_tilt (w : ℕ → ℝ≥0)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (h0 : stepTotalMass (tilt w a b) ≠ 0) (htop : stepTotalMass (tilt w a b) ≠ ∞)
    (n m : ℕ) (h : 0 < normalizer w n m) :
    (positionLaw w n m h).toMeasure =
      (conditionedIidMeasure (tilt w a b) h0 htop n m).map (partialSums n) := by
  have ht : 0 < normalizer (tilt w a b) n m := (normalizer_tilt_pos_iff w ha hb n m).2 h
  calc
    (positionLaw w n m h).toMeasure = (positionLaw (tilt w a b) n m ht).toMeasure := by
      rw [positionLaw_tilt w ha hb n m h]
    _ = (conditionedIidMeasure (tilt w a b) h0 htop n m).map (partialSums n) :=
      positionLaw_toMeasure_eq_map_conditionedIidMeasure (tilt w a b) h0 htop n m ht

end BGW.Probability.WeightedBridge
