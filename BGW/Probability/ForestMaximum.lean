/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TailMoments
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Independent finite maxima

The finite product law below constructs independent natural-valued samples. Its all-below event
has exact mass `(1-q)^m`, where `q` is the single-sample upper tail, and satisfies scalar union,
exponential, and limit bounds reused from `BGW.Probability.TailMoments`.

Provenance: donor `critical-trees-candidate`.
Revision: `96b7595`.
Sources:
`CriticalTrees/Probability/ForestMax.lean`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BGW.Probability

noncomputable section

/-- The law of `m` independent natural-valued samples with mass function `q`. -/
def finiteIidLaw (q : PMF ℕ) (m : ℕ) : Measure (Fin m → ℕ) :=
  Measure.pi (fun _ => q.toMeasure)

/-- The finite product of `m` independent samples with mass function `q` is a probability
measure. This instance concerns iid samples; the file name refers to their maximum application. -/
instance finiteIidLaw_isProbability (q : PMF ℕ) (m : ℕ) :
    IsProbabilityMeasure (finiteIidLaw q m) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => q.toMeasure)))

/-- The non-strict upper tail of one sample. -/
def upperTail (q : PMF ℕ) (h : ℕ) : ℝ≥0∞ :=
  q.toMeasure {k | h ≤ k}

/-- Every sample is strictly below the threshold; at zero samples this is `Set.univ`. -/
def allBelow (m h : ℕ) : Set (Fin m → ℕ) :=
  Set.univ.pi (fun _ => {k | k < h})

/-- Membership in the all-below event is coordinatewise strict inequality. -/
theorem mem_allBelow (m h : ℕ) (x : Fin m → ℕ) :
    x ∈ allBelow m h ↔ ∀ i, x i < h := by
  simp [allBelow]

/-- Exceedance of the strict all-below event has a witness at or above the threshold. -/
theorem mem_compl_allBelow (m h : ℕ) (x : Fin m → ℕ) :
    x ∈ (allBelow m h)ᶜ ↔ ∃ i, h ≤ x i := by
  simp [mem_allBelow]

/-- The strict all-below event is measurable.
-/
theorem measurableSet_allBelow (m h : ℕ) : MeasurableSet (allBelow m h) :=
  MeasurableSet.univ_pi (fun _ => Set.to_countable _ |>.measurableSet)

/-- A PMF upper tail is at most one. -/
theorem upperTail_le_one (q : PMF ℕ) (h : ℕ) : upperTail q h ≤ 1 := prob_le_one

/-- The exact finite-product all-below mass is `(1 - upperTail q h) ^ m`. -/
theorem allBelow_mass (q : PMF ℕ) (m h : ℕ) :
    finiteIidLaw q m (allBelow m h) = (1 - upperTail q h) ^ m := by
  have hcomp : ({k : ℕ | k < h} : Set ℕ) = {k | h ≤ k}ᶜ := by
    ext k
    simp
  have hsingle : q.toMeasure {k | k < h} = 1 - upperTail q h := by
    rw [hcomp, measure_compl (Set.to_countable _ |>.measurableSet)
      (measure_ne_top _ _), measure_univ]
    rfl
  rw [finiteIidLaw, allBelow, Measure.pi_pi]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Real-valued exact finite-product all-below mass. -/
theorem allBelow_mass_toReal (q : PMF ℕ) (m h : ℕ) :
    (finiteIidLaw q m (allBelow m h)).toReal = (1 - (upperTail q h).toReal) ^ m := by
  rw [allBelow_mass, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (upperTail_le_one q h) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- The real probability that some sample reaches the threshold is `1 - (1 - upperTail) ^ m`.
 -/
theorem someAbove_mass_toReal (q : PMF ℕ) (m h : ℕ) :
    (finiteIidLaw q m (allBelow m h)ᶜ).toReal = 1 - (1 - (upperTail q h).toReal) ^ m := by
  rw [measure_compl (measurableSet_allBelow m h) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, allBelow_mass_toReal]

/-- The actual finite-product maximum satisfies the union and exponential bounds, using
`TailMoments`. -/
theorem iid_maximum_bounds (q : PMF ℕ) (m h : ℕ) :
    (finiteIidLaw q m (allBelow m h)ᶜ).toReal ≤ (m : ℝ) * (upperTail q h).toReal ∧
      (finiteIidLaw q m (allBelow m h)).toReal ≤
        Real.exp (-((m : ℝ) * (upperTail q h).toReal)) := by
  have hp : (upperTail q h).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using upperTail_le_one q h)
  rw [someAbove_mass_toReal, allBelow_mass_toReal]
  exact ⟨(one_sub_pow_bounds ENNReal.toReal_nonneg hp m).2, one_sub_pow_le_exp hp m⟩

/-- No sample reaches the threshold with probability tending to one when the expected exceedance
count vanishes. -/
theorem allBelow_tendsto_one (q : PMF ℕ) (m h : ℕ → ℕ)
    (hprod : Tendsto (fun n => (m n : ℝ) * (upperTail q (h n)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => (finiteIidLaw q (m n) (allBelow (m n) (h n))).toReal)
      atTop (𝓝 1) := by
  simp_rw [allBelow_mass_toReal]
  exact tendsto_one_sub_pow_of_mul_tendsto_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using upperTail_le_one q (h n))) hprod

/-- No sample reaches the threshold with probability tending to zero when the expected exceedance
count diverges. -/
theorem allBelow_tendsto_zero (q : PMF ℕ) (m h : ℕ → ℕ)
    (hprod : Tendsto (fun n => (m n : ℝ) * (upperTail q (h n)).toReal) atTop atTop) :
    Tendsto (fun n => (finiteIidLaw q (m n) (allBelow (m n) (h n))).toReal)
      atTop (𝓝 0) := by
  simp_rw [allBelow_mass_toReal]
  exact tendsto_one_sub_pow_of_mul_tendsto_atTop
    (fun n => ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using upperTail_le_one q (h n))) hprod

end

end BGW.Probability
