/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.GeneralA.Regroup
public import BGW.StableTrees.Attraction.CanonicalAttraction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/GeneralA/Moments.lean`.

Finite moments of geometric sums of arbitrary integer increments. No lower
support bound or non-degeneracy of the increment law is assumed.
-/

@[expose] public section
namespace BGW.StableTrees.LeafConditioning.GeneralA.Moments

open MeasureTheory ProbabilityTheory Filter BGW.Probability.RandomWalk
open scoped ENNReal Topology

private instance walk_probability (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (intWalk ν n) := by
  induction n with
  | zero => simp only [intWalk]; infer_instance
  | succ n ih => simpa only [intWalk] using
      (inferInstance : IsProbabilityMeasure ((intWalk ν n).conv ν))

/-- The mixture `∑ₖ q (1 - q)^k • ν^{*k}`: law of a sum of a geometric(`q`) number of
independent `ν`-steps. -/
noncomputable def geometricLaw (q : ℝ≥0∞) (ν : Measure ℤ) : Measure ℤ :=
  Measure.sum fun k : ℕ => (q * (1 - q) ^ k) • intWalk ν k

/-- A geometric block law with nonzero mass parameter at most one is a probability measure. -/
theorem geometricLaw_probability {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq1 : q ≤ 1)
    (ν : Measure ℤ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (geometricLaw q ν) := by
  constructor
  simp only [geometricLaw, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hq1]
  exact ENNReal.mul_inv_cancel hq0 (ne_of_lt (lt_of_le_of_lt hq1 ENNReal.one_lt_top))

/-- Convolution preserves first-moment integrability and adds the means of two integer
probability measures. -/
theorem conv_firstMoment (α β : Measure ℤ) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : Integrable (fun z : ℤ => (z : ℝ)) α)
    (hβ : Integrable (fun z : ℤ => (z : ℝ)) β) :
    Integrable (fun z : ℤ => (z : ℝ)) (α.conv β) ∧
      mean (α.conv β) = mean α + mean β := by
  have hp : Integrable (fun p : ℤ × ℤ => ((p.1 + p.2 : ℤ) : ℝ)) (α.prod β) := by
    convert (hα.comp_fst β).add (hβ.comp_snd α) using 1
    ext p
    simp
  constructor
  · rw [Measure.conv]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 hp
  · rw [mean, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [Int.cast_add]
    rw [integral_add (hα.comp_fst β) (hβ.comp_snd α), integral_fun_fst, integral_fun_snd]
    simp [mean]

end BGW.StableTrees.LeafConditioning.GeneralA.Moments
