/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.StableProcessAttraction

/-!
# Narrow consumer: integer and offspring stable-process convergence

The concrete critical binary law has mass one-half at zero and two. Its finite-variance
stable-domain witness has normalization `√n / √2` and drives both application functional limit
corollaries.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace BGW.StableTrees

open BGW.Probability.RealWalk

private noncomputable def criticalBinary : PMF ℕ :=
  PMF.ofFinset (fun n => if n = 0 ∨ n = 2 then (1 / 2 : ℝ≥0∞) else 0) {0, 2}
    (by
      norm_num
      exact ENNReal.inv_two_add_inv_two) (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

private theorem criticalBinary_isCritical : IsCritical criticalBinary := by
  unfold IsCritical
  rw [tsum_eq_sum (s := {0, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by intro h; subst b; simp at hb
    have hb2 : b ≠ 2 := by intro h; subst b; simp at hb
    simp [criticalBinary, hb0, hb2])]
  norm_num [criticalBinary]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem criticalBinary_nondegenerate : criticalBinary 1 ≠ 1 := by
  norm_num [criticalBinary]

private theorem criticalBinary_memLp :
    MemLp (fun j : ℕ => (j : ℝ)) 2 criticalBinary.toMeasure := by
  have hsupport : criticalBinary.support ⊆ {j : ℕ | j = 0 ∨ j = 2} := by
    intro j hj
    change criticalBinary j ≠ 0 at hj
    by_cases h0 : j = 0
    · exact Or.inl h0
    by_cases h2 : j = 2
    · exact Or.inr h2
    exact (hj (by simp [criticalBinary, h0, h2])).elim
  have hmeasure : criticalBinary.toMeasure {j : ℕ | j = 0 ∨ j = 2} = 1 :=
    (criticalBinary.toMeasure_apply_eq_one_iff MeasurableSet.of_discrete).2 hsupport
  have hmem : ∀ᵐ j ∂criticalBinary.toMeasure, j ∈ {j : ℕ | j = 0 ∨ j = 2} :=
    (ae_mem_iff_measure_eq MeasurableSet.of_discrete.nullMeasurableSet).2 (by
      simpa using hmeasure)
  apply memLp_of_bounded (a := 0) (b := 2) _ (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [hmem] with j hj
  rcases hj with rfl | rfl <;> norm_num

private theorem criticalBinary_secondMoment :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw criticalBinary = 1 := by
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  change (∫ j : ℕ, ((j : ℝ) - 1) ^ 2 ∂criticalBinary.toMeasure) = 1
  rw [criticalBinary.integral_eq_tsum _ (by
    simpa only [Pi.sub_apply] using
      (criticalBinary_memLp.sub (memLp_const 1)).integrable_sq)]
  rw [tsum_eq_sum (s := {0, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by intro h; subst b; simp at hb
    have hb2 : b ≠ 2 := by intro h; subst b; simp at hb
    simp [criticalBinary, hb0, hb2])]
  norm_num [criticalBinary]

private theorem criticalBinary_domain :
    StableDomain criticalBinary 2 (fun n : ℕ => Real.sqrt n / Real.sqrt 2) := by
  have h := Scalar.stableDomain_of_finiteVariance criticalBinary_isCritical
    criticalBinary_nondegenerate criticalBinary_memLp
  rw [criticalBinary_secondMoment] at h
  simpa only [Real.sqrt_one, div_eq_mul_inv, one_mul, mul_comm] using h

example :
    Tendsto
      (fun n => stepPathLaw (castLaw (stepLaw criticalBinary)) 1
        (fun n : ℕ => Real.sqrt n / Real.sqrt 2) n)
      atTop (𝓝 (stableProcessLaw 2 1)) :=
  (Attraction.stableDomain_isStableAttracted criticalBinary_domain).tendsto_stepPathLaw
    (T := 1) (by norm_num)

example :
    Tendsto
      (fun n => stepPathLaw (realOffspringStepLaw criticalBinary) 1
        (fun n : ℕ => Real.sqrt n / Real.sqrt 2) n)
      atTop (𝓝 (stableProcessLaw 2 1)) :=
  criticalBinary_domain.tendsto_stepPathLaw (by norm_num)

end BGW.StableTrees
