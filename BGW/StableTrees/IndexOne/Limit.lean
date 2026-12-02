/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Existence
public import BGW.StableTrees.IndexOne.Witness
public import BGW.StableTrees.IndexOne.LimitAux

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The index-one stable limit theorems

Proves the limit theorems `tendsto_truncCentering`, `isStableOneAttracted`, and
`tendsto_pi_sum_truncCentering` from the `LimitAux` convergence theorem and the existence
of `stableLawOne`. The centered limit is obtained by composing test functions with a translation;
the independent-product statement is reduced to `intWalk` by `map_sum_pi_eq_intWalk`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BGW.StableTrees.IndexOne
open BGW.Probability.RandomWalk

open BGW.StableTrees BGW.StableTrees.Attraction

/-- **The index-one stable limit theorem**, with the truncated-mean centering `b_n`:
`(S_n - b_n) / a_n → 𝒞₁ + (1 - γ_E)` in distribution, for any norming
with `n P(X ≥ a_n) → 1`. -/
theorem tendsto_truncCentering (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂((intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n)))
      atTop (𝓝 (∫ y, f (y + (1 - Real.eulerMascheroniConstant))
        ∂(stableLawOne : Measure ℝ))) :=
  hν.tendsto_integral_normalizedWalk ha isStableOneLaw_stableLawOne f

/-- **The index-one stable limit theorem**, with the centering `b_n + (1 - γ_E) a_n`,
whose limit is exactly `𝒞₁`. -/
theorem isStableOneAttracted (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    IsStableOneAttracted ν a
      (fun n => truncCentering ν a n + (1 - Real.eulerMascheroniConstant) * a n) := by
  let c : ℝ := 1 - Real.eulerMascheroniConstant
  refine ⟨hν.tendsto_scale_atTop ha |>.eventually_gt_atTop 0, fun f => ?_⟩
  let g : BoundedContinuousFunction ℝ ℝ :=
    f.compContinuous ⟨fun y : ℝ => y - c, by fun_prop⟩
  have hlim := tendsto_truncCentering ν hν ha g
  have hlim' : Tendsto (fun n : ℕ => ∫ x, f (x - c) ∂((intWalk ν n).map
      (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n))) atTop
      (𝓝 (∫ y, f y ∂(stableLawOne : Measure ℝ))) := by
    convert hlim using 1
    · funext n
      apply integral_congr_ae
      filter_upwards [] with x
      simp [g, BoundedContinuousFunction.compContinuous_apply]
    · congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      simp [g, c, BoundedContinuousFunction.compContinuous_apply]
  have heq : (fun n : ℕ => ∫ x, f x ∂((intWalk ν n).map
      (fun z : ℤ => ((z : ℝ) - (truncCentering ν a n + c * a n)) / a n))) =ᶠ[atTop]
      (fun n : ℕ => ∫ x, f (x - c) ∂((intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n))) := by
    filter_upwards [hν.tendsto_scale_atTop ha |>.eventually_gt_atTop 0] with n han
    have hmap : (intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - (truncCentering ν a n + c * a n)) / a n) =
        ((intWalk ν n).map (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n)).map
          (fun x : ℝ => x - c) := by
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      congr 1
      funext z
      simp only [Function.comp_apply]
      field_simp [han.ne']
      ring
    rw [hmap]
    exact integral_map (φ := fun x : ℝ => x - c)
      (μ := (intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n))
      (f := fun x : ℝ => f x) (by fun_prop) f.continuous.aestronglyMeasurable
  simpa only [c] using hlim'.congr' heq.symm

/-- The limit theorem in the form of the Cauchy project's (2.4): i.i.d. steps as `Measure.pi`. -/
theorem tendsto_pi_sum_truncCentering (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (((∑ i, (x i : ℝ)) - truncCentering ν a n) / a n)
        ∂(Measure.pi fun _ : Fin n => ν))
      atTop (𝓝 (∫ y, f (y + (1 - Real.eulerMascheroniConstant))
        ∂(stableLawOne : Measure ℝ))) := by
  apply (tendsto_truncCentering ν hν ha f).congr'
  filter_upwards [] with n
  rw [← map_sum_pi_eq_intWalk ν n,
    Measure.map_map (by fun_prop) (measurable_of_countable _)]
  have hfun : ((fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n) ∘
      fun x : Fin n → ℤ => ∑ i, x i) =
      (fun x : Fin n → ℤ => ((∑ i, (x i : ℝ)) - truncCentering ν a n) / a n) := by
    funext x
    simp only [Function.comp_apply, Int.cast_sum]
  rw [hfun]
  convert (integral_map
    (φ := fun x : Fin n → ℤ => ((∑ i, (x i : ℝ)) - truncCentering ν a n) / a n)
    (μ := Measure.pi fun _ : Fin n => ν) (f := fun y : ℝ => f y)
    (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable).symm using 1
  · exact integral_map
      (φ := fun x : Fin n → ℤ => ((∑ i, (x i : ℝ)) - truncCentering ν a n) / a n)
      (μ := Measure.pi fun _ : Fin n => ν) (f := fun y : ℝ => f y)
      (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable
  · exact (integral_map
      (φ := fun x : Fin n → ℤ => ((∑ i, (x i : ℝ)) - truncCentering ν a n) / a n)
      (μ := Measure.pi fun _ : Fin n => ν) (f := fun y : ℝ => f y)
      (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable).symm

end BGW.StableTrees.IndexOne
