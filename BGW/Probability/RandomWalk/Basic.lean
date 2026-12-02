/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Basic laws of generic integer random walks

The convolution power of a probability measure is a probability measure, and the sum of
independent integer steps has the corresponding convolution-power law.

This content was moved from `BGW.StableTrees.IndexOne.LimitAux` during the November 2026
consolidation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace BGW.Probability.RandomWalk

noncomputable section

/-- The convolution power of a probability measure is a probability measure. -/
instance isProbabilityMeasure_intWalk (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (intWalk ν n) := by
  induction n with
  | zero => simp only [intWalk]; infer_instance
  | succ n ih => simpa only [intWalk] using
      (inferInstance : IsProbabilityMeasure ((intWalk ν n) ∗ ν))

/-- The sum of `n` independent integer steps has law `intWalk ν n`. -/
theorem map_sum_pi_eq_intWalk (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi fun _ : Fin n => ν).map (fun x : Fin n → ℤ => ∑ i, x i) = intWalk ν n := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
    rfl
  | succ n ih =>
    rw [intWalk, Measure.conv, ← ih]
    set P := ν
    have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0
    have hW : (Measure.pi fun _ : Fin (n + 1) => P) =
        (P.prod (Measure.pi fun _ : Fin n => P)).map
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℤ) 0).symm := by
      rw [← hpres.symm.map_eq]
    have hprod : ((Measure.pi fun _ : Fin n => P).map (fun ω => ∑ i, ω i)).prod P =
        ((Measure.pi fun _ : Fin n => P).prod P).map
          (Prod.map (fun ω => ∑ i, ω i) id) := by
      rw [← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id, Measure.map_id]
    rw [hW, Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hprod,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      ← Measure.prod_swap, Measure.map_map (measurable_of_countable _)
        (measurable_of_countable _)]
    congr 1
    funext p
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Prod.map,
      id]
    rw [Fin.sum_univ_succAbove _ 0]
    simp [Fin.insertNthEquiv, add_comm]

end

end BGW.Probability.RandomWalk
