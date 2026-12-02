/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.TailTreeMaximumAux2
public import BGW.LocallyFinite.Normalization
public import BGW.LocallyFinite.SurvivalBridges
import all BGW.Looptrees.TailTreeMaximumAux

/-!
# The finite-tree cylinders have total mass one

This module is private to `BGW.Looptrees.TailTreeMaximum`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace BGW.Looptrees.TailTreeMaximumFinite

open BGW BGW.Probability.RandomWalk BGW.StableTrees

/-- If tree cylinders imply a quantified conclusion, they supply it almost surely whenever their
memberhip in that conclusion is provided. -/
private theorem ae_of_treeCylinder {μ : PMF ℕ}
    (hm : BGW.LocallyFinite.offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1)
    {A : Set (ℕ → ℤ)}
    (hdisj : Pairwise (Function.onFun Disjoint
      (fun t : PlaneTree => Set.ofPred (fun ω : ℕ → ℤ =>
        (List.range t.size).map ω = t.increments))))
    (hmem : ∀ (t : PlaneTree) (ω : ℕ → ℤ),
      (List.range t.size).map ω = t.increments → ω ∈ A) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => stepLaw μ), ω ∈ A := by
  let C (t : PlaneTree) : Set (ℕ → ℤ) := {ω | (List.range t.size).map ω = t.increments}
  have hmeas (t : PlaneTree) : MeasurableSet (C t) :=
    TailTreeMaximumAux.measurableSet_range_map_eq t.size t.increments
  have hne' : μ.toMeasure {1} ≠ 1 := by
    rwa [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)]
  have hm' : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := hm
  have hsum : ∑' t : PlaneTree, PlaneTree.weight (fun d => μ d) t = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      BGW.LocallyFinite.tsum_weight_eq_one μ.toMeasure hm' hne'
  have hmass : (Measure.infinitePi fun _ : ℕ => stepLaw μ) (⋃ t, C t) = 1 := by
    rw [measure_iUnion hdisj hmeas]
    calc
      _ = ∑' t : PlaneTree, PlaneTree.weight (fun d => μ d) t := by
        apply tsum_congr
        intro t
        exact TailTreeMaximumAtoms.measure_infinitePi_treeCylinder μ t
      _ = 1 := hsum
  have hae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => stepLaw μ), ω ∈ ⋃ t, C t := by
    have h := hmass
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hmeas)] at h
    exact h
  filter_upwards [hae] with ω hω
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
  exact hmem t ω ht

end BGW.Looptrees.TailTreeMaximumFinite
