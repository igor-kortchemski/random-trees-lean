/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Finite
public import BGW.Tree.Weight
public import BGW.Probability.WeightedFinite

/-!
# Simply generated finite plane trees

A simply generated tree law assigns to each plane tree of a fixed size a probability proportional
to the product of the weights of its vertex outdegrees. This is the law `ℚ^w` of
[KortchemskiMarzouk2015NonCrossing]
(Kortchemski–Marzouk, *Simply generated non-crossing partitions*), line 1133.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.PlaneTree

private theorem weight_coe_ne_top (p : ℕ → ℝ≥0) (t : PlaneTree) :
    weight (fun k => (p k : ℝ≥0∞)) t ≠ ∞ := by
  simp only [weight]
  generalize t.degrees = ds
  induction ds with
  | nil => simp
  | cons d ds ih => simpa using ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := p d)) ih

/-- The total weight of plane trees of a given size, for finite weights, is finite. -/
theorem sum_weight_coe_ne_top (p : ℕ → ℝ≥0) (m : ℕ) :
    ∑ t : {t : PlaneTree // t.size = m}, weight (fun k => (p k : ℝ≥0∞)) t.1 ≠ ∞ := by
  exact ENNReal.sum_ne_top.2 fun t _ => weight_coe_ne_top p t.1

/-- The simply generated law of a plane tree with `m` vertices: probability proportional to the
degree-product weight `∏_u p(k_u)` ([KortchemskiMarzouk2015NonCrossing] l. 1133). -/
noncomputable def simplyGeneratedPMF (p : ℕ → ℝ≥0) (m : ℕ)
    (h : ∑ t : {t : PlaneTree // t.size = m}, weight (fun k => (p k : ℝ≥0∞)) t.1 ≠ 0) :
    PMF {t : PlaneTree // t.size = m} :=
  BGW.Probability.weightedFinitePMF (fun t => weight (fun k => (p k : ℝ≥0∞)) t.1) h
    (sum_weight_coe_ne_top p m)

end BGW.PlaneTree
