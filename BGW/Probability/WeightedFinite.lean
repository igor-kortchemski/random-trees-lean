/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Probability mass functions from finite weights

This module normalizes a finite family of extended nonnegative real weights and proves that the
resulting law is invariant under transport by an equivalence, including transport of weights up
to a finite positive multiplicative constant. These are the finite weighted laws used for simply
generated trees in [KortchemskiMarzouk2015NonCrossing]
(Kortchemski–Marzouk, *Simply generated non-crossing partitions*).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Probability

/-- The law `x ↦ W x / ∑ y, W y` on a finite type, for weights whose total is neither `0` nor `∞`. -/
noncomputable def weightedFinitePMF {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) : PMF X :=
  PMF.normalize W (by rwa [tsum_fintype]) (by rwa [tsum_fintype])

/-- The mass of a point is its weight divided by the total weight. -/
theorem weightedFinitePMF_apply {X : Type*} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) (x : X) :
    weightedFinitePMF W h0 htop x = W x / ∑ y, W y := by
  rw [weightedFinitePMF, PMF.normalize_apply, tsum_fintype, div_eq_mul_inv]

/-- The law `x ↦ W x / ∑ y, W y` for weights in `ℝ≥0` with a positive total. -/
noncomputable def weightedFinitePMFNNReal {X : Type*} [Fintype X] (W : X → ℝ≥0)
    (h : 0 < ∑ x, W x) : PMF X :=
  weightedFinitePMF (fun x => (W x : ℝ≥0∞))
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact_mod_cast h.ne')
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact ENNReal.coe_ne_top)

/-- Transport along an equivalence that carries the weights. -/
theorem map_weightedFinitePMF {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (W : X → ℝ≥0∞) (V : Y → ℝ≥0∞) (hV : ∀ x, V (e x) = W x) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) (h0' : ∑ y, V y ≠ 0) (htop' : ∑ y, V y ≠ ∞) :
    (∑ y, V y = ∑ x, W x) ∧ (weightedFinitePMF W h0 htop).map e = weightedFinitePMF V h0' htop' := by
  classical
  have hsum : ∑ y, V y = ∑ x, W x := by
    calc
      ∑ y, V y = ∑ x, V (e x) := (Equiv.sum_comp e V).symm
      _ = ∑ x, W x := Finset.sum_congr rfl fun x _ => hV x
  refine ⟨hsum, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [PMF.map_apply, tsum_fintype]
  simp [weightedFinitePMF_apply, hV, hsum]

/-- Transport along an equivalence that carries the weights up to a constant factor. -/
theorem map_weightedFinitePMF_of_smul {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (W : X → ℝ≥0∞) (V : Y → ℝ≥0∞) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hV : ∀ x, V (e x) = c * W x) (h0 : ∑ x, W x ≠ 0) (htop : ∑ x, W x ≠ ∞)
    (h0' : ∑ y, V y ≠ 0) (htop' : ∑ y, V y ≠ ∞) :
    (∑ y, V y = c * ∑ x, W x) ∧
      (weightedFinitePMF W h0 htop).map e = weightedFinitePMF V h0' htop' := by
  classical
  have hsum : ∑ y, V y = c * ∑ x, W x := by
    calc
      ∑ y, V y = ∑ x, V (e x) := (Equiv.sum_comp e V).symm
      _ = ∑ x, c * W x := Finset.sum_congr rfl fun x _ => hV x
      _ = c * ∑ x, W x := by rw [Finset.mul_sum]
  refine ⟨hsum, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [PMF.map_apply, tsum_fintype]
  simp only [weightedFinitePMF_apply, hV, hsum]
  have hi : (∑ x' : X, if e x = e x' then W x' / ∑ y, W y else 0) = W x / ∑ y, W y := by
    simp
  rw [hi]
  exact (ENNReal.mul_div_mul_left (W x) (∑ x, W x) hc0 hctop).symm

end BGW.Probability
