/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing

/-!
# Narrow consumer examples: simply generated non-crossing partitions

These examples import only the optional layer `BGW.Combinatorics.NonCrossing` from BGW. With unit
weights, every size is admissible; the simply generated partition is carried to the simply generated
tree (law transport), and the number of blocks of size two has the law of the number of entries equal
to two in a conditioned sequence of independent offspring variables (exact block-count law).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Combinatorics.NonCrossingPartition

/-- With unit weights, the partition function is positive at every size. -/
theorem partitionFunction_one_pos (n : ℕ) : 0 < partitionFunction (fun _ => (1 : ℝ≥0)) n :=
  (partitionFunction_pos_iff _ n).2 ⟨List.replicate n 1, by simp, by simp⟩

/-- Law transport with unit weights: the tree of a uniform non-crossing partition of `Fin n` is a
simply generated tree with `n + 1` vertices. -/
example (n : ℕ) :
    (simplyGeneratedPMF (fun _ => 1) n (partitionFunction_one_pos n)).map (equivPlaneTree n) =
      PlaneTree.simplyGeneratedPMF (withUnitLeaf fun _ => 1) (n + 1)
        (sum_weight_withUnitLeaf_ne_zero _ n (partitionFunction_one_pos n)) :=
  (map_simplyGeneratedPMF_equivPlaneTree _ n _).1

/-- Exact block-count law for blocks of size two, under any exponential tilt of the weights. -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0) (a b : ℝ≥0∞) (ha0 : a ≠ 0)
    (hatop : a ≠ ∞) (hb0 : b ≠ 0) (hbtop : b ≠ ∞)
    (hμ : ∀ k, μ {k} = a * b ^ k * (withUnitLeaf w k : ℝ≥0∞)) (n : ℕ)
    (h : 0 < partitionFunction w n) (c : ℕ) :
    (simplyGeneratedPMF w n h).toOuterMeasure {P | ∀ _j : Fin 1, P.sizeCount 2 = c} =
      (Measure.pi (fun _ : Fin (n + 1) => μ))[|countBridges (n + 1)]
        {ω | ∀ _j : Fin 1, (List.ofFn ω).count 2 = c} :=
  simplyGeneratedPMF_sizeCounts μ w a b ha0 hatop hb0 hbtop hμ n h 1 (fun _ => 2) (fun _ => c)
    (fun _ => by norm_num)

/-- The unit-weight partition function at sizes one and two. -/
example : partitionFunction (fun _ => (1 : ℝ≥0)) 1 = 1 ∧
    partitionFunction (fun _ => (1 : ℝ≥0)) 2 = 2 := by
  refine ⟨partitionFunction_one _, ?_⟩
  rw [partitionFunction_two]
  norm_num

/-- The geometric offspring law of parameter `1/2`: `μ {k} = 2^-(k+1)`. -/
noncomputable def geometricHalf : Measure ℕ :=
  Measure.sum fun k : ℕ => ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac k

instance : IsProbabilityMeasure geometricHalf := ⟨by
  rw [geometricHalf, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

/-- The geometric law of parameter `1/2` is the exponential tilt of the unit weights with
`a = b = 1/2`. -/
theorem geometricHalf_singleton (k : ℕ) :
    geometricHalf {k} = 2⁻¹ * 2⁻¹ ^ k * (withUnitLeaf (fun _ => (1 : ℝ≥0)) k : ℝ≥0∞) := by
  rw [geometricHalf, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · simp [pow_succ, mul_comm, withUnitLeaf, Function.update_apply]
  · intro j hj
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), Ne.symm hj]

/-- The hypotheses of the block-count law are satisfiable: uniform non-crossing partitions of
`Fin 3` and geometric offspring variables of parameter `1/2`. -/
example :
    (simplyGeneratedPMF (fun _ => 1) 3 (partitionFunction_one_pos 3)).toOuterMeasure
        {P | ∀ _j : Fin 1, P.sizeCount 2 = 1} =
      (Measure.pi (fun _ : Fin (3 + 1) => geometricHalf))[|countBridges (3 + 1)]
        {ω | ∀ _j : Fin 1, (List.ofFn ω).count 2 = 1} :=
  simplyGeneratedPMF_sizeCounts geometricHalf _ 2⁻¹ 2⁻¹ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) geometricHalf_singleton 3 (partitionFunction_one_pos 3) 1 (fun _ => 2)
    (fun _ => 1) (fun _ => by norm_num)

end BGW.Combinatorics.NonCrossingPartition
