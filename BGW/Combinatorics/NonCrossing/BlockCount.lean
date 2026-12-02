/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Law
public import BGW.Combinatorics.NonCrossing.Count
public import BGW.LocallyFinite.DegreeConditioning
public import BGW.LocallyFinite.WalkLaw

/-!
# The joint law of block counts

The tree-partition correspondence identifies prescribed block counts with prescribed degree
counts in a size-conditioned Bienaymé tree. Kemperman's identity then identifies the ratio of
the marked and unmarked tree masses with the corresponding ratio of product-measure bridge
masses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Combinatorics.NonCrossingPartition

/-- **Main result (viii).** Exact joint law of block counts: the numbers of blocks of sizes
`ks j ≥ 1` of a simply generated non-crossing partition of `Fin n` have the joint law of the
numbers of coordinates equal to `ks j` among `n + 1` independent `μ`-distributed variables
conditioned to sum to `n`. -/
theorem simplyGeneratedPMF_sizeCounts (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b : ℝ≥0∞) (ha0 : a ≠ 0) (hatop : a ≠ ∞) (hb0 : b ≠ 0) (hbtop : b ≠ ∞)
    (hμ : ∀ k, μ {k} = a * b ^ k * (withUnitLeaf w k : ℝ≥0∞)) (n : ℕ)
    (h : 0 < partitionFunction w n) (r : ℕ) (ks cs : Fin r → ℕ) (hks : ∀ j, 1 ≤ ks j) :
    (simplyGeneratedPMF w n h).toOuterMeasure {P | ∀ j, P.sizeCount (ks j) = cs j} =
      (Measure.pi (fun _ : Fin (n + 1) => μ))[|countBridges (n + 1)]
        {ω | ∀ j, (List.ofFn ω).count (ks j) = cs j} := by
  classical
  have hpre : {P : NonCrossingPartition n | ∀ j, P.sizeCount (ks j) = cs j} =
      (fun P => (equivPlaneTree n P).1.toLocallyFinite) ⁻¹'
        LocallyFinite.degreeSizeEvent (n + 1) r ks cs := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [LocallyFinite.toLocallyFinite_mem_degreeSizeEvent_iff]
    constructor
    · intro hP
      refine ⟨(equivPlaneTree n P).2, fun j => ?_⟩
      rw [← sizeCount_eq_degreeCount P (hks j)]
      exact hP j
    · intro hP j
      rw [sizeCount_eq_degreeCount P (hks j)]
      exact hP.2 j
  calc
    (simplyGeneratedPMF w n h).toOuterMeasure {P | ∀ j, P.sizeCount (ks j) = cs j} =
        ((simplyGeneratedPMF w n h).map fun P =>
          (equivPlaneTree n P).1.toLocallyFinite).toOuterMeasure
            (LocallyFinite.degreeSizeEvent (n + 1) r ks cs) := by
      rw [PMF.toOuterMeasure_map_apply, ← hpre]
    _ = ((simplyGeneratedPMF w n h).map fun P =>
          (equivPlaneTree n P).1.toLocallyFinite).toMeasure
            (LocallyFinite.degreeSizeEvent (n + 1) r ks cs) :=
      (PMF.toMeasure_apply_eq_toOuterMeasure _ _).symm
    _ = (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent (n + 1)]
          (LocallyFinite.degreeSizeEvent (n + 1) r ks cs) := by
      rw [toMeasure_map_simplyGeneratedPMF μ w a b ha0 hatop hb0 hbtop hμ n h]
    _ = LocallyFinite.bienaymeLaw μ (LocallyFinite.degreeSizeEvent (n + 1) r ks cs) /
        LocallyFinite.bienaymeLaw μ (LocallyFinite.sizeEvent (n + 1)) := by
      rw [ProbabilityTheory.cond_apply (LocallyFinite.measurableSet_sizeEvent _),
        Set.inter_eq_right.mpr (LocallyFinite.degreeSizeEvent_subset _ _ _ _),
        ENNReal.div_eq_inv_mul]
    _ = Measure.pi (fun _ : Fin (n + 1) => μ)
          (countBridges (n + 1) ∩ {ω | ∀ j, (List.ofFn ω).count (ks j) = cs j}) /
        Measure.pi (fun _ : Fin (n + 1) => μ) (countBridges (n + 1)) := by
      rw [← LocallyFinite.natCast_mul_bienaymeLaw_degreeSizeEvent μ (n + 1) r ks cs,
        ← LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent_eq_pi μ (n + 1)]
      exact (ENNReal.mul_div_mul_left _ _ (by simp) (by simp)).symm
    _ = (Measure.pi (fun _ : Fin (n + 1) => μ))[|countBridges (n + 1)]
        {ω | ∀ j, (List.ofFn ω).count (ks j) = cs j} := by
      rw [ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet,
        ENNReal.div_eq_inv_mul]

end BGW.Combinatorics.NonCrossingPartition
