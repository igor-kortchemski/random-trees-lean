/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Weight
public import BGW.Tree.SimplyGenerated
public import BGW.Probability.WeightedFinite
public import BGW.Tree.Tilting
public import BGW.Tree.LocallyFinite
public import BGW.LocallyFinite.SizeConditioning
public import BGW.LocallyFinite.Atoms

/-!
# Simply generated non-crossing partitions and conditioned Bienaymé trees

The sibling-block correspondence transports the law proportional to block weights to the simply
generated law on plane trees. If an offspring law is an exponential tilt of those weights, this
law is also the Bienaymé tree law conditioned on the total number of vertices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Combinatorics.NonCrossingPartition

/-- The simply generated non-crossing partition of `Fin n`: probability proportional to the block
weight ([KortchemskiMarzouk2015NonCrossing] l. 190). -/
noncomputable def simplyGeneratedPMF (w : ℕ → ℝ≥0) (n : ℕ) (h : 0 < partitionFunction w n) :
    PMF (NonCrossingPartition n) :=
  BGW.Probability.weightedFinitePMFNNReal (blockWeight w) h

/-- The tree normalizer is positive when the partition function is. -/
theorem sum_weight_withUnitLeaf_ne_zero (w : ℕ → ℝ≥0) (n : ℕ) (h : 0 < partitionFunction w n) :
    ∑ t : {t : PlaneTree // t.size = n + 1},
      PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t.1 ≠ 0 := by
  rw [← partitionFunction_eq_sum_weight]
  exact_mod_cast h.ne'

/-- **Main result (iv)** ([KortchemskiMarzouk2015NonCrossing], the proposition at l. 1137). The tree
    of a simply generated
non-crossing partition is a simply generated tree with weights `withUnitLeaf w`, and conversely. -/
theorem map_simplyGeneratedPMF_equivPlaneTree (w : ℕ → ℝ≥0) (n : ℕ) (h : 0 < partitionFunction w n) :
    (NonCrossingPartition.simplyGeneratedPMF w n h).map (equivPlaneTree n) =
      PlaneTree.simplyGeneratedPMF (withUnitLeaf w) (n + 1) (sum_weight_withUnitLeaf_ne_zero w n h) ∧
    (PlaneTree.simplyGeneratedPMF (withUnitLeaf w) (n + 1) (sum_weight_withUnitLeaf_ne_zero w n h)).map
        ofPlaneTree = NonCrossingPartition.simplyGeneratedPMF w n h := by
  have hmap : (NonCrossingPartition.simplyGeneratedPMF w n h).map (equivPlaneTree n) =
      PlaneTree.simplyGeneratedPMF (withUnitLeaf w) (n + 1)
        (sum_weight_withUnitLeaf_ne_zero w n h) := by
    have h0 : ∑ P : NonCrossingPartition n, (blockWeight w P : ℝ≥0∞) ≠ 0 := by
      rw [← ENNReal.ofNNReal_finsetSum]
      exact_mod_cast h.ne'
    have htop : ∑ P : NonCrossingPartition n, (blockWeight w P : ℝ≥0∞) ≠ ∞ := by
      rw [← ENNReal.ofNNReal_finsetSum]
      exact ENNReal.coe_ne_top
    change (BGW.Probability.weightedFinitePMF (fun P => (blockWeight w P : ℝ≥0∞)) h0 htop).map
        (equivPlaneTree n) = BGW.Probability.weightedFinitePMF
      (fun t => PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t.1)
        (sum_weight_withUnitLeaf_ne_zero w n h) (PlaneTree.sum_weight_coe_ne_top _ _)
    exact (BGW.Probability.map_weightedFinitePMF (equivPlaneTree n)
      (fun P => (blockWeight w P : ℝ≥0∞))
      (fun t => PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t.1)
      (weight_eq_blockWeight w) h0 htop _ _).2
  refine ⟨hmap, ?_⟩
  calc
    (PlaneTree.simplyGeneratedPMF (withUnitLeaf w) (n + 1)
        (sum_weight_withUnitLeaf_ne_zero w n h)).map ofPlaneTree =
        ((NonCrossingPartition.simplyGeneratedPMF w n h).map (equivPlaneTree n)).map
          ofPlaneTree := by rw [hmap]
    _ = (NonCrossingPartition.simplyGeneratedPMF w n h).map
        (ofPlaneTree ∘ equivPlaneTree n) := PMF.map_comp _ _ _
    _ = NonCrossingPartition.simplyGeneratedPMF w n h := by
      rw [show ofPlaneTree ∘ equivPlaneTree n = id from
        funext fun P => ofPlaneTree_equivPlaneTree P, PMF.map_id]

/-- **Main result (v)**, mass of the size event. If the offspring law is an exponential tilt of the
weights, `μ {k} = a b^k w(k)` with `w(0) = 1`, the Bienaymé tree has `n + 1` vertices with
probability `a^(n+1) b^n Z_n`. No condition on `a` and `b` is needed for this identity. -/
theorem bienaymeLaw_sizeEvent_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b : ℝ≥0∞) (hμ : ∀ k, μ {k} = a * b ^ k * (withUnitLeaf w k : ℝ≥0∞)) (n : ℕ) :
    LocallyFinite.bienaymeLaw μ (LocallyFinite.sizeEvent (n + 1)) =
      a ^ (n + 1) * b ^ n * (partitionFunction w n : ℝ≥0∞) := by
  rw [LocallyFinite.bienaymeLaw_sizeEvent]
  simp_rw [hμ, PlaneTree.weight_tilt]
  calc
    _ = a ^ (n + 1) * b ^ n * ∑' t : PlaneTree,
        {t : PlaneTree | t.size = n + 1}.indicator
          (fun t => PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t) t := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      by_cases ht : t.size = n + 1
      · simp [ht, Set.indicator]
      · simp [ht, Set.indicator]
    _ = a ^ (n + 1) * b ^ n * ∑' t : {t : PlaneTree // t.size = n + 1},
        PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t.1 := by
      rw [← tsum_subtype {t : PlaneTree | t.size = n + 1}
        (fun t => PlaneTree.weight (fun k => (withUnitLeaf w k : ℝ≥0∞)) t)]
      rfl
    _ = _ := by rw [tsum_fintype, ← partitionFunction_eq_sum_weight]

private theorem measure_eq_sum_dirac_sizeEvent {n : ℕ} (ν : Measure LocallyFinite.Tree)
    [IsProbabilityMeasure ν] (hν : ν (LocallyFinite.sizeEvent (n + 1)) = 1) :
    ν = Measure.sum fun t : {t : PlaneTree // t.size = n + 1} =>
      ν {t.1.toLocallyFinite} • Measure.dirac t.1.toLocallyFinite := by
  have hE := LocallyFinite.measurableSet_sizeEvent (n + 1)
  have hcompl : ν (LocallyFinite.sizeEvent (n + 1))ᶜ = 0 := by
    rw [measure_compl hE (measure_ne_top _ _), hν, measure_univ]
    simp
  ext A hA
  rw [Measure.sum_apply _ hA]
  have hzero : ν (A \ LocallyFinite.sizeEvent (n + 1)) = 0 :=
    measure_mono_null (fun _ hx => hx.2) hcompl
  have hsplit : ν A = ν (A ∩ LocallyFinite.sizeEvent (n + 1)) := by
    calc
      ν A = ν (A ∩ LocallyFinite.sizeEvent (n + 1) ∪
          A \ LocallyFinite.sizeEvent (n + 1)) := by congr 1; ext; simp
      _ = ν (A ∩ LocallyFinite.sizeEvent (n + 1)) +
          ν (A \ LocallyFinite.sizeEvent (n + 1)) :=
        measure_union (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2) (hA.diff hE)
      _ = _ := by rw [hzero, add_zero]
  rw [hsplit]
  have hUnion : A ∩ LocallyFinite.sizeEvent (n + 1) =
      ⋃ t : {t : PlaneTree // t.size = n + 1}, A ∩ {t.1.toLocallyFinite} := by
    ext T
    constructor
    · rintro ⟨hTA, hTE⟩
      rw [LocallyFinite.sizeEvent_eq_image] at hTE
      obtain ⟨t, ht, rfl⟩ := hTE
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hTA, rfl⟩
    · intro hT
      obtain ⟨t, hTA, hTt⟩ := Set.mem_iUnion.mp hT
      refine ⟨hTA, ?_⟩
      rw [LocallyFinite.sizeEvent_eq_image]
      exact ⟨t.1, t.2, (Set.mem_singleton_iff.mp hTt).symm⟩
  rw [hUnion, measure_iUnion
    (fun s t hst => (LocallyFinite.pairwise_disjoint_singleton_toLocallyFinite
      (fun h => hst (Subtype.ext h))).mono Set.inter_subset_right Set.inter_subset_right)
    fun t => hA.inter (measurableSet_singleton _)]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : t.1.toLocallyFinite ∈ A
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ht)]
    simp [ht]
  · rw [Set.inter_singleton_eq_empty.mpr ht]
    simp [ht]

/-- **Main result (v)**, identification. Under the same tilt hypothesis and `Z_n > 0`, the tree of
the simply generated non-crossing partition has the law of the Bienaymé tree conditioned to have
`n + 1` vertices. No criticality assumption is needed. -/
theorem toMeasure_map_simplyGeneratedPMF (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b : ℝ≥0∞) (ha0 : a ≠ 0) (hatop : a ≠ ∞) (hb0 : b ≠ 0) (hbtop : b ≠ ∞)
    (hμ : ∀ k, μ {k} = a * b ^ k * (withUnitLeaf w k : ℝ≥0∞)) (n : ℕ)
    (h : 0 < partitionFunction w n) :
    ((simplyGeneratedPMF w n h).map fun P => (equivPlaneTree n P).1.toLocallyFinite).toMeasure =
      (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent (n + 1)] := by
  classical
  let p := (simplyGeneratedPMF w n h).map fun P => (equivPlaneTree n P).1.toLocallyFinite
  have hmass : LocallyFinite.bienaymeLaw μ (LocallyFinite.sizeEvent (n + 1)) ≠ 0 := by
    rw [bienaymeLaw_sizeEvent_eq μ w a b hμ n]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0))
      (by exact_mod_cast h.ne')
  have hpE : p.toMeasure (LocallyFinite.sizeEvent (n + 1)) = 1 := by
    rw [PMF.toMeasure_apply p (LocallyFinite.measurableSet_sizeEvent _)]
    calc
      ∑' T, (LocallyFinite.sizeEvent (n + 1)).indicator p T = ∑' T, p T := by
        apply tsum_congr
        intro T
        by_cases hT : T ∈ LocallyFinite.sizeEvent (n + 1)
        · simp [Set.indicator_of_mem hT]
        · have hp : p T = 0 := by
            dsimp [p]
            rw [PMF.map_apply]
            apply ENNReal.tsum_eq_zero.mpr
            intro P
            split_ifs with heq
            · subst T
              exact (hT ((LocallyFinite.toLocallyFinite_mem_sizeEvent_iff _ _).mpr
                (equivPlaneTree n P).2)).elim
            · rfl
          simp [Set.indicator_of_notMem hT, hp]
      _ = 1 := p.tsum_coe
  let _ : IsProbabilityMeasure (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent (n + 1)] :=
    LocallyFinite.isProbabilityMeasure_cond_sizeEvent μ hmass
  have hcE : (LocallyFinite.bienaymeLaw μ)[|LocallyFinite.sizeEvent (n + 1)]
      (LocallyFinite.sizeEvent (n + 1)) = 1 :=
    LocallyFinite.cond_sizeEvent_self μ hmass
  rw [measure_eq_sum_dirac_sizeEvent p.toMeasure hpE,
    measure_eq_sum_dirac_sizeEvent _ hcE]
  congr 1
  funext t
  congr 1
  have hpmap : p = (PlaneTree.simplyGeneratedPMF (withUnitLeaf w) (n + 1)
      (sum_weight_withUnitLeaf_ne_zero w n h)).map (fun t => t.1.toLocallyFinite) := by
    dsimp [p]
    rw [← (map_simplyGeneratedPMF_equivPlaneTree w n h).1, PMF.map_comp]
    rfl
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hpmap, PMF.map_apply,
    tsum_eq_single t]
  · rw [PlaneTree.simplyGeneratedPMF, BGW.Probability.weightedFinitePMF_apply,
      LocallyFinite.cond_sizeEvent_singleton, ite_eq_left t.2,
      bienaymeLaw_sizeEvent_eq μ w a b hμ n]
    simp_rw [hμ, PlaneTree.weight_tilt, t.2]
    rw [← partitionFunction_eq_sum_weight]
    exact (ENNReal.mul_div_mul_left _ _
      (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hatop) (ENNReal.pow_ne_top hbtop))).symm
  · intro u hut
    have hne : t.1.toLocallyFinite ≠ u.1.toLocallyFinite := by
      intro heq
      exact hut (Subtype.ext (PlaneTree.toLocallyFinite_injective heq.symm))
    simp [hne]

end BGW.Combinatorics.NonCrossingPartition
