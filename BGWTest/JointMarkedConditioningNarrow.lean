/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MarkedConditioning.Joint
public import BGW.Combinatorics.NonCrossing.JointMarkedConditioning
public import BGW.Combinatorics.NonCrossing.Law
public import Mathlib.Probability.Distributions.Geometric

/-!
# Narrow test for joint marked conditioning

Concrete overlapping, repeated and critical-binary fixtures exercise the public interface through
ordinary imports of its two modules and the established noncrossing law.
-/

@[expose] public section

namespace BGWTest.JointMarkedConditioningNarrow

open MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open BGW.Combinatorics BGW.Combinatorics.NonCrossingPartition
open scoped ENNReal NNReal BigOperators

attribute [local instance] Classical.propDecidable

private def overlapMarks : Fin 2 → Set ℕ := ![{1, 2}, {2, 3}]

private theorem overlap_positive (j : Fin 2) (k : ℕ) (hk : k ∈ overlapMarks j) : 1 ≤ k := by
  fin_cases j <;> simp [overlapMarks] at hk <;> omega

example {P : NonCrossingPartition 3} :
    P ∈ (fun Q : NonCrossingPartition 3 => (equivPlaneTree 3 Q).1.toLocallyFinite) ⁻¹'
        jointMarkedSizeEvent 4 2 overlapMarks ![2, 1] ↔
      ∀ j, P.blockCountIn (overlapMarks j) = ![2, 1] j :=
  Set.ext_iff.mp (preimage_jointMarkedSizeEvent overlapMarks ![2, 1] overlap_positive) P

private noncomputable def unitPartitionLaw : PMF (NonCrossingPartition 3) :=
  simplyGeneratedPMF (fun _ => 1) 3 ((partitionFunction_pos_iff _ 3).2
    ⟨List.replicate 3 1, by simp⟩)

set_option maxRecDepth 20000 in
private theorem unitPartitionLaw_apply (P : NonCrossingPartition 3) :
    unitPartitionLaw P = (1 : ℝ≥0∞) / partitionFunction (fun _ => 1) 3 := by
  unfold unitPartitionLaw simplyGeneratedPMF BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply]
  congr 1
  simp [blockWeight]

set_option maxRecDepth 20000 in
private theorem partitionFunction_unit_three : partitionFunction (fun _ => (1 : ℝ≥0)) 3 = 5 := by
  norm_num [partitionFunction, blockWeight]
  exact_mod_cast (show Fintype.card (NonCrossingPartition 3) = 5 from of_decide_eq_true rfl)

private theorem unitPartitionLaw_five (P : NonCrossingPartition 3) :
    unitPartitionLaw P = (5 : ℝ≥0∞)⁻¹ := by
  rw [unitPartitionLaw_apply, partitionFunction_unit_three]
  norm_num

set_option maxRecDepth 20000 in
example : unitPartitionLaw.toOuterMeasure {P | ∀ j, P.blockCountIn (overlapMarks j) = ![2, 1] j} =
    3 / 5 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp_rw [Set.indicator, unitPartitionLaw_five]
  norm_num [overlapMarks, blockCountIn, Finset.sum_ite]
  rw [show (Finset.univ.filter fun x : NonCrossingPartition 3 =>
      {B ∈ x.1.parts | B.card = 1 ∨ B.card = 2}.card = 2 ∧
        {B ∈ x.1.parts | B.card = 2 ∨ B.card = 3}.card = 1).card = 3 from
    of_decide_eq_true rfl]
  norm_num [div_eq_mul_inv]

set_option maxRecDepth 20000 in
example : unitPartitionLaw.toOuterMeasure {P | ∀ j, P.blockCountIn (overlapMarks j) = ![2, 0] j} =
    0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp_rw [Set.indicator, unitPartitionLaw_five]
  norm_num [overlapMarks, blockCountIn, Finset.sum_ite]
  exact of_decide_eq_true rfl

private noncomputable def geometricHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem geometricHalf_ne_zero : geometricHalf ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  norm_num [geometricHalf] at h'

private theorem geometricHalf_apply (k : ℕ) :
    geometricMeasure geometricHalf {k} = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  rw [geometricMeasure_singleton geometricHalf_ne_zero]
  norm_num [geometricHalf, pow_succ, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos,
    ENNReal.ofReal_div_of_pos]

private theorem geometricHalf_tilt_unit (k : ℕ) :
    geometricMeasure geometricHalf {k} =
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k *
        (withUnitLeaf (fun _ => 1) k : ℝ≥0∞) := by
  rw [geometricHalf_apply]
  simp [withUnitLeaf, pow_succ, mul_comm]

private def boundedBridgeVector (ω : Fin 4 → Fin 4) : Fin 4 → ℕ := fun i => ω i

private theorem boundedBridgeVector_injective : Function.Injective boundedBridgeVector := by
  intro ω τ h
  funext i
  exact Fin.ext (congrFun h i)

private theorem pi_apply_boundedBridge (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set (Fin 4 → ℕ)) (hA : A ⊆ countBridges 4) :
    Measure.pi (fun _ : Fin 4 => μ) A =
      ∑' ω : Fin 4 → Fin 4,
        Set.indicator A (fun ω => ∏ i, μ {ω i}) (boundedBridgeVector ω) := by
  rw [BGW.pi_eq_tsum_indicator]
  rw [← boundedBridgeVector_injective.tsum_eq]
  intro ω hω
  have hmem : ω ∈ A := by
    by_contra h
    exact hω (by simp [h])
  have hsum : ∑ i, ω i = 3 := by
    have h := hA hmem
    simp only [countBridges, Set.mem_ofPred_eq] at h
    omega
  have hlt : ∀ i, ω i < 4 := by
    intro i
    have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (ω j)) (Finset.mem_univ i)
    omega
  exact ⟨fun i => ⟨ω i, hlt i⟩, rfl⟩

private theorem geometricHalf_product_of_countBridges {ω : Fin 4 → Fin 4}
    (hω : boundedBridgeVector ω ∈ countBridges 4) :
    ∏ i, geometricMeasure geometricHalf {(ω i : ℕ)} = (2 : ℝ≥0∞)⁻¹ ^ 7 := by
  simp_rw [geometricHalf_apply]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : ∑ i, (ω i : ℕ) = 3 := by
    have h := hω
    simp only [boundedBridgeVector, countBridges, Set.mem_ofPred_eq] at h
    omega
  simp [Finset.sum_add_distrib, hsum]

private theorem pi_geometricHalf_of_subset_countBridges (A : Set (Fin 4 → ℕ))
    (hA : A ⊆ countBridges 4) :
    Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf) A =
      ((Finset.univ.filter fun ω : Fin 4 → Fin 4 =>
        boundedBridgeVector ω ∈ A).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 7 := by
  rw [pi_apply_boundedBridge _ _ hA, tsum_fintype]
  calc
    (∑ ω : Fin 4 → Fin 4,
        Set.indicator A (fun ω => ∏ i, geometricMeasure geometricHalf {(ω i : ℕ)})
          (boundedBridgeVector ω)) =
        ∑ ω : Fin 4 → Fin 4, if boundedBridgeVector ω ∈ A then 2⁻¹ ^ 7 else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : boundedBridgeVector ω ∈ A
      · simp only [Set.indicator_of_mem hω, ite_eq_left hω]
        exact geometricHalf_product_of_countBridges (hA hω)
      · simp [hω]
    _ = _ := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

set_option maxRecDepth 20000 in
private theorem pi_geometricHalf_size :
    Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf) (countBridges 4) = 5 / 32 := by
  rw [pi_geometricHalf_of_subset_countBridges _ (fun _ h => h)]
  norm_num [countBridges, boundedBridgeVector, div_eq_mul_inv, ← ENNReal.inv_pow,
    ENNReal.mul_inv]
  rw [show (Finset.univ.filter fun x : Fin 4 → Fin 4 =>
      (∑ i, (x i : ℕ)) = 3).card = 20 from of_decide_eq_true rfl]
  calc
    (20 : ℝ≥0∞) * (128 : ℝ≥0∞)⁻¹ = 5 * 4 * (32 * 4)⁻¹ := by norm_num
    _ = 5 * (4 * 4⁻¹) * 32⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      ring
    _ = 5 * 32⁻¹ := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

set_option maxRecDepth 20000 in
private theorem pi_geometricHalf_overlap_two_one :
    Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf)
      (jointMarkedBridges 4 2 overlapMarks ![2, 1]) = 3 / 32 := by
  rw [pi_geometricHalf_of_subset_countBridges _ (fun _ h => h.1)]
  norm_num [jointMarkedBridges, countBridges, overlapMarks, boundedBridgeVector,
    BGW.wordACount, div_eq_mul_inv, ← ENNReal.inv_pow, ENNReal.mul_inv]
  rw [show (Finset.univ.filter fun x : Fin 4 → Fin 4 =>
      (∑ i, (x i : ℕ)) = 3 ∧
        List.countP (fun z => decide ((z + 1).toNat = 1) || decide ((z + 1).toNat = 2))
            (stepWord (boundedBridgeVector x)) = 2 ∧
        List.countP (fun z => decide ((z + 1).toNat = 2) || decide ((z + 1).toNat = 3))
            (stepWord (boundedBridgeVector x)) = 1).card = 12 from of_decide_eq_true rfl]
  calc
    (12 : ℝ≥0∞) * (128 : ℝ≥0∞)⁻¹ = 3 * 4 * (32 * 4)⁻¹ := by norm_num
    _ = 3 * (4 * 4⁻¹) * 32⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      ring
    _ = 3 * 32⁻¹ := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

set_option maxRecDepth 20000 in
private theorem pi_geometricHalf_overlap_two_zero :
    Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf)
      (jointMarkedBridges 4 2 overlapMarks ![2, 0]) = 0 := by
  rw [pi_geometricHalf_of_subset_countBridges _ (fun _ h => h.1)]
  norm_num [jointMarkedBridges, countBridges, overlapMarks, boundedBridgeVector,
    BGW.wordACount]
  exact of_decide_eq_true rfl

private theorem unitPartitionLaw_overlap_ratio (m : Fin 2 → ℕ) :
    unitPartitionLaw.toOuterMeasure {P | ∀ j, P.blockCountIn (overlapMarks j) = m j} =
      Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf)
          (jointMarkedBridges 4 2 overlapMarks m) /
        Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf) (countBridges 4) := by
  have hpre : {P : NonCrossingPartition 3 |
      ∀ j, P.blockCountIn (overlapMarks j) = m j} =
      (fun P : NonCrossingPartition 3 => (equivPlaneTree 3 P).1.toLocallyFinite) ⁻¹'
        jointMarkedSizeEvent 4 2 overlapMarks m :=
    (preimage_jointMarkedSizeEvent overlapMarks m overlap_positive).symm
  calc
    unitPartitionLaw.toOuterMeasure {P | ∀ j, P.blockCountIn (overlapMarks j) = m j} =
        ((unitPartitionLaw.map fun P => (equivPlaneTree 3 P).1.toLocallyFinite).toOuterMeasure
          (jointMarkedSizeEvent 4 2 overlapMarks m)) := by
      rw [PMF.toOuterMeasure_map_apply, ← hpre]
    _ = ((unitPartitionLaw.map fun P => (equivPlaneTree 3 P).1.toLocallyFinite).toMeasure
          (jointMarkedSizeEvent 4 2 overlapMarks m)) :=
      (PMF.toMeasure_apply_eq_toOuterMeasure _ _).symm
    _ = (bienaymeLaw (geometricMeasure geometricHalf))[|sizeEvent 4]
          (jointMarkedSizeEvent 4 2 overlapMarks m) := by
      rw [unitPartitionLaw,
        toMeasure_map_simplyGeneratedPMF (geometricMeasure geometricHalf) (fun _ => 1)
          (2 : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞)⁻¹ (by simp) (by simp) (by simp) (by simp)
          geometricHalf_tilt_unit]
    _ = bienaymeLaw (geometricMeasure geometricHalf)
          (jointMarkedSizeEvent 4 2 overlapMarks m) /
        bienaymeLaw (geometricMeasure geometricHalf) (sizeEvent 4) := by
      rw [ProbabilityTheory.cond_apply (measurableSet_sizeEvent 4),
        Set.inter_eq_right.mpr (jointMarkedSizeEvent_subset_sizeEvent 4 2 overlapMarks m),
        ENNReal.div_eq_inv_mul]
    _ = Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf)
          (jointMarkedBridges 4 2 overlapMarks m) /
        Measure.pi (fun _ : Fin 4 => geometricMeasure geometricHalf) (countBridges 4) := by
      rw [← natCast_mul_bienaymeLaw_jointMarkedSizeEvent (geometricMeasure geometricHalf)
          4 2 overlapMarks m,
        ← natCast_mul_bienaymeLaw_sizeEvent_eq_pi (geometricMeasure geometricHalf) 4]
      exact (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).symm

example : unitPartitionLaw.toOuterMeasure {P | ∀ j, P.blockCountIn (overlapMarks j) = ![2, 1] j} =
    3 / 5 := by
  rw [unitPartitionLaw_overlap_ratio, pi_geometricHalf_overlap_two_one, pi_geometricHalf_size]
  norm_num [div_eq_mul_inv, ENNReal.mul_inv]
  calc
    3 * (32 : ℝ≥0∞)⁻¹ * (5⁻¹ * 32) = 3 * 5⁻¹ * (32⁻¹ * 32) := by ring
    _ = 3 * 5⁻¹ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

example : unitPartitionLaw.toOuterMeasure {P | ∀ j, P.blockCountIn (overlapMarks j) = ![2, 0] j} =
    0 := by
  rw [unitPartitionLaw_overlap_ratio, pi_geometricHalf_overlap_two_zero]
  simp

private def fork : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]
private def path : PlaneTree := PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]

private theorem fork_counts : fork.size = 3 ∧
    PlaneTree.treeACount {0, 2} fork = 3 := by
  norm_num [fork, PlaneTree.treeACount, PlaneTree.size, PlaneTree.degrees, PlaneTree.leaf]

private theorem path_counts : path.size = 3 ∧
    PlaneTree.treeACount {0, 2} path = 1 := by
  norm_num [path, PlaneTree.treeACount, PlaneTree.size, PlaneTree.degrees, PlaneTree.leaf]

example : (jointMarkedSizeEvent 3 2 (fun _ => {0, 2}) (fun _ => 3)).Nonempty := by
  rw [jointMarkedSizeEvent_pair_repeat]
  exact ⟨fork.toLocallyFinite, (toLocallyFinite_mem_markedSizeEvent_iff _ _ _ _).mpr
    ⟨fork_counts.1, fork_counts.2⟩⟩

example : jointMarkedSizeEvent 3 2 (fun _ => {0, 2}) ![3, 1] = ∅ :=
  jointMarkedSizeEvent_pair_repeat_of_ne {0, 2} 3 3 1 (by norm_num)

example : path.toLocallyFinite ∈ markedSizeEvent {0, 2} 3 1 :=
  (toLocallyFinite_mem_markedSizeEvent_iff _ _ _ _).mpr ⟨path_counts.1, path_counts.2⟩


/-- Cyclic adjacency of the two degree-two increments (which equal `1`). -/
private def cyclicAdjacentOnes (x : List ℤ) : Prop := (1, 1) ∈ x.zip (x.rotate 1)

private theorem cyclicAdjacentOnes_rotate (x : List ℤ) (i : ℕ) :
    cyclicAdjacentOnes (x.rotate i) ↔ cyclicAdjacentOnes x := by
  unfold cyclicAdjacentOnes
  change (1, 1) ∈ List.zipWith (fun a b : ℤ => (a, b)) (x.rotate i)
      ((x.rotate i).rotate 1) ↔
    (1, 1) ∈ List.zipWith (fun a b : ℤ => (a, b)) x (x.rotate 1)
  rw [List.rotate_rotate, Nat.add_comm i 1]
  rw [← List.rotate_rotate]
  rw [← List.zipWith_rotate_distrib (fun a b : ℤ => (a, b)) x (x.rotate 1) i (by simp)]
  rw [List.mem_rotate]

private noncomputable def fairBinary : Measure ℕ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 2)

private instance : IsProbabilityMeasure fairBinary := ⟨by
  norm_num [fairBinary, Measure.smul_apply, smul_eq_mul]
  calc
    (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
⟩

private def boundedBinaryVector {n : ℕ} (ω : Fin n → Fin 3) : Fin n → ℕ := fun i => ω i

private theorem boundedBinaryVector_injective {n : ℕ} :
    Function.Injective (boundedBinaryVector (n := n)) := by
  intro ω τ h
  funext i
  exact Fin.ext (congrFun h i)

private theorem pi_apply_boundedBinary (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hμ : ∀ d, 2 < d → μ {d} = 0) (A : Set (Fin n → ℕ)) :
    Measure.pi (fun _ : Fin n => μ) A =
      ∑' ω : Fin n → Fin 3,
        Set.indicator A (fun ω => ∏ i, μ {ω i}) (boundedBinaryVector ω) := by
  rw [BGW.pi_eq_tsum_indicator]
  rw [← (boundedBinaryVector_injective (n := n)).tsum_eq]
  intro ω hω
  have hle : ∀ i, ω i ≤ 2 := by
    intro i
    by_contra hi
    have hki : 2 < ω i := Nat.lt_of_not_ge hi
    have hprod : ∏ j, μ {ω j} = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hμ _ hki)
    exact hω (by simp [hprod])
  exact ⟨fun i => ⟨ω i, Nat.lt_succ_of_le (hle i)⟩, rfl⟩

private theorem fairBinary_vanishes_above_two {d : ℕ} (hd : 2 < d) : fairBinary {d} = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hd2 : d ≠ 2 := by omega
  simp [fairBinary, smul_eq_mul, hd0, hd2]

private def binaryMarks : Fin 2 → Set ℕ := ![{0, 2}, {2}]

private theorem binary_product_of_joint {ω : Fin 5 → Fin 3}
    (hω : boundedBinaryVector ω ∈ jointMarkedBridges 5 2 binaryMarks ![5, 2]) :
    ∏ i, fairBinary {(ω i : ℕ)} = (2 : ℝ≥0∞)⁻¹ ^ 5 := by
  have hcount := hω.2 0
  rw [wordACount_stepWord_eq_card] at hcount
  have hfilter : (Finset.univ.filter fun i : Fin 5 =>
      boundedBinaryVector ω i ∈ binaryMarks 0) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcount)
  calc
    (∏ i, fairBinary {(ω i : ℕ)}) = ∏ _i : Fin 5, (2 : ℝ≥0∞)⁻¹ := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : boundedBinaryVector ω i ∈ binaryMarks 0 := by
        have hmem : i ∈ Finset.univ.filter fun j : Fin 5 =>
            boundedBinaryVector ω j ∈ binaryMarks 0 := hfilter.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hmem).2
      generalize hd : ω i = d at hi ⊢
      fin_cases d <;> simp_all [binaryMarks, fairBinary, smul_eq_mul]
      have hbad := hfilter i
      simp [boundedBinaryVector, hd] at hbad
    _ = _ := by simp

set_option maxRecDepth 20000 in
private theorem pi_binary_of_subset_joint (A : Set (Fin 5 → ℕ))
    (hA : A ⊆ jointMarkedBridges 5 2 binaryMarks ![5, 2]) :
    Measure.pi (fun _ : Fin 5 => fairBinary) A =
      ((Finset.univ.filter fun ω : Fin 5 → Fin 3 => boundedBinaryVector ω ∈ A).card : ℝ≥0∞) *
        (2 : ℝ≥0∞)⁻¹ ^ 5 := by
  rw [pi_apply_boundedBinary fairBinary (fun _ h => fairBinary_vanishes_above_two h),
    tsum_fintype]
  calc
    (∑ ω : Fin 5 → Fin 3,
        Set.indicator A (fun ω => ∏ i, fairBinary {(ω i : ℕ)}) (boundedBinaryVector ω)) =
        ∑ ω : Fin 5 → Fin 3, if boundedBinaryVector ω ∈ A then 2⁻¹ ^ 5 else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : boundedBinaryVector ω ∈ A
      · simp only [Set.indicator_of_mem hω, ite_eq_left hω]
        exact binary_product_of_joint (hA hω)
      · simp [hω]
    _ = _ := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

set_option maxRecDepth 20000 in
private theorem pi_binary_jointMass :
    Measure.pi (fun _ : Fin 5 => fairBinary) (jointMarkedBridges 5 2 binaryMarks ![5, 2]) =
      5 / 16 := by
  rw [pi_binary_of_subset_joint _ (fun _ h => h)]
  norm_num [jointMarkedBridges, countBridges, binaryMarks, boundedBinaryVector,
    BGW.wordACount, div_eq_mul_inv, ← ENNReal.inv_pow, ENNReal.mul_inv]
  rw [show (Finset.univ.filter fun x : Fin 5 → Fin 3 =>
      (∑ i, (x i : ℕ)) = 4 ∧
        List.countP (fun z => decide (z < 0) || decide ((z + 1).toNat = 2))
            (stepWord (boundedBinaryVector x)) = 5 ∧
        List.countP (fun z => decide ((z + 1).toNat = 2))
            (stepWord (boundedBinaryVector x)) = 2).card = 10 from of_decide_eq_true rfl]
  calc
    10 * (32 : ℝ≥0∞)⁻¹ = 5 * 2 * (2 * 16)⁻¹ := by norm_num
    _ = 5 * (2 * 2⁻¹) * 16⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      ring
    _ = 5 * 16⁻¹ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

set_option maxRecDepth 20000 in
private theorem pi_binary_adjacent :
    Measure.pi (fun _ : Fin 5 => fairBinary)
      (jointMarkedBridges 5 2 binaryMarks ![5, 2] ∩
        {ω | cyclicAdjacentOnes (stepWord ω)}) = 5 / 32 := by
  rw [pi_binary_of_subset_joint _ Set.inter_subset_left]
  norm_num [jointMarkedBridges, countBridges, binaryMarks, boundedBinaryVector,
    BGW.wordACount, cyclicAdjacentOnes, stepWord,
    div_eq_mul_inv, ← ENNReal.inv_pow, ENNReal.mul_inv]
  rw [show (Finset.univ.filter fun x : Fin 5 → Fin 3 =>
      ((∑ i, (x i : ℕ)) = 4 ∧
        List.countP (fun z => decide (z < 0) || decide ((z + 1).toNat = 2))
            [(x 0 : ℤ) - 1, (x 1 : ℤ) - 1, (x 2 : ℤ) - 1,
              (x 3 : ℤ) - 1, (x 4 : ℤ) - 1] = 5 ∧
        List.countP (fun z => decide ((z + 1).toNat = 2))
            [(x 0 : ℤ) - 1, (x 1 : ℤ) - 1, (x 2 : ℤ) - 1,
              (x 3 : ℤ) - 1, (x 4 : ℤ) - 1] = 2) ∧
        (1 = (x 0 : ℤ) - 1 ∧ 1 = (x 1 : ℤ) - 1 ∨
          1 = (x 1 : ℤ) - 1 ∧ 1 = (x 2 : ℤ) - 1 ∨
          1 = (x 2 : ℤ) - 1 ∧ 1 = (x 3 : ℤ) - 1 ∨
          1 = (x 3 : ℤ) - 1 ∧ 1 = (x 4 : ℤ) - 1 ∨
          1 = (x 4 : ℤ) - 1 ∧ 1 = (x 0 : ℤ) - 1)).card = 5 from
    of_decide_eq_true rfl]
  norm_num [ENNReal.mul_inv]

set_option maxRecDepth 20000 in
private theorem pi_binary_notAdjacent :
    Measure.pi (fun _ : Fin 5 => fairBinary)
      (jointMarkedBridges 5 2 binaryMarks ![5, 2] ∩
        {ω | ¬cyclicAdjacentOnes (stepWord ω)}) = 5 / 32 := by
  rw [pi_binary_of_subset_joint _ Set.inter_subset_left]
  norm_num [jointMarkedBridges, countBridges, binaryMarks, boundedBinaryVector,
    BGW.wordACount, cyclicAdjacentOnes, stepWord,
    div_eq_mul_inv, ← ENNReal.inv_pow, ENNReal.mul_inv]
  rw [show (Finset.univ.filter fun x : Fin 5 → Fin 3 =>
      ((∑ i, (x i : ℕ)) = 4 ∧
        List.countP (fun z => decide (z < 0) || decide ((z + 1).toNat = 2))
            [(x 0 : ℤ) - 1, (x 1 : ℤ) - 1, (x 2 : ℤ) - 1,
              (x 3 : ℤ) - 1, (x 4 : ℤ) - 1] = 5 ∧
        List.countP (fun z => decide ((z + 1).toNat = 2))
            [(x 0 : ℤ) - 1, (x 1 : ℤ) - 1, (x 2 : ℤ) - 1,
              (x 3 : ℤ) - 1, (x 4 : ℤ) - 1] = 2) ∧
        (1 = (x 0 : ℤ) - 1 → ¬1 = (x 1 : ℤ) - 1) ∧
        (1 = (x 1 : ℤ) - 1 → ¬1 = (x 2 : ℤ) - 1) ∧
        (1 = (x 2 : ℤ) - 1 → ¬1 = (x 3 : ℤ) - 1) ∧
        (1 = (x 3 : ℤ) - 1 → ¬1 = (x 4 : ℤ) - 1) ∧
        (1 = (x 4 : ℤ) - 1 → ¬1 = (x 0 : ℤ) - 1)).card = 5 from
    of_decide_eq_true rfl]
  norm_num [ENNReal.mul_inv]

private theorem binary_conditional_ratio :
    ((5 : ℝ≥0∞) / 16)⁻¹ * (5 / 32) = 1 / 2 := by
  rw [← ENNReal.div_eq_inv_mul]
  rw [show (5 / 32 : ℝ≥0∞) = ((5 / 32 : ℝ≥0) : ℝ≥0∞) by
      exact (ENNReal.coe_div (by norm_num)).symm,
    show (5 / 16 : ℝ≥0∞) = ((5 / 16 : ℝ≥0) : ℝ≥0∞) by
      exact (ENNReal.coe_div (by norm_num)).symm]
  rw [← ENNReal.coe_div (by norm_num : (5 / 16 : ℝ≥0) ≠ 0)]
  norm_num

private def fullBinaryFive : PlaneTree := PlaneTree.node [fork, PlaneTree.leaf]

private theorem fullBinaryFive_spec : fullBinaryFive.size = 5 ∧
    ∀ j, PlaneTree.treeACount (binaryMarks j) fullBinaryFive = ![5, 2] j := by
  constructor
  · norm_num [fullBinaryFive, fork, PlaneTree.size, PlaneTree.leaf]
  · intro j
    fin_cases j <;>
      norm_num [fullBinaryFive, fork, binaryMarks, PlaneTree.treeACount,
        PlaneTree.degrees, PlaneTree.leaf]

private theorem binary_cell_ne_zero :
    bienaymeLaw fairBinary (jointMarkedSizeEvent 5 2 binaryMarks ![5, 2]) ≠ 0 := by
  apply (bienaymeLaw_jointMarkedSizeEvent_ne_zero_iff fairBinary 5 2 binaryMarks ![5, 2]).mpr
  refine ⟨fullBinaryFive, fullBinaryFive_spec.1, fullBinaryFive_spec.2, ?_⟩
  norm_num [PlaneTree.weight, fullBinaryFive, fork, PlaneTree.degrees, PlaneTree.leaf,
    fairBinary]

example :
    (bienaymeLaw fairBinary)[|jointMarkedSizeEvent 5 2 binaryMarks ![5, 2]]
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | cyclicAdjacentOnes t.increments}) = 1 / 2 ∧
      (bienaymeLaw fairBinary)[|jointMarkedSizeEvent 5 2 binaryMarks ![5, 2]]
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | ¬cyclicAdjacentOnes t.increments}) =
          1 / 2 := by
  rw [cond_jointMarkedSizeEvent_bridge_of_rotation_invariant fairBinary binary_cell_ne_zero
    cyclicAdjacentOnes cyclicAdjacentOnes_rotate]
  rw [cond_jointMarkedSizeEvent_bridge_of_rotation_invariant fairBinary binary_cell_ne_zero
    (fun x => ¬cyclicAdjacentOnes x) (fun x i => not_congr (cyclicAdjacentOnes_rotate x i))]
  constructor <;>
    rw [ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, pi_binary_jointMass]
  · rw [pi_binary_adjacent]
    exact binary_conditional_ratio
  · rw [pi_binary_notAdjacent]
    exact binary_conditional_ratio


end BGWTest.JointMarkedConditioningNarrow
