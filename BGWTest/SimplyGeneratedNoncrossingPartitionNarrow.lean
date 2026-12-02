/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.SimplyGeneratedNoncrossingPartition
import BGW.StableTrees.Attraction.StableDomainTail
import Mathlib.Analysis.PSeries

/-!
# Simply generated noncrossing partition examples

Concrete sibling blocks, conditioned offspring laws and shifted walk sizes.
-/

namespace BGWTest.SimplyGeneratedNoncrossingPartitionNarrow

open BGW BGW.Combinatorics BGW.Laminations BGW.Looptrees BGW.Skorokhod BGW.StableTrees
open BGW.StableTrees.DiscreteForest BGW.Combinatorics.NonCrossingPartition
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

private def unary : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]

private def ternary : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]

private def twoBranches : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf], PlaneTree.node [PlaneTree.leaf]]

private def siblings (t : PlaneTree) {n : ℕ} (a b : Fin n) : Prop :=
  (t.vertices[a.val + 1]?).map List.dropLast =
    (t.vertices[b.val + 1]?).map List.dropLast

local instance (t : PlaneTree) {n : ℕ} (a b : Fin n) : Decidable (siblings t a b) := by
  unfold siblings
  infer_instance

private theorem mem_sibling {n : ℕ} (t : PlaneTree) (a b : Fin n) :
    b ∈ (siblingPartition t n).part a ↔ siblings t a b := by
  let : DecidableRel (Setoid.ker fun a : Fin n =>
      (t.vertices[a.val + 1]?).map List.dropLast).r := fun _ _ =>
    inferInstanceAs (Decidable (_ = _))
  exact Finpartition.mem_part_ofSetoid_iff_rel

private def successorSpec {n : ℕ} (t : PlaneTree) (a b : Fin n) : Prop :=
  siblings t a b ∧
    ((a < b ∧ ∀ c, siblings t a c → a < c → b ≤ c) ∨
      ((∀ c, siblings t a c → c ≤ a) ∧ ∀ c, siblings t a c → b ≤ c))

local instance {n : ℕ} (t : PlaneTree) (a b : Fin n) : Decidable (successorSpec t a b) := by
  unfold successorSpec
  infer_instance

private theorem successor_of_spec {n : ℕ} (t : PlaneTree) {a b : Fin n}
    (h : successorSpec t a b) : cyclicSuccessor ((siblingPartition t n).part a) a = b := by
  let C := (siblingPartition t n).part a
  have hb : b ∈ C := (mem_sibling t a b).mpr h.1
  rcases h.2 with ⟨hab, hmin⟩ | ⟨hmax, hmin⟩
  · have hb' : b ∈ C.filter (fun c => a < c) := Finset.mem_filter.mpr ⟨hb, hab⟩
    rw [cyclicSuccessor_of_exists_gt ⟨b, hb'⟩]
    refine (Finset.min'_eq_iff _ _ _).mpr ⟨hb', fun c hc => ?_⟩
    obtain ⟨hc, hac⟩ := Finset.mem_filter.mp hc
    exact hmin c ((mem_sibling t a c).mp hc) hac
  · have hno : ¬ (C.filter (fun c => a < c)).Nonempty := by
      rintro ⟨c, hc⟩
      obtain ⟨hc, hac⟩ := Finset.mem_filter.mp hc
      exact hac.not_ge (hmax c ((mem_sibling t a c).mp hc))
    rw [cyclicSuccessor_of_not_exists_gt ⟨b, hb⟩ hno]
    exact (Finset.min'_eq_iff _ _ _).mpr ⟨hb, fun c hc => hmin c ((mem_sibling t a c).mp hc)⟩

private def fixtureRelation {n : ℕ} (succ : Fin n → Fin n) : Set (unitInterval × unitInterval) :=
  range fun i => (labelTime i, labelTime (succ i))

private theorem finite_fixture {n : ℕ} (t : {t : PlaneTree // t.size = n + 1})
    (succ : Fin n → Fin n) (h : ∀ i, successorSpec t.val i (succ i)) :
    finiteCompacts (ofPlaneTree t) = codedCompactsOfRelation (fixtureRelation succ) := by
  change codedCompactsOfRelation (range (fun i : Fin n =>
    (labelTime i, labelTime (cyclicSuccessor ((siblingPartition t.val n).part i) i)))) = _
  unfold fixtureRelation
  congr 2
  funext i
  rw [successor_of_spec _ (h i)]

private def unaryTree : {t : PlaneTree // t.size = 2 + 1} := ⟨unary, by decide⟩
private def ternaryTree : {t : PlaneTree // t.size = 3 + 1} := ⟨ternary, by decide⟩
private def twoBranchesTree : {t : PlaneTree // t.size = 4 + 1} := ⟨twoBranches, by decide⟩
private def leafTree : {t : PlaneTree // t.size = 0 + 1} := ⟨PlaneTree.leaf, by decide⟩

private def ternarySucc (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

private def twoBranchesSucc (i : Fin 4) : Fin 4 :=
  if i = 0 then 2 else if i = 2 then 0 else i

example : finiteCompacts (ofPlaneTree unaryTree) =
    codedCompactsOfRelation (fixtureRelation (n := 2) id) :=
  finite_fixture unaryTree id (by decide)

example : finiteCompacts (ofPlaneTree ternaryTree) =
    codedCompactsOfRelation (fixtureRelation ternarySucc) :=
  finite_fixture ternaryTree ternarySucc (by decide)

example : finiteCompacts (ofPlaneTree twoBranchesTree) =
    codedCompactsOfRelation (fixtureRelation twoBranchesSucc) :=
  finite_fixture twoBranchesTree twoBranchesSucc (by decide)

example : (finiteCompacts (ofPlaneTree leafTree) : Set ClosedDisk) = {boundaryPoint 0} :=
  finiteCompacts_zero _

example :
    ¬chord (labelTime (0 : Fin 2)) (labelTime (1 : Fin 2)) ⊆
      (finiteCompacts (ofPlaneTree unaryTree) : Set ClosedDisk) := by
  let z : ClosedDisk := ⟨0, by simp⟩
  have hfirst : (boundaryPoint (labelTime (0 : Fin 2)) : ℂ) = -1 := by
    have htime : (labelTime (0 : Fin 2) : ℝ) = 1 / 2 := by norm_num [labelTime]
    change Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((labelTime (0 : Fin 2) : ℝ) : ℂ)) = -1
    rw [htime, show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
      -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hlast : labelTime (1 : Fin 2) = 1 := by
    apply Subtype.ext
    norm_num [labelTime]
  have hlast' : (boundaryPoint (labelTime (1 : Fin 2)) : ℂ) = 1 := by
    rw [hlast, ← boundaryPoint_zero_eq_one]
    norm_num [boundaryPoint]
  have hdiam : z ∈ chord (labelTime (0 : Fin 2)) (labelTime (1 : Fin 2)) := by
    change (0 : ℂ) ∈ segment ℝ _ _
    rw [hfirst, hlast']
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num [Complex.real_smul]⟩
  have hdiag (a : unitInterval) : z ∉ chord a a := by
    intro hz
    have he : (0 : ℂ) = boundaryPoint a := by simpa [z, chord] using hz
    have hn : ‖(boundaryPoint a : ℂ)‖ = 1 := by simp [boundaryPoint, Complex.norm_exp]
    rw [← he, norm_zero] at hn
    exact zero_ne_one hn
  intro h
  have hz := h hdiam
  rw [coe_finiteCompacts] at hz
  simp only [codedSet, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with hz | ⟨p, ⟨i, rfl⟩, hz⟩
  · exact hdiag 0 hz
  · have hs : ∀ i : Fin 2, successorSpec unary i i := by decide
    change z ∈ chord (labelTime i)
      (labelTime (cyclicSuccessor ((siblingPartition unary 2).part i) i)) at hz
    rw [successor_of_spec unary (hs i)] at hz
    exact hdiag (labelTime i) hz

private theorem apply_coder_bridge {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) :
    finiteCompacts (ofPlaneTree t) = lukasiewiczCompacts t.val.increments := by
  simpa only [equivPlaneTree_ofPlaneTree] using
    finiteCompacts_eq_lukasiewiczCompacts_equivPlaneTree (ofPlaneTree t)

example : finiteCompacts (ofPlaneTree unaryTree) = lukasiewiczCompacts [0, 0, -1] := by
  exact apply_coder_bridge unaryTree

example : finiteCompacts (ofPlaneTree ternaryTree) = lukasiewiczCompacts [2, -1, -1, -1] := by
  exact apply_coder_bridge ternaryTree

example : finiteCompacts (ofPlaneTree twoBranchesTree) =
    lukasiewiczCompacts [1, 0, -1, 0, -1] := by
  exact apply_coder_bridge twoBranchesTree

example : finiteCompacts (ofPlaneTree leafTree) = lukasiewiczCompacts [-1] := by
  exact apply_coder_bridge leafTree

private def fourAtoms (a b c d : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  if k = 0 then a else if k = 1 then b else if k = 2 then c else if k = 3 then d else 0

private def fourLaw (a b c d : ℝ≥0) (h : a + b + c + d = 1) : PMF ℕ :=
  PMF.ofFinset (fun k => (fourAtoms a b c d k : ℝ≥0∞)) {0, 1, 2, 3} (by
    rw [← ENNReal.ofNNReal_finsetSum]
    exact_mod_cast (show ∑ k ∈ ({0, 1, 2, 3} : Finset ℕ), fourAtoms a b c d k = 1 by
      simpa [fourAtoms, ← add_assoc] using h)) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [fourAtoms, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2])

private theorem fourLaw_critical {a b c d : ℝ≥0} (hm : a + b + c + d = 1)
    (hc : b + 2 * c + 3 * d = 1) : IsCritical (fourLaw a b c d hm) := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * fourLaw a b c d hm k = 1
  rw [tsum_eq_sum (s := ({0, 1, 2, 3} : Finset ℕ))]
  · have hcast := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hc
    simpa [fourLaw, PMF.ofFinset_apply, fourAtoms, ← add_assoc] using hcast
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [fourLaw, fourAtoms, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

private def pairLaw : PMF ℕ := fourLaw (1 / 4) (1 / 2) (1 / 4) 0 (by norm_num)
private def sparseLaw : PMF ℕ := fourLaw (1 / 2) (1 / 4) 0 (1 / 4) (by norm_num)
private def binaryLaw : PMF ℕ := fourLaw (1 / 2) 0 (1 / 2) 0 (by norm_num)

example : IsCritical pairLaw :=
  fourLaw_critical _ (by norm_num)

example : IsCritical sparseLaw :=
  fourLaw_critical _ (by norm_num)

private theorem pair_atoms :
    pairLaw 0 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      pairLaw 1 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧ pairLaw 2 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  norm_num [pairLaw, fourLaw, fourAtoms]

private theorem sparse_atoms :
    sparseLaw 0 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      sparseLaw 1 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧ sparseLaw 2 = 0 := by
  norm_num [sparseLaw, fourLaw, fourAtoms]

private theorem pair_leaf : pairLaw 0 ≠ 0 := by
  rw [pair_atoms.1]
  positivity

private theorem sparse_leaf : sparseLaw 0 ≠ 0 := by
  rw [sparse_atoms.1]
  positivity

private def discreteTwo : NonCrossingPartition 2 := ⟨⊥, by
  intro B hB C hC a b c d hab hbc hcd ha hc hb hd
  rw [Finpartition.parts_bot] at hB hC
  simp only [Finset.mem_map] at hB hC
  obtain ⟨x, hx, rfl⟩ := hB
  obtain ⟨y, hy, rfl⟩ := hC
  simp_all
  omega⟩

private def indiscreteTwo : NonCrossingPartition 2 :=
  ⟨Finpartition.indiscrete (by simp [Finset.ext_iff]), by
    intro B hB C hC a b c d hab hbc hcd ha hc hb hd
    rw [Finpartition.indiscrete_parts] at hB hC
    simp only [Finset.mem_singleton] at hB hC
    rw [hB, hC]⟩

private lemma discreteTwo_or_indiscreteTwo (P : NonCrossingPartition 2) :
    P = discreteTwo ∨ P = indiscreteTwo := by
  fin_cases P
  · exact Or.inl (by rfl)
  · exact Or.inr (by rfl)

private lemma blockWeight_discreteTwo (w : ℕ → ℝ≥0) :
    blockWeight w discreteTwo = w 1 ^ 2 := by
  change (∏ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts, w B.card) = _
  rw [Finpartition.parts_bot]
  simp [Finset.univ_fin2, pow_two]

private lemma blockWeight_indiscreteTwo (w : ℕ → ℝ≥0) :
    blockWeight w indiscreteTwo = w 2 := by
  change (∏ B ∈ (Finpartition.indiscrete (by simp [Finset.ext_iff] :
    (Finset.univ : Finset (Fin 2)) ≠ ∅)).parts, w B.card) = _
  rw [Finpartition.indiscrete_parts]
  simp


private def binaryTree : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

example :
    blockWeight (offspringBlockWeights pairLaw) discreteTwo /
        blockWeight (offspringBlockWeights pairLaw) indiscreteTwo = 4 ∧
      blockWeight (fun k => (pairLaw k).toNNReal) discreteTwo /
        blockWeight (fun k => (pairLaw k).toNNReal) indiscreteTwo = 1 ∧
      (PlaneTree.weight pairLaw unary).toReal /
        (PlaneTree.weight pairLaw binaryTree).toReal = 4 := by
  rw [blockWeight_discreteTwo, blockWeight_indiscreteTwo, blockWeight_discreteTwo,
    blockWeight_indiscreteTwo]
  simp only [offspringBlockWeights, pair_atoms.1, pair_atoms.2.1, pair_atoms.2.2,
    ENNReal.toNNReal_coe]
  norm_num [pair_atoms.1, pair_atoms.2.1, pair_atoms.2.2,
    unary, binaryTree, PlaneTree.weight_node, PlaneTree.weight_leaf, ENNReal.toReal_mul]

example : withUnitLeaf (offspringBlockWeights pairLaw) 1 = 2 := by
  rw [withUnitLeaf_offspringBlockWeights_of_pos pairLaw (by decide : 0 < 1)]
  simp only [offspringBlockWeights, pair_atoms.1, pair_atoms.2.1, ENNReal.toNNReal_coe]
  norm_num

example : pairLaw 2 = pairLaw 0 * (withUnitLeaf (offspringBlockWeights pairLaw) 2 : ℝ≥0∞) :=
  coe_pmf_eq_mul_withUnitLeaf_offspringBlockWeights pairLaw pair_leaf 2

private theorem pair_partition_pos : 0 < partitionFunction (offspringBlockWeights pairLaw) 2 := by
  rw [partitionFunction_two]
  simp only [offspringBlockWeights, pair_atoms.1, pair_atoms.2.1, pair_atoms.2.2,
    ENNReal.toNNReal_coe]
  norm_num

private theorem sparse_partition_pos :
    0 < partitionFunction (offspringBlockWeights sparseLaw) 2 := by
  rw [partitionFunction_two]
  simp only [offspringBlockWeights, sparse_atoms.1, sparse_atoms.2.1, sparse_atoms.2.2,
    ENNReal.toNNReal_coe, ENNReal.toNNReal_zero]
  norm_num

private theorem admissible_of_weight {μ : PMF ℕ} (t : PlaneTree)
    (hw : PlaneTree.weight μ t ≠ 0) : Admissible μ t.size := by
  unfold Admissible
  apply (LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff μ.toMeasure t.size).mpr
  exact ⟨t, rfl, by simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hw⟩

private theorem pair_admissible : Admissible pairLaw (2 + 1) := by
  change Admissible pairLaw unary.size
  apply admissible_of_weight
  simp only [unary, PlaneTree.weight_node, List.length_singleton, List.map_singleton,
    List.prod_singleton, PlaneTree.weight_leaf, mul_ne_zero_iff]
  exact ⟨by rw [pair_atoms.2.1]; positivity, by rw [pair_atoms.2.1]; positivity, pair_leaf⟩

private theorem sparse_admissible : Admissible sparseLaw (2 + 1) := by
  change Admissible sparseLaw unary.size
  apply admissible_of_weight
  simp only [unary, PlaneTree.weight_node, List.length_singleton, List.map_singleton,
    List.prod_singleton, PlaneTree.weight_leaf, mul_ne_zero_iff]
  exact ⟨by rw [sparse_atoms.2.1]; positivity, by rw [sparse_atoms.2.1]; positivity, sparse_leaf⟩

example : 0 < partitionFunction (offspringBlockWeights pairLaw) 2 ↔ Admissible pairLaw (2 + 1) :=
  ⟨fun _ => pair_admissible, fun _ => pair_partition_pos⟩

example : 0 < partitionFunction (offspringBlockWeights sparseLaw) 2 ↔
    Admissible sparseLaw (2 + 1) :=
  ⟨fun _ => sparse_admissible, fun _ => sparse_partition_pos⟩

example :
    ((simplyGeneratedPMF (offspringBlockWeights pairLaw) 2 pair_partition_pos).map
      (fun P => (equivPlaneTree 2 P).val.toLocallyFinite)).toMeasure =
      (LocallyFinite.bienaymeLaw pairLaw.toMeasure)[|LocallyFinite.sizeEvent 3] :=
  toMeasure_map_simplyGeneratedPMF_offspringBlockWeights pairLaw 2 pair_leaf pair_partition_pos

private def scale (n : ℕ) : ℝ := if n = 3 then 2 else 1

example : scale 2 = 1 ∧ scale 3 = 2 := ⟨rfl, rfl⟩

example :
    ((simplyGeneratedPMF (offspringBlockWeights pairLaw) 2 pair_partition_pos).map
      (fun P => stepPath (equivPlaneTree 2 P).val.increments (scale 3))).toMeasure =
      (DiscreteBridge.exactWalkLaw pairLaw scale 3 pair_admissible : Measure (D 1 ℝ)) :=
  map_stepPath_simplyGeneratedPMF_offspringBlockWeights pairLaw scale 2 pair_leaf pair_admissible

example :
    stepPath (equivPlaneTree 2 (ofPlaneTree unaryTree)).val.increments (scale (2 + 1)) 1 =
      (-1 / 2 : ℝ) := by
  rw [equivPlaneTree_ofPlaneTree]
  change ((([0, 0, -1] : List ℤ).take ⌊(3 : ℝ) * (1 : unitInterval)⌋₊).sum : ℝ) / 2 = _
  norm_num

private theorem unary_partition : ofPlaneTree unaryTree = discreteTwo := by
  rcases discreteTwo_or_indiscreteTwo (ofPlaneTree unaryTree) with h | h
  · exact h
  · have hm : (1 : Fin 2) ∈ (siblingPartition unary 2).part 0 := by
      change (1 : Fin 2) ∈ (ofPlaneTree unaryTree).val.part 0
      rw [h]
      have hp : (Finset.univ : Finset (Fin 2)) ∈ indiscreteTwo.val.parts := by
        simp [indiscreteTwo]
      have he := indiscreteTwo.val.part_eq_of_mem hp (Finset.mem_univ (0 : Fin 2))
      exact (congrArg (fun S : Finset (Fin 2) => (1 : Fin 2) ∈ S) he).mpr (Finset.mem_univ _)
    exact (by decide : ¬siblings unary (0 : Fin 2) 1) ((mem_sibling _ _ _).mp hm) |>.elim

private theorem sparse_partition_concentrates :
    (simplyGeneratedNoncrossingPartitionLaw sparseLaw 2 sparse_partition_pos :
      Measure (NonemptyCompacts ClosedDisk)) {finiteCompacts (ofPlaneTree unaryTree)} = 1 := by
  let : MeasurableSpace (NonCrossingPartition 2) := ⊤
  let p := simplyGeneratedPMF (offspringBlockWeights sparseLaw) 2 sparse_partition_pos
  let C := finiteCompacts (ofPlaneTree unaryTree)
  have hzero : p indiscreteTwo = 0 := by
    change BGW.Probability.weightedFinitePMFNNReal _ _ _ = _
    unfold BGW.Probability.weightedFinitePMFNNReal
    rw [BGW.Probability.weightedFinitePMF_apply, blockWeight_indiscreteTwo]
    simp [offspringBlockWeights, sparse_atoms.2.2]
  change (p.map finiteCompacts).toMeasure {C} = 1
  rw [← PMF.toMeasure_map _ _ measurable_from_top, Measure.map_apply measurable_from_top
    (measurableSet_singleton _)]
  apply (PMF.toMeasure_apply_eq_one_iff _ (measurable_from_top (measurableSet_singleton C))).mpr
  intro P hP
  rcases discreteTwo_or_indiscreteTwo P with rfl | rfl
  · rw [← unary_partition]
    rfl
  · exact ((PMF.mem_support_iff _ _).mp hP hzero).elim

example :
    (simplyGeneratedNoncrossingPartitionLaw sparseLaw 2 sparse_partition_pos :
      Measure (NonemptyCompacts ClosedDisk)) {finiteCompacts (ofPlaneTree unaryTree)} = 1 :=
  sparse_partition_concentrates

example :
    letI : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
    ((exactPlaneTreeLaw sparseLaw 3 : Measure PlaneTree).map
      (fun t => lukasiewiczCompacts t.increments))
      {finiteCompacts (ofPlaneTree unaryTree)} = 1 := by
  let : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
  rw [← simplyGeneratedNoncrossingPartitionLaw_eq_map_lukasiewiczCompacts sparseLaw 2
    sparse_leaf sparse_admissible]
  exact sparse_partition_concentrates

private def unaryOnly : PMF ℕ := PMF.pure 1

private theorem unaryOnly_Z_zero :
    partitionFunction (offspringBlockWeights unaryOnly) 0 = 1 := partitionFunction_zero _

private theorem unaryOnly_size_one_mass :
    LocallyFinite.bienaymeLaw unaryOnly.toMeasure (LocallyFinite.sizeEvent 1) = 0 := by
  by_contra hn
  obtain ⟨t, hsize, hweight⟩ :=
    (LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff unaryOnly.toMeasure 1).mp hn
  have ht : t = PlaneTree.leaf := by
    cases t with
    | node ts =>
      cases ts with
      | nil => rfl
      | cons t ts =>
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at hsize
        have := t.size_pos
        omega
  apply hweight
  rw [ht, PlaneTree.weight_leaf, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [unaryOnly, PMF.pure_apply]

example : unaryOnly 0 = 0 := by simp [unaryOnly, PMF.pure_apply]

example :
    ∃ hp : 0 < partitionFunction (offspringBlockWeights unaryOnly) 0,
      (simplyGeneratedNoncrossingPartitionLaw unaryOnly 0 hp :
          Measure (NonemptyCompacts ClosedDisk))
          {finiteCompacts (ofPlaneTree leafTree)} = 1 ∧
        LocallyFinite.bienaymeLaw unaryOnly.toMeasure (LocallyFinite.sizeEvent 1) = 0 := by
  have hp : 0 < partitionFunction (offspringBlockWeights unaryOnly) 0 := by
    rw [unaryOnly_Z_zero]
    exact zero_lt_one
  refine ⟨hp, ?_, unaryOnly_size_one_mass⟩
  apply (PMF.toMeasure_apply_eq_one_iff _ (measurableSet_singleton _)).mpr
  intro K hK
  rw [Set.mem_singleton_iff]
  obtain ⟨P, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hK
  apply NonemptyCompacts.ext
  rw [finiteCompacts_zero, finiteCompacts_zero]

private theorem binary_leaf : binaryLaw 0 ≠ 0 := by
  norm_num [binaryLaw, fourLaw, fourAtoms]

example : partitionFunction (offspringBlockWeights binaryLaw) 1 = 0 ∧
    ¬Admissible binaryLaw 2 := by
  have hz : partitionFunction (offspringBlockWeights binaryLaw) 1 = 0 := by
    rw [partitionFunction_one]
    norm_num [offspringBlockWeights, binaryLaw, fourLaw, fourAtoms]
  exact ⟨hz, fun h => (partitionFunction_offspringBlockWeights_pos binaryLaw 1 binary_leaf h).ne'
    hz⟩

private def binaryComb : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [PlaneTree.leaf, binaryComb k]

private theorem binaryComb_size (k : ℕ) : (binaryComb k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [binaryComb, ih]
    omega

private theorem binaryComb_weight (k : ℕ) : PlaneTree.weight binaryLaw (binaryComb k) ≠ 0 := by
  have h2 : binaryLaw 2 ≠ 0 := by norm_num [binaryLaw, fourLaw, fourAtoms]
  induction k with
  | zero => simpa [binaryComb, PlaneTree.weight_leaf] using binary_leaf
  | succ k ih => simp [binaryComb, PlaneTree.weight_node, PlaneTree.weight_leaf,
      binary_leaf, h2, ih]

private theorem binaryAdmissible (k : ℕ) : Admissible binaryLaw (2 * k + 1) := by
  rw [← binaryComb_size]
  exact admissible_of_weight _ (binaryComb_weight k)

private theorem binary_critical : IsCritical binaryLaw :=
  fourLaw_critical _ (by norm_num)

private theorem binary_nondegenerate : binaryLaw 1 ≠ 1 := by
  norm_num [binaryLaw, fourLaw, fourAtoms]

private theorem binary_memLp : MemLp (fun k : ℕ => (k : ℝ)) 2 binaryLaw.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := binaryLaw)] with k hk
  have hle : k ≤ 2 := by
    by_contra! h
    apply hk
    simp [binaryLaw, fourLaw, fourAtoms, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega]
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  exact_mod_cast hle

example :
    Tendsto (fun k => simplyGeneratedNoncrossingPartitionLaw binaryLaw (2 * k)
      (partitionFunction_offspringBlockWeights_pos binaryLaw (2 * k) binary_leaf
        (binaryAdmissible k))) atTop (𝓝 brownianTriangulationLaw) := by
  have hB := Scalar.stableDomain_of_finiteVariance binary_critical binary_nondegenerate binary_memLp
  have hq : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k; omega) tendsto_id
  exact tendsto_simplyGeneratedNoncrossingPartitionLaw_brownian hB hq binaryAdmissible

/-! ### An offspring law with tail exponent `3 / 2` -/

private def powerTail (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((j + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))

private theorem powerTail_pos (j : ℕ) : 0 < powerTail j :=
  ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

private theorem powerTail_antitone : Antitone powerTail := by
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
    (by norm_num)

private theorem powerTail_tsum_finite (j : ℕ) : ∑' n, powerTail (n + j) ≠ ∞ := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [powerTail, Nat.add_assoc] using
    ((summable_nat_add_iff (j + 2)).mpr hs).tsum_ofReal_ne_top

private def powerAtom (j : ℕ) : ℝ≥0∞ := powerTail j - powerTail (j + 1)

private theorem powerAtom_tsum (j : ℕ) : ∑' n, powerAtom (n + j) = powerTail j := by
  have hf : (∑' n, powerTail (n + j + 1)) ≠ ∞ := by
    simpa only [Nat.add_assoc] using powerTail_tsum_finite (j + 1)
  have he : (∑' n, powerTail (n + j)) =
      powerTail j + ∑' n, powerTail (n + j + 1) := by
    simpa only [Nat.zero_add, Nat.add_right_comm] using
      tsum_eq_zero_add' (f := fun n => powerTail (n + j)) ENNReal.summable
  unfold powerAtom
  rw [ENNReal.tsum_sub hf (fun n => powerTail_antitone (Nat.le_succ (n + j)))]
  exact (ENNReal.eq_sub_of_add_eq hf he.symm).symm

private theorem tsum_after (f : ℕ → ℝ≥0∞) (j : ℕ) :
    (∑' n, (Ici j).indicator f n) = ∑' n, f (n + j) := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := (Ici j).indicator f) (k := j)]
  have hsum : ∑ n ∈ Finset.range j, (Ici j).indicator f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact Set.indicator_of_notMem ((Nat.not_le_of_lt (Finset.mem_range.mp hn))) _
  rw [hsum, zero_add]
  apply tsum_congr
  intro n
  exact Set.indicator_of_mem (by simp) _

private def tailMoment : ℝ≥0∞ := ∑' n, ((n + 2 : ℕ) : ℝ≥0∞) * powerAtom n

private theorem tailMoment_eq : tailMoment = powerTail 0 + ∑' i, powerTail i := by
  have hrow (n : ℕ) :
      ((n + 2 : ℕ) : ℝ≥0∞) * powerAtom n =
        powerAtom n + ∑' i, (Ici i).indicator powerAtom n := by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · have hEq : ∀ i ∈ Finset.range (n + 1), (Ici i).indicator powerAtom n = powerAtom n := by
        intro i hi
        exact Set.indicator_of_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _
      rw [Finset.sum_congr rfl hEq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show (n + 2 : ℕ) = (n + 1) + 1 by rfl, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_comm _ _
    · intro i hi
      apply Set.indicator_of_notMem
      change ¬i ≤ n
      simp only [Finset.mem_range] at hi
      omega
  unfold tailMoment
  simp_rw [hrow]
  rw [ENNReal.tsum_add, ENNReal.tsum_comm]
  simp_rw [tsum_after, powerAtom_tsum]
  rw [show (∑' i, powerAtom i) = powerTail 0 by simpa only [Nat.add_zero] using powerAtom_tsum 0]

private theorem tailMoment_ne_top : tailMoment ≠ ∞ := by
  have hh : (∑' j, powerTail j) ≠ ∞ := by
    simpa only [Nat.add_zero] using powerTail_tsum_finite 0
  rw [tailMoment_eq]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hh⟩

private theorem tailMom_gt : powerTail 0 < tailMoment := by
  rw [tailMoment_eq]
  apply ENNReal.lt_add_right ENNReal.ofReal_ne_top
  exact ((powerTail_pos 0).trans_le (ENNReal.le_tsum 0)).ne'

-- The positive-degree tail contributes half the mean. The atom at one contributes the rest,
-- and the atom at zero accounts for the remaining mass.
private def tailScale : ℝ≥0∞ := (1 / 2) / tailMoment

private theorem tailScale_pos : 0 < tailScale :=
  ENNReal.div_pos (by simp) tailMoment_ne_top

private theorem tailScale_ne_top : tailScale ≠ ∞ :=
  ENNReal.div_ne_top (by norm_num) ((powerTail_pos 0).trans tailMom_gt).ne'

private theorem tailScale_mul_moment : tailScale * tailMoment = 1 / 2 :=
  ENNReal.div_mul_cancel ((powerTail_pos 0).trans tailMom_gt).ne' tailMoment_ne_top

private theorem tailScale_atom_lt_half : tailScale * powerTail 0 < 1 / 2 := by
  rw [← tailScale_mul_moment]
  exact ENNReal.mul_lt_mul_right tailScale_pos.ne' tailScale_ne_top tailMom_gt

private def stableAtoms : ℕ → ℝ≥0∞
  | 0 => 1 / 2 - tailScale * powerTail 0
  | 1 => 1 / 2
  | j + 2 => tailScale * powerAtom j

private theorem stableAtoms_tsum : ∑' j, stableAtoms j = 1 := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := stableAtoms) (k := 2)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, stableAtoms,
    ENNReal.tsum_mul_left]
  rw [show (∑' i, powerAtom i) = powerTail 0 by simpa using powerAtom_tsum 0,
    add_right_comm, tsub_add_cancel_of_le tailScale_atom_lt_half.le]
  simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))

private def stableLaw : PMF ℕ :=
  ⟨stableAtoms, stableAtoms_tsum ▸ (ENNReal.summable (f := stableAtoms)).hasSum⟩

private theorem stable_leaf : stableLaw 0 ≠ 0 :=
  (tsub_pos_of_lt tailScale_atom_lt_half).ne'

private theorem stable_unary : stableLaw 1 ≠ 0 := by
  change (1 / 2 : ℝ≥0∞) ≠ 0
  norm_num

private theorem stable_nondegenerate : stableLaw 1 ≠ 1 := by
  change (1 / 2 : ℝ≥0∞) ≠ 1
  norm_num

private theorem stable_critical : IsCritical stableLaw := by
  change ∑' j : ℕ, (j : ℝ≥0∞) * stableAtoms j = 1
  rw [← ENNReal.summable.sum_add_tsum_nat_add'
    (f := fun j : ℕ => (j : ℝ≥0∞) * stableAtoms j) (k := 2)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, stableAtoms]
  simp_rw [mul_left_comm _ tailScale, ENNReal.tsum_mul_left]
  rw [← tailMoment, tailScale_mul_moment]
  simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))

private theorem stable_tail (j : ℕ) :
    stableLaw.toMeasure (Ici (j + 2)) = tailScale * powerTail j := by
  rw [PMF.toMeasure_apply _ (measurableSet_Ici), tsum_after]
  calc
    (∑' n : ℕ, stableLaw (n + (j + 2))) =
        ∑' n : ℕ, tailScale * powerAtom (n + j) := by
      apply tsum_congr
      intro n
      rw [← Nat.add_assoc]
      rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, powerAtom_tsum]

private def stableSlowFactor (x : ℝ) : ℝ :=
  if x = 1 then (stableLaw.toMeasure (Ici 1)).toReal else tailScale.toReal

private theorem stableSlowFactor_slowlyVarying :
    BGW.Analysis.RegularVariation.SlowlyVarying stableSlowFactor := by
  intro a ha
  have ht : Tendsto (fun x : ℝ => a * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually_gt_atTop 1] with x hx hax
  simp [stableSlowFactor, hx.ne', hax.ne',
    (ENNReal.toReal_pos tailScale_pos.ne' tailScale_ne_top).ne']

private theorem stable_attraction : ∃ B, StableDomain stableLaw (3 / 2) B := by
  apply Attraction.exists_stableDomain_of_tail stable_critical stable_nondegenerate
    (by norm_num) (L := stableSlowFactor)
  · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  · intro x _
    unfold stableSlowFactor
    split
    · exact ENNReal.toReal_nonneg
    · exact ENNReal.toReal_nonneg
  · exact stableSlowFactor_slowlyVarying
  · intro j hj
    by_cases h : j = 1
    · subst j
      simp [stableSlowFactor]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, by omega⟩
    subst j
    have hh : ((m + 2 : ℕ) : ℝ) ≠ 1 := by exact_mod_cast (show m + 2 ≠ 1 by omega)
    rw [stable_tail, ENNReal.toReal_mul, stableSlowFactor, ite_eq_right hh, powerTail,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _), mul_comm]

private def unaryChain : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [unaryChain k]

private theorem unaryChain_size (k : ℕ) : (unaryChain k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [unaryChain, ih, add_comm]

private theorem unaryChain_weight (k : ℕ) : PlaneTree.weight stableLaw (unaryChain k) ≠ 0 := by
  induction k with
  | zero => simpa [unaryChain, PlaneTree.weight_leaf] using stable_leaf
  | succ k ih => simp [unaryChain, PlaneTree.weight_node, stable_unary, ih]

private theorem stableAdmissible (k : ℕ) : Admissible stableLaw (k + 1) := by
  rw [← unaryChain_size]
  exact admissible_of_weight _ (unaryChain_weight k)

example :
    Tendsto (fun k => simplyGeneratedNoncrossingPartitionLaw stableLaw k
      (partitionFunction_offspringBlockWeights_pos stableLaw k stable_leaf
        (stableAdmissible k))) atTop (𝓝 (stableLaminationLaw (3 / 2))) := by
  obtain ⟨B, hB⟩ := stable_attraction
  exact tendsto_simplyGeneratedNoncrossingPartitionLaw_stable hB (by norm_num)
    (q := id) tendsto_id stableAdmissible

end

end BGWTest.SimplyGeneratedNoncrossingPartitionNarrow
