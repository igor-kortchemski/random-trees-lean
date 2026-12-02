/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkVervaat
import BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
import BGW.StableTrees.LeafConditioning.LeafLimits.VervaatLaw

/-! Numerical checks for arbitrary-mark bridge paths. -/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter BGW BGW.LocallyFinite
open BGW.StableTrees BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open scoped ENNReal NNReal BigOperators Topology

noncomputable section
attribute [local instance] Classical.propDecidable
private noncomputable def acceptanceBinaryPMF : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2) (1 / 2)) (by
    norm_num [ENNReal.mul_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).map
    (fun b => cond b 2 0)

/-- A walk with offspring prefix `[0,0,2]`, followed by zeros. -/
private def acceptanceWalk : ℕ → ℕ :=
  fun i => if i = 2 then 2 else 0


/-- Fair offspring on degrees zero and two, as a point-mass formula. -/
private theorem acceptanceBinaryPMF_apply (j : ℕ) :
    acceptanceBinaryPMF j = if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
  cases j with
  | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
  | succ j =>
    cases j with
    | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
    | succ j =>
      cases j with
      | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
      | succ j => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

/-- Point masses under the fair binary measure. -/
private theorem acceptanceBinaryMeasure_apply (j : ℕ) :
    acceptanceBinaryPMF.toMeasure {j} =
      if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact acceptanceBinaryPMF_apply j

private theorem acceptance_inv_two_mul (a b : ℝ≥0∞) (ha : a ≠ 0) (ha' : a ≠ ⊤) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  ENNReal.mul_inv (Or.inl ha) (Or.inl ha')

private theorem acceptance_inv_four_prod : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
  calc
    (4 : ℝ≥0∞)⁻¹ = (2 * 2)⁻¹ := by norm_num
    _ = _ := acceptance_inv_two_mul 2 2 (by norm_num) (by norm_num)

private theorem acceptance_inv_eight_prod :
    (8 : ℝ≥0∞)⁻¹ = 2⁻¹ * (2⁻¹ * 2⁻¹) := by
  calc
    (8 : ℝ≥0∞)⁻¹ = (2 * (2 * 2))⁻¹ := by norm_num
    _ = 2⁻¹ * (2 * 2)⁻¹ :=
      acceptance_inv_two_mul 2 (2 * 2) (by norm_num) (by norm_num)
    _ = 2⁻¹ * (4 : ℝ≥0∞)⁻¹ := by norm_num
    _ = _ := by rw [acceptance_inv_four_prod]

private theorem acceptance_inv_sixteen_prod :
    (16 : ℝ≥0∞)⁻¹ = 2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹)) := by
  calc
    (16 : ℝ≥0∞)⁻¹ = (2 * (2 * (2 * 2)))⁻¹ := by norm_num
    _ = 2⁻¹ * (2 * (2 * 2))⁻¹ := acceptance_inv_two_mul 2 (2 * (2 * 2))
      (by norm_num) (by norm_num)
    _ = 2⁻¹ * (8 : ℝ≥0∞)⁻¹ := by norm_num
    _ = _ := by rw [acceptance_inv_eight_prod]

private theorem acceptance_inv_thirtytwo_prod :
    (32 : ℝ≥0∞)⁻¹ = 2⁻¹ * (2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹))) := by
  calc
    (32 : ℝ≥0∞)⁻¹ = (2 * (2 * (2 * (2 * 2))))⁻¹ := by norm_num
    _ = 2⁻¹ * (2 * (2 * (2 * 2)))⁻¹ := acceptance_inv_two_mul 2 (2 * (2 * (2 * 2)))
      (by norm_num) (by norm_num)
    _ = 2⁻¹ * (16 : ℝ≥0∞)⁻¹ := by norm_num
    _ = _ := by rw [acceptance_inv_sixteen_prod]

private theorem acceptance_two_mul_inv_eight : (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = 4⁻¹ := by
  have hc : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = 2 * (2⁻¹ * (2⁻¹ * 2⁻¹)) := by
      rw [acceptance_inv_eight_prod]
    _ = (2 * 2⁻¹) * (2⁻¹ * 2⁻¹) := by ring
    _ = 2⁻¹ * 2⁻¹ := by rw [hc, one_mul]
    _ = (4 : ℝ≥0∞)⁻¹ := acceptance_inv_four_prod.symm

private theorem acceptance_two_mul_inv_sixteen :
    (2 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ = 8⁻¹ := by
  have hc : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    (2 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ = 2 * (2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹))) := by
      rw [acceptance_inv_sixteen_prod]
    _ = (2 * 2⁻¹) * (2⁻¹ * (2⁻¹ * 2⁻¹)) := by ring
    _ = 2⁻¹ * (2⁻¹ * 2⁻¹) := by rw [hc, one_mul]
    _ = (8 : ℝ≥0∞)⁻¹ := acceptance_inv_eight_prod.symm

private theorem acceptance_two_mul_inv_thirtytwo :
    (2 : ℝ≥0∞) * (32 : ℝ≥0∞)⁻¹ = 16⁻¹ := by
  have hc : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    (2 : ℝ≥0∞) * (32 : ℝ≥0∞)⁻¹ =
        2 * (2⁻¹ * (2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹)))) := by
      rw [acceptance_inv_thirtytwo_prod]
    _ = (2 * 2⁻¹) * (2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹))) := by ring
    _ = 2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹)) := by rw [hc, one_mul]
    _ = (16 : ℝ≥0∞)⁻¹ := acceptance_inv_sixteen_prod.symm

private theorem acceptance_conditional_ratio : (8 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ = 2⁻¹ := by
  have hc : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    (8 : ℝ≥0∞) * (16 : ℝ≥0∞)⁻¹ =
        (2 * 2⁻¹) ^ 3 * 2⁻¹ := by rw [acceptance_inv_sixteen_prod]; ring
    _ = 2⁻¹ := by rw [hc]; ring

private theorem acceptance_inv_sixteen_eq_sum_products :
    2⁻¹ * (2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹))) +
      2⁻¹ * (2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹))) = (16 : ℝ≥0∞)⁻¹ := by
  rw [← acceptance_inv_thirtytwo_prod]
  calc
    (32 : ℝ≥0∞)⁻¹ + (32 : ℝ≥0∞)⁻¹ = 2 * (32 : ℝ≥0∞)⁻¹ := by ring
    _ = (16 : ℝ≥0∞)⁻¹ := acceptance_two_mul_inv_thirtytwo

/-- The three basic walk-word masses used below. -/
private theorem acceptance_walkWord_cherry :
    iidWalk acceptanceBinaryPMF {ω | walkWord ω 3 = [1, -1, -1]} = 1 / 8 := by
  change (Measure.infinitePi fun _ : ℕ => acceptanceBinaryPMF.toMeasure)
    {ω | walkWord ω [1, -1, -1].length = [1, -1, -1]} = 1 / 8
  rw [walkWord_atom]
  norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv]
  exact acceptance_inv_eight_prod.symm

private theorem acceptance_walkWord_left :
    iidWalk acceptanceBinaryPMF
      {ω | walkWord ω 5 = [1, 1, -1, -1, -1]} = 1 / 32 := by
  change (Measure.infinitePi fun _ : ℕ => acceptanceBinaryPMF.toMeasure)
    {ω | walkWord ω [1, 1, -1, -1, -1].length = [1, 1, -1, -1, -1]} = 1 / 32
  rw [walkWord_atom]
  norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv]
  exact acceptance_inv_thirtytwo_prod.symm

private theorem acceptance_walkWord_right :
    iidWalk acceptanceBinaryPMF
      {ω | walkWord ω 5 = [1, -1, 1, -1, -1]} = 1 / 32 := by
  change (Measure.infinitePi fun _ : ℕ => acceptanceBinaryPMF.toMeasure)
    {ω | walkWord ω [1, -1, 1, -1, -1].length = [1, -1, 1, -1, -1]} = 1 / 32
  rw [walkWord_atom]
  norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv]
  exact acceptance_inv_thirtytwo_prod.symm

private def acceptanceTreeOne : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private def acceptanceTreeLeft : PlaneTree :=
  PlaneTree.node [acceptanceTreeOne, PlaneTree.leaf]

private def acceptanceTreeRight : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, acceptanceTreeOne]

/-- Ordered full binary trees. -/
private inductive FullBinaryTree : PlaneTree → Prop
  | leaf : FullBinaryTree PlaneTree.leaf
  | node {a b : PlaneTree} : FullBinaryTree a → FullBinaryTree b →
      FullBinaryTree (PlaneTree.node [a, b])

/-- A tree of nonzero fair-binary weight is full binary. -/
private theorem fullBinaryTree_of_weight_ne_zero {t : PlaneTree}
    (hw : PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t ≠ 0) :
    FullBinaryTree t := by
  let p : ℕ → ℝ≥0∞ := fun d => acceptanceBinaryPMF.toMeasure {d}
  induction t with
  | node ts ih =>
    have hall := (PlaneTree.weight_ne_zero_iff p _).mp hw
    have hroot : p ts.length ≠ 0 := hall ts.length (by simp [PlaneTree.degrees_node])
    have hlen : ts.length = 0 ∨ ts.length = 2 := by
      by_cases h0 : ts.length = 0
      · exact Or.inl h0
      by_cases h2 : ts.length = 2
      · exact Or.inr h2
      exfalso
      apply hroot
      dsimp [p]
      simp [acceptanceBinaryMeasure_apply, h0, h2]
    have hchild (s : PlaneTree) (hs : s ∈ ts) : PlaneTree.weight p s ≠ 0 := by
      intro hz
      obtain ⟨d, hd, hpd⟩ := (PlaneTree.weight_eq_zero_iff p s).mp hz
      apply hall d
      · simp only [PlaneTree.degrees_node, List.mem_cons]
        exact Or.inr (List.mem_flatten.mpr
          ⟨s.degrees, List.mem_map.mpr ⟨s, hs, rfl⟩, hd⟩)
      · exact hpd
    rcases hlen with hlen | hlen
    · have hnil : ts = [] := List.length_eq_zero_iff.mp hlen
      subst ts
      exact FullBinaryTree.leaf
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
      exact FullBinaryTree.node
        (ih a (by simp) (hchild a (by simp)))
        (ih b (by simp) (hchild b (by simp)))

private theorem fullBinaryTree_count_node (a b : PlaneTree) :
    PlaneTree.treeACount {2} (PlaneTree.node [a, b]) =
      1 + PlaneTree.treeACount {2} a + PlaneTree.treeACount {2} b := by
  classical
  simp [PlaneTree.treeACount, PlaneTree.degrees_node, List.countP_append]
  omega

private theorem fullBinaryTree_eq_leaf_of_count_zero {t : PlaneTree}
    (hf : FullBinaryTree t) (hc : PlaneTree.treeACount {2} t = 0) :
    t = PlaneTree.leaf := by
  cases hf with
  | leaf => rfl
  | node ha hb =>
    rw [fullBinaryTree_count_node] at hc
    omega

private theorem fullBinaryTree_eq_one_of_count_one {t : PlaneTree}
    (hf : FullBinaryTree t) (hc : PlaneTree.treeACount {2} t = 1) :
    t = acceptanceTreeOne := by
  cases hf with
  | leaf => simp [PlaneTree.treeACount, PlaneTree.leaf] at hc
  | @node a b ha hb =>
    rw [fullBinaryTree_count_node] at hc
    have hca : PlaneTree.treeACount {2} a = 0 := by omega
    have hcb : PlaneTree.treeACount {2} b = 0 := by omega
    rw [fullBinaryTree_eq_leaf_of_count_zero ha hca,
      fullBinaryTree_eq_leaf_of_count_zero hb hcb]
    rfl

private theorem fullBinaryTree_eq_two_of_count_two {t : PlaneTree}
    (hf : FullBinaryTree t) (hc : PlaneTree.treeACount {2} t = 2) :
    t = acceptanceTreeLeft ∨ t = acceptanceTreeRight := by
  cases hf with
  | leaf => simp [PlaneTree.treeACount, PlaneTree.leaf] at hc
  | @node a b ha hb =>
    rw [fullBinaryTree_count_node] at hc
    have hab : (PlaneTree.treeACount {2} a = 0 ∧ PlaneTree.treeACount {2} b = 1) ∨
        (PlaneTree.treeACount {2} a = 1 ∧ PlaneTree.treeACount {2} b = 0) := by omega
    rcases hab with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · right
      rw [fullBinaryTree_eq_leaf_of_count_zero ha ha0,
        fullBinaryTree_eq_one_of_count_one hb hb1]
      rfl
    · left
      rw [fullBinaryTree_eq_one_of_count_one ha ha1,
        fullBinaryTree_eq_leaf_of_count_zero hb hb0]
      rfl

private theorem acceptance_zetaAEvent_eq_tsum (A : Set ℕ) (n : ℕ) :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent A n) =
      ∑' t : PlaneTree, if PlaneTree.treeACount A t = n then
        PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0 := by
  have h := congrArg (fun ν : Measure LocallyFinite.Tree => ν (zetaAEvent A n))
    (bienaymeLaw_restrict_finiteVertices acceptanceBinaryPMF.toMeasure)
  rw [Measure.restrict_apply (measurableSet_zetaAEvent A n),
    Set.inter_eq_left.mpr (by
      rintro T ⟨t, rfl, ht⟩
      exact t.finiteVertices_toLocallyFinite),
    Measure.sum_apply _ (measurableSet_zetaAEvent A n)] at h
  have hd (t : PlaneTree) :
      PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t *
          (Measure.dirac t.toLocallyFinite) (zetaAEvent A n) =
        if PlaneTree.treeACount A t = n then
          PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_zetaAEvent A n)]
    by_cases hc : PlaneTree.treeACount A t = n
    · have ht : t.toLocallyFinite ∈ zetaAEvent A n := ⟨t, rfl, hc⟩
      simp [Set.indicator_of_mem ht, hc]
    · have ht : t.toLocallyFinite ∉ zetaAEvent A n := by
        rintro ⟨u, hu, huc⟩
        have hut : u = t := PlaneTree.toLocallyFinite_injective hu
        subst u
        exact hc huc
      simp [Set.indicator_of_notMem ht, hc]
  simpa only [Measure.smul_apply, smul_eq_mul, hd] using h

private theorem acceptance_count_one :
    PlaneTree.treeACount {2} acceptanceTreeOne = 1 := by
  rw [acceptanceTreeOne, fullBinaryTree_count_node]
  norm_num [PlaneTree.treeACount, PlaneTree.leaf]

private theorem acceptance_count_left :
    PlaneTree.treeACount {2} acceptanceTreeLeft = 2 := by
  rw [acceptanceTreeLeft, fullBinaryTree_count_node, acceptance_count_one]
  norm_num [PlaneTree.treeACount, PlaneTree.leaf]

private theorem acceptance_count_right :
    PlaneTree.treeACount {2} acceptanceTreeRight = 2 := by
  rw [acceptanceTreeRight, fullBinaryTree_count_node, acceptance_count_one]
  norm_num [PlaneTree.treeACount, PlaneTree.leaf]

private theorem acceptance_tree_two_mark_one :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {2} 1) = 1 / 8 := by
  classical
  rw [acceptance_zetaAEvent_eq_tsum]
  calc
    (∑' t : PlaneTree, if PlaneTree.treeACount {2} t = 1 then
        PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0) =
        (if PlaneTree.treeACount {2} acceptanceTreeOne = 1 then
          PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) acceptanceTreeOne
          else 0) := by
      apply tsum_eq_single acceptanceTreeOne
      intro t hne
      by_cases hc : PlaneTree.treeACount {2} t = 1
      · rw [ite_eq_left hc]
        by_cases hw : PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = 0
        · exact hw
        · exact (hne (fullBinaryTree_eq_one_of_count_one
            (fullBinaryTree_of_weight_ne_zero hw) hc)).elim
      · rw [ite_eq_right hc]
    _ = 1 / 8 := by
      rw [acceptance_count_one]
      norm_num [acceptanceTreeOne, PlaneTree.weight, PlaneTree.degrees,
        acceptanceBinaryMeasure_apply, PlaneTree.leaf]
      exact acceptance_inv_eight_prod.symm

private theorem acceptance_tree_two_mark_two :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {2} 2) = 1 / 16 := by
  classical
  rw [acceptance_zetaAEvent_eq_tsum]
  calc
    (∑' t : PlaneTree, if PlaneTree.treeACount {2} t = 2 then
        PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0) =
        ∑ t ∈ {acceptanceTreeLeft, acceptanceTreeRight}, if PlaneTree.treeACount {2} t = 2 then
          PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0 := by
      apply tsum_eq_sum
      intro t ht
      by_cases hc : PlaneTree.treeACount {2} t = 2
      · rw [ite_eq_left hc]
        by_cases hw : PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = 0
        · exact hw
        · rcases fullBinaryTree_eq_two_of_count_two
            (fullBinaryTree_of_weight_ne_zero hw) hc with he | he
          · subst t
            simp at ht
          · subst t
            simp at ht
      · rw [ite_eq_right hc]
    _ = 1 / 16 := by
      have hleft : (if PlaneTree.treeACount {2} acceptanceTreeLeft = 2 then
          PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) acceptanceTreeLeft
          else 0) = (32 : ℝ≥0∞)⁻¹ := by
        rw [acceptance_count_left]
        norm_num [acceptanceTreeLeft, acceptanceTreeOne, PlaneTree.weight, PlaneTree.degrees,
          acceptanceBinaryMeasure_apply, PlaneTree.leaf]
        exact acceptance_inv_thirtytwo_prod.symm
      have hright : (if PlaneTree.treeACount {2} acceptanceTreeRight = 2 then
          PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) acceptanceTreeRight
          else 0) = (32 : ℝ≥0∞)⁻¹ := by
        rw [acceptance_count_right]
        norm_num [acceptanceTreeRight, acceptanceTreeOne, PlaneTree.weight, PlaneTree.degrees,
          acceptanceBinaryMeasure_apply, PlaneTree.leaf]
        exact acceptance_inv_thirtytwo_prod.symm
      have hne : acceptanceTreeLeft ≠ acceptanceTreeRight := by
        intro h
        have hi := congrArg PlaneTree.increments h
        norm_num [acceptanceTreeLeft, acceptanceTreeRight, acceptanceTreeOne,
          PlaneTree.leaf] at hi
      rw [Finset.sum_pair hne, hleft, hright, ← two_mul]
      simpa only [one_div] using acceptance_two_mul_inv_thirtytwo

private theorem fullBinaryTree_count_zero_node (a b : PlaneTree) :
    PlaneTree.treeACount {0} (PlaneTree.node [a, b]) =
      PlaneTree.treeACount {0} a + PlaneTree.treeACount {0} b := by
  classical
  simp [PlaneTree.treeACount, PlaneTree.degrees_node, List.countP_append]

private theorem fullBinaryTree_leaf_eq_internal_add_one {t : PlaneTree}
    (hf : FullBinaryTree t) :
    PlaneTree.treeACount {0} t = PlaneTree.treeACount {2} t + 1 := by
  induction hf with
  | leaf => norm_num [PlaneTree.treeACount, PlaneTree.leaf]
  | @node a b ha hb iha ihb =>
    rw [fullBinaryTree_count_zero_node, fullBinaryTree_count_node, iha, ihb]
    omega

private theorem acceptance_tree_leaf_two :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0} 2) = 1 / 8 := by
  calc
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0} 2) =
        bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {2} 1) := by
      rw [acceptance_zetaAEvent_eq_tsum, acceptance_zetaAEvent_eq_tsum]
      apply tsum_congr
      intro t
      by_cases hw : PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = 0
      · simp [hw]
      · have hr := fullBinaryTree_leaf_eq_internal_add_one
          (fullBinaryTree_of_weight_ne_zero hw)
        by_cases h2 : PlaneTree.treeACount {2} t = 1
        · have h0 : PlaneTree.treeACount {0} t = 2 := by omega
          simp [h0, h2]
        · have h0 : PlaneTree.treeACount {0} t ≠ 2 := by omega
          simp [h0, h2]
    _ = 1 / 8 := acceptance_tree_two_mark_one

private theorem acceptance_atom_two_mark_one :
    bienaymeLaw acceptanceBinaryPMF.toMeasure
      (treeWordAMarks {2} 1 [1, -1, -1]) = 1 / 8 := by
  rw [treeWordAMarks_prob, ite_eq_left ⟨by norm_num [IsTreeExcursion]; decide,
    by norm_num [BGW.wordACount]⟩]
  exact acceptance_walkWord_cherry

private theorem acceptance_atom_two_mark_two_left :
    bienaymeLaw acceptanceBinaryPMF.toMeasure
      (treeWordAMarks {2} 2 [1, 1, -1, -1, -1]) = 1 / 32 := by
  rw [treeWordAMarks_prob, ite_eq_left ⟨by norm_num [IsTreeExcursion]; decide,
    by norm_num [BGW.wordACount]⟩]
  exact acceptance_walkWord_left

private theorem acceptance_atom_two_mark_two_right :
    bienaymeLaw acceptanceBinaryPMF.toMeasure
      (treeWordAMarks {2} 2 [1, -1, 1, -1, -1]) = 1 / 32 := by
  rw [treeWordAMarks_prob, ite_eq_left ⟨by norm_num [IsTreeExcursion]; decide,
    by norm_num [BGW.wordACount]⟩]
  exact acceptance_walkWord_right

private theorem acceptance_atom_leaf_two :
    bienaymeLaw acceptanceBinaryPMF.toMeasure
      (treeWordAMarks {0} 2 [1, -1, -1]) = 1 / 8 := by
  rw [treeWordAMarks_prob, ite_eq_left ⟨by norm_num [IsTreeExcursion]; decide,
    by norm_num [BGW.wordACount]⟩]
  exact acceptance_walkWord_cherry

/-- The stopping-word and Vervaat-rotation hand check. -/
private theorem acceptance_ae_binary :
    ∀ᵐ ω ∂iidWalk acceptanceBinaryPMF, ∀ i, ω i = 0 ∨ ω i = 2 := by
  rw [ae_all_iff]
  intro i
  have hm : Measurable (fun ω : ℕ → ℕ => ω i) := measurable_pi_apply i
  apply (ae_map_iff hm.aemeasurable
    (MeasurableSet.of_discrete (s := {j : ℕ | j = 0 ∨ j = 2}))).mp
  change ∀ᵐ j ∂(Measure.infinitePi fun _ : ℕ => acceptanceBinaryPMF.toMeasure).map
    (fun ω => ω i), j = 0 ∨ j = 2
  rw [Measure.infinitePi_map_eval, ae_iff]
  apply (PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete)).2
  refine Set.disjoint_left.2 ?_
  intro j hj hbad
  change ¬ (j = 0 ∨ j = 2) at hbad
  exact (PMF.mem_support_iff _ _).mp hj
    (by simp [acceptanceBinaryPMF_apply, (not_or.mp hbad).1, (not_or.mp hbad).2])

/-- The two ways to express the endpoint in terms of the binary mark counts. -/
private theorem acceptance_walkSum_binary {ω : ℕ → ℕ}
    (hω : ∀ i, ω i = 0 ∨ ω i = 2) (k : ℕ) :
    walkSum ω k = 2 * (walkACount {2} ω k : ℤ) - k ∧
      walkSum ω k = (k : ℤ) - 2 * (walkACount {0} ω k : ℤ) := by
  induction k with
  | zero => simp [walkSum, walkACount]
  | succ k ih =>
    rcases hω k with h | h <;>
      simp only [walkSum, Finset.sum_range_succ, walkACount_succ, h,
        Set.mem_singleton_iff, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_succ,
        Nat.cast_zero, add_zero] at * <;> omega

/-- The first three mark counts, obtained by one application of the recurrence per step. -/
private theorem acceptance_walkACount_prefix (A : Set ℕ) (ω : ℕ → ℕ) :
    walkACount A ω 0 = 0 ∧
      walkACount A ω 1 = (if ω 0 ∈ A then 1 else 0) ∧
      walkACount A ω 2 =
        (if ω 0 ∈ A then 1 else 0) + (if ω 1 ∈ A then 1 else 0) ∧
      walkACount A ω 3 =
        (if ω 0 ∈ A then 1 else 0) + (if ω 1 ∈ A then 1 else 0) +
          (if ω 2 ∈ A then 1 else 0) := by
  have h0 : walkACount A ω 0 = 0 := by simp [walkACount]
  have h1 : walkACount A ω 1 = (if ω 0 ∈ A then 1 else 0) := by
    simpa only [h0, zero_add] using walkACount_succ A ω 0
  have h2 : walkACount A ω 2 =
      (if ω 0 ∈ A then 1 else 0) + (if ω 1 ∈ A then 1 else 0) := by
    simpa only [h1] using walkACount_succ A ω 1
  exact ⟨h0, h1, h2, by simpa only [h2] using walkACount_succ A ω 2⟩

/-- The endpoint and the first degree-two mark select a single cylinder on binary support. -/
private theorem acceptance_bridge_two_mark_one :
    iidWalk acceptanceBinaryPMF (bridgeAtAMark {2} 1) = 1 / 8 := by
  have he : bridgeAtAMark {2} 1 =ᵐ[iidWalk acceptanceBinaryPMF]
      {ω | walkWord ω 3 = [-1, -1, 1]} := by
    filter_upwards [acceptance_ae_binary] with ω hω
    apply propext
    change (∃ k, IsAMarkTime {2} 1 ω k ∧ walkSum ω k = -1) ↔
      walkWord ω 3 = [-1, -1, 1]
    have hword : walkWord ω 3 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1] := rfl
    rw [hword]
    obtain ⟨hc0, hc1, hc2, hc3⟩ := acceptance_walkACount_prefix {2} ω
    constructor
    · rintro ⟨k, hk, hs⟩
      have hcount := hk.1
      have hsum := (acceptance_walkSum_binary hω k).1
      have hk3 : k = 3 := by omega
      subst k
      have hsecond := hk.2 2 (by decide)
      rcases hω 0 with h0 | h0 <;> rcases hω 1 with h1 | h1 <;> rcases hω 2 with h2 | h2 <;>
        norm_num [hc3, h0, h1, h2] at hcount
      all_goals norm_num [hc2, h0, h1] at hsecond
      all_goals norm_num [h0, h1, h2]
    · simp only [List.cons.injEq, and_true]
      rintro ⟨h0, h1, h2⟩
      have h0' : ω 0 = 0 := by omega
      have h1' : ω 1 = 0 := by omega
      have h2' : ω 2 = 2 := by omega
      refine ⟨3, ⟨?_, ?_⟩, ?_⟩
      · norm_num [hc3, h0', h1', h2']
      · intro q hq
        interval_cases q <;> norm_num [hc0, hc1, hc2, h0', h1']
      · norm_num [walkSum, Finset.sum_range_succ, h0', h1', h2']
  rw [measure_congr he]
  change (Measure.infinitePi fun _ : ℕ => acceptanceBinaryPMF.toMeasure)
    {ω | walkWord ω [-1, -1, 1].length = [-1, -1, 1]} = 1 / 8
  rw [walkWord_atom]
  norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv]
  exact acceptance_inv_eight_prod.symm

/-- Nonconstant norming `B k = k`, used to expose the actual stopping length in the path test. -/
private def acceptanceScale (k : ℕ) : ℝ := k

private def acceptanceLeafWalk : ℕ → ℕ :=
  fun i => if i = 1 then 2 else 0

private theorem acceptanceVervaatWord : vervaat [-1, -1, 1] = [1, -1, -1] := by
  have hvi : vervaatIdx [-1, -1, 1] = 2 := by
    apply vervaatIdx_unique (x := [-1, -1, 1]) (i := 2) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)
    apply mem_SBar_iff.mpr
    norm_num [cyclicShift, IsTreeExcursion]
    decide
  simp [vervaat, hvi, cyclicShift]

private theorem acceptanceLeafVervaatWord : vervaat [-1, 1, -1] = [1, -1, -1] := by
  have hvi : vervaatIdx [-1, 1, -1] = 1 := by
    apply vervaatIdx_unique (x := [-1, 1, -1]) (i := 1) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)
    apply mem_SBar_iff.mpr
    norm_num [cyclicShift, IsTreeExcursion]
    decide
  simp [vervaat, hvi, cyclicShift]

private theorem acceptanceLeafVervaatWord_alt : vervaat [1, -1, -1] = [1, -1, -1] := by
  have hvi : vervaatIdx [1, -1, -1] = 3 := by
    apply vervaatIdx_unique (x := [1, -1, -1]) (i := 3) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)
    apply mem_SBar_iff.mpr
    norm_num [cyclicShift, IsTreeExcursion]
    decide
  simp [vervaat, hvi, cyclicShift]

private theorem acceptanceFirstHit :
    IsAMarkTime {2} 1 acceptanceWalk 3 ∧ walkSum acceptanceWalk 3 = -1 := by
  norm_num [IsAMarkTime, walkACount, walkSum, acceptanceWalk]
  decide

private theorem acceptanceLeafFirstHit :
    IsAMarkTime {0} 2 acceptanceLeafWalk 3 ∧ walkSum acceptanceLeafWalk 3 = -1 := by
  norm_num [IsAMarkTime, walkACount, walkSum, acceptanceLeafWalk]
  decide

private theorem acceptanceWalk_word :
    aWalkVWord {2} 1 acceptanceWalk = [1, -1, -1] := by
  rw [aWalkVWord_eq_of_isAMarkTime acceptanceFirstHit.1]
  norm_num [walkWord, acceptanceWalk]
  exact acceptanceVervaatWord

private theorem acceptanceLeafWalk_word :
    aWalkVWord {0} 2 acceptanceLeafWalk = [1, -1, -1] := by
  have ht : markTime 2 acceptanceLeafWalk = 3 :=
    (aMarkTime_singleton_zero 2 acceptanceLeafWalk).symm.trans
      (aMarkTime_eq acceptanceLeafFirstHit.1)
  rw [aWalkVWord_singleton_zero, ht]
  have hw : walkWord acceptanceLeafWalk 3 = [-1, 1, -1] := by decide
  rw [hw, acceptanceLeafVervaatWord]

private local instance wordMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

private local instance wordDiscreteMeasurableSpace : DiscreteMeasurableSpace (List ℤ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem map_eq_dirac_of_ae_eq_const {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → β) (b : β) (h : f =ᵐ[ν] fun _ => b) : ν.map f = Measure.dirac b := by
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

private theorem acceptance_cond_two_stopped_word :
    ∀ᵐ ω ∂((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]),
      walkWord ω 3 = [-1, -1, 1] := by
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {2} 1),
    cond_absolutelyContinuous.ae_le acceptance_ae_binary] with
    ω hω hbin
  obtain ⟨k, hk, hs⟩ := hω
  have hcount := hk.1
  have hsum := (acceptance_walkSum_binary hbin k).1.symm.trans hs
  have hk3 : k = 3 := by omega
  subst k
  have hword : walkWord ω 3 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1] := rfl
  rw [hword]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := acceptance_walkACount_prefix {2} ω
  have hcount := hk.1
  have hsecond := hk.2 2 (by decide)
  rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
    rcases hbin 2 with h2 | h2 <;> norm_num [hc3, h0, h1, h2] at hcount
  all_goals norm_num [hc2, h0, h1] at hsecond
  all_goals norm_num [h0, h1, h2]

private theorem acceptance_cond_two_maps [MeasurableSpace (List ℤ)] :
    ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map (aWalkVWord {2} 1) =
        Measure.dirac [1, -1, -1] ∧
      ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map
        (fun ω => (aWalkVWord {2} 1 ω, aMarkTime {2} 1 ω)) =
          Measure.dirac ([1, -1, -1], 3) ∧
      ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map
        (fun ω => Skorokhod.vervaatD (aBridgeWalkPath {2} acceptanceScale 1 ω)) =
          Measure.dirac (Skorokhod.stepPath [1, -1, -1] 3) := by
  have hm : iidWalk acceptanceBinaryPMF (bridgeAtAMark {2} 1) ≠ 0 := by
    rw [acceptance_bridge_two_mark_one]
    norm_num [ENNReal.mul_inv]
  let _ : IsProbabilityMeasure ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]) :=
    cond_isProbabilityMeasure hm
  have hdata : ∀ᵐ ω ∂((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]),
      aWalkVWord {2} 1 ω = [1, -1, -1] ∧ aMarkTime {2} 1 ω = 3 ∧
        Skorokhod.vervaatD (aBridgeWalkPath {2} acceptanceScale 1 ω) =
          Skorokhod.stepPath [1, -1, -1] 3 := by
    filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {2} 1),
      acceptance_cond_two_stopped_word, cond_absolutelyContinuous.ae_le acceptance_ae_binary] with
      ω hω hword hbin
    obtain ⟨k, hk, hs⟩ := hω
    have hcount := hk.1
    have hsum := (acceptance_walkSum_binary hbin k).1.symm.trans hs
    have hk3 : k = 3 := by omega
    have hv : aWalkVWord {2} 1 ω = [1, -1, -1] := by
      rw [aWalkVWord_eq_of_isAMarkTime hk, hk3, hword, acceptanceVervaatWord]
    have hBk : 0 < acceptanceScale k := by
      rw [hk3]
      norm_num [acceptanceScale]
    refine ⟨hv, (aMarkTime_eq hk).trans hk3, ?_⟩
    rw [vervaatD_aBridgeWalkPath_eq_stepPath_aWalkVWord acceptanceScale hk hs hBk, hv]
    rw [hk3]
    norm_num [acceptanceScale]
  exact ⟨map_eq_dirac_of_ae_eq_const _ _ _ (hdata.mono fun _ h => h.1),
    map_eq_dirac_of_ae_eq_const _ _ _ (hdata.mono fun ω h => by
      change (aWalkVWord {2} 1 ω, aMarkTime {2} 1 ω) = ([1, -1, -1], 3)
      rw [h.1, h.2.1]),
    map_eq_dirac_of_ae_eq_const _ _ _ (hdata.mono fun _ h => h.2.2)⟩

private theorem acceptance_cond_leaf_stopped_word :
    ∀ᵐ ω ∂((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {0} 2]),
      walkWord ω 3 = [-1, 1, -1] ∨ walkWord ω 3 = [1, -1, -1] := by
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {0} 2),
    cond_absolutelyContinuous.ae_le acceptance_ae_binary] with
    ω hω hbin
  obtain ⟨k, hk, hs⟩ := hω
  have hcount := hk.1
  have hsum := (acceptance_walkSum_binary hbin k).2.symm.trans hs
  have hk3 : k = 3 := by omega
  subst k
  have hword : walkWord ω 3 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1] := rfl
  rw [hword]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := acceptance_walkACount_prefix {0} ω
  have hcount := hk.1
  have hsecond := hk.2 2 (by decide)
  rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
    rcases hbin 2 with h2 | h2 <;> norm_num [hc3, h0, h1, h2] at hcount
  all_goals norm_num [hc2, h0, h1] at hsecond
  all_goals norm_num [h0, h1, h2]

private theorem acceptance_cond_leaf_path_map :
    ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {0} 2]).map
      (fun ω => Skorokhod.vervaatD (aBridgeWalkPath {0} acceptanceScale 2 ω)) =
        Measure.dirac (Skorokhod.stepPath [1, -1, -1] 3) := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {0} 2 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_leaf_two]
    norm_num [ENNReal.mul_inv]
  have hm : iidWalk acceptanceBinaryPMF (bridgeAtAMark {0} 2) ≠ 0 := by
    rw [walkLaw_bridgeAtAMark_eq_mul_bienaymeLaw_zetaAEvent]
    exact mul_ne_zero (by norm_num) ha
  let _ : IsProbabilityMeasure ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {0} 2]) :=
    cond_isProbabilityMeasure hm
  apply map_eq_dirac_of_ae_eq_const
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {0} 2),
    acceptance_cond_leaf_stopped_word, cond_absolutelyContinuous.ae_le acceptance_ae_binary] with
    ω hω hword hbin
  obtain ⟨k, hk, hs⟩ := hω
  have hcount := hk.1
  have hsum := (acceptance_walkSum_binary hbin k).2.symm.trans hs
  have hk3 : k = 3 := by omega
  have hv : aWalkVWord {0} 2 ω = [1, -1, -1] := by
    rw [aWalkVWord_eq_of_isAMarkTime hk, hk3]
    rcases hword with hword | hword
    · rw [hword, acceptanceLeafVervaatWord]
    · rw [hword, acceptanceLeafVervaatWord_alt]
  have hBk : 0 < acceptanceScale k := by
    rw [hk3]
    norm_num [acceptanceScale]
  rw [vervaatD_aBridgeWalkPath_eq_stepPath_aWalkVWord acceptanceScale hk hs hBk, hv, hk3]
  norm_num [acceptanceScale]

/-- At leaf marks, the arbitrary-mark path law specializes to the packaged leaf-tree law. -/
example (μ : PMF ℕ) (B : ℕ → ℝ) (hBpos : ∀ m, 1 ≤ m → 0 < B m)
    {n : ℕ} (hn : 1 ≤ n) (hadm : LeafAdmissible μ n) :
    (leafTreeLaw μ n : Measure LocallyFinite.Tree).map
        (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      ((iidWalk μ)[|bridgeAtMark n]).map
        (fun ω => Skorokhod.vervaatD (bridgeWalkPath B n ω)) := by
  have ha : ZetaAAdmissible μ {0} n := (zetaAAdmissible_singleton_zero μ n).2 hadm
  simpa only [zetaATreeLaw_singleton_zero, bridgeAtAMark_singleton_zero,
    aBridgeWalkPath_singleton_zero] using
    zetaATreeLaw_map_rescaledLuka_eq_cond_vervaatD_aBridgeWalkPath
      μ {0} B hBpos hn ha

/-- The walk has an explicit first-hit witness at time `3`, ending at `-1`. -/
example :
    IsAMarkTime {2} 1 acceptanceWalk 3 ∧ walkSum acceptanceWalk 3 = -1 := by
  exact acceptanceFirstHit

/-- The first-hit and rotation checks survive the random-length word coding. -/
example :
    aMarkTime {2} 1 acceptanceWalk = 3 ∧
      aWalkVWord {2} 1 acceptanceWalk = [1, -1, -1] ∧
        (aWalkVWord {2} 1 acceptanceWalk).length = aMarkTime {2} 1 acceptanceWalk := by
  exact ⟨aMarkTime_eq acceptanceFirstHit.1, acceptanceWalk_word,
    (length_aWalkVWord_of_isAMarkTime acceptanceFirstHit.1).trans
      (aMarkTime_eq acceptanceFirstHit.1).symm⟩

/-- Before Vervaat transformation, the bridge path has stopping word `[-1,-1,1]` and scale `3`.
-/
example :
    aBridgeWalkPath {2} acceptanceScale 1 acceptanceWalk =
      Skorokhod.stepPath [-1, -1, 1] 3 := by
  unfold aBridgeWalkPath
  rw [aMarkTime_eq acceptanceFirstHit.1]
  norm_num [acceptanceScale]
  congr 1

/-- After Vervaat transformation, the path has word `[1,-1,-1]` at the same actual scale `3`. -/
example :
    Skorokhod.vervaatD (aBridgeWalkPath {2} acceptanceScale 1 acceptanceWalk) =
      Skorokhod.stepPath [1, -1, -1] 3 := by
  rw [vervaatD_aBridgeWalkPath_eq_stepPath_aWalkVWord acceptanceScale acceptanceFirstHit.1
    acceptanceFirstHit.2 (by norm_num [acceptanceScale]), acceptanceWalk_word]
  norm_num [acceptanceScale]

/-- The binary arbitrary-mark conditioning event is admissible, independently using the `1/8`
mass computation. -/
example : ZetaAAdmissible acceptanceBinaryPMF {2} 1 := by
  unfold ZetaAAdmissible
  rw [acceptance_tree_two_mark_one]
  norm_num [ENNReal.mul_inv]

/-- The full word law and the joint word/length law of the example. -/
example [MeasurableSpace (List ℤ)] [DiscreteMeasurableSpace (List ℤ)] :
    (zetaATreeLaw acceptanceBinaryPMF {2} 1 : Measure LocallyFinite.Tree).map
        PathTail.treeIncrements =
      ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map (aWalkVWord {2} 1) ∧
    (zetaATreeLaw acceptanceBinaryPMF {2} 1 : Measure LocallyFinite.Tree).map
        (fun τ => (PathTail.treeIncrements τ, treeSize τ)) =
      ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map
        (fun ω => (aWalkVWord {2} 1 ω, aMarkTime {2} 1 ω)) := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {2} 1 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_two_mark_one]
    norm_num [ENNReal.mul_inv]
  exact ⟨zetaATreeLaw_map_treeIncrements_eq_iidWalk_cond_map_aWalkVWord
      acceptanceBinaryPMF {2} (by omega) ha,
    zetaATreeLaw_map_treeIncrements_treeSize_eq_cond_aWalkVWord_aMarkTime
      acceptanceBinaryPMF {2} (by omega) ha⟩

/-- Both joint pushforwards of the example give mass one to the distinguished atom. -/
example [MeasurableSpace (List ℤ)] [DiscreteMeasurableSpace (List ℤ)] :
    ((zetaATreeLaw acceptanceBinaryPMF {2} 1 : Measure LocallyFinite.Tree).map
        (fun τ => (PathTail.treeIncrements τ, treeSize τ))) {([1, -1, -1], 3)} = 1 ∧
    (((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map
        (fun ω => (aWalkVWord {2} 1 ω, aMarkTime {2} 1 ω))) {([1, -1, -1], 3)} = 1 := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {2} 1 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_two_mark_one]
    norm_num [ENNReal.mul_inv]
  rw [zetaATreeLaw_map_treeIncrements_treeSize_eq_cond_aWalkVWord_aMarkTime
    acceptanceBinaryPMF {2} (by omega) ha, acceptance_cond_two_maps.2.1]
  simp

/-- Both full-word pushforwards of the example give mass one to the word `[1,-1,-1]`. -/
example [MeasurableSpace (List ℤ)] [DiscreteMeasurableSpace (List ℤ)] :
    ((zetaATreeLaw acceptanceBinaryPMF {2} 1 : Measure LocallyFinite.Tree).map
        PathTail.treeIncrements) {[1, -1, -1]} = 1 ∧
    (((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map
        (aWalkVWord {2} 1)) {[1, -1, -1]} = 1 := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {2} 1 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_two_mark_one]
    norm_num [ENNReal.mul_inv]
  rw [zetaATreeLaw_map_treeIncrements_eq_iidWalk_cond_map_aWalkVWord
    acceptanceBinaryPMF {2} (by omega) ha, acceptance_cond_two_maps.1]
  simp

/-- The conditional path law is a Dirac mass at the actual random length. -/
example :
    (zetaATreeLaw acceptanceBinaryPMF {2} 1 : Measure LocallyFinite.Tree).map
        (fun τ => rescaledLuka (treeSize τ) (acceptanceScale (treeSize τ)) τ) =
      ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map
        (fun ω => Skorokhod.vervaatD
          (aBridgeWalkPath {2} acceptanceScale 1 ω)) ∧
    ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1]).map
        (fun ω => Skorokhod.vervaatD
          (aBridgeWalkPath {2} acceptanceScale 1 ω)) =
      Measure.dirac (Skorokhod.stepPath [1, -1, -1] 3) := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {2} 1 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_two_mark_one]
    norm_num [ENNReal.mul_inv]
  exact ⟨zetaATreeLaw_map_rescaledLuka_eq_cond_vervaatD_aBridgeWalkPath
    acceptanceBinaryPMF {2} acceptanceScale
      (fun m _ => by
        simp only [acceptanceScale, Nat.cast_pos]
        omega) (by omega) ha,
    acceptance_cond_two_maps.2.2⟩

/-- The fair binary law has an admissible two-leaf event, both as a marked and as a leaf event. -/
example : ZetaAAdmissible acceptanceBinaryPMF {0} 2 ∧ LeafAdmissible acceptanceBinaryPMF 2 := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {0} 2 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_leaf_two]
    norm_num [ENNReal.mul_inv]
  exact ⟨ha, (zetaAAdmissible_singleton_zero acceptanceBinaryPMF 2).1 ha⟩

/-- At the walk with offspring prefix `[0,2,0]`, the arbitrary-mark and leaf data agree. -/
example :
    aMarkTime {0} 2 acceptanceLeafWalk = 3 ∧ markTime 2 acceptanceLeafWalk = 3 ∧
      aWalkVWord {0} 2 acceptanceLeafWalk = [1, -1, -1] ∧
      aBridgeWalkPath {0} acceptanceScale 2 acceptanceLeafWalk =
        bridgeWalkPath acceptanceScale 2 acceptanceLeafWalk := by
  have ht : aMarkTime {0} 2 acceptanceLeafWalk = 3 := aMarkTime_eq acceptanceLeafFirstHit.1
  exact ⟨ht, (aMarkTime_singleton_zero 2 acceptanceLeafWalk).symm.trans ht,
    acceptanceLeafWalk_word, aBridgeWalkPath_singleton_zero acceptanceScale 2 acceptanceLeafWalk⟩

/-- The two-leaf path law agrees with the leaf bridge path and is the expected Dirac mass. -/
example :
    (leafTreeLaw acceptanceBinaryPMF 2 : Measure LocallyFinite.Tree).map
        (fun τ => rescaledLuka (treeSize τ) (acceptanceScale (treeSize τ)) τ) =
      ((iidWalk acceptanceBinaryPMF)[|bridgeAtMark 2]).map
        (fun ω => Skorokhod.vervaatD (bridgeWalkPath acceptanceScale 2 ω)) ∧
    ((iidWalk acceptanceBinaryPMF)[|bridgeAtMark 2]).map
        (fun ω => Skorokhod.vervaatD (bridgeWalkPath acceptanceScale 2 ω)) =
      Measure.dirac (Skorokhod.stepPath [1, -1, -1] 3) := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {0} 2 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_leaf_two]
    norm_num [ENNReal.mul_inv]
  have hl : LeafAdmissible acceptanceBinaryPMF 2 :=
    (zetaAAdmissible_singleton_zero acceptanceBinaryPMF 2).1 ha
  have hScale (m : ℕ) (hm : 1 ≤ m) : 0 < acceptanceScale m := by
    simp only [acceptanceScale, Nat.cast_pos]
    omega
  have hn : 1 ≤ (2 : ℕ) := by decide
  constructor
  · have hLeaf :
        (leafTreeLaw acceptanceBinaryPMF 2 : Measure LocallyFinite.Tree).map
            (fun τ => rescaledLuka (treeSize τ) (acceptanceScale (treeSize τ)) τ) =
          ((iidWalk acceptanceBinaryPMF)[|bridgeAtMark 2]).map
            (fun ω => Skorokhod.vervaatD (bridgeWalkPath acceptanceScale 2 ω)) := by
      rw [coe_leafTreeLaw hl]
      exact LeafLimits.VervaatLaw.map_rescaledLuka_cond_leafCount_eq_map_vervaatD_bridge
        acceptanceBinaryPMF acceptanceScale hScale hn
    have hPackaged :
        (leafTreeLaw acceptanceBinaryPMF 2 : Measure LocallyFinite.Tree).map
            (fun τ => rescaledLuka (treeSize τ) (acceptanceScale (treeSize τ)) τ) =
          ((iidWalk acceptanceBinaryPMF)[|bridgeAtMark 2]).map
            (fun ω => Skorokhod.vervaatD (bridgeWalkPath acceptanceScale 2 ω)) := by
      have h := congrArg (fun ν : ProbabilityMeasure (Skorokhod.D 1 ℝ) => ν.toMeasure)
        (LeafLimits.LeafLukasiewiczLaw.map_leafTreeLaw_eq_map_vervaat
          acceptanceBinaryPMF acceptanceScale hScale hn hl)
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map Skorokhod.measurable_vervaatD (measurable_bridgeWalkPath acceptanceScale 2),
        coe_bridgeWalkLaw ((iidWalk_bridgeAtMark_ne_zero_iff acceptanceBinaryPMF hn).mpr hl)] at h
      exact h
    simpa only [← zetaATreeLaw_singleton_zero, ← bridgeAtAMark_singleton_zero,
      ← aBridgeWalkPath_singleton_zero] using
      zetaATreeLaw_map_rescaledLuka_eq_cond_vervaatD_aBridgeWalkPath
        acceptanceBinaryPMF {0} acceptanceScale hScale hn ha
  · simpa only [← bridgeAtAMark_singleton_zero, ← aBridgeWalkPath_singleton_zero] using
      acceptance_cond_leaf_path_map

/-- No-hit control: with no marks at all, the clock is zero and no first-hit witness exists. -/
example (ω : ℕ → ℕ) :
    aMarkTime (∅ : Set ℕ) 1 ω = 0 ∧ (¬ ∃ k, IsAMarkTime (∅ : Set ℕ) 1 ω k) ∧
      ω ∉ bridgeAtAMark (∅ : Set ℕ) 1 := by
  have hn : ¬ ∃ k, IsAMarkTime (∅ : Set ℕ) 1 ω k := by
    rintro ⟨k, hk⟩
    simpa [walkACount] using hk.1
  refine ⟨?_, hn, ?_⟩
  · unfold aMarkTime markTime walkLeafTime
    have hc (m : ℕ) : walkLeafCount (markIndicator (∅ : Set ℕ) ω) m = 0 := by
      simp [walkLeafCount, markIndicator]
    simp only [hc]
    simp
  · rintro ⟨k, hk, hs⟩
    exact hn ⟨k, hk⟩

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
