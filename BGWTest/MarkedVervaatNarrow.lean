/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkCyclic

/-! Numerical checks for the marked Vervaat word law. -/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory BGW BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open scoped ENNReal NNReal BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/- Narrow test fixtures and checks; none belongs to the maintained public API. -/

/-- The fair offspring law on `0` and `2`, encoded directly as a finite PMF. -/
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
example :
    IsAMarkTime {2} 1 acceptanceWalk 3 ∧ walkSum acceptanceWalk 3 = -1 ∧
      walkWord acceptanceWalk 3 = [-1, -1, 1] ∧
        vervaat [-1, -1, 1] = [1, -1, -1] := by
  have hvi : vervaatIdx [-1, -1, 1] = 2 := by
    apply vervaatIdx_unique (x := [-1, -1, 1]) (i := 2) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)
    apply mem_SBar_iff.mpr
    norm_num [cyclicShift, IsTreeExcursion]; decide
  norm_num [IsAMarkTime, walkACount, walkSum, walkWord, acceptanceWalk]
  simp [vervaat, hvi, cyclicShift]
  decide

/-- The rotated increment word identifies the unique full binary tree with three vertices. -/
example :
    treeWordAMarks {2} 1 [1, -1, -1] =
      {(PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]).toLocallyFinite} := by
  obtain ⟨t, ht, -⟩ := (PlaneTree.isTreeExcursion_iff_existsUnique [1, -1, -1]).mp
    (by norm_num [IsTreeExcursion]; decide)
  have hte : t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] :=
    PlaneTree.increments_injective (by simpa [PlaneTree.leaf] using ht)
  subst t
  ext T
  constructor
  · rintro ⟨s, rfl, hs, hc⟩
    have hse : s = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] :=
      PlaneTree.increments_injective (by simpa [PlaneTree.leaf] using hs)
    subst s
    rfl
  · rintro rfl
    exact ⟨acceptanceTreeOne, rfl, by simp [acceptanceTreeOne, PlaneTree.leaf],
      by norm_num [acceptanceTreeOne, PlaneTree.treeACount, PlaneTree.leaf]⟩

/-- Every coordinate of a fair binary walk has degree zero or two almost surely. -/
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

/-- Both conditioning events have mass `1/8`. -/
example :
    iidWalk acceptanceBinaryPMF (bridgeAtAMark {2} 1) = 1 / 8 ∧
      bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {2} 1) = 1 / 8 :=
  ⟨acceptance_bridge_two_mark_one, acceptance_tree_two_mark_one⟩

/-- The binary check is non-vacuous after conditioning: the distinguished full word
atom has mass one on both sides. -/
example :
    ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1])
        (vervaatAtAMark {2} 1 [1, -1, -1]) = 1 ∧
      (zetaATreeLaw acceptanceBinaryPMF {2} 1 : Measure LocallyFinite.Tree)
        (treeWordAMarks {2} 1 [1, -1, -1]) = 1 := by
  have hadm : ZetaAAdmissible acceptanceBinaryPMF {2} 1 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_two_mark_one]
    norm_num [ENNReal.mul_inv]
  have hsub : vervaatAtAMark {2} 1 [1, -1, -1] ⊆ bridgeAtAMark {2} 1 := by
    rintro ω ⟨k, hk, hs, -⟩
    exact ⟨k, hk, hs⟩
  have ha : iidWalk acceptanceBinaryPMF (vervaatAtAMark {2} 1 [1, -1, -1]) = 1 / 8 := by
    rw [walkLaw_vervaatAtAMark_eq_mul_bienaymeLaw_treeWordAMarks,
      acceptance_atom_two_mark_one]
    norm_num
  have hwalk : ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 1])
      (vervaatAtAMark {2} 1 [1, -1, -1]) = 1 := by
    rw [cond_apply (measurableSet_bridgeAtAMark {2} 1),
      Set.inter_eq_right.2 hsub, acceptance_bridge_two_mark_one, ha]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have he := iidWalk_cond_vervaatAtAMark_eq_zetaATreeLaw_treeWordAMarks
    acceptanceBinaryPMF {2} (n := 1) (by omega) hadm [1, -1, -1]
  exact ⟨hwalk, he.symm.trans hwalk⟩

/-- On binary support, the second-leaf bridge stops at three, after one of the two prefixes
`[0,2,0]` and `[2,0,0]`. Both give the same full Vervaat word. -/
example :
    vervaatAtAMark {0} 2 [1, -1, -1] =ᵐ[iidWalk acceptanceBinaryPMF]
      {ω | (ω 0 = 0 ∧ ω 1 = 2 ∧ ω 2 = 0) ∨ (ω 0 = 2 ∧ ω 1 = 0 ∧ ω 2 = 0)} := by
  filter_upwards [acceptance_ae_binary] with ω hω
  apply propext
  change (∃ k, IsAMarkTime {0} 2 ω k ∧ walkSum ω k = -1 ∧
    vervaat (walkWord ω k) = [1, -1, -1]) ↔
      (ω 0 = 0 ∧ ω 1 = 2 ∧ ω 2 = 0) ∨ (ω 0 = 2 ∧ ω 1 = 0 ∧ ω 2 = 0)
  obtain ⟨hc0, hc1, hc2, hc3⟩ := acceptance_walkACount_prefix {0} ω
  constructor
  · rintro ⟨k, hk, hs, -⟩
    have hcount := hk.1
    have hsum := (acceptance_walkSum_binary hω k).2
    have hk3 : k = 3 := by omega
    subst k
    have hbefore := hk.2 2 (by decide)
    rcases hω 0 with h0 | h0 <;> rcases hω 1 with h1 | h1 <;> rcases hω 2 with h2 | h2 <;>
      norm_num [hc3, h0, h1, h2] at hcount <;>
      norm_num [hc2, h0, h1] at hbefore <;>
      norm_num [h0, h1, h2]
  · have hword : walkWord ω 3 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1] := rfl
    have hrot₁ : vervaat [-1, 1, -1] = [1, -1, -1] := by
      have hi : vervaatIdx [-1, 1, -1] = 1 := by
        apply vervaatIdx_unique (x := [-1, 1, -1]) (i := 1) (n := 2)
          (by norm_num) (by norm_num) (by norm_num)
        apply mem_SBar_iff.mpr
        norm_num [cyclicShift, IsTreeExcursion]; decide
      simp [vervaat, hi, cyclicShift]
    have hrot₂ : vervaat [1, -1, -1] = [1, -1, -1] := by
      have hi : vervaatIdx [1, -1, -1] = 3 := by
        apply vervaatIdx_unique (x := [1, -1, -1]) (i := 3) (n := 2)
          (by norm_num) (by norm_num) (by norm_num)
        apply mem_SBar_iff.mpr
        norm_num [cyclicShift, IsTreeExcursion]; decide
      simp [vervaat, hi, cyclicShift]
    rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · refine ⟨3, ⟨?_, ?_⟩, ?_, ?_⟩
      · norm_num [hc3, h0, h1, h2]
      · intro q hq
        interval_cases q <;> norm_num [hc0, hc1, hc2, h0, h1]
      · norm_num [walkSum, Finset.sum_range_succ, h0, h1, h2]
      · norm_num [hword, h0, h1, h2, hrot₁]
    · refine ⟨3, ⟨?_, ?_⟩, ?_, ?_⟩
      · norm_num [hc3, h0, h1, h2]
      · intro q hq
        interval_cases q <;> norm_num [hc0, hc1, hc2, h0, h1]
      · norm_num [walkSum, Finset.sum_range_succ, h0, h1, h2]
      · norm_num [hword, h0, h1, h2, hrot₂]

/-- At leaf count two, the bridge and distinguished word atom have mass `1/4`, while the tree
conditioning event and corresponding tree-word atom have mass `1/8`. -/
example :
    iidWalk acceptanceBinaryPMF (bridgeAtAMark {0} 2) = 1 / 4 ∧
      iidWalk acceptanceBinaryPMF (vervaatAtAMark {0} 2 [1, -1, -1]) = 1 / 4 ∧
        bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0} 2) = 1 / 8 ∧
          bienaymeLaw acceptanceBinaryPMF.toMeasure
            (treeWordAMarks {0} 2 [1, -1, -1]) = 1 / 8 := by
  rw [walkLaw_bridgeAtAMark_eq_mul_bienaymeLaw_zetaAEvent,
    walkLaw_vervaatAtAMark_eq_mul_bienaymeLaw_treeWordAMarks,
    acceptance_tree_leaf_two, acceptance_atom_leaf_two]
  exact ⟨by simpa only [Nat.cast_ofNat, one_div] using acceptance_two_mul_inv_eight,
    by simpa only [Nat.cast_ofNat, one_div] using acceptance_two_mul_inv_eight, rfl, rfl⟩

/-- The word-atom identity has the nonconstant factor two in the leaf-count-two fixture. -/
example :
    iidWalk acceptanceBinaryPMF (vervaatAtAMark {0} 2 [1, -1, -1]) =
      (2 : ℝ≥0∞) * bienaymeLaw acceptanceBinaryPMF.toMeasure
        (treeWordAMarks {0} 2 [1, -1, -1]) := by
  rw [walkLaw_vervaatAtAMark_eq_mul_bienaymeLaw_treeWordAMarks,
    acceptance_atom_leaf_two]
  norm_num [one_div]

/-- The total identity has the nonconstant factor two in the leaf-count-two fixture. -/
example :
    iidWalk acceptanceBinaryPMF (bridgeAtAMark {0} 2) =
      (2 : ℝ≥0∞) * bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0} 2) := by
  rw [walkLaw_bridgeAtAMark_eq_mul_bienaymeLaw_zetaAEvent, acceptance_tree_leaf_two]
  norm_num [one_div]

/-- The leaf specializations rewrite the tree side in the leaf-count-two test fixture. -/
example :
    zetaAEvent {0} 2 = leafCountEvent 2 ∧
      (ZetaAAdmissible acceptanceBinaryPMF {0} 2 ↔
        LeafAdmissible acceptanceBinaryPMF 2) ∧
          zetaATreeLaw acceptanceBinaryPMF {0} 2 = leafTreeLaw acceptanceBinaryPMF 2 := by
  exact ⟨zetaAEvent_singleton_zero 2, zetaAAdmissible_singleton_zero _ _,
    zetaATreeLaw_singleton_zero _ _⟩

/-- The leaf bridge, rotated atom and tree-word atom are the singleton-zero specializations. -/
example :
    bridgeAtAMark {0} 2 = bridgeAtMark 2 ∧
      vervaatAtAMark {0} 2 [1, -1, -1] = vervaatAtMark 2 [1, -1, -1] ∧
        treeWordAMarks {0} 2 [1, -1, -1] = treeWordLeaves 2 [1, -1, -1] :=
  ⟨bridgeAtAMark_singleton_zero 2, vervaatAtAMark_singleton_zero 2 _,
    treeWordAMarks_singleton_zero 2 _⟩

/-- The conditional marked identity specializes to the packaged leaf law. -/
example (μ : PMF ℕ) {n : ℕ} (hn : 1 ≤ n) (hadm : LeafAdmissible μ n) (x : List ℤ) :
    ((iidWalk μ)[|bridgeAtMark n]) (vervaatAtMark n x) =
      (leafTreeLaw μ n : Measure LocallyFinite.Tree) (treeWordLeaves n x) := by
  have ha := (zetaAAdmissible_singleton_zero μ n).mpr hadm
  simpa only [bridgeAtAMark_singleton_zero, vervaatAtAMark_singleton_zero,
    zetaATreeLaw_singleton_zero, treeWordAMarks_singleton_zero] using
    iidWalk_cond_vervaatAtAMark_eq_zetaATreeLaw_treeWordAMarks μ {0} hn ha x

/-- At two degree-two marks, the binary bridge has mass `1/8` and the tree event has mass `1/16`.
-/
example :
    iidWalk acceptanceBinaryPMF (bridgeAtAMark {2} 2) = 1 / 8 ∧
      bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {2} 2) = 1 / 16 := by
  rw [walkLaw_bridgeAtAMark_eq_mul_bienaymeLaw_zetaAEvent, acceptance_tree_two_mark_two]
  exact ⟨by simpa only [Nat.cast_ofNat, one_div] using acceptance_two_mul_inv_sixteen,
    rfl⟩

private theorem acceptance_walk_cond_two_mark_two (x : List ℤ)
    (hx : bienaymeLaw acceptanceBinaryPMF.toMeasure (treeWordAMarks {2} 2 x) = 1 / 32) :
    ((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 2])
      (vervaatAtAMark {2} 2 x) = 1 / 2 := by
  have hsub : vervaatAtAMark {2} 2 x ⊆ bridgeAtAMark {2} 2 := by
    rintro ω ⟨k, hk, hs, -⟩
    exact ⟨k, hk, hs⟩
  have hb : iidWalk acceptanceBinaryPMF (bridgeAtAMark {2} 2) = 1 / 8 := by
    rw [walkLaw_bridgeAtAMark_eq_mul_bienaymeLaw_zetaAEvent, acceptance_tree_two_mark_two]
    simpa only [Nat.cast_ofNat, one_div] using acceptance_two_mul_inv_sixteen
  have ha : iidWalk acceptanceBinaryPMF (vervaatAtAMark {2} 2 x) = 1 / 16 := by
    rw [walkLaw_vervaatAtAMark_eq_mul_bienaymeLaw_treeWordAMarks, hx]
    simpa only [Nat.cast_ofNat, one_div] using acceptance_two_mul_inv_thirtytwo
  rw [cond_apply (measurableSet_bridgeAtAMark {2} 2), Set.inter_eq_right.2 hsub, hb, ha]
  simpa only [one_div, inv_inv] using acceptance_conditional_ratio

/-- Each of the two full binary words has conditional mass `1/2` on both sides at two marks. -/
example :
    (((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 2])
          (vervaatAtAMark {2} 2 [1, 1, -1, -1, -1]) = 1 / 2 ∧
        (zetaATreeLaw acceptanceBinaryPMF {2} 2 : Measure LocallyFinite.Tree)
          (treeWordAMarks {2} 2 [1, 1, -1, -1, -1]) = 1 / 2) ∧
      (((iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {2} 2])
          (vervaatAtAMark {2} 2 [1, -1, 1, -1, -1]) = 1 / 2 ∧
        (zetaATreeLaw acceptanceBinaryPMF {2} 2 : Measure LocallyFinite.Tree)
          (treeWordAMarks {2} 2 [1, -1, 1, -1, -1]) = 1 / 2) := by
  have hadm : ZetaAAdmissible acceptanceBinaryPMF {2} 2 := by
    unfold ZetaAAdmissible
    rw [acceptance_tree_two_mark_two]
    norm_num [ENNReal.mul_inv]
  have he (x : List ℤ) := iidWalk_cond_vervaatAtAMark_eq_zetaATreeLaw_treeWordAMarks
    acceptanceBinaryPMF {2} (n := 2) (by omega) hadm x
  exact ⟨⟨acceptance_walk_cond_two_mark_two _ acceptance_atom_two_mark_two_left,
      (he [1, 1, -1, -1, -1]).symm.trans
        (acceptance_walk_cond_two_mark_two _ acceptance_atom_two_mark_two_left)⟩,
    ⟨acceptance_walk_cond_two_mark_two _ acceptance_atom_two_mark_two_right,
      (he [1, -1, 1, -1, -1]).symm.trans
        (acceptance_walk_cond_two_mark_two _ acceptance_atom_two_mark_two_right)⟩⟩


example : bridgeAtAMark {2} 0 = ∅ := bridgeAtAMark_zero {2}

example {μ : PMF ℕ} {A : Set ℕ} {n : ℕ} (h : ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n : Measure LocallyFinite.Tree) =
      (bienaymeLaw μ.toMeasure)[|zetaAEvent A n] := coe_zetaATreeLaw h

example {μ : PMF ℕ} {A : Set ℕ} {n : ℕ} (h : ¬ ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n : Measure LocallyFinite.Tree) =
      Measure.dirac LocallyFinite.leaf := zetaATreeLaw_of_not_admissible h

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
