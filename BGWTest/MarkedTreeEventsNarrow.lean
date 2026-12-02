/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.LocallyFinite.SizeConditioning
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.SupportLattice

/-! Numerical checks for marked-tree events and completion kernels. -/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open scoped ENNReal NNReal BigOperators Classical

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Fair offspring on degrees zero and two. -/
private noncomputable def acceptanceBinaryPMF : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 2 0)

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

private theorem acceptanceBinaryMeasure_apply (j : ℕ) :
    acceptanceBinaryPMF.toMeasure {j} =
      if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact acceptanceBinaryPMF_apply j

private theorem acceptanceBinary_critical : IsCritical acceptanceBinaryPMF := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * acceptanceBinaryPMF k = 1
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [acceptanceBinaryPMF_apply]
    simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk2 : k ≠ 2 := by simpa using fun h => hk (by simp [h])
    simp [acceptanceBinaryPMF_apply, hk0, hk2]

private theorem acceptanceBinary_nondegenerate : acceptanceBinaryPMF 1 ≠ 1 := by
  simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem acceptanceBinary_null_singleton_one :
    acceptanceBinaryPMF.toMeasure {1} = 0 := by
  simp [acceptanceBinaryMeasure_apply]

private theorem acceptanceBinary_full_mass : acceptanceBinaryPMF.toMeasure {0, 2} = 1 := by
  rw [show ({0, 2} : Set ℕ) = {0} ∪ {2} by rfl,
    measure_union (by simp : Disjoint ({0} : Set ℕ) {2}) MeasurableSet.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
  norm_num [acceptanceBinaryPMF_apply]
  simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))

private theorem acceptance_inv_two_mul (a b : ℝ≥0∞) (ha : a ≠ 0) (ha' : a ≠ ⊤) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := ENNReal.mul_inv (Or.inl ha) (Or.inl ha')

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

private def acceptanceCorolla : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private inductive FullBinaryTree : PlaneTree → Prop
  | leaf : FullBinaryTree PlaneTree.leaf
  | node {a b : PlaneTree} : FullBinaryTree a → FullBinaryTree b →
      FullBinaryTree (PlaneTree.node [a, b])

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

private theorem fullBinaryTree_count_zero_node (a b : PlaneTree) :
    PlaneTree.treeACount {0} (PlaneTree.node [a, b]) =
      PlaneTree.treeACount {0} a + PlaneTree.treeACount {0} b := by
  classical
  simp [PlaneTree.treeACount, PlaneTree.degrees_node, List.countP_append]

private theorem fullBinaryTree_eq_leaf_of_count_zero {t : PlaneTree}
    (hf : FullBinaryTree t) (hc : PlaneTree.treeACount {2} t = 0) :
    t = PlaneTree.leaf := by
  cases hf with
  | leaf => rfl
  | node ha hb =>
    rw [fullBinaryTree_count_node] at hc
    omega

private theorem fullBinaryTree_eq_corolla_of_count_one {t : PlaneTree}
    (hf : FullBinaryTree t) (hc : PlaneTree.treeACount {2} t = 1) :
    t = acceptanceCorolla := by
  cases hf with
  | leaf => simp [PlaneTree.treeACount, PlaneTree.leaf] at hc
  | @node a b ha hb =>
    rw [fullBinaryTree_count_node] at hc
    have hca : PlaneTree.treeACount {2} a = 0 := by omega
    have hcb : PlaneTree.treeACount {2} b = 0 := by omega
    rw [fullBinaryTree_eq_leaf_of_count_zero ha hca,
      fullBinaryTree_eq_leaf_of_count_zero hb hcb]
    rfl

private theorem fullBinaryTree_leaf_eq_internal_add_one {t : PlaneTree}
    (hf : FullBinaryTree t) :
    PlaneTree.treeACount {0} t = PlaneTree.treeACount {2} t + 1 := by
  induction hf with
  | leaf => norm_num [PlaneTree.treeACount, PlaneTree.leaf]
  | @node a b ha hb iha ihb =>
    rw [fullBinaryTree_count_zero_node, fullBinaryTree_count_node, iha, ihb]
    omega

private theorem fullBinaryTree_size_eq {t : PlaneTree} (hf : FullBinaryTree t) :
    t.size = 2 * PlaneTree.treeACount {2} t + 1 := by
  induction hf with
  | leaf => norm_num [PlaneTree.treeACount, PlaneTree.leaf]
  | @node a b ha hb iha ihb =>
    rw [fullBinaryTree_count_node]
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega

private theorem fullBinaryTree_eq_leaf_of_size_one {t : PlaneTree}
    (hf : FullBinaryTree t) (hs : t.size = 1) : t = PlaneTree.leaf := by
  rw [fullBinaryTree_size_eq hf] at hs
  have hc : PlaneTree.treeACount {2} t = 0 := by omega
  exact fullBinaryTree_eq_leaf_of_count_zero hf hc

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

private theorem acceptance_count_corolla :
    PlaneTree.treeACount {2} acceptanceCorolla = 1 := by
  rw [acceptanceCorolla, fullBinaryTree_count_node]
  norm_num [PlaneTree.treeACount, PlaneTree.leaf]

private theorem acceptance_tree_internal_one :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {2} 1) = 1 / 8 := by
  classical
  rw [acceptance_zetaAEvent_eq_tsum]
  calc
    (∑' t : PlaneTree, if PlaneTree.treeACount {2} t = 1 then
        PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0) =
        (if PlaneTree.treeACount {2} acceptanceCorolla = 1 then
          PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) acceptanceCorolla
          else 0) := by
      apply tsum_eq_single acceptanceCorolla
      intro t hne
      by_cases hc : PlaneTree.treeACount {2} t = 1
      · rw [ite_eq_left hc]
        by_cases hw : PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = 0
        · exact hw
        · exact (hne (fullBinaryTree_eq_corolla_of_count_one
            (fullBinaryTree_of_weight_ne_zero hw) hc)).elim
      · rw [ite_eq_right hc]
    _ = 1 / 8 := by
      rw [acceptance_count_corolla]
      norm_num [acceptanceCorolla, PlaneTree.weight, PlaneTree.degrees,
        acceptanceBinaryMeasure_apply, PlaneTree.leaf]
      exact acceptance_inv_eight_prod.symm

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
    _ = 1 / 8 := acceptance_tree_internal_one

private theorem fullBinaryTree_count_full_node (a b : PlaneTree) :
    PlaneTree.treeACount {0, 2} (PlaneTree.node [a, b]) =
      1 + PlaneTree.treeACount {0, 2} a + PlaneTree.treeACount {0, 2} b := by
  classical
  simp [PlaneTree.treeACount, PlaneTree.degrees_node, List.countP_append]
  omega

private theorem acceptance_full_count_eq_size {t : PlaneTree} (hf : FullBinaryTree t) :
    PlaneTree.treeACount {0, 2} t = t.size := by
  induction hf with
  | leaf => norm_num [PlaneTree.treeACount, PlaneTree.leaf]
  | @node a b ha hb iha ihb =>
    rw [fullBinaryTree_count_full_node, iha, ihb]
    simp [PlaneTree.size_node]
    omega

private theorem acceptance_tree_full_three :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0, 2} 3) = 1 / 8 := by
  calc
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0, 2} 3) =
        bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {2} 1) := by
      rw [acceptance_zetaAEvent_eq_tsum, acceptance_zetaAEvent_eq_tsum]
      apply tsum_congr
      intro t
      by_cases hw : PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = 0
      · simp [hw]
      · have hf := fullBinaryTree_of_weight_ne_zero hw
        have hc := acceptance_full_count_eq_size hf
        have hs := fullBinaryTree_size_eq hf
        by_cases hi : PlaneTree.treeACount {2} t = 1
        · have hh : PlaneTree.treeACount {0, 2} t = 3 := by omega
          simp [hh, hi]
        · have hh : PlaneTree.treeACount {0, 2} t ≠ 3 := by omega
          simp [hh, hi]
    _ = 1 / 8 := acceptance_tree_internal_one

private theorem acceptance_size_three_mass :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 3) = 1 / 8 := by
  rw [← measure_congr (full_marks_event_ae acceptanceBinary_critical
    acceptanceBinary_nondegenerate acceptanceBinary_full_mass 3)]
  exact acceptance_tree_full_three

private theorem acceptance_size_one_mass :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 1) = 1 / 2 := by
  rw [bienaymeLaw_sizeEvent]
  calc
    (∑' t : PlaneTree, if t.size = 1 then
        PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0) =
        PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) PlaneTree.leaf := by
      apply tsum_eq_single PlaneTree.leaf
      intro t ht
      by_cases hs : t.size = 1
      · rw [ite_eq_left hs]
        by_cases hw : PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = 0
        · exact hw
        · exact (ht (fullBinaryTree_eq_leaf_of_size_one
            (fullBinaryTree_of_weight_ne_zero hw) hs)).elim
      · rw [ite_eq_right hs]
    _ = 1 / 2 := by
      norm_num [PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
        acceptanceBinaryMeasure_apply]

private theorem acceptance_size_two_null :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 2) = 0 := by
  rw [bienaymeLaw_sizeEvent, ENNReal.tsum_eq_zero]
  intro t
  by_cases hs : t.size = 2
  · rw [ite_eq_left hs]
    by_contra hw
    have hf := fullBinaryTree_of_weight_ne_zero hw
    have he := fullBinaryTree_size_eq hf
    omega
  · rw [ite_eq_right hs]

private theorem acceptance_full_two_null :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0, 2} 2) = 0 := by
  rw [measure_congr (full_marks_event_ae acceptanceBinary_critical
    acceptanceBinary_nondegenerate acceptanceBinary_full_mass 2)]
  exact acceptance_size_two_null

private def acceptanceOddTree : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [PlaneTree.leaf, acceptanceOddTree k]

private theorem acceptanceOddTree_size (k : ℕ) : (acceptanceOddTree k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [acceptanceOddTree, PlaneTree.size_node, ih]; omega

private theorem acceptanceOddTree_weight (k : ℕ) :
    PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) (acceptanceOddTree k) ≠ 0 := by
  induction k with
  | zero => norm_num [acceptanceOddTree, PlaneTree.weight, PlaneTree.degrees,
      PlaneTree.leaf, acceptanceBinaryMeasure_apply]
  | succ k ih =>
    rw [acceptanceOddTree, PlaneTree.weight_node]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    apply mul_ne_zero
    · norm_num [acceptanceBinaryMeasure_apply]
    · apply mul_ne_zero
      · norm_num [PlaneTree.weight_node, PlaneTree.leaf, acceptanceBinaryMeasure_apply]
      · exact ih

private theorem acceptance_admissible_odd (k : ℕ) : Admissible acceptanceBinaryPMF (2 * k + 1) := by
  rw [Admissible, bienaymeLaw_sizeEvent_ne_zero_iff]
  exact ⟨acceptanceOddTree k, acceptanceOddTree_size k, acceptanceOddTree_weight k⟩

private theorem acceptance_full_admissible_odd (k : ℕ) :
    ZetaAAdmissible acceptanceBinaryPMF {0, 2} (2 * k + 1) :=
  (zetaAAdmissible_iff_admissible acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass (2 * k + 1)).mpr (acceptance_admissible_odd k)

private theorem acceptance_two_not_admissible : ¬ Admissible acceptanceBinaryPMF 2 := by
  simpa [Admissible] using acceptance_size_two_null

private theorem acceptance_full_two_not_admissible :
    ¬ ZetaAAdmissible acceptanceBinaryPMF {0, 2} 2 := by
  simpa [ZetaAAdmissible] using acceptance_full_two_null

private theorem acceptance_forest_mass_of_count (A : Set ℕ) (n : ℕ)
    (hcount : ∀ ts : Fin 2 → PlaneTree, (∀ i, FullBinaryTree (ts i)) →
      ((∑ i, PlaneTree.treeACount A (ts i)) = n ↔
        (∑ i, PlaneTree.treeACount {2} (ts i)) = 0)) :
    forestLaw acceptanceBinaryPMF 2 (markedForestEvent A 2 n) = 1 / 4 := by
  have hi (i : Fin 2) : ∀ᵐ F ∂(Measure.pi fun _ : Fin 2 =>
      bienaymeLaw acceptanceBinaryPMF.toMeasure), ∀ t : PlaneTree,
      F i = t.toLocallyFinite → PlaneTree.weight (fun k => acceptanceBinaryPMF k) t ≠ 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 =>
      bienaymeLaw acceptanceBinaryPMF.toMeasure) (i := i)).eventually
      (LeafLimitsGeneral.SupportLattice.ae_tree_weight_ne_zero acceptanceBinaryPMF)
  have hs : ∀ᵐ F ∂forestLaw acceptanceBinaryPMF 2, ∀ (i : Fin 2) (t : PlaneTree),
      F i = t.toLocallyFinite → PlaneTree.weight (fun k => acceptanceBinaryPMF k) t ≠ 0 :=
    ae_all_iff.mpr hi
  have he : markedForestEvent A 2 n =ᵐ[forestLaw acceptanceBinaryPMF 2]
      {fun _ : Fin 2 => PlaneTree.leaf.toLocallyFinite} := by
    filter_upwards [hs] with F hF
    apply propext
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, hn⟩
      choose ts hts using fun i => (exists_toLocallyFinite_iff (F i)).mpr (hf i)
      have ha : (∑ i, PlaneTree.treeACount A (ts i)) = n := by
        apply ENat.natCast_inj.mp
        rw [← hn, Nat.cast_sum]
        simpa only [GeneralA.Marked.treeACount] using
          (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => by
            rw [← hts i, zetaA_toLocallyFinite]
            rfl)
      have hw (i : Fin 2) :
          PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) (ts i) ≠ 0 := by
        simpa only [PMF.toMeasure_apply_singleton acceptanceBinaryPMF _
          (measurableSet_singleton _)] using hF i (ts i) (hts i).symm
      have hb (i : Fin 2) : FullBinaryTree (ts i) := fullBinaryTree_of_weight_ne_zero (hw i)
      have hz : (∑ i, PlaneTree.treeACount {2} (ts i)) = 0 := (hcount ts hb).mp ha
      have hzero (i : Fin 2) : PlaneTree.treeACount {2} (ts i) = 0 := by
        rw [Fin.sum_univ_two] at hz
        fin_cases i <;> dsimp at hz ⊢ <;> omega
      funext i
      rw [← hts i, fullBinaryTree_eq_leaf_of_count_zero (hb i) (hzero i)]
    · intro hF
      subst F
      refine ⟨fun _ => PlaneTree.leaf.finiteVertices_toLocallyFinite, ?_⟩
      have hb : ∀ i : Fin 2, FullBinaryTree ((fun _ : Fin 2 => PlaneTree.leaf) i) :=
        fun _ => FullBinaryTree.leaf
      have hz : (∑ i, PlaneTree.treeACount {2} ((fun _ : Fin 2 => PlaneTree.leaf) i)) = 0 := by
        norm_num [PlaneTree.treeACount, PlaneTree.leaf]
      have ha := (hcount (fun _ : Fin 2 => PlaneTree.leaf) hb).mpr hz
      simp only [zetaA_toLocallyFinite, ← Nat.cast_sum, ENat.natCast_inj]
      exact ha
  rw [measure_congr he]
  change (Measure.pi fun _ : Fin 2 => bienaymeLaw acceptanceBinaryPMF.toMeasure)
    {fun _ : Fin 2 => PlaneTree.leaf.toLocallyFinite} = 1 / 4
  rw [Measure.pi_singleton, Fin.prod_univ_two]
  simp only [bienaymeLaw_toLocallyFinite]
  norm_num [PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
    acceptanceBinaryMeasure_apply]
  exact acceptance_inv_four_prod.symm

private theorem acceptance_completion_internal_zero :
    completionMass acceptanceBinaryPMF {2} 2 0 = 1 / 4 := by
  rw [completionMass_eq_forest acceptanceBinaryPMF acceptanceBinary_critical
    acceptanceBinary_nondegenerate]
  exact acceptance_forest_mass_of_count {2} 0 (fun _ _ => Iff.rfl)

private theorem acceptance_completion_leaf_two :
    completionMass acceptanceBinaryPMF {0} 2 2 = 1 / 4 := by
  rw [completionMass_eq_forest acceptanceBinaryPMF acceptanceBinary_critical
    acceptanceBinary_nondegenerate]
  apply acceptance_forest_mass_of_count
  intro ts hb
  have hsum : (∑ i, PlaneTree.treeACount {0} (ts i)) =
      (∑ i, PlaneTree.treeACount {2} (ts i)) + 2 := by
    calc
      _ = ∑ i, (PlaneTree.treeACount {2} (ts i) + 1) :=
        Finset.sum_congr rfl fun i _ => fullBinaryTree_leaf_eq_internal_add_one (hb i)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  omega

private theorem acceptance_surviving_two : IsSurvivingPrefix [2] := by
  intro i hi
  have hi' : i ≤ 1 := by simpa using hi
  interval_cases i <;> norm_num [prefixWalk]

/-- Null marks, positive sequences, and the one-component forest adapter. -/
example : ZetaAAdmissible acceptanceBinaryPMF {1} 0 := by
  intro hz
  have hs : ({PlaneTree.leaf.toLocallyFinite} : Set LocallyFinite.Tree) ⊆ zetaAEvent {1} 0 := by
    intro T hT
    rw [Set.mem_singleton_iff] at hT
    subst T
    exact ⟨PlaneTree.leaf, rfl, by norm_num [PlaneTree.treeACount, PlaneTree.leaf]⟩
  have hnull := measure_mono_null hs hz
  rw [bienaymeLaw_toLocallyFinite] at hnull
  norm_num [PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
    acceptanceBinaryMeasure_apply] at hnull

example : ¬ ZetaAAdmissible acceptanceBinaryPMF {1} 1 := by
  intro ha
  exact (measure_ne_zero_of_admissible acceptanceBinary_critical acceptanceBinary_nondegenerate
    (by omega) ha) acceptanceBinary_null_singleton_one

example {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible acceptanceBinaryPMF {1} (q k)) : False := by
  exact (measure_ne_zero_of_sequence acceptanceBinary_critical acceptanceBinary_nondegenerate
    hqtop hq) acceptanceBinary_null_singleton_one

example : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
  exact tendsto_atTop_mono (f := fun k : ℕ => k) (g := fun k => 2 * k + 1)
    (fun k => by omega) tendsto_id

example (k : ℕ) : ZetaAAdmissible acceptanceBinaryPMF {0, 2} (2 * k + 1) :=
  acceptance_full_admissible_odd k

example : forestLaw acceptanceBinaryPMF 1 (markedForestEvent {0, 2} 1 3) =
    forestLaw acceptanceBinaryPMF 1 {F | ∑ i, zetaA {0, 2} (F i) = (3 : ℕ∞)} :=
  markedForestEvent_mass_eq acceptanceBinaryPMF acceptanceBinary_critical
    acceptanceBinary_nondegenerate {0, 2} 1 3

/-- Full-mark laws, exact masses, and both inadmissible branches. -/
example : zetaATreeLaw acceptanceBinaryPMF {0, 2} 3 = exactTreeLaw acceptanceBinaryPMF 3 :=
  full_marks_law_eq acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass

example : bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 3) = 1 / 8 ∧
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 1) = 1 / 2 :=
  ⟨acceptance_size_three_mass, acceptance_size_one_mass⟩

example : bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {0, 2} 2) = 0 ∧
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 2) = 0 :=
  ⟨acceptance_full_two_null, acceptance_size_two_null⟩

example : (zetaATreeLaw acceptanceBinaryPMF {0, 2} 2 : Measure LocallyFinite.Tree) =
      Measure.dirac LocallyFinite.leaf ∧
    (exactTreeLaw acceptanceBinaryPMF 2 : Measure LocallyFinite.Tree) =
      Measure.dirac LocallyFinite.leaf := by
  have he := full_marks_law_eq acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass (n := 2)
  refine ⟨zetaATreeLaw_of_not_admissible acceptance_full_two_not_admissible, ?_⟩
  rw [← he]
  exact zetaATreeLaw_of_not_admissible acceptance_full_two_not_admissible

example : ¬ ZetaAAdmissible acceptanceBinaryPMF {0, 2} 0 := by
  rw [zetaAAdmissible_iff_admissible acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass]
  simp [Admissible, LocallyFinite.sizeEvent_zero]

example : zetaATreeLaw acceptanceBinaryPMF {0} 2 ≠ exactTreeLaw acceptanceBinaryPMF 2 := by
  have ha : ZetaAAdmissible acceptanceBinaryPMF {0} 2 := by
    rw [ZetaAAdmissible, acceptance_tree_leaf_two]
    norm_num
  intro heq
  have hself : (zetaATreeLaw acceptanceBinaryPMF {0} 2 : Measure LocallyFinite.Tree)
      (zetaAEvent {0} 2) = 1 := by
    rw [coe_zetaATreeLaw ha, cond_apply_self ha (measure_ne_top _ _)]
  have hzero : (exactTreeLaw acceptanceBinaryPMF 2 : Measure LocallyFinite.Tree)
      (zetaAEvent {0} 2) = 0 := by
    have he : exactTreeLaw acceptanceBinaryPMF 2 =
        (⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩ :
          ProbabilityMeasure LocallyFinite.Tree) := by
      unfold exactTreeLaw
      exact dite_eq_right acceptance_two_not_admissible
    rw [he]
    simp only [ProbabilityMeasure.coe_mk]
    have hnot : LocallyFinite.leaf ∉ zetaAEvent {0} 2 := by
      rintro ⟨t, ht, hc⟩
      have htl : t = PlaneTree.leaf :=
        PlaneTree.toLocallyFinite_injective (ht.trans PlaneTree.toLocallyFinite_leaf.symm)
      subst t
      norm_num [PlaneTree.treeACount, PlaneTree.leaf] at hc
    rw [Measure.dirac_apply' _ (measurableSet_zetaAEvent {0} 2),
      Set.indicator_of_notMem hnot]
  rw [heq, hzero] at hself
  exact zero_ne_one hself

/-- Guarded and unguarded prefix calculations, and the empty completion forest. -/
example : bienaymeLaw acceptanceBinaryPMF.toMeasure
      (zetaAEvent {2} 0 ∩ prefixCylinder [2].length [2]) = 0 := by
  rw [zetaAEvent_prefixCylinder_mass acceptanceBinaryPMF acceptanceBinary_critical
    acceptanceBinary_nondegenerate {2} [2] 0 acceptance_surviving_two]
  norm_num [prefixMarks]

example : ([2].map acceptanceBinaryPMF).prod *
      completionMass acceptanceBinaryPMF {2} (prefixStack [2]) (0 - prefixMarks {2} [2]) =
      1 / 8 := by
  norm_num [prefixMarks, prefixStack]
  rw [acceptance_completion_internal_zero]
  norm_num [acceptanceBinaryPMF_apply, one_div]
  rw [acceptance_inv_eight_prod, acceptance_inv_four_prod]

example : bienaymeLaw acceptanceBinaryPMF.toMeasure
      (zetaAEvent {0} 2 ∩ prefixCylinder [2].length [2]) = 1 / 8 := by
  rw [zetaAEvent_prefixCylinder_mass acceptanceBinaryPMF acceptanceBinary_critical
    acceptanceBinary_nondegenerate {0} [2] 2 acceptance_surviving_two]
  norm_num [prefixMarks]
  have hp : prefixStack [2] = 2 := by norm_num [prefixStack]
  rw [hp, ← completionMass_eq_forest acceptanceBinaryPMF acceptanceBinary_critical
    acceptanceBinary_nondegenerate, acceptance_completion_leaf_two]
  norm_num [acceptanceBinaryPMF_apply, one_div]
  rw [acceptance_inv_eight_prod, acceptance_inv_four_prod]

example (A : Set ℕ) : completionMass acceptanceBinaryPMF A 0 0 = 1 := by
  have he : {ω | completionMarks A 0 ω = 0} = Set.univ := by
    ext ω
    simp [completionMarks, DiscreteForest.ladderTime_zero, seqPrefix, prefixMarks]
  rw [completionMass, he, measure_univ]

example (A : Set ℕ) (n : ℕ) : completionMass acceptanceBinaryPMF A 0 (n + 1) = 0 := by
  have he : {ω | completionMarks A 0 ω = n + 1} = ∅ := by
    ext ω
    simp [completionMarks, DiscreteForest.ladderTime_zero, seqPrefix, prefixMarks]
  rw [completionMass, he, measure_empty]

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
