/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeLocal
import BGW.StableTrees.Scalar.DensityPositive
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.LocallyFinite.SizeConditioning
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.SupportLattice

/-! Numerical checks for marked-tree local limits, including null and full marks. -/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk
open scoped ENNReal NNReal BigOperators Classical Topology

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
private theorem acceptance_full_two_not_admissible :
    ¬ ZetaAAdmissible acceptanceBinaryPMF {0, 2} 2 := by
  simpa [ZetaAAdmissible] using acceptance_full_two_null

/-- Null marks exclude every unbounded admissible sequence. -/
example {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible acceptanceBinaryPMF {1} (q k)) : False := by
  exact (measure_ne_zero_of_sequence acceptanceBinary_critical acceptanceBinary_nondegenerate
    hqtop hq) acceptanceBinary_null_singleton_one

/-- Full marks: the odd sizes are admissible, and the laws agree with exact-size laws,
including the common Dirac-leaf junk branch at the inadmissible size two. -/
example (k : ℕ) : ZetaAAdmissible acceptanceBinaryPMF {0, 2} (2 * k + 1) :=
  acceptance_full_admissible_odd k

example : zetaATreeLaw acceptanceBinaryPMF {0, 2} 3 = exactTreeLaw acceptanceBinaryPMF 3 :=
  full_marks_law_eq acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass

example : (zetaATreeLaw acceptanceBinaryPMF {0, 2} 2 : Measure LocallyFinite.Tree) =
      Measure.dirac LocallyFinite.leaf ∧
    (exactTreeLaw acceptanceBinaryPMF 2 : Measure LocallyFinite.Tree) =
      Measure.dirac LocallyFinite.leaf := by
  have he := full_marks_law_eq acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass (n := 2)
  refine ⟨zetaATreeLaw_of_not_admissible acceptance_full_two_not_admissible, ?_⟩
  rw [← he]
  exact zetaATreeLaw_of_not_admissible acceptance_full_two_not_admissible

private theorem acceptanceBinary_memLp :
    MemLp (fun j : ℕ => (j : ℝ)) 2 acceptanceBinaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := acceptanceBinaryPMF)] with k hk
  have hk2 : k ≤ 2 := by
    by_contra h
    apply hk
    simp [acceptanceBinaryPMF_apply, show k ≠ 0 by omega, show k ≠ 2 by omega]
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  exact_mod_cast hk2

private theorem acceptanceBinary_hDA : ∃ a, StableDomain acceptanceBinaryPMF 2 a :=
  ⟨norming (stepLaw acceptanceBinaryPMF) 2,
    Attraction.stableDomain_norming_finiteVariance acceptanceBinary_critical
      acceptanceBinary_nondegenerate acceptanceBinary_memLp⟩

private theorem acceptanceBinary_eq_zero_or_two {k : ℕ} (hk : acceptanceBinaryPMF k ≠ 0) :
    k = 0 ∨ k = 2 := by
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  by_cases hk2 : k = 2
  · exact Or.inr hk2
  exact (hk (by simp [acceptanceBinaryPMF_apply, hk0, hk2])).elim

private theorem acceptance_arithFactor : arithFactor acceptanceBinaryPMF {0, 2} = 2 := by
  apply Nat.dvd_antisymm
  · exact_mod_cast GeneralA.Arithmetic.arithFactor_dvd acceptanceBinary_critical
      acceptanceBinary_nondegenerate (s := (2 : ℤ))
      ⟨2, by simp [acceptanceBinaryPMF_apply], Or.inl ⟨by simp, rfl⟩⟩
  · apply GeneralA.Arithmetic.dvd_arithFactor acceptanceBinary_critical
      acceptanceBinary_nondegenerate
    intro s hs
    rcases hs with ⟨k, hk, hm | hu⟩
    · rcases hm with ⟨hkA, rfl⟩
      rcases acceptanceBinary_eq_zero_or_two hk with rfl | rfl <;> simp
    · exfalso
      apply hu.1
      rcases acceptanceBinary_eq_zero_or_two hk with rfl | rfl <;> simp

private theorem acceptanceOdd_tendsto : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with k hk
  omega

private theorem acceptance_markedMass_eq_sizeReal (n : ℕ) :
    markedMass acceptanceBinaryPMF {0, 2} n =
      (bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent n)).toReal := by
  exact congrArg ENNReal.toReal (measure_congr
    (full_marks_event_ae acceptanceBinary_critical acceptanceBinary_nondegenerate
      acceptanceBinary_full_mass n))

private theorem acceptance_full_forest_one_even_null {n : ℕ} (he : Even n) :
    forestLaw acceptanceBinaryPMF 1 (markedForestEvent {0, 2} 1 n) = 0 := by
  have hs : ∀ᵐ F ∂forestLaw acceptanceBinaryPMF 1, ∀ t : PlaneTree,
      F 0 = t.toLocallyFinite →
        PlaneTree.weight (fun k => acceptanceBinaryPMF k) t ≠ 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 1 =>
      bienaymeLaw acceptanceBinaryPMF.toMeasure) (i := 0)).eventually
      (LeafLimitsGeneral.SupportLattice.ae_tree_weight_ne_zero acceptanceBinaryPMF)
  have hnull : markedForestEvent {0, 2} 1 n =ᵐ[forestLaw acceptanceBinaryPMF 1]
      (∅ : Set (Fin 1 → LocallyFinite.Tree)) := by
    filter_upwards [hs] with F hF
    simp only [Set.mem_empty_iff_false]
    apply eq_false_intro
    rintro ⟨hf, hn⟩
    obtain ⟨t, ht⟩ := (exists_toLocallyFinite_iff (F 0)).mpr (hf 0)
    have hw : PlaneTree.weight (fun k => acceptanceBinaryPMF.toMeasure {k}) t ≠ 0 := by
      simpa only [PMF.toMeasure_apply_singleton acceptanceBinaryPMF _
        (measurableSet_singleton _)] using hF t ht.symm
    have hb := fullBinaryTree_of_weight_ne_zero hw
    have hn' : zetaA {0, 2} (F 0) = (n : ℕ∞) := by simpa using hn
    have hc : PlaneTree.treeACount {0, 2} t = n := by
      apply ENat.natCast_inj.mp
      calc
        (PlaneTree.treeACount {0, 2} t : ℕ∞) = zetaA {0, 2} (F 0) := by
          rw [← ht, zetaA_toLocallyFinite]
          rfl
        _ = (n : ℕ∞) := hn'
    rw [acceptance_full_count_eq_size hb] at hc
    have hs := fullBinaryTree_size_eq hb
    obtain ⟨r, rfl⟩ := he
    omega
  rw [measure_congr hnull, measure_empty]

/-- Null marks: no positive count is admissible, and the exact identity reads `0 = 0`. -/
example {n : ℕ} (hn : 1 ≤ n) : ¬ ZetaAAdmissible acceptanceBinaryPMF {1} n := by
  intro ha
  exact (measure_ne_zero_of_admissible acceptanceBinary_critical acceptanceBinary_nondegenerate
    hn ha) acceptanceBinary_null_singleton_one

example : markedMass acceptanceBinaryPMF {1} 1 = 0 ∧
    intWalkProb (blockStep acceptanceBinaryPMF {1}) 1 (-1) = 0 := by
  have ha : ¬ ZetaAAdmissible acceptanceBinaryPMF {1} 1 := by
    intro ha
    exact (measure_ne_zero_of_admissible acceptanceBinary_critical
      acceptanceBinary_nondegenerate (by omega) ha) acceptanceBinary_null_singleton_one
  have hz : bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {1} 1) = 0 :=
    not_ne_iff.mp ha
  have hm : markedMass acceptanceBinaryPMF {1} 1 = 0 := by
    change (bienaymeLaw acceptanceBinaryPMF.toMeasure (zetaAEvent {1} 1)).toReal = 0
    rw [hz]
    rfl
  have hi := n_mul_markedMass acceptanceBinary_critical acceptanceBinary_nondegenerate
    {1} (n := 1) (by omega)
  rw [hm] at hi
  exact ⟨hm, by norm_num at hi ⊢; exact hi.symm⟩

/-- Full marks have mass one, period two, and no floor clock change. -/
example (n : ℕ) : markScale acceptanceBinaryPMF {0, 2} 2 n =
    norming (stepLaw acceptanceBinaryPMF) 2 n := by
  simp [markScale, acceptanceBinary_full_mass]

example : Tendsto (markScale acceptanceBinaryPMF {0, 2} 2) atTop atTop :=
  markScale_atTop acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)

/-- Exact concrete masses at one and three, mediated by the block-walk identity. -/
example : markedMass acceptanceBinaryPMF {0, 2} 1 = 1 / 2 ∧
    intWalkProb (blockStep acceptanceBinaryPMF {0, 2}) 1 (-1) = 1 / 2 := by
  have hm : markedMass acceptanceBinaryPMF {0, 2} 1 = 1 / 2 := by
    rw [acceptance_markedMass_eq_sizeReal, acceptance_size_one_mass]
    norm_num
  have hi := n_mul_markedMass acceptanceBinary_critical acceptanceBinary_nondegenerate
    {0, 2} (n := 1) (by omega)
  rw [hm] at hi
  exact ⟨hm, by norm_num at hi ⊢; exact hi.symm⟩

example : markedMass acceptanceBinaryPMF {0, 2} 3 = 1 / 8 ∧
    intWalkProb (blockStep acceptanceBinaryPMF {0, 2}) 3 (-1) = 3 / 8 := by
  have hm : markedMass acceptanceBinaryPMF {0, 2} 3 = 1 / 8 := by
    rw [acceptance_markedMass_eq_sizeReal, acceptance_size_three_mass]
    norm_num
  have hi := n_mul_markedMass acceptanceBinary_critical acceptanceBinary_nondegenerate
    {0, 2} (n := 3) (by omega)
  rw [hm] at hi
  exact ⟨hm, by norm_num at hi ⊢; exact hi.symm⟩

/-- Arbitrary odd admissible sequences have the stated nonzero normalized limit. -/
example : Tendsto (fun k => ((2 * k + 1 : ℕ) : ℝ) *
    markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1) *
      markedMass acceptanceBinaryPMF {0, 2} (2 * k + 1)) atTop
    (𝓝 (2 * Scalar.stableDensity 2 0)) := by
  have ht := normalized_markedMass_tendsto acceptanceBinary_critical
    acceptanceBinary_nondegenerate acceptanceBinary_hDA acceptanceOdd_tendsto
    acceptance_full_admissible_odd
  rwa [acceptance_arithFactor] at ht

example : (2 : ℝ) * Scalar.stableDensity 2 0 ≠ 0 :=
  mul_ne_zero (by norm_num)
    (Scalar.stableDensity_zero_pos (by norm_num)).ne'

/-- Off the period-two residue (even `n`, `j = 1`), both the approximation and the finite
event vanish. -/
example {n : ℕ} (hn : Even n) :
    ¬ (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣ (n : ℤ) - 1 := by
  rw [acceptance_arithFactor]
  rintro ⟨d, hd⟩
  rcases hn with ⟨r, rfl⟩
  push_cast at hd
  omega

example {α : ℝ} (hα : 0 < α) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (1 : ℝ) ≤ α * norming (stepLaw acceptanceBinaryPMF) 2 n →
    |(n : ℝ) * (forestLaw acceptanceBinaryPMF 1).real
      (markedForestEvent {0, 2} 1 n) -
        (if (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣ (n : ℤ) - 1 then
          (arithFactor acceptanceBinaryPMF {0, 2} : ℝ) *
            q₁ 2 (1 / markScale acceptanceBinaryPMF {0, 2} 2 n) else 0)| ≤ 1 := by
  obtain ⟨N, hN⟩ := forest_local acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero) hα zero_lt_one
  refine ⟨N, fun n hn he hj => ?_⟩
  have hj' : ((1 : ℕ) : ℝ) ≤ α * norming (stepLaw acceptanceBinaryPMF) 2 n := by
    simpa only [Nat.cast_one] using hj
  have hnot : ¬ (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣ (n : ℤ) - 1 := by
    rw [acceptance_arithFactor]
    rintro ⟨d, hd⟩
    rcases he with ⟨r, rfl⟩
    push_cast at hd
    omega
  rw [ite_eq_right hnot]
  have hh := hN n hn 1 (by omega) hj'
  rw [ite_eq_right (by simpa only [Nat.cast_one] using hnot)] at hh
  simpa only [Nat.cast_one] using hh

example {n : ℕ} (he : Even n) :
    (forestLaw acceptanceBinaryPMF 1).real (markedForestEvent {0, 2} 1 n) = 0 := by
  change (forestLaw acceptanceBinaryPMF 1 (markedForestEvent {0, 2} 1 n)).toReal = 0
  rw [acceptance_full_forest_one_even_null he]
  rfl

private noncomputable def acceptanceMovingJ (k : ℕ) : ℕ :=
  2 * ⌊markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1) / 2⌋₊ + 1

private theorem acceptanceMoving_ratio : Tendsto (fun k =>
    (acceptanceMovingJ k : ℝ) / markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1)) atTop
    (𝓝 1) := by
  have hs := (markScale_atTop acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)).comp
      acceptanceOdd_tendsto
  have hfloor : Tendsto (fun k =>
      (⌊markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1) / 2⌋₊ : ℝ) /
        markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [one_div, div_eq_mul_inv, Function.comp_def, one_mul, mul_comm] using
      (tendsto_nat_floor_mul_div_atTop (R := ℝ) (show 0 ≤ (1 / 2 : ℝ) by norm_num)).comp hs
  have hi : Tendsto (fun k => (1 : ℝ) /
      markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have ht := (hfloor.const_mul (2 : ℝ)).add hi
  norm_num at ht
  apply ht.congr'
  filter_upwards [] with k
  simp [acceptanceMovingJ, add_div]
  ring

private theorem acceptanceMoving_residue : ∀ k : ℕ,
    (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) -
      (acceptanceMovingJ k : ℤ) := by
  intro k
  rw [acceptance_arithFactor]
  refine ⟨(k : ℤ) - ⌊markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1) / 2⌋₊, ?_⟩
  simp only [acceptanceMovingJ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The moving odd forest and the reference-count form have nonzero limits. -/
example : Tendsto (fun k => ((2 * k + 1 : ℕ) : ℝ) *
    (forestLaw acceptanceBinaryPMF (acceptanceMovingJ k)).real
      (markedForestEvent {0, 2} (acceptanceMovingJ k) (2 * k + 1))) atTop
    (𝓝 (2 * q₁ 2 1)) := by
  have ht := moving_forest_local acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)
    acceptanceOdd_tendsto (Eventually.of_forall fun k => by simp [acceptanceMovingJ])
    (Eventually.of_forall acceptanceMoving_residue) acceptanceMoving_ratio
  rwa [acceptance_arithFactor] at ht

example : (2 : ℝ) * q₁ 2 1 ≠ 0 := by
  rw [show (2 : ℝ) * q₁ 2 1 = 2 * Scalar.stableDensity 2 (-1) by
    unfold q₁
    ring]
  exact mul_ne_zero (by norm_num)
    (BGW.StableTrees.stableDensity_pos (θ := 2) (by norm_num) (-1)).ne'

private theorem acceptanceOdd_div_id : Tendsto (fun k : ℕ =>
    ((2 * k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 2) := by
  have hi : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ => (2 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add hi
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp

example : Tendsto (fun k : ℕ => (k : ℝ) *
    (forestLaw acceptanceBinaryPMF (acceptanceMovingJ k)).real
      (markedForestEvent {0, 2} (acceptanceMovingJ k) (2 * k + 1))) atTop
    (𝓝 (q₁ 2 1)) := by
  have ht := moving_forest_reference acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)
    acceptanceOdd_tendsto (show 0 < (2 : ℝ) by norm_num)
    (Eventually.of_forall fun k => by simp [acceptanceMovingJ])
    (Eventually.of_forall acceptanceMoving_residue) acceptanceMoving_ratio acceptanceOdd_div_id
  rw [acceptance_arithFactor] at ht
  convert ht using 1
  norm_num

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
