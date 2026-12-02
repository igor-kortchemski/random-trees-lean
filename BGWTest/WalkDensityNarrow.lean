/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkStopped
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkLocal
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkStrongMarkov
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkDenominator
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkDensity
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkBridgeClock
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeLocal
import BGW.StableTrees.Scalar.DensityPositive
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.LocallyFinite.SizeConditioning
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.SupportLattice

/-! Narrow checks for the arbitrary-mark stopped-walk density interface. -/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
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

private theorem acceptance_admissible_odd (k : ℕ) :
    Admissible acceptanceBinaryPMF (2 * k + 1) := by
  rw [Admissible, bienaymeLaw_sizeEvent_ne_zero_iff]
  exact ⟨acceptanceOddTree k, acceptanceOddTree_size k, acceptanceOddTree_weight k⟩

private theorem acceptance_full_admissible_odd (k : ℕ) :
    ZetaAAdmissible acceptanceBinaryPMF {0, 2} (2 * k + 1) :=
  (zetaAAdmissible_iff_admissible acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass (2 * k + 1)).mpr (acceptance_admissible_odd k)

/-- Null marks exclude every unbounded admissible sequence. -/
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

private theorem acceptance_full_two_not_admissible :
    ¬ ZetaAAdmissible acceptanceBinaryPMF {0, 2} 2 := by
  intro ha
  have hd := admissible_dvd acceptanceBinary_critical acceptanceBinary_nondegenerate ha
  rw [acceptance_arithFactor] at hd
  norm_num at hd

private theorem acceptance_arithFactor_two : arithFactor acceptanceBinaryPMF {2} = 1 := by
  apply Nat.dvd_one.mp
  have hd : (arithFactor acceptanceBinaryPMF {2} : ℤ) ∣ (-1 : ℤ) :=
    GeneralA.Arithmetic.arithFactor_dvd acceptanceBinary_critical
      acceptanceBinary_nondegenerate
      ⟨0, by simp [acceptanceBinaryPMF_apply], Or.inr ⟨by simp, by norm_num⟩⟩
  exact_mod_cast (dvd_neg.mp hd)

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

/-- Null marks rule out positive admissibility. -/
example {n : ℕ} (hn : 1 ≤ n) : ¬ ZetaAAdmissible acceptanceBinaryPMF {1} n := by
  intro ha
  exact (measure_ne_zero_of_admissible acceptanceBinary_critical
    acceptanceBinary_nondegenerate hn ha) acceptanceBinary_null_singleton_one

open BGW.StableTrees.LeafConditioning.LeafLimitsGeneral

private theorem acceptance_unmarked_full :
    GeneralA.MarkedWalk.unmarkedStep (fun k => acceptanceBinaryPMF k) {0, 2} = 0 := by
  classical
  ext s hs
  unfold GeneralA.MarkedWalk.unmarkedStep GeneralA.MarkedWalk.markedStep
  unfold GeneralA.MarkedWalk.weightedStep
  rw [Measure.sum_apply _ hs]
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  by_cases hkA : k ∈ ({0, 2} : Set ℕ)
  · simp [hkA]
  · have hk0 : k ≠ 0 := by intro h; subst k; exact hkA (by simp)
    have hk2 : k ≠ 2 := by intro h; subst k; exact hkA (by simp)
    have hμ : acceptanceBinaryPMF k = 0 := by
      rw [acceptanceBinaryPMF_apply]
      simp [hk0, hk2]
    simp [hμ]

private theorem acceptance_marked_full :
    GeneralA.MarkedWalk.markedStep (fun k => acceptanceBinaryPMF k) {0, 2} =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ) := by
  classical
  ext s hs
  unfold GeneralA.MarkedWalk.markedStep GeneralA.MarkedWalk.weightedStep
  rw [Measure.sum_apply _ hs, tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · simp only [acceptanceBinaryPMF_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [Measure.add_apply]
  · intro k hk
    have hk0 : k ≠ 0 := by intro h; subst k; exact hk (by simp)
    have hk2 : k ≠ 2 := by intro h; subst k; exact hk (by simp)
    simp [hk0, hk2]

private theorem acceptance_block_full :
    blockStep acceptanceBinaryPMF {0, 2} =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ) := by
  unfold blockStep GeneralA.Regroup.blockLaw
  rw [acceptance_marked_full, acceptance_unmarked_full]
  have hz : (Measure.sum fun k : ℕ => intWalk (0 : Measure ℤ) k) = Measure.dirac 0 := by
    classical
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single 0]
    · simp [intWalk]
    · intro k hk
      cases k <;> simp_all [intWalk, Measure.conv_zero]
  rw [hz, Measure.conv_dirac]
  simp

private theorem acceptance_full_atoms (n : ℕ) (j : ℤ) :
    chiA acceptanceBinaryPMF {0, 2} n j =
      intWalk ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) n {-1 - j} := by
  rw [chiA_eq_blockWalk, acceptance_block_full]

private theorem acceptance_full_succ (n : ℕ) (z : ℤ) :
    intWalk ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) (n + 1) {z} =
      (1 / 2 : ℝ≥0∞) *
        (intWalk ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) n {z + 1} +
         intWalk ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) n {z - 1}) := by
  rw [intWalk, Measure.conv_add, Measure.conv_smul_right, Measure.conv_smul_right,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.conv_dirac, Measure.conv_dirac]
  · have h1 := Measure.map_apply
        (μ := intWalk ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) n)
        (f := fun x : ℤ => x + -1) (by fun_prop) (measurableSet_singleton z)
    have h2 := Measure.map_apply (μ := intWalk ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) n)
        (f := fun x : ℤ => x + 1) (by fun_prop) (measurableSet_singleton z)
    rw [h1, h2]
    have e1 : (fun x : ℤ => x + -1) ⁻¹' {z} = {z + 1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    have e2 : (fun x : ℤ => x + 1) ⁻¹' {z} = {z - 1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [e1, e2, smul_eq_mul, smul_eq_mul, ← mul_add]

private theorem acceptance_full_zero (z : ℤ) :
    intWalk ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) 0 {z} = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst z
    simp [intWalk]
  · have h0 : (0 : ℤ) ∉ ({z} : Set ℤ) := by simpa [Set.mem_singleton_iff] using Ne.symm hz
    simp [intWalk, Measure.dirac_apply', hz, h0]

private theorem acceptance_inv_eight : (8 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ 3 := by
  rw [acceptance_inv_eight_prod]
  ring

private theorem acceptance_inv_four : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ 2 := by
  rw [acceptance_inv_four_prod]
  ring

private theorem acceptance_chi_three_zero :
    chiA acceptanceBinaryPMF {0, 2} 3 0 = 3 / 8 := by
  rw [acceptance_full_atoms]
  simp_rw [acceptance_full_succ, acceptance_full_zero]
  norm_num [acceptance_inv_eight_prod, acceptance_inv_four_prod]
  simp only [div_eq_mul_inv, acceptance_inv_eight]
  ring

private theorem acceptance_chi_three_minus_two :
    chiA acceptanceBinaryPMF {0, 2} 3 (-2) = 3 / 8 := by
  rw [acceptance_full_atoms]
  simp_rw [acceptance_full_succ, acceptance_full_zero]
  norm_num [acceptance_inv_eight_prod, acceptance_inv_four_prod]
  simp only [div_eq_mul_inv, acceptance_inv_eight]
  ring

private theorem acceptance_chi_three_two :
    chiA acceptanceBinaryPMF {0, 2} 3 2 = 1 / 8 := by
  rw [acceptance_full_atoms]
  simp_rw [acceptance_full_succ, acceptance_full_zero]
  norm_num [acceptance_inv_eight_prod, acceptance_inv_four_prod]

private theorem acceptance_chi_one_zero :
    chiA acceptanceBinaryPMF {0, 2} 1 0 = 1 / 2 := by
  rw [acceptance_full_atoms]
  simp_rw [acceptance_full_succ, acceptance_full_zero]
  norm_num [acceptance_inv_four_prod]

private theorem acceptance_chi_two_zero :
    chiA acceptanceBinaryPMF {0, 2} 2 0 = 0 := by
  rw [acceptance_full_atoms]
  simp_rw [acceptance_full_succ, acceptance_full_zero]
  norm_num [acceptance_inv_eight_prod, acceptance_inv_four_prod]

private theorem acceptance_chi_two_minus_one :
    chiA acceptanceBinaryPMF {0, 2} 2 (-1) = 1 / 2 := by
  rw [acceptance_full_atoms]
  simp_rw [acceptance_full_succ, acceptance_full_zero]
  norm_num [acceptance_inv_eight_prod, acceptance_inv_four_prod]

  rw [show (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 by
    simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)), mul_one]
private theorem acceptance_chi_two_one :
    chiA acceptanceBinaryPMF {0, 2} 2 1 = 1 / 4 := by
  rw [acceptance_full_atoms]
  simp_rw [acceptance_full_succ, acceptance_full_zero]
  norm_num [acceptance_inv_eight_prod, acceptance_inv_four_prod]

private theorem acceptance_real_attraction :
    IsRealStableAttracted (realOffspringStepLaw acceptanceBinaryPMF) 2
      (norming (stepLaw acceptanceBinaryPMF) 2) := by
  exact (Attraction.stableDomain_norming_finiteVariance acceptanceBinary_critical
    acceptanceBinary_nondegenerate acceptanceBinary_memLp).isRealStableAttracted

example {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℤ,
      |markScale acceptanceBinaryPMF {0, 2} 2 n *
          (chiA acceptanceBinaryPMF {0, 2} n j).toReal -
        (if (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣ (n : ℤ) - 1 - j then
          (arithFactor acceptanceBinaryPMF {0, 2} : ℝ) * Scalar.stableDensity 2
            (-((j : ℝ) / markScale acceptanceBinaryPMF {0, 2} 2 n)) else 0)| ≤ ε := by
  apply chiA_local_signed acceptanceBinary_critical acceptanceBinary_hDA _ hε
  rw [acceptanceBinary_full_mass]
  exact one_ne_zero

example : Tendsto (fun k => markScale acceptanceBinaryPMF {0, 2} 2 (2 * k + 1) *
    (chiA acceptanceBinaryPMF {0, 2} (2 * k + 1) 0).toReal) atTop
    (𝓝 ((arithFactor acceptanceBinaryPMF {0, 2} : ℝ) * Scalar.stableDensity 2 0)) :=
  chi_zero_asymp acceptanceBinary_critical acceptanceBinary_hDA acceptanceOdd_tendsto
    acceptance_full_admissible_odd

example {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {f : ℕ → Skorokhod.D a ℝ} {g : Skorokhod.D a ℝ} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun k => clockPrefixDensity acceptanceBinaryPMF {0, 2}
      (norming (stepLaw acceptanceBinaryPMF) 2) (2 * k + 1) ha (f k)) atTop
      (𝓝 (ENNReal.ofReal (bridgePrefixWeight 2 a ha.le g))) :=
  tendsto_clockPrefixDensity acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_real_attraction acceptanceOdd_tendsto acceptance_full_admissible_odd ha ha1 hf

example {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun k => (aBridgeLaw acceptanceBinaryPMF {0, 2} (2 * k + 1)).map
      (aClockPath {0, 2} (acceptanceBinaryPMF.toMeasure {0, 2}).toReal
        (norming (stepLaw acceptanceBinaryPMF) 2) (2 * k + 1) ha)) atTop
      (𝓝 ((stableBridgeLaw 2).map (Skorokhod.restrict ha1.le))) :=
  tendsto_aClockPath_bridge acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_real_attraction acceptanceOdd_tendsto acceptance_full_admissible_odd ha ha1

private def acceptanceConst {a : ℝ} (x : ℝ) : Skorokhod.D a ℝ :=
  Skorokhod.ofContinuous (ContinuousMap.const _ x)

private theorem acceptance_project_two : Residue.project 2 1 0 = 1 := by
  norm_num [Residue.project]

example : clockPrefixDensity acceptanceBinaryPMF {0, 2} (fun _ => 1) 3
    (by norm_num : (0 : ℝ) < 1 / 2) (acceptanceConst (-1)) = 4 / 3 := by
  norm_num [clockPrefixDensity, acceptanceBinary_full_mass, acceptance_arithFactor,
    acceptanceConst, Skorokhod.ofContinuous, Residue.project, acceptance_chi_three_zero,
    acceptance_chi_two_minus_one]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

example : clockPrefixDensity acceptanceBinaryPMF {0, 2} (fun _ => 1) 3
    (by norm_num : (0 : ℝ) < 1 / 2) (acceptanceConst 0) = 2 / 3 := by
  norm_num [clockPrefixDensity, acceptanceBinary_full_mass, acceptance_arithFactor,
    acceptanceConst, Skorokhod.ofContinuous, Residue.project, acceptance_chi_three_zero,
    acceptance_chi_two_one]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

example : clockPrefixDensity acceptanceBinaryPMF {0, 2} (fun _ => 1) 3
    (by norm_num : (0 : ℝ) < 1 / 2) (acceptanceConst 1) = 2 / 3 := by
  norm_num [clockPrefixDensity, acceptanceBinary_full_mass, acceptance_arithFactor,
    acceptanceConst, Skorokhod.ofContinuous, Residue.project, acceptance_chi_three_zero,
    acceptance_chi_two_one]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

example : Measurable (clockPrefixDensity acceptanceBinaryPMF {0, 2} (fun _ => 1) 3
    (by norm_num : (0 : ℝ) < 1 / 2)) :=
  measurable_clockPrefixDensity _ _ _ _ _

example (μ : PMF ℕ) (A : Set ℕ) (j : ℤ) :
    chiA μ A 0 j = if j = -1 then 1 else 0 := chiA_zero_count μ A j

example (A : Set ℕ) : aStopEvent A 0 0 = Set.univ := by
  ext ω
  simp only [aStopEvent, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
  exact ⟨0, by simp [IsAMarkTime, walkACount], by simp [walkSum]⟩

example (A : Set ℕ) (z : ℤ) (hz : z ≠ 0) : aStopEvent A 0 z = ∅ := by
  ext ω
  simp only [aStopEvent, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
  rintro ⟨k, hk, hs⟩
  have hk0 : k = 0 := by
    by_contra hk0
    have := hk.2 0 (Nat.pos_of_ne_zero hk0)
    omega
  subst k
  exact hz (by simpa [walkSum] using hs.symm)

example (A : Set ℕ) (ω : ℕ → ℕ) (n : ℕ) :
    (timeE A ω n).toNat = aMarkTime A n ω := timeE_toNat A ω n

example : timeE {1} (fun _ => 0) 1 = ⊤ := by
  unfold timeE walkLeafTime
  simp [walkLeafCount, markIndicator]

example : (timeE {1} (fun _ => 0) 1).toNat = 0 ∧
    stopPos {1} (fun _ => 0) 1 = 0 ∧ stopPath {1} (fun _ => 0) 1 = [0] := by
  have ht : timeE {1} (fun _ => 0) 1 = ⊤ := by
    unfold timeE walkLeafTime
    simp [walkLeafCount, markIndicator]
  simp [stopPos, stopPath, ht, walkSum]

example (A : Set ℕ) (ω : ℕ → ℕ) :
    timeE A ω 0 = 0 ∧ (timeE A ω 0).toNat = 0 ∧
      stopPos A ω 0 = 0 ∧ stopPath A ω 0 = [0] := by
  have ht : timeE A ω 0 = 0 := by
    unfold timeE walkLeafTime
    apply le_antisymm
    · exact iInf_le_of_le 0 (iInf_le_of_le (by simp [walkLeafCount]) (by simp))
    · exact bot_le
  simp [stopPos, stopPath, ht, walkSum]

example : ¬ ZetaAAdmissible acceptanceBinaryPMF {1} 1 := by
  intro ha
  exact (measure_ne_zero_of_admissible acceptanceBinary_critical
    acceptanceBinary_nondegenerate (by omega) ha) acceptanceBinary_null_singleton_one

example {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible acceptanceBinaryPMF {1} (q k)) : False :=
  (measure_ne_zero_of_sequence acceptanceBinary_critical acceptanceBinary_nondegenerate
    hqtop hq) acceptanceBinary_null_singleton_one

example : (aBridgeLaw acceptanceBinaryPMF {1} 1 : Measure (ℕ → ℕ)) =
    Measure.dirac (fun _ => 0) := by
  have hm : iidWalk acceptanceBinaryPMF (bridgeAtAMark {1} 1) = 0 := by
    by_contra hm
    have ha := (bridgeAtAMark_ne_zero_iff acceptanceBinaryPMF {1} (by omega)).mp hm
    exact (measure_ne_zero_of_admissible acceptanceBinary_critical
      acceptanceBinary_nondegenerate (by omega) ha) acceptanceBinary_null_singleton_one
  have he : aBridgeLaw acceptanceBinaryPMF {1} 1 =
      ⟨Measure.dirac (fun _ => 0), inferInstance⟩ := by
    unfold aBridgeLaw
    exact dite_eq_right (not_not_intro hm)
  rw [he]
  rfl

example (μ : PMF ℕ) (n : ℕ) (j : ℤ) : chiA μ {0} n j = chi μ n j :=
  chiA_singleton_zero μ n j

example (μ : PMF ℕ) (n : ℕ) : aBridgeLaw μ {0} n = bridgeWalkLaw μ n :=
  aBridgeLaw_singleton_zero μ n

example (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (f : Skorokhod.D a ℝ) :
    clockPrefixDensity μ {0} B n ha f = BridgeLattice.clockPrefixDensity μ B n ha f :=
  clockPrefixDensity_singleton_zero μ B n ha f

private theorem acceptance_marked_two :
    GeneralA.MarkedWalk.markedStep (fun k => acceptanceBinaryPMF k) {2} =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℤ) := by
  ext s hs
  unfold GeneralA.MarkedWalk.markedStep GeneralA.MarkedWalk.weightedStep
  rw [Measure.sum_apply _ hs, tsum_eq_single 2]
  · simp [acceptanceBinaryPMF_apply]
  · intro k hk
    by_cases hk0 : k = 0
    · subst k
      simp
    · have hk2 : k ≠ 2 := hk
      simp [hk2]

private theorem acceptance_unmarked_two :
    GeneralA.MarkedWalk.unmarkedStep (fun k => acceptanceBinaryPMF k) {2} =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℤ) := by
  ext s hs
  unfold GeneralA.MarkedWalk.unmarkedStep GeneralA.MarkedWalk.markedStep
  unfold GeneralA.MarkedWalk.weightedStep
  rw [Measure.sum_apply _ hs, tsum_eq_single 0]
  · simp [acceptanceBinaryPMF_apply]
  · intro k hk
    have hk0 : k ≠ 0 := hk
    by_cases hk2 : k = 2
    · subst k
      simp
    · simp [acceptanceBinaryPMF_apply, hk0, hk2]

private theorem acceptance_unmarked_two_walk (n : ℕ) :
    intWalk ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℤ)) n =
      ((2 : ℝ≥0∞)⁻¹ ^ n) • Measure.dirac (-(n : ℤ)) := by
  induction n with
  | zero => simp [intWalk]
  | succ n ih =>
      rw [intWalk, ih, Measure.conv_smul_left, Measure.conv_smul_right,
        Measure.dirac_conv_dirac, smul_smul]
      congr 1
      · rw [pow_succ, mul_comm]
      · congr 1
        push_cast
        ring

private theorem acceptance_block_two :
    blockStep acceptanceBinaryPMF {2} = Measure.sum fun q : ℕ =>
      ((2 : ℝ≥0∞)⁻¹ ^ (q + 1)) • Measure.dirac (1 - (q : ℤ)) := by
  unfold blockStep GeneralA.Regroup.blockLaw
  rw [acceptance_marked_two, acceptance_unmarked_two, GeneralA.Regroup.conv_sum_right]
  congr 1
  funext q
  rw [acceptance_unmarked_two_walk, Measure.conv_smul_left, Measure.conv_smul_right,
    Measure.dirac_conv_dirac, smul_smul]
  congr 1
  · rw [pow_succ, mul_comm]

private theorem acceptance_chi_partial (j : ℤ) (hj : -2 ≤ j) :
    chiA acceptanceBinaryPMF {2} 1 j = (2 : ℝ≥0∞) ^ (-(j + 3)) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = (q : ℤ) - 2 := by
    have hq : 0 ≤ j + 2 := by omega
    exact ⟨(j + 2).toNat, by omega⟩
  rw [chiA_eq_blockWalk, acceptance_block_two]
  simp only [intWalk, Measure.dirac_conv, zero_add, Measure.map_id']
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single q]
  · have he : (1 : ℤ) - q = -1 - ((q : ℤ) - 2) := by omega
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _
      (measurableSet_singleton _), he, Set.indicator_of_mem (Set.mem_singleton _),
      Pi.one_apply, mul_one]
    rw [show -((q : ℤ) - 2 + 3) = -((q + 1 : ℕ) : ℤ) by push_cast; ring,
      ENNReal.zpow_neg, zpow_natCast, ← ENNReal.inv_pow]
  · intro q' hq
    have he : (1 : ℤ) - q' ≠ -1 - ((q : ℤ) - 2) := by omega
    simp [Measure.smul_apply, Measure.dirac_apply', he]

private theorem acceptance_chi_partial_small (j : ℤ) (hj : j < -2) :
    chiA acceptanceBinaryPMF {2} 1 j = 0 := by
  rw [chiA_eq_blockWalk, acceptance_block_two]
  simp only [intWalk, Measure.dirac_conv, zero_add, Measure.map_id']
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  apply ENNReal.tsum_eq_zero.mpr
  intro q
  have he : (1 : ℤ) - q ≠ -1 - j := by omega
  simp [Measure.smul_apply, Measure.dirac_apply', he]

example : chiA acceptanceBinaryPMF {2} 1 (-2) = 1 / 2 := by
  rw [acceptance_chi_partial _ (by omega)]
  norm_num [zpow_neg, zpow_natCast, one_div, zpow_one, zpow_neg_one, zpow_negSucc]

example : chiA acceptanceBinaryPMF {2} 1 0 = 1 / 8 := by
  rw [acceptance_chi_partial _ (by omega)]
  norm_num [zpow_neg, zpow_natCast, acceptance_inv_eight, inv_pow, zpow_negSucc]
  rw [show (-3 : ℤ) = Int.negSucc 2 by rfl, zpow_negSucc]
  norm_num [acceptance_inv_eight]

example : chiA acceptanceBinaryPMF {2} 1 (-3) = 0 :=
  acceptance_chi_partial_small _ (by omega)

private theorem ae_avoids_null_marks {μ : PMF ℕ} {A : Set ℕ} (hA : μ.toMeasure A = 0) :
    ∀ᵐ ω ∂iidWalk μ, ∀ i, ω i ∉ A := by
  have hi : ∀ i : ℕ, ∀ᵐ ω ∂iidWalk μ, ω i ∉ A := by
    intro i
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ.toMeasure) i
    have hμ : ∀ᵐ x ∂μ.toMeasure, x ∉ A := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hA
    exact hmp.quasiMeasurePreserving.ae hμ
  exact ae_all_iff.2 hi

example {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : chiA acceptanceBinaryPMF {1} n j = 0 := by
  have hae := ae_avoids_null_marks acceptanceBinary_null_singleton_one
  have hbad : iidWalk acceptanceBinaryPMF {ω | ¬ ∀ i, ω i ∉ ({1} : Set ℕ)} = 0 := by
    rw [← ae_iff]
    exact hae
  rw [chiA]
  apply measure_mono_null ?_ hbad
  intro ω hω hall
  obtain ⟨k, hk, _⟩ := hω
  have hc := hk.1
  simp [walkACount, hall] at hc
  omega

private theorem acceptance_exact_conditional_density :
    ∫⁻ ω, (1 : List ℤ → ℝ≥0∞) (stopPath {0, 2} ω 1)
        ∂((iidWalk acceptanceBinaryPMF)[|stopEvent {0, 2} 3 (-1)]) =
      ∫⁻ ω, (1 : List ℤ → ℝ≥0∞) (stopPath {0, 2} ω 1) *
        (chiA acceptanceBinaryPMF {0, 2} 2 (stopPos {0, 2} ω 1) /
          chiA acceptanceBinaryPMF {0, 2} 3 0) ∂iidWalk acceptanceBinaryPMF := by
  apply lintegral_cond_stopEvent_eq_mul_chiA_div {0, 2} _
    (n := 3) (k := 1) (by omega) _ (fun _ => 1)
  · rw [acceptanceBinary_full_mass]
    exact one_ne_zero
  · rw [acceptance_chi_three_zero]
    norm_num

private theorem acceptance_exact_bridge_density :
    ∫⁻ ω, (1 : List ℤ → ℝ≥0∞) (stopPath {0, 2} ω 1)
        ∂(aBridgeLaw acceptanceBinaryPMF {0, 2} 3).toMeasure =
      ∫⁻ ω, (1 : List ℤ → ℝ≥0∞) (stopPath {0, 2} ω 1) *
        (chiA acceptanceBinaryPMF {0, 2} 2 (stopPos {0, 2} ω 1) /
          chiA acceptanceBinaryPMF {0, 2} 3 0) ∂iidWalk acceptanceBinaryPMF := by
  apply lintegral_bridge_stopPath {0, 2} _ (n := 3) (k := 1)
    (acceptance_full_admissible_odd 1) (by omega) (fun _ => 1)
  rw [acceptanceBinary_full_mass]
  exact one_ne_zero

private theorem acceptance_stopPos_first {d : ℕ} (hd : d ∈ ({0, 2} : Set ℕ))
    {ω : ℕ → ℕ} (hω : ω 0 = d) : stopPos {0, 2} ω 1 = (d : ℤ) - 1 := by
  have hm : IsAMarkTime {0, 2} 1 ω 1 :=
    (last_mark_iff {0, 2} 0 ω 0).2 ⟨by simp [walkACount], by simpa [hω] using hd⟩
  simp [stopPos, timeE_toNat, aMarkTime_eq hm, walkSum, hω]

private theorem acceptance_iidWalk_apply_zero (d : ℕ) :
    iidWalk acceptanceBinaryPMF {ω | ω 0 = d} = acceptanceBinaryPMF d := by
  change (Measure.infinitePi fun _ : ℕ => acceptanceBinaryPMF.toMeasure)
    ((fun ω : ℕ → ℕ => ω 0) ⁻¹' {d}) = acceptanceBinaryPMF d
  rw [(measurePreserving_eval_infinitePi
    (fun _ : ℕ => acceptanceBinaryPMF.toMeasure) 0).measure_preimage
      (measurableSet_singleton d).nullMeasurableSet]
  exact PMF.toMeasure_apply_singleton acceptanceBinaryPMF d (measurableSet_singleton d)

private theorem acceptance_measurable_zero (d : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | ω 0 = d} := by
  change MeasurableSet ((fun ω : ℕ → ℕ => ω 0) ⁻¹' {d})
  exact (measurable_pi_apply 0) (measurableSet_singleton d)

private theorem acceptance_weighted_first_zero :
    ∫⁻ ω in {ω | ω 0 = 0},
      chiA acceptanceBinaryPMF {0, 2} 2 (stopPos {0, 2} ω 1) /
        chiA acceptanceBinaryPMF {0, 2} 3 0 ∂iidWalk acceptanceBinaryPMF = 2 / 3 := by
  rw [setLIntegral_congr_fun (acceptance_measurable_zero 0) (g := fun _ => 4 / 3) (fun ω hω => by
    rw [acceptance_stopPos_first (by simp) hω]
    change chiA acceptanceBinaryPMF {0, 2} 2 (-1) /
      chiA acceptanceBinaryPMF {0, 2} 3 0 = 4 / 3
    rw [acceptance_chi_two_minus_one, acceptance_chi_three_zero]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv])]
  rw [setLIntegral_const, acceptance_iidWalk_apply_zero]
  norm_num [acceptanceBinaryPMF_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem acceptance_weighted_first_two :
    ∫⁻ ω in {ω | ω 0 = 2},
      chiA acceptanceBinaryPMF {0, 2} 2 (stopPos {0, 2} ω 1) /
        chiA acceptanceBinaryPMF {0, 2} 3 0 ∂iidWalk acceptanceBinaryPMF = 1 / 3 := by
  rw [setLIntegral_congr_fun (acceptance_measurable_zero 2) (g := fun _ => 2 / 3) (fun ω hω => by
    rw [acceptance_stopPos_first (by simp) hω]
    change chiA acceptanceBinaryPMF {0, 2} 2 1 /
      chiA acceptanceBinaryPMF {0, 2} 3 0 = 2 / 3
    rw [acceptance_chi_two_one, acceptance_chi_three_zero]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv])]
  rw [setLIntegral_const, acceptance_iidWalk_apply_zero]
  norm_num [acceptanceBinaryPMF_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private def acceptanceTerminalEvent {a : ℝ} (ha : 0 < a) : Set (Skorokhod.D a ℝ) :=
  {f | f ⟨a, ha.le, le_rfl⟩ = -1}

private theorem measurableSet_acceptanceTerminalEvent {a : ℝ} (ha : 0 < a) :
    MeasurableSet (acceptanceTerminalEvent ha) := by
  exact Skorokhod.measurable_eval ⟨a, ha.le, le_rfl⟩ (measurableSet_singleton (-1))

private theorem acceptance_terminal_preimage :
    (aClockPath {0, 2} (acceptanceBinaryPMF.toMeasure {0, 2}).toReal
        (fun _ => 1) 3 (by norm_num : (0 : ℝ) < 1 / 2)) ⁻¹'
      acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2) =
    {ω | stopPos {0, 2} ω 1 = -1} := by
  ext ω
  change aClockPath {0, 2} (acceptanceBinaryPMF.toMeasure {0, 2}).toReal
      (fun _ => 1) 3 (by norm_num : (0 : ℝ) < 1 / 2) ω
        ⟨1 / 2, by norm_num, le_rfl⟩ = -1 ↔ _
  rw [aClockPath_end]
  norm_num [acceptanceBinary_full_mass]
  norm_cast

private theorem acceptance_stopPos_eq_stopEvent :
    {ω | stopPos {0, 2} ω 1 = -1} = stopEvent {0, 2} 1 (-1) := by
  ext ω
  simp only [Set.mem_ofPred_eq, stopEvent]
  constructor
  · intro h
    refine ⟨?_, h⟩
    intro ht
    unfold stopPos at h
    rw [ht] at h
    norm_num [walkSum] at h
  · intro h
    exact h.2

private theorem acceptance_terminal_mass :
    iidWalk acceptanceBinaryPMF {ω | stopPos {0, 2} ω 1 = -1} = 1 / 2 := by
  rw [acceptance_stopPos_eq_stopEvent]
  calc
    iidWalk acceptanceBinaryPMF (stopEvent {0, 2} 1 (-1)) =
        chiA acceptanceBinaryPMF {0, 2} 1 0 := by
      simpa using (chiA_eq_stopEvent acceptanceBinaryPMF {0, 2} 1 0).symm
    _ = 1 / 2 := acceptance_chi_one_zero

private theorem acceptance_bridge_coe :
    (aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ)) =
      (iidWalk acceptanceBinaryPMF)[|bridgeAtAMark {0, 2} 3] :=
  coe_aBridgeLaw (by omega) (acceptance_full_admissible_odd 1)

example :
    ((aBridgeLaw acceptanceBinaryPMF {0, 2} 3).map
      (aClockPath {0, 2} (acceptanceBinaryPMF.toMeasure {0, 2}).toReal
        (fun _ => 1) 3 (by norm_num : (0 : ℝ) < 1 / 2))).toMeasure
        (acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2)) = 2 / 3 := by
  have hadm : ZetaAAdmissible acceptanceBinaryPMF {0, 2} 3 :=
    acceptance_full_admissible_odd 1
  have hB : (fun _ : ℕ => (1 : ℝ)) ⌊(3 : ℝ) /
      (acceptanceBinaryPMF.toMeasure {0, 2}).toReal⌋₊ ≠ 0 := by simp
  have hmap := map_clockPath_eq_withDensity acceptanceBinary_critical
    acceptanceBinary_nondegenerate (n := 3) (by omega) hadm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun _ => 1) hB
  have hformula := clockPrefixDensity_clockPath (B := fun _ => 1)
    acceptanceBinary_critical acceptanceBinary_nondegenerate hadm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hB
  have hX := measurable_aClockPath {0, 2}
    (acceptanceBinaryPMF.toMeasure {0, 2}).toReal (fun _ => 1) 3
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hs := measurableSet_acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hmap, ProbabilityMeasure.toMeasure_map, withDensity_apply _ hs,
    ← lintegral_indicator hs,
    lintegral_map ((measurable_clockPrefixDensity acceptanceBinaryPMF {0, 2}
      (fun _ => 1) 3 (by norm_num : (0 : ℝ) < 1 / 2)).indicator hs) hX]
  calc
    (∫⁻ ω, (acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2)).indicator
        (clockPrefixDensity acceptanceBinaryPMF {0, 2} (fun _ => 1) 3
          (by norm_num : (0 : ℝ) < 1 / 2))
        (aClockPath {0, 2} (acceptanceBinaryPMF.toMeasure {0, 2}).toReal
          (fun _ => 1) 3 (by norm_num : (0 : ℝ) < 1 / 2) ω) ∂walkLawPM acceptanceBinaryPMF) =
      ∫⁻ ω, ((aClockPath {0, 2} (acceptanceBinaryPMF.toMeasure {0, 2}).toReal
          (fun _ => 1) 3 (by norm_num : (0 : ℝ) < 1 / 2)) ⁻¹'
        acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2)).indicator
          (fun _ => (4 / 3 : ℝ≥0∞)) ω ∂iidWalk acceptanceBinaryPMF := by
        apply lintegral_congr_ae
        filter_upwards [hformula] with ω hω
        by_cases hmem : aClockPath {0, 2} (acceptanceBinaryPMF.toMeasure {0, 2}).toReal
            (fun _ => 1) 3 (by norm_num : (0 : ℝ) < 1 / 2) ω ∈
            acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2)
        · have hmem' : ω ∈ (aClockPath {0, 2}
              (acceptanceBinaryPMF.toMeasure {0, 2}).toReal (fun _ => 1) 3
              (by norm_num : (0 : ℝ) < 1 / 2)) ⁻¹'
              acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2) := hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hω]
          have hp : stopPos {0, 2} ω 1 = -1 :=
            (Set.ext_iff.mp acceptance_terminal_preimage ω).mp hmem'
          norm_num [hp, acceptance_chi_two_minus_one, acceptance_chi_three_zero]
          apply (ENNReal.toReal_eq_toReal_iff'
            (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by finiteness)).mp
          norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]
        · have hmem' : ω ∉ (aClockPath {0, 2}
              (acceptanceBinaryPMF.toMeasure {0, 2}).toReal (fun _ => 1) 3
              (by norm_num : (0 : ℝ) < 1 / 2)) ⁻¹'
              acceptanceTerminalEvent (by norm_num : (0 : ℝ) < 1 / 2) := hmem
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    _ = 2 / 3 := by
      rw [lintegral_indicator (hX hs), setLIntegral_const,
        acceptance_terminal_preimage, acceptance_terminal_mass]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_mul]

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
