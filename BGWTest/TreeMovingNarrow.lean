/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMoving
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeResidue
import BGW.StableTrees.Scalar.DensityPositive
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.LocallyFinite.SizeConditioning
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.SupportLattice

/-! Checks for moving marked-forest limits and pending-tree lattice projections. -/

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

private theorem fullBinaryTree_size_eq {t : PlaneTree} (hf : FullBinaryTree t) :
    t.size = 2 * PlaneTree.treeACount {2} t + 1 := by
  induction hf with
  | leaf => norm_num [PlaneTree.treeACount, PlaneTree.leaf]
  | @node a b ha hb iha ihb =>
    rw [fullBinaryTree_count_node]
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega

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


private def acceptanceQ (k : ℕ) : ℕ := 2 * k + 1

private def acceptanceU (k : ℕ) : ℕ := 2 * acceptanceQ k

private noncomputable def acceptanceM (k : ℕ) : ℝ :=
  markScale acceptanceBinaryPMF {0, 2} 2 (acceptanceQ k)

private noncomputable def acceptanceEvenJ (k : ℕ) : ℕ := 2 * ⌊acceptanceM k / 2⌋₊

private noncomputable def acceptanceOddJ (k : ℕ) : ℕ := acceptanceEvenJ k + 1

private theorem acceptanceQ_tendsto : Tendsto acceptanceQ atTop atTop := by
  change Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop
  exact acceptanceOdd_tendsto

private theorem acceptanceU_tendsto : Tendsto acceptanceU atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [acceptanceQ_tendsto.eventually_ge_atTop b] with k hk
  dsimp only [acceptanceU]
  omega

private theorem acceptanceU_div_Q : Tendsto (fun k => (acceptanceU k : ℝ) /
    acceptanceQ k) atTop (𝓝 2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [] with k
  simp only [acceptanceU, acceptanceQ, Nat.cast_mul, Nat.cast_ofNat]
  have hq : ((acceptanceQ k : ℕ) : ℝ) ≠ 0 := by
    simp only [acceptanceQ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    positivity
  field_simp

private theorem acceptanceM_tendsto : Tendsto acceptanceM atTop atTop :=
  (markScale_atTop acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)).comp
    acceptanceQ_tendsto

/-- 1. Divergence and stable scale transport, specialized to the Gaussian square root. -/
example : Tendsto acceptanceU atTop atTop := acceptanceU_tendsto

example : Tendsto (fun k => markScale acceptanceBinaryPMF {0, 2} 2 (acceptanceU k) /
    markScale acceptanceBinaryPMF {0, 2} 2 (acceptanceQ k)) atTop
    (𝓝 ((2 : ℝ) ^ (1 / (2 : ℝ)))) :=
  markScale_ratio acceptanceBinary_critical
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)
    acceptanceQ_tendsto (by norm_num) acceptanceU_div_Q

example : Tendsto (fun k => markScale acceptanceBinaryPMF {0, 2} 2 (acceptanceU k) /
    markScale acceptanceBinaryPMF {0, 2} 2 (acceptanceQ k)) atTop (𝓝 (√2)) := by
  simpa only [← Real.sqrt_eq_rpow] using
    (markScale_ratio acceptanceBinary_critical
      acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)
      acceptanceQ_tendsto (by norm_num) acceptanceU_div_Q)

private theorem acceptanceFloor_ratio : Tendsto (fun k =>
    (⌊acceptanceM k / 2⌋₊ : ℝ) / acceptanceM k) atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa only [one_div, div_eq_mul_inv, Function.comp_def, one_mul, mul_comm] using
    (tendsto_nat_floor_mul_div_atTop (R := ℝ)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)).comp acceptanceM_tendsto

private theorem acceptanceEven_ratio : Tendsto (fun k =>
    (acceptanceEvenJ k : ℝ) / acceptanceM k) atTop (𝓝 1) := by
  have ht := acceptanceFloor_ratio.const_mul (2 : ℝ)
  norm_num at ht
  apply ht.congr'
  filter_upwards [] with k
  simp only [acceptanceEvenJ, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem acceptanceOdd_ratio : Tendsto (fun k =>
    (acceptanceOddJ k : ℝ) / acceptanceM k) atTop (𝓝 1) := by
  have hi : Tendsto (fun k => (1 : ℝ) / acceptanceM k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop acceptanceM_tendsto
  have ht := acceptanceEven_ratio.add hi
  norm_num at ht
  apply ht.congr'
  filter_upwards [] with k
  simp only [acceptanceOddJ, Nat.cast_add, Nat.cast_one, add_div, one_div]

private theorem acceptanceEven_pos : ∀ᶠ k in atTop, 1 ≤ acceptanceEvenJ k := by
  filter_upwards [acceptanceEven_ratio.eventually (eventually_gt_nhds zero_lt_one),
    acceptanceM_tendsto.eventually (eventually_gt_atTop 0)] with k hj hM
  have hj' : (0 : ℝ) < acceptanceEvenJ k := (div_pos_iff_of_pos_right hM).mp hj
  exact_mod_cast hj'

private theorem acceptanceEven_residue : ∀ k : ℕ,
    (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣
      (acceptanceU k : ℤ) - acceptanceEvenJ k := by
  intro k
  rw [acceptance_arithFactor]
  refine ⟨(acceptanceQ k : ℤ) - ⌊acceptanceM k / 2⌋₊, ?_⟩
  simp only [acceptanceU, acceptanceEvenJ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- 2. The even moving endpoint gives the positive scaled Kendall-kernel limit. -/
example : Tendsto (fun k => (acceptanceQ k : ℝ) *
    (forestLaw acceptanceBinaryPMF (acceptanceEvenJ k)).real
      (markedForestEvent {0, 2} (acceptanceEvenJ k) (acceptanceU k))) atTop
    (𝓝 (2 * LeafConditioning.qKernel 2 2 1)) := by
  have ht := moving_forest_limit acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)
    acceptanceQ_tendsto (by norm_num) acceptanceU_div_Q acceptanceEven_ratio
    acceptanceEven_pos (Eventually.of_forall acceptanceEven_residue)
  rwa [acceptance_arithFactor] at ht

example : 0 < 2 * LeafConditioning.qKernel 2 2 1 := by
  apply mul_pos (by norm_num)
  rw [LocalEstimates.SizeTailKernel.qKernel_scaling (by norm_num : (0 : ℝ) < 2),
    LeafConditioning.qKernel_one]
  simp only [one_mul]
  exact mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (BGW.StableTrees.stableDensity_pos (θ := 2) (by norm_num) _))

example (k : ℕ) :
    pendingProject 2 (acceptanceU k) 0 (acceptanceOddJ k) = acceptanceOddJ k + 1 := by
  have hb := pendingProject_bounds (by omega : 0 < 2) (acceptanceU k) 0 (acceptanceOddJ k)
  have hr := pendingProject_residue (by omega : 0 < 2) (acceptanceU k) 0 (acceptanceOddJ k)
  rw [Nat.sub_zero] at hr
  rcases hr with ⟨d, hd⟩
  push_cast at hd
  change (acceptanceU k : ℤ) - pendingProject 2 (acceptanceU k) 0
    (acceptanceOddJ k) = 2 * d at hd
  have hu : (acceptanceU k : ℤ) = 2 * acceptanceQ k := by
    simp only [acceptanceU, Nat.cast_mul, Nat.cast_ofNat]
  have hodd : (acceptanceOddJ k : ℤ) = 2 * ⌊acceptanceM k / 2⌋₊ + 1 := by
    simp only [acceptanceOddJ, acceptanceEvenJ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
  rw [hu] at hd
  omega

/-- 2′. The projected odd endpoint has the same limit and satisfies every side condition. -/
example : Tendsto (fun k => (acceptanceQ k : ℝ) *
    (forestLaw acceptanceBinaryPMF
      (pendingProject 2 (acceptanceU k) 0 (acceptanceOddJ k))).real
      (markedForestEvent {0, 2} (pendingProject 2 (acceptanceU k) 0 (acceptanceOddJ k))
        (acceptanceU k))) atTop (𝓝 (2 * LeafConditioning.qKernel 2 2 1)) := by
  have hr : ∀ k : ℕ, ((2 : ℕ) : ℤ) ∣ (acceptanceU k : ℤ) -
      pendingProject 2 (acceptanceU k) 0 (acceptanceOddJ k) := by
    intro k
    simpa only [Nat.sub_zero, Nat.cast_ofNat] using
      pendingProject_residue (by omega : 0 < 2) (acceptanceU k) 0 (acceptanceOddJ k)
  have hp : ∀ᶠ k in atTop, 1 ≤ pendingProject 2 (acceptanceU k) 0 (acceptanceOddJ k) := by
    filter_upwards [] with k
    have hb := pendingProject_bounds (by omega : 0 < 2) (acceptanceU k) 0 (acceptanceOddJ k)
    have hpos : 1 ≤ acceptanceOddJ k := by simp [acceptanceOddJ]
    exact hpos.trans hb.1
  have hx := pendingProject_normalized_tendsto (e := 2) (n := acceptanceU)
    (k := fun _ => 0) (j := acceptanceOddJ) (by omega : 0 < 2) acceptanceM_tendsto
    acceptanceOdd_ratio
  have ht := moving_forest_limit acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_hDA (by rw [acceptanceBinary_full_mass]; exact one_ne_zero)
    acceptanceQ_tendsto (by norm_num) acceptanceU_div_Q hx hp
    (by simpa only [acceptance_arithFactor] using Eventually.of_forall hr)
  rwa [acceptance_arithFactor] at ht

private theorem acceptance_surviving_two : IsSurvivingPrefix [2] := by
  intro i hi
  have hi' : i ≤ 1 := by simpa using hi
  interval_cases i <;> norm_num [prefixWalk]

private theorem acceptance_supported_two : ∀ d ∈ [2], acceptanceBinaryPMF d ≠ 0 := by
  intro d hd
  simp only [List.mem_singleton] at hd
  subst d
  simp [acceptanceBinaryPMF_apply]

private theorem acceptance_admissible_three : ZetaAAdmissible acceptanceBinaryPMF {0, 2} 3 := by
  simpa using acceptance_full_admissible_odd 1

/-- 3. Prefix arithmetic, its pending residue, and the projection fixed point. -/
example : (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣
    prefixWalk [2] + (prefixMarks {0, 2} [2] : ℤ) :=
  prefix_arithmetic acceptanceBinary_critical acceptanceBinary_nondegenerate {0, 2} [2]
    acceptance_supported_two

example : (arithFactor acceptanceBinaryPMF {0, 2} : ℤ) ∣
    ((3 - prefixMarks {0, 2} [2] : ℕ) : ℤ) - prefixStack [2] := by
  apply pending_residue acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_admissible_three acceptance_surviving_two acceptance_supported_two
  norm_num [prefixMarks]

example : prefixStack [2] = 2 := by norm_num [prefixStack, prefixWalk]

example : pendingProject 2 3 1 2 = 2 := by
  norm_num [pendingProject, LeafLimitsGeneral.Residue.natProject,
    LeafLimitsGeneral.Residue.project]

example : pendingProject (arithFactor acceptanceBinaryPMF {0, 2}) 3
    (prefixMarks {0, 2} [2]) (prefixStack [2]) = prefixStack [2] := by
  have ht := pendingProject_prefix acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_admissible_three acceptance_surviving_two acceptance_supported_two
    (by norm_num [prefixMarks] : prefixMarks {0, 2} [2] ≤ 3)
  simpa only [acceptance_arithFactor, prefixMarks, prefixStack, prefixWalk, List.countP_cons,
    List.countP_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] using ht


/-- 4. One-step parity correction, with both residue and bound API applications. -/
example : pendingProject 2 5 1 1 = 2 := by
  norm_num [pendingProject, LeafLimitsGeneral.Residue.natProject,
    LeafLimitsGeneral.Residue.project]

example : pendingProject 2 5 1 2 = 2 := by
  norm_num [pendingProject, LeafLimitsGeneral.Residue.natProject,
    LeafLimitsGeneral.Residue.project]

example : (2 : ℤ) ∣ ((5 - 1 : ℕ) : ℤ) - pendingProject 2 5 1 1 ∧
    1 ≤ pendingProject 2 5 1 1 ∧ pendingProject 2 5 1 1 < 1 + 2 :=
  ⟨pendingProject_residue (e := 2) (by omega) 5 1 1,
    pendingProject_bounds (e := 2) (by omega) 5 1 1⟩

example : (2 : ℤ) ∣ ((5 - 1 : ℕ) : ℤ) - pendingProject 2 5 1 2 ∧
    2 ≤ pendingProject 2 5 1 2 ∧ pendingProject 2 5 1 2 < 2 + 2 :=
  ⟨pendingProject_residue (e := 2) (by omega) 5 1 2,
    pendingProject_bounds (e := 2) (by omega) 5 1 2⟩

/-- 5. Alternating parity corrections and bounded normalized correction transport. -/
example (i : ℕ) (hi : Even i) : pendingProject 2 (i + 2) 1 (2 * i) = 2 * i + 1 := by
  have hb := pendingProject_bounds (by omega : 0 < 2) (i + 2) 1 (2 * i)
  have hr := pendingProject_residue (by omega : 0 < 2) (i + 2) 1 (2 * i)
  rw [show i + 2 - 1 = i + 1 by omega] at hr
  rcases hr with ⟨d, hd⟩
  obtain ⟨r, hir⟩ := hi
  push_cast at hd
  omega

example (i : ℕ) (hi : Odd i) : pendingProject 2 (i + 2) 1 (2 * i) = 2 * i := by
  have hb := pendingProject_bounds (by omega : 0 < 2) (i + 2) 1 (2 * i)
  have hr := pendingProject_residue (by omega : 0 < 2) (i + 2) 1 (2 * i)
  rw [show i + 2 - 1 = i + 1 by omega] at hr
  rcases hr with ⟨d, hd⟩
  obtain ⟨r, hir⟩ := hi
  push_cast at hd
  omega

example : Tendsto (fun i : ℕ => (pendingProject 2 (i + 2) 1 (2 * i) : ℝ) /
    ((i : ℝ) + 1)) atTop (𝓝 2) := by
  have hB : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  apply pendingProject_normalized_tendsto (by omega : 0 < 2) hB
  have hi : Tendsto (fun i : ℕ => (2 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB
  have ht : Tendsto (fun i : ℕ => (2 : ℝ) - 2 / ((i : ℝ) + 1)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub hi
  norm_num at ht
  apply ht.congr'
  filter_upwards [] with i
  push_cast
  field_simp
  ring

private theorem acceptance_partial_arithFactor : arithFactor acceptanceBinaryPMF {2} = 1 := by
  apply Nat.dvd_one.mp
  have hd : (arithFactor acceptanceBinaryPMF {2} : ℤ) ∣ (-1 : ℤ) :=
    GeneralA.Arithmetic.arithFactor_dvd acceptanceBinary_critical
      acceptanceBinary_nondegenerate
      ⟨0, by simp [acceptanceBinaryPMF_apply], Or.inr ⟨by simp, by norm_num⟩⟩
  have hp : (arithFactor acceptanceBinaryPMF {2} : ℤ) ∣ (1 : ℤ) := by simpa using hd
  exact_mod_cast hp


/-- 6. Partial marks have unit span; null marks have zero scale and no divergent admissible path. -/
example (n k j : ℕ) : pendingProject (arithFactor acceptanceBinaryPMF {2}) n k j = j := by
  rw [acceptance_partial_arithFactor]
  simp [pendingProject, LeafLimitsGeneral.Residue.natProject, LeafLimitsGeneral.Residue.project]

example : acceptanceBinaryPMF.toMeasure {1} = 0 := acceptanceBinary_null_singleton_one

example {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (ha : ∀ k, ZetaAAdmissible acceptanceBinaryPMF {1} (r k)) : False :=
  (measure_ne_zero_of_sequence acceptanceBinary_critical acceptanceBinary_nondegenerate
    hr ha) acceptanceBinary_null_singleton_one

example (n : ℕ) : markScale acceptanceBinaryPMF {1} 2 n = 0 := by
  simp [markScale, acceptanceBinary_null_singleton_one, norming]

example : ¬ Tendsto (fun k => markScale acceptanceBinaryPMF {1} 2 (acceptanceU k) /
    markScale acceptanceBinaryPMF {1} 2 (acceptanceQ k)) atTop (𝓝 (√2)) := by
  intro ht
  have hz' : Tendsto (fun k => markScale acceptanceBinaryPMF {1} 2 (acceptanceU k) /
      markScale acceptanceBinaryPMF {1} 2 (acceptanceQ k)) atTop (𝓝 0) := by
    simp [markScale, acceptanceBinary_null_singleton_one, norming]
  have he := tendsto_nhds_unique ht hz'
  exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne' he

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
