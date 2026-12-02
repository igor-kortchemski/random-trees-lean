/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.ContourTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMain
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMarkTail
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeDensity
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeContour
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMirror
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ContourHeightLattice
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.JointLattice
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.WalkLattice
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.StableTrees.ExactContourTerminal
import BGW.StableTrees.LeafConditioning.LeafLimits.AbsPair
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic

/-!
# Narrow consumer for contour transport

The examples replay the periodic leaf interfaces, arbitrary-mark laws, full-mark mass,
and the arbitrary-mark coding-triple composition through ordinary imports.
-/

namespace BGWTest.ContourTransportNarrow

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.PlaneTree (node leaf)
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal NNReal Topology BigOperators Classical

noncomputable section

private noncomputable def binaryPMF : PMF ℕ :=
  let p : ℝ≥0∞ := 2⁻¹
  have hp : p ≤ 1 := by dsimp [p]; norm_num
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b 2 0)

private theorem binary_zero : binaryPMF 0 = 2⁻¹ := by
  norm_num [binaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem binary_one : binaryPMF 1 = 0 := by
  norm_num [binaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem binary_two : binaryPMF 2 = 2⁻¹ := by
  norm_num [binaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem binary_eq_zero {n : ℕ} (h0 : n ≠ 0) (h2 : n ≠ 2) : binaryPMF n = 0 := by
  norm_num [binaryPMF, PMF.map_apply, PMF.ofFintype_apply, h0, h2]

private theorem binary_support {n : ℕ} (hn : binaryPMF n ≠ 0) : n = 0 ∨ n = 2 := by
  by_contra h
  push Not at h
  exact hn (binary_eq_zero h.1 h.2)

private theorem binary_critical : IsCritical binaryPMF := by
  rw [IsCritical, tsum_eq_sum (s := {0, 2})]
  · norm_num [binary_zero, binary_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rw [binary_eq_zero hb.1 hb.2, mul_zero]

private theorem binary_nondegenerate : binaryPMF 1 ≠ 1 := by
  rw [binary_one]
  exact zero_ne_one

private theorem binary_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 binaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [Scalar.ae_toMeasure_ne_zero] with n hn
  rcases binary_support hn with rfl | rfl <;> norm_num

private theorem binary_toMeasure : binaryPMF.toMeasure =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 := by
  apply Measure.ext_of_singleton
  intro j
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rcases eq_or_ne j 0 with rfl | h0
  · simp [binary_zero]
  rcases eq_or_ne j 2 with rfl | h2
  · simp [binary_two]
  simp [binary_eq_zero h0 h2, Ne.symm h0, Ne.symm h2]

private theorem binary_stepLaw : stepLaw binaryPMF =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 := by
  let f := fun j : ℕ => (j : ℤ) - 1
  have hf : Measurable f := measurable_of_countable _
  rw [stepLaw, binary_toMeasure, Measure.map_add _ _ hf]
  simp only [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]
  rfl

private theorem integral_binary_stepLaw (f : ℤ → ℝ) :
    (∫ z, f z ∂stepLaw binaryPMF) = f (-1) / 2 + f 1 / 2 := by
  rw [binary_stepLaw, integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  all_goals
    apply (integrable_dirac (by finiteness)).smul_measure
    finiteness

private theorem binary_secondMoment :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw binaryPMF) = 1 := by
  rw [integral_binary_stepLaw]
  norm_num

private theorem binary_stableDomain :
    StableDomain binaryPMF 2 (fun n : ℕ => Real.sqrt ((n : ℝ) / 2)) := by
  have h := Scalar.stableDomain_of_finiteVariance binary_critical binary_nondegenerate
    binary_finiteVariance
  rw [binary_secondMoment, Real.sqrt_one] at h
  convert h using 1
  funext n
  rw [Real.sqrt_div (by positivity : 0 ≤ (n : ℝ))]
  ring

private abbrev cherry : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]


private noncomputable abbrev binaryWeight := PlaneTree.weight (fun d => binaryPMF d)

private theorem binaryWeight_eq (t : PlaneTree) :
    PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) t = binaryWeight t := by
  congr
  funext d
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

private theorem binary_positive_shape {t : PlaneTree} (ht : binaryWeight t ≠ 0) :
    t = PlaneTree.leaf ∨ ∃ s r,
      t = PlaneTree.node [s, r] ∧ binaryWeight s ≠ 0 ∧ binaryWeight r ≠ 0 := by
  cases t with
  | node ts =>
    rw [binaryWeight, PlaneTree.weight_node, mul_ne_zero_iff] at ht
    rcases binary_support ht.1 with h0 | h2
    · exact Or.inl (by rw [List.length_eq_zero_iff.mp h0]; rfl)
    · obtain ⟨s, r, rfl⟩ := List.length_eq_two.mp h2
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        mul_ne_zero_iff] at ht
      exact Or.inr ⟨s, r, rfl, ht.2.1, ht.2.2⟩



private def fullTree : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [fullTree k, PlaneTree.leaf]

private theorem fullTree_size (k : ℕ) : (fullTree k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fullTree, ih]; omega

private theorem count_leaf (A : Set ℕ) :
    treeACount A PlaneTree.leaf = if 0 ∈ A then 1 else 0 := by
  simp [treeACount, PlaneTree.treeACount, PlaneTree.leaf, PlaneTree.degrees_node]

private theorem count_pair (A : Set ℕ) (s r : PlaneTree) :
    treeACount A (PlaneTree.node [s, r]) =
      (if 2 ∈ A then 1 else 0) + treeACount A s + treeACount A r := by
  by_cases h : 2 ∈ A <;>
    simp [treeACount, PlaneTree.treeACount, PlaneTree.degrees_node, h, add_assoc]
  all_goals omega

private theorem fullTree_weight (k : ℕ) : binaryWeight (fullTree k) ≠ 0 := by
  induction k with
  | zero => simp [fullTree, binaryWeight, binary_zero]
  | succ k ih =>
      simp only [fullTree, binaryWeight, PlaneTree.weight_node, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
      norm_num [binary_two, ih, binary_zero]

private theorem fullTree_marks (k : ℕ) : treeACount {2} (fullTree k) = k := by
  induction k with
  | zero => simp [fullTree, count_leaf]
  | succ k ih => simp [fullTree, count_pair, count_leaf, ih]; omega

private theorem fullTree_allMarks (k : ℕ) : treeACount {0, 2} (fullTree k) = 2 * k + 1 := by
  induction k with
  | zero => simp [fullTree, count_leaf]
  | succ k ih =>
      simp [fullTree, count_pair, count_leaf, ih]
      omega

private theorem fullTree_leaves (k : ℕ) : treeACount {0} (fullTree k) = k + 1 := by
  induction k with
  | zero => simp [fullTree, count_leaf]
  | succ k ih =>
      simp [fullTree, count_pair, count_leaf, ih]

private inductive FullBinary : PlaneTree → Prop
  | leaf : FullBinary PlaneTree.leaf
  | node {s r : PlaneTree} : FullBinary s → FullBinary r →
      FullBinary (PlaneTree.node [s, r])

private theorem fullBinary_of_weight {t : PlaneTree} (hw : binaryWeight t ≠ 0) :
    FullBinary t := by
  induction t with
  | node ts ih =>
      rcases binary_positive_shape hw with h | ⟨s, r, h, hs, hr⟩
      · rw [h]
        exact .leaf
      · have hts : ts = [s, r] := PlaneTree.node_inj.mp h
        subst ts
        exact .node (ih s (by simp) hs) (ih r (by simp) hr)

private theorem fullBinary_count_one {t : PlaneTree} (hf : FullBinary t) :
    treeACount {1} t = 0 := by
  induction hf with
  | leaf => simp [count_leaf]
  | node ha hb iha ihb => simp [count_pair, iha, ihb]

private theorem fullBinary_size {t : PlaneTree} (hf : FullBinary t) :
    t.size = 2 * treeACount {2} t + 1 := by
  induction hf with
  | leaf => simp [count_leaf]
  | node ha hb iha ihb =>
      rw [count_pair]
      simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Set.mem_singleton_iff, ↓reduceIte]
      omega



private theorem fullBinary_leaf_of_zero {t : PlaneTree} (hf : FullBinary t)
    (hc : treeACount {2} t = 0) : t = PlaneTree.leaf := by
  cases hf with
  | leaf => rfl
  | node ha hb => rw [count_pair] at hc; norm_num at hc

private theorem fullBinary_cherry_of_one {t : PlaneTree} (hf : FullBinary t)
    (hc : treeACount {2} t = 1) : t = cherry := by
  cases hf with
  | leaf => simp [count_leaf] at hc
  | @node s r ha hb =>
      rw [count_pair] at hc
      norm_num only [Set.mem_singleton_iff, ↓reduceIte] at hc
      have hs : treeACount {2} s = 0 := by omega
      have hr : treeACount {2} r = 0 := by omega
      rw [fullBinary_leaf_of_zero ha hs, fullBinary_leaf_of_zero hb hr]

private theorem binary_zetaAEvent_tsum (A : Set ℕ) (n : ℕ) :
    bienaymeLaw binaryPMF.toMeasure (zetaAEvent A n) =
      ∑' t : PlaneTree, if PlaneTree.treeACount A t = n then
        PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) t else 0 := by
  have h := congrArg (fun ν : Measure LocallyFinite.Tree => ν (zetaAEvent A n))
    (bienaymeLaw_restrict_finiteVertices binaryPMF.toMeasure)
  rw [Measure.restrict_apply (measurableSet_zetaAEvent A n),
    Set.inter_eq_left.mpr (by rintro T ⟨t, rfl, ht⟩; exact t.finiteVertices_toLocallyFinite),
    Measure.sum_apply _ (measurableSet_zetaAEvent A n)] at h
  have hd (t : PlaneTree) :
      PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) t *
          (Measure.dirac t.toLocallyFinite) (zetaAEvent A n) =
        if PlaneTree.treeACount A t = n then
          PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) t else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_zetaAEvent A n)]
    by_cases hc : PlaneTree.treeACount A t = n
    · simp [Set.indicator_of_mem (show t.toLocallyFinite ∈ zetaAEvent A n from
        ⟨t, rfl, hc⟩), hc]
    · have ht : t.toLocallyFinite ∉ zetaAEvent A n := by
        rintro ⟨u, hu, huc⟩
        have hut : u = t := PlaneTree.toLocallyFinite_injective hu
        subst u
        exact hc huc
      simp [Set.indicator_of_notMem ht, hc]
  simpa only [Measure.smul_apply, smul_eq_mul, hd] using h

private theorem binary_marked_mass_one :
    bienaymeLaw binaryPMF.toMeasure (zetaAEvent {2} 1) = 1 / 8 := by
  rw [binary_zetaAEvent_tsum]
  calc
    _ = if PlaneTree.treeACount {2} cherry = 1 then
        PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) cherry else 0 := by
      apply tsum_eq_single cherry
      intro t ht
      by_cases hc : PlaneTree.treeACount {2} t = 1
      · rw [ite_eq_left hc]
        by_cases hw : PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) t = 0
        · exact hw
        · change treeACount {2} t = 1 at hc
          rw [binaryWeight_eq] at hw
          exact (ht (fullBinary_cherry_of_one (fullBinary_of_weight hw) hc)).elim
      · rw [ite_eq_right hc]
    _ = 1 / 8 := by
      have hc : treeACount {2} cherry = 1 := by norm_num [cherry, count_pair, count_leaf]
      change (if PlaneTree.treeACount {2} cherry = 1 then _ else _) = _
      change PlaneTree.treeACount {2} cherry = 1 at hc
      rw [hc, ite_eq_left rfl]
      norm_num [cherry, PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
        PMF.toMeasure_apply_singleton, binary_zero, binary_two]
      norm_num [← ENNReal.mul_inv]

private theorem binary_zero_mark_mass :
    bienaymeLaw binaryPMF.toMeasure (zetaAEvent {2} 0) = 1 / 2 := by
  rw [binary_zetaAEvent_tsum]
  calc
    _ = if PlaneTree.treeACount {2} PlaneTree.leaf = 0 then
        PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) PlaneTree.leaf else 0 := by
      apply tsum_eq_single PlaneTree.leaf
      intro t ht
      by_cases hc : PlaneTree.treeACount {2} t = 0
      · rw [ite_eq_left hc]
        by_cases hw : PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) t = 0
        · exact hw
        · change treeACount {2} t = 0 at hc
          rw [binaryWeight_eq] at hw
          exact (ht (fullBinary_leaf_of_zero (fullBinary_of_weight hw) hc)).elim
      · rw [ite_eq_right hc]
    _ = 1 / 2 := by
      change (if treeACount {2} PlaneTree.leaf = 0 then _ else _) = _
      rw [show treeACount {2} PlaneTree.leaf = 0 by simp [count_leaf]]
      norm_num [PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
        PMF.toMeasure_apply_singleton, binary_zero]

private theorem binary_forest_zero_one :
    (forestLaw binaryPMF 1 (markedForestEvent {2} 1 0)).toReal = 1 / 2 := by
  have he : (MeasurableEquiv.funUnique (Fin 1) LocallyFinite.Tree) ⁻¹'
      zetaAEvent {2} 0 = markedForestEvent {2} 1 0 := by
    ext T
    simp [markedForestEvent, zetaAEvent_eq_finiteVertices]
  rw [← he]
  change ((Measure.pi fun _ : Fin 1 => bienaymeLaw binaryPMF.toMeasure)
    ((MeasurableEquiv.funUnique (Fin 1) LocallyFinite.Tree) ⁻¹'
      zetaAEvent {2} 0)).toReal = 1 / 2
  calc
    _ = (bienaymeLaw binaryPMF.toMeasure (zetaAEvent {2} 0)).toReal :=
      congrArg ENNReal.toReal ((measurePreserving_funUnique
        (bienaymeLaw binaryPMF.toMeasure) (Fin 1)).measure_preimage_equiv _)
    _ = 1 / 2 := by rw [binary_zero_mark_mass]; norm_num

private theorem binary_forest_zero_two :
    forestLaw binaryPMF 2 (markedForestEvent {2} 2 0) = 1 / 4 := by
  have hi (i : Fin 2) : ∀ᵐ F ∂forestLaw binaryPMF 2, ∀ t : PlaneTree,
      F i = t.toLocallyFinite → PlaneTree.weight (fun k => binaryPMF k) t ≠ 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 =>
      bienaymeLaw binaryPMF.toMeasure) (i := i)).eventually
      (LeafLimitsGeneral.SupportLattice.ae_tree_weight_ne_zero binaryPMF)
  have hs : ∀ᵐ F ∂forestLaw binaryPMF 2, ∀ (i : Fin 2) (t : PlaneTree),
      F i = t.toLocallyFinite → PlaneTree.weight (fun k => binaryPMF k) t ≠ 0 :=
    ae_all_iff.mpr hi
  have he : markedForestEvent {2} 2 0 =ᵐ[forestLaw binaryPMF 2]
      {fun _ : Fin 2 => PlaneTree.leaf.toLocallyFinite} := by
    filter_upwards [hs] with F hF
    apply propext
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, hn⟩
      choose ts hts using fun i => (exists_toLocallyFinite_iff (F i)).mpr (hf i)
      have ha : (∑ i, treeACount {2} (ts i)) = 0 := by
        apply ENat.natCast_inj.mp
        rw [← hn, Nat.cast_sum]
        simpa only [GeneralA.Marked.treeACount] using
          (Finset.sum_congr rfl fun i _ => by rw [← hts i, zetaA_toLocallyFinite]; rfl)
      have hw (i : Fin 2) : binaryWeight (ts i) ≠ 0 := by
        rw [← binaryWeight_eq]
        simpa only [PMF.toMeasure_apply_singleton binaryPMF _
          (measurableSet_singleton _)] using hF i (ts i) (hts i).symm
      have hb (i : Fin 2) : FullBinary (ts i) := fullBinary_of_weight (hw i)
      have hzero (i : Fin 2) : treeACount {2} (ts i) = 0 := by
        rw [Fin.sum_univ_two] at ha
        fin_cases i <;> dsimp at ha ⊢ <;> omega
      funext i
      rw [← hts i, fullBinary_leaf_of_zero (hb i) (hzero i)]
    · intro hF
      subst F
      refine ⟨fun _ => PlaneTree.leaf.finiteVertices_toLocallyFinite, ?_⟩
      simp only [zetaA_toLocallyFinite, ← Nat.cast_sum, ENat.natCast_inj]
      change (∑ _ : Fin 2, treeACount {2} PlaneTree.leaf) = 0
      simp [count_leaf]
  rw [measure_congr he]
  change (Measure.pi fun _ : Fin 2 => bienaymeLaw binaryPMF.toMeasure)
    {fun _ : Fin 2 => PlaneTree.leaf.toLocallyFinite} = 1 / 4
  rw [Measure.pi_singleton, Fin.prod_univ_two]
  simp only [bienaymeLaw_toLocallyFinite]
  norm_num [PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
    PMF.toMeasure_apply_singleton, binary_zero]
  norm_num [← ENNReal.mul_inv]

private theorem binary_size_one :
    bienaymeLaw binaryPMF.toMeasure (sizeEvent 1) = 1 / 2 := by
  rw [bienaymeLaw_sizeEvent]
  calc
    _ = PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) PlaneTree.leaf := by
      apply tsum_eq_single PlaneTree.leaf
      intro t ht
      by_cases hs : t.size = 1
      · rw [ite_eq_left hs]
        by_cases hw : PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) t = 0
        · exact hw
        · rw [binaryWeight_eq] at hw
          have hf := fullBinary_of_weight hw
          have he := fullBinary_size hf
          have hc : treeACount {2} t = 0 := by omega
          exact (ht (fullBinary_leaf_of_zero hf hc)).elim
      · rw [ite_eq_right hs]
    _ = 1 / 2 := by
      norm_num [PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
        PMF.toMeasure_apply_singleton, binary_zero]

private theorem binary_size_two : bienaymeLaw binaryPMF.toMeasure (sizeEvent 2) = 0 := by
  rw [bienaymeLaw_sizeEvent, ENNReal.tsum_eq_zero]
  intro t
  by_cases hs : t.size = 2
  · rw [ite_eq_left hs]
    by_contra hw
    rw [binaryWeight_eq] at hw
    have hf := fullBinary_of_weight hw
    have he := fullBinary_size hf
    omega
  · rw [ite_eq_right hs]

private theorem total_forest_mass (j : ℕ) : ∑' n, forestMass binaryPMF j n = 1 := by
  change ∑' n, (BGW.forestWeight binaryPMF j n).toReal = 1
  rw [← ENNReal.tsum_toReal_eq (fun n => Scalar.forestWeight_ne_top binaryPMF j n),
    Scalar.tsum_forestWeight_eq_one binary_critical binary_nondegenerate j,
    ENNReal.toReal_one]

private theorem forest_tail_at_min (j : ℕ) : forestTail binaryPMF j j = 1 := by
  have hs := (summable_forestMass binaryPMF j).sum_add_tsum_nat_add j
  have hz : ∑ n ∈ Finset.range j, forestMass binaryPMF j n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact congrArg ENNReal.toReal (BGW.forestWeight_eq_zero_of_lt _ (Finset.mem_range.mp hn))
  rw [hz, zero_add, total_forest_mass] at hs
  rw [forestTail_eq_tsum_shift binaryPMF j j (summable_forestMass binaryPMF j)]
  simpa only [Nat.add_comm] using hs

private theorem forest_tail_one_three : forestTail binaryPMF 1 3 = 1 / 2 := by
  have hs := (summable_forestMass binaryPMF 1).sum_add_tsum_nat_add 3
  rw [total_forest_mass] at hs
  rw [forestTail_eq_tsum_shift binaryPMF 1 3 (summable_forestMass binaryPMF 1)]
  have h0 : forestMass binaryPMF 1 0 = 0 :=
    congrArg ENNReal.toReal (BGW.forestWeight_eq_zero_of_lt _ (by omega))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  rw [h0] at hs
  simp only [forestMass_one_eq_sizeProb, binary_size_one, binary_size_two, Measure.real] at hs
  norm_num at hs
  simp only [forestMass_one_eq_sizeProb, Measure.real, Nat.add_comm]
  linarith [hs]

private theorem admissible_of_fullTree (A : Set ℕ) (n k : ℕ)
    (hn : treeACount A (fullTree k) = n) : ZetaAAdmissible binaryPMF A n := by
  rw [zetaAAdmissible_iff_measure_ne_zero binaryPMF binary_critical binary_nondegenerate]
  rw [GeneralA.MarkedLaw.bienaymeLaw_zetaA_eq_tsum A binary_critical binary_nondegenerate]
  intro hz
  change PlaneTree.treeACount A (fullTree k) = n at hn
  have ht := ENNReal.tsum_eq_zero.mp hz (fullTree k)
  rw [hn, ite_eq_left rfl] at ht
  exact fullTree_weight k ht

private theorem marked_admissible (k : ℕ) :
    ZetaAAdmissible binaryPMF {2} (k + 1) := by
  exact admissible_of_fullTree {2} (k + 1) (k + 1) (fullTree_marks (k + 1))

private theorem full_marks_mass : binaryPMF.toMeasure {0, 2} = 1 := by
  rw [PMF.toMeasure_apply_eq_tsum]
  rw [tsum_eq_sum (s := {0, 2})]
  · norm_num [binary_zero, binary_two]
    exact ENNReal.inv_two_add_inv_two
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    have hb0 : b ∉ ({0, 2} : Set ℕ) := by simpa [not_or] using hb
    simp [hb0]

private theorem full_admissible (k : ℕ) :
    ZetaAAdmissible binaryPMF {0, 2} (2 * k + 1) := by
  exact admissible_of_fullTree {0, 2} (2 * k + 1) k (fullTree_allMarks k)

private theorem univ_marks_mass : binaryPMF.toMeasure Set.univ = 1 := measure_univ

private theorem univ_admissible (k : ℕ) :
    ZetaAAdmissible binaryPMF Set.univ (2 * k + 1) := by
  apply (zetaAAdmissible_iff_admissible binary_critical binary_nondegenerate
    univ_marks_mass _).mpr
  exact (zetaAAdmissible_iff_admissible binary_critical binary_nondegenerate
    full_marks_mass _).mp (full_admissible k)

private theorem atTop_succ : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id

private theorem atTop_two_mul_succ : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  rw [eventually_atTop]
  exact ⟨N, fun n hn => by omega⟩
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw binaryPMF {2} (k + 1)).toMeasure.real
      {τ | ε < dist ((treeSize τ : ℝ) / (k + 1)) 2}) atTop (𝓝 0) := by
  have hm : binaryPMF.toMeasure {2} = 2⁻¹ := by
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using binary_two
  have ht := tendsto_treeSize_div_marked binary_critical binary_nondegenerate
    ⟨fun n => Real.sqrt ((n : ℝ) / 2), binary_stableDomain⟩
    (fun _ => Or.inl (Set.finite_singleton 2)) atTop_succ marked_admissible hε
  norm_num [hm, Real.dist_eq] at ht ⊢
  exact ht
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (exactTreeLaw binaryPMF (2 * k + 1)).toMeasure.real
      {τ | ε < dist ((treeSize τ : ℝ) / (2 * k + 1)) 1}) atTop (𝓝 0) := by
  have ht := tendsto_treeSize_div_marked binary_critical binary_nondegenerate
    ⟨fun n => Real.sqrt ((n : ℝ) / 2), binary_stableDomain⟩
    (fun _ => Or.inl (Set.toFinite {0, 2}))
    atTop_two_mul_succ full_admissible hε
  simp_rw [full_marks_law_eq binary_critical binary_nondegenerate full_marks_mass] at ht
  simpa only [full_marks_mass, ENNReal.toReal_one, div_one, Real.dist_eq,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using ht
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (leafTreeLaw binaryPMF (k + 1)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / (k + 1) - 1 / (binaryPMF 0).toReal|})
      atTop (𝓝 0) := by
  have hq : ∀ k, LeafAdmissible binaryPMF (k + 1) := by
    intro k
    apply (zetaAAdmissible_singleton_zero binaryPMF (k + 1)).mp
    exact admissible_of_fullTree {0} (k + 1) k (fullTree_leaves k)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf
      (μ := binaryPMF) (θ := 2) (q := fun k => k + 1) (ε := ε)
      binary_critical binary_nondegenerate
      ⟨fun n => Real.sqrt ((n : ℝ) / 2), binary_stableDomain⟩ atTop_succ hq hε)
example : prefixRemainingMass binaryPMF {2} 1 [2] = 1 / 4 ∧
    prefixRemainingMass binaryPMF {2} 0 [2] = 0 ∧
    prefixRemainingMass binaryPMF {2} 1 [2, 0] = 1 / 2 := by
  have hs2 : prefixStack [2] = 2 := by decide
  have hs20 : prefixStack [2, 0] = 1 := by decide
  norm_num [prefixRemainingMass, prefixMarks]
  rw [hs2, hs20, binary_forest_zero_two, binary_forest_zero_one]
  norm_num
example : markedPrefixDensity binaryPMF {2} 1 3 [2] = 1 ∧
    markedPrefixDensity binaryPMF {2} 1 3 [2, 0] = 2 := by
  have hm := binary_marked_mass_one
  have h2 := forest_tail_at_min 2
  have h1 := forest_tail_at_min 1
  have hs2 : prefixStack [2] = 2 := by decide
  have hs20 : prefixStack [2, 0] = 1 := by decide
  norm_num [markedPrefixDensity, prefixRemainingMass, prefixMarks, Measure.real, hm,
    forest_tail_one_three, h1, h2]
  rw [hs2, hs20, binary_forest_zero_two, binary_forest_zero_one, h1, h2]
  norm_num

private theorem surviving_two : IsSurvivingPrefix [2] := by
  intro i hi
  have hi' : i ≤ 1 := by simpa using hi
  interval_cases i <;> norm_num


private theorem cherry_contour_zero (m : ℕ) (hm : 4 ≤ m) : cherry.contourAt m = 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm
  · decide
  · exact PlaneTree.contourAt_of_lt cherry (by simpa using hm)

set_option linter.style.haveILetI false in
private theorem cherry_contourHeightError_le (B : ℕ → ℝ) :
    ExactContour.contourHeightError B 3 1 cherry.toLocallyFinite ≤ |B 3 / 3| := by
  letI : Nonempty (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :=
    ⟨⟨0, by norm_num⟩⟩
  apply ciSup_le
  intro t
  change |B 3 / 3 * ExactContour.treeContourLin cherry.toLocallyFinite
      (2 * (3 : ℝ) * (t : ℝ)) -
    B 3 / 3 * TailPair.treeHeightLin cherry.toLocallyFinite (3 * (t : ℝ))| ≤ |B 3 / 3|
  simp only [ExactContour.treeContourLin_toLocallyFinite,
    LeafLimits.AbsPair.treeHeightLin_toLocallyFinite]
  rw [show B 3 / 3 * cherry.contourLin (2 * (3 : ℝ) * (t : ℝ)) -
      B 3 / 3 * cherry.heightLin ((3 : ℝ) * (t : ℝ)) =
    B 3 / 3 * (cherry.contourLin (2 * (3 : ℝ) * (t : ℝ)) -
      cherry.heightLin ((3 : ℝ) * (t : ℝ))) by ring, abs_mul]
  nth_rewrite 2 [← mul_one |B 3 / 3|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have htupper : (t : ℝ) ≤ 1 := t.2.2
  have floor_of_bounds (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
      (hl : (n : ℝ) ≤ x) (hu : x < (n : ℝ) + 1) : ⌊x⌋₊ = n :=
    (Nat.floor_eq_iff hx).mpr ⟨hl, hu⟩
  rcases lt_or_ge (t : ℝ) (1 / 6) with h16 | h16
  · have hf6 : ⌊2 * (3 : ℝ) * (t : ℝ)⌋₊ = 0 := by
      refine floor_of_bounds 0 (2 * (3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · exact mul_nonneg (by norm_num) ht0
      · norm_num
        exact ht0
      · calc
          2 * (3 : ℝ) * (t : ℝ) < 2 * 3 * (1 / 6) := by gcongr
          _ ≤ ((0 : ℕ) : ℝ) + 1 := by norm_num
    have hf3 : ⌊(3 : ℝ) * (t : ℝ)⌋₊ = 0 := by
      refine floor_of_bounds 0 ((3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · positivity
      · norm_num
        positivity
      · calc
          (3 : ℝ) * (t : ℝ) < 3 * (1 / 6) := by gcongr
          _ ≤ ((0 : ℕ) : ℝ) + 1 := by norm_num
    simp only [PlaneTree.contourLin, PlaneTree.heightLin, hf6, hf3]
    norm_num [cherry, PlaneTree.contourAt, PlaneTree.contour, PlaneTree.heightSeq,
      PlaneTree.height, PlaneTree.vertices, PlaneTree.leaf, PlaneTree.fold_node]
    rw [abs_of_nonneg (by linarith [ht0])]
    linarith
  rcases lt_or_ge (t : ℝ) (1 / 3) with h13 | h13
  · have hf6 : ⌊2 * (3 : ℝ) * (t : ℝ)⌋₊ = 1 := by
      refine floor_of_bounds 1 (2 * (3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · exact mul_nonneg (by norm_num) ht0
      · calc
          ((1 : ℕ) : ℝ) = 2 * 3 * (1 / 6) := by norm_num
          _ ≤ 2 * (3 : ℝ) * (t : ℝ) := by gcongr
      · calc
          2 * (3 : ℝ) * (t : ℝ) < 2 * 3 * (1 / 3) := by gcongr
          _ ≤ ((1 : ℕ) : ℝ) + 1 := by norm_num
    have hf3 : ⌊(3 : ℝ) * (t : ℝ)⌋₊ = 0 := by
      refine floor_of_bounds 0 ((3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · positivity
      · norm_num
        positivity
      · calc
          (3 : ℝ) * (t : ℝ) < 3 * (1 / 3) := by gcongr
          _ ≤ ((0 : ℕ) : ℝ) + 1 := by norm_num
    simp only [PlaneTree.contourLin, PlaneTree.heightLin, hf6, hf3]
    norm_num [cherry, PlaneTree.contourAt, PlaneTree.contour, PlaneTree.heightSeq,
      PlaneTree.height, PlaneTree.vertices, PlaneTree.leaf, PlaneTree.fold_node]
    rw [abs_le]
    constructor <;> ring_nf <;> linarith
  rcases lt_or_ge (t : ℝ) (1 / 2) with h12 | h12
  · have hf6 : ⌊2 * (3 : ℝ) * (t : ℝ)⌋₊ = 2 := by
      refine floor_of_bounds 2 (2 * (3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · exact mul_nonneg (by norm_num) ht0
      · calc
          (2 : ℝ) = 2 * 3 * (1 / 3) := by norm_num
          _ ≤ 2 * (3 : ℝ) * (t : ℝ) := by gcongr
      · calc
          2 * (3 : ℝ) * (t : ℝ) < 2 * 3 * (1 / 2) := by gcongr
          _ ≤ ((2 : ℕ) : ℝ) + 1 := by norm_num
    have hf3 : ⌊(3 : ℝ) * (t : ℝ)⌋₊ = 1 := by
      refine floor_of_bounds 1 ((3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · positivity
      · calc
          ((1 : ℕ) : ℝ) = 3 * (1 / 3) := by norm_num
          _ ≤ (3 : ℝ) * (t : ℝ) := by gcongr
      · calc
          (3 : ℝ) * (t : ℝ) < 3 * (1 / 2) := by gcongr
          _ ≤ ((1 : ℕ) : ℝ) + 1 := by norm_num
    simp only [PlaneTree.contourLin, PlaneTree.heightLin, hf6, hf3]
    norm_num [cherry, PlaneTree.contourAt, PlaneTree.contour, PlaneTree.heightSeq,
      PlaneTree.height, PlaneTree.vertices, PlaneTree.leaf, PlaneTree.fold_node]
    rw [abs_le]
    constructor <;> ring_nf <;> linarith
  rcases lt_or_ge (t : ℝ) (2 / 3) with h23 | h23
  · have hf6 : ⌊2 * (3 : ℝ) * (t : ℝ)⌋₊ = 3 := by
      refine floor_of_bounds 3 (2 * (3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · exact mul_nonneg (by norm_num) ht0
      · calc
          (3 : ℝ) = 2 * 3 * (1 / 2) := by norm_num
          _ ≤ 2 * (3 : ℝ) * (t : ℝ) := by gcongr
      · calc
          2 * (3 : ℝ) * (t : ℝ) < 2 * 3 * (2 / 3) := by gcongr
          _ ≤ ((3 : ℕ) : ℝ) + 1 := by norm_num
    have hf3 : ⌊(3 : ℝ) * (t : ℝ)⌋₊ = 1 := by
      refine floor_of_bounds 1 ((3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · positivity
      · calc
          ((1 : ℕ) : ℝ) = 3 * (1 / 3) := by norm_num
          _ ≤ (3 : ℝ) * (t : ℝ) := by gcongr
      · calc
          (3 : ℝ) * (t : ℝ) < 3 * (2 / 3) := by gcongr
          _ ≤ ((1 : ℕ) : ℝ) + 1 := by norm_num
    simp only [PlaneTree.contourLin, PlaneTree.heightLin, hf6, hf3]
    norm_num [cherry, PlaneTree.contourAt, PlaneTree.contour, PlaneTree.heightSeq,
      PlaneTree.height, PlaneTree.vertices, PlaneTree.leaf, PlaneTree.fold_node]
    rw [abs_le]
    constructor <;> ring_nf <;> linarith
  have hf6 : 4 ≤ ⌊2 * (3 : ℝ) * (t : ℝ)⌋₊ := by
    apply Nat.le_floor
    calc
      (4 : ℝ) = 2 * 3 * (2 / 3) := by norm_num
      _ ≤ 2 * (3 : ℝ) * (t : ℝ) := by gcongr
  have hf6' : 4 ≤ ⌊2 * (3 : ℝ) * (t : ℝ)⌋₊ + 1 := by omega
  by_cases ht1 : (t : ℝ) = 1
  · have hf3 : ⌊(3 : ℝ) * (t : ℝ)⌋₊ = 3 := by rw [ht1]; norm_num
    simp only [PlaneTree.contourLin, PlaneTree.heightLin, hf3]
    rw [cherry_contour_zero _ hf6, cherry_contour_zero _ hf6']
    norm_num [cherry, PlaneTree.heightSeq, PlaneTree.height, PlaneTree.vertices,
      PlaneTree.leaf, PlaneTree.fold_node]
  · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne htupper ht1
    have hf3 : ⌊(3 : ℝ) * (t : ℝ)⌋₊ = 2 := by
      refine floor_of_bounds 2 ((3 : ℝ) * (t : ℝ)) ?_ ?_ ?_
      · positivity
      · calc
          (2 : ℝ) = 3 * (2 / 3) := by norm_num
          _ ≤ (3 : ℝ) * (t : ℝ) := by gcongr
      · calc
          (3 : ℝ) * (t : ℝ) < 3 * 1 := by gcongr
          _ = ((2 : ℕ) : ℝ) + 1 := by norm_num
    simp only [PlaneTree.contourLin, PlaneTree.heightLin, hf3]
    rw [cherry_contour_zero _ hf6, cherry_contour_zero _ hf6']
    norm_num [cherry, PlaneTree.heightSeq, PlaneTree.height, PlaneTree.vertices,
      PlaneTree.leaf, PlaneTree.fold_node]
    rw [abs_of_nonpos (by linarith)]
    linarith

private theorem cherry_contourHeightError_abs (B : ℕ → ℝ) :
    ExactContour.contourHeightError B 3 1 cherry.toLocallyFinite = |B 3 / 3| := by
  apply le_antisymm (cherry_contourHeightError_le B)
  let t₁ : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨1 / 3, by norm_num⟩
  let t₂ : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨2 / 3, by norm_num⟩
  have h₁ := ExactContour.contourHeightError_ge B 3 1 cherry.toLocallyFinite t₁
  have h₂ := ExactContour.contourHeightError_ge B 3 1 cherry.toLocallyFinite t₂
  have he₁ : |B 3 / 3| ≤ ExactContour.contourHeightError B 3 1 cherry.toLocallyFinite := by
    convert h₁ using 1
    rw [ExactContour.treeContourPath_toLocallyFinite,
      TailPair.treeHeightPath_toLocallyFinite]
    norm_num [t₁, PlaneTree.contourLin, PlaneTree.heightLin, cherry,
      PlaneTree.contourAt, PlaneTree.contour, PlaneTree.heightSeq,
      PlaneTree.height, PlaneTree.vertices, PlaneTree.leaf, PlaneTree.fold_node]
  have he₂ : |B 3 / 3| ≤ ExactContour.contourHeightError B 3 1 cherry.toLocallyFinite := by
    convert h₂ using 1
    rw [ExactContour.treeContourPath_toLocallyFinite,
      TailPair.treeHeightPath_toLocallyFinite]
    norm_num [t₂, PlaneTree.contourLin, PlaneTree.heightLin, cherry,
      PlaneTree.contourAt, PlaneTree.contour, PlaneTree.heightSeq,
      PlaneTree.height, PlaneTree.vertices, PlaneTree.leaf, PlaneTree.fold_node]
  rw [← max_self |B 3 / 3|]
  exact max_le he₁ he₂
example (B : ℕ → ℝ) (hB : 0 ≤ B 3) :
    ExactContour.contourHeightError B 3 1 cherry.toLocallyFinite = B 3 / 3 := by
  rw [cherry_contourHeightError_abs B]
  exact abs_of_nonneg (div_nonneg hB (by norm_num))

private theorem binary_integrable_sq :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw binaryPMF) :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mp
    (Scalar.memLp_step_of_memLp_offspring binary_finiteVariance)

private theorem binary_mass_zero : binaryPMF.toMeasure {0} = 2⁻¹ := by
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using binary_zero

private theorem binary_mass_two : binaryPMF.toMeasure {2} = 2⁻¹ := by
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using binary_two

private theorem leaf_admissible (k : ℕ) : LeafAdmissible binaryPMF (k + 1) :=
  (zetaAAdmissible_singleton_zero binaryPMF (k + 1)).mp
    (admissible_of_fullTree {0} (k + 1) k (fullTree_leaves k))

private theorem marked_size (k : ℕ) : ∀ᵐ τ ∂(zetaATreeLaw binaryPMF {2} k).toMeasure,
    treeSize τ = 2 * k + 1 := by
  have ha : ZetaAAdmissible binaryPMF {2} k :=
    admissible_of_fullTree {2} k k (fullTree_marks k)
  have hm := ae_finite_marks ha
  have hw : ∀ᵐ τ ∂(zetaATreeLaw binaryPMF {2} k).toMeasure, ∀ t : PlaneTree,
      τ = t.toLocallyFinite → binaryWeight t ≠ 0 := by
    rw [coe_zetaATreeLaw ha]
    exact (cond_absolutelyContinuous :
      (bienaymeLaw binaryPMF.toMeasure)[|zetaAEvent {2} k] ≪
        bienaymeLaw binaryPMF.toMeasure).ae_le
      (LeafLimitsGeneral.SupportLattice.ae_tree_weight_ne_zero binaryPMF)
  filter_upwards [hm, hw] with τ hτ hw
  obtain ⟨t, rfl, ht⟩ := hτ
  rw [treeSize_toLocallyFinite, fullBinary_size (fullBinary_of_weight (hw t rfl)), ht]
example (B : ℕ → ℝ) :
    GeneralAFunctional.sizePair B (1 / 2) LocallyFinite.leaf =
      restrictPair (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        ((codingTriple B LocallyFinite.leaf).1, (codingTriple B LocallyFinite.leaf).2.2) := by
  exact sizePair_eq_restrictPair_codingTriple B (by norm_num) LocallyFinite.leaf

set_option linter.style.haveILetI false in
example (B : ℕ → ℝ) : ExactContour.contourHeightError B 1 1 LocallyFinite.leaf = 0 := by
  rw [← PlaneTree.toLocallyFinite_leaf]
  unfold ExactContour.contourHeightError
  letI : Nonempty (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :=
    ⟨⟨0, by norm_num⟩⟩
  have hzero (t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :
      |B 1 / 1 * ExactContour.treeContourLin PlaneTree.leaf.toLocallyFinite
          (2 * (1 : ℝ) * (t : ℝ)) -
        B 1 / 1 * TailPair.treeHeightLin PlaneTree.leaf.toLocallyFinite
          ((1 : ℝ) * (t : ℝ))| = 0 := by
    have hc (n : ℕ) : ([0][n]?).getD 0 = 0 := by
      cases n <;> rfl
    have hh (n : ℕ) : (([([] : List ℕ)][n]?).map List.length).getD 0 = 0 := by
      cases n <;> rfl
    rw [ExactContour.treeContourLin_toLocallyFinite,
      LeafLimits.AbsPair.treeHeightLin_toLocallyFinite]
    norm_num [PlaneTree.contourLin, PlaneTree.heightLin, PlaneTree.contourAt,
      PlaneTree.contour, PlaneTree.heightSeq, PlaneTree.height, PlaneTree.vertices,
      PlaneTree.leaf, PlaneTree.fold_node, hc, hh]
  trans ⨆ _ : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), (0 : ℝ)
  · apply iSup_congr
    intro t
    convert hzero t <;> norm_num
  · exact ciSup_const

private theorem binary_clock (k : ℕ) :
    ⌊(k : ℝ) / (2⁻¹ : ℝ≥0∞).toReal⌋₊ = 2 * k := by
  calc
    _ = ⌊((2 * k : ℕ) : ℝ)⌋₊ := by
      congr 1
      norm_num [div_eq_mul_inv]
      ring
    _ = 2 * k := Nat.floor_natCast _

private theorem general_leaf_mirror (μ : PMF ℕ) (q : ℕ) :
    (leafTreeLaw μ q).map ExactContour.treeMirror = leafTreeLaw μ q := by
  have h := map_mirror_zetaATreeLaw μ {0} q
  rwa [zetaATreeLaw_singleton_zero] at h

private theorem general_leaf_size_diverges {μ : PMF ℕ} {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) (N : ℕ) :
    ∀ᶠ k in atTop, ∀ᵐ τ ∂(leafTreeLaw μ (q k)).toMeasure, N ≤ treeSize τ := by
  have h := eventually_ae_le_treeSize (μ := μ) (A := {0}) (q := q) hqtop
    (fun k => (zetaAAdmissible_singleton_zero μ (q k)).mpr (hq k)) N
  simpa only [zetaATreeLaw_singleton_zero] using h
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < ExactContour.contourHeightError B (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  exact tendsto_global_contour_error_of_sizePair hc hne hB (fun k => leafTreeLaw μ (q k))
    (general_leaf_size_diverges hqtop hq) (fun k => general_leaf_mirror μ (q k)) (fun a ha =>
      LeafLimitsGeneral.ContourHeightLattice.tendsto_treePairPath_treeSize_general
        hc hne hB ha hqtop hq) hε
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) : Tendsto
    (fun k => (leafTreeLaw μ (q k)).map (fun τ => (codingTriple B τ).2)) atTop
      (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  exact tendsto_contourHeight_of_sizePair hc hne hB (fun k => leafTreeLaw μ (q k))
    (general_leaf_size_diverges hqtop hq) (fun k => general_leaf_mirror μ (q k)) (fun a ha =>
      LeafLimitsGeneral.ContourHeightLattice.tendsto_treePairPath_treeSize_general
        hc hne hB ha hqtop hq)
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  exact tendsto_codingTriple_of_sizePair hc hne hB (fun k => leafTreeLaw μ (q k))
    (general_leaf_size_diverges hqtop hq) (fun k => general_leaf_mirror μ (q k)) (fun a ha =>
      LeafLimitsGeneral.ContourHeightLattice.tendsto_treePairPath_treeSize_general
        hc hne hB ha hqtop hq)
      (LeafLimitsGeneral.WalkLattice.tendsto_leafTreeLaw_rescaledLuka
        hc hne hB hqtop hq)
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {a : ℝ≥0}
    (ha : a ∈ Ioo (0 : ℝ≥0) 1) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) : Tendsto
    (fun k => (leafTreeLaw μ (q k)).map (GeneralAFunctional.sizePair B a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  have h := tendsto_zetaATreeLaw_sizePair (A := {0}) hc hne
    (fun _ => Or.inl (Set.finite_singleton 0)) hB ha hqtop
    (fun k => (zetaAAdmissible_singleton_zero μ (q k)).mpr (hq k))
  simpa only [zetaATreeLaw_singleton_zero] using h
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < ExactContour.contourHeightError B (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  have h := tendsto_zetaATreeLaw_global_contour_error (A := {0}) hc hne
    (fun _ => Or.inl (Set.finite_singleton 0)) hB hqtop
    (fun k => (zetaAAdmissible_singleton_zero μ (q k)).mpr (hq k)) hε
  simpa only [zetaATreeLaw_singleton_zero] using h
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) : Tendsto
    (fun k => (leafTreeLaw μ (q k)).map (fun τ => (codingTriple B τ).2)) atTop
      (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  have h := tendsto_zetaATreeLaw_contourHeight (A := {0}) hc hne
    (fun _ => Or.inl (Set.finite_singleton 0)) hB hqtop
    (fun k => (zetaAAdmissible_singleton_zero μ (q k)).mpr (hq k))
  simpa only [zetaATreeLaw_singleton_zero] using h
example {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) : Tendsto
    (fun k => (exactTreeLaw binaryPMF (2 * k + 1)).map
      (TailPair.treePairPath (fun n => Real.sqrt ((n : ℝ) / 2)) (2 * k + 1) a)) atTop
      (𝓝 ((excLaw 2).map (restrictPair ha.2.le))) := by
  have h := tendsto_zetaATreeLaw_treePairPath (A := {0, 2}) binary_critical binary_nondegenerate
    binary_stableDomain.isRealStableAttracted ha atTop_two_mul_succ full_admissible
  simp_rw [full_marks_law_eq binary_critical binary_nondegenerate full_marks_mass] at h
  simpa only [full_marks_mass, ENNReal.toReal_one, div_one, Nat.floor_natCast] using h
example {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) : Tendsto
    (fun k => (exactTreeLaw binaryPMF (2 * k + 1)).map
      (TailPair.treePairPath (fun n => Real.sqrt ((n : ℝ) / 2)) (2 * k + 1) a)) atTop
      (𝓝 ((excLaw 2).map (restrictPair ha.2.le))) := by
  have h := tendsto_zetaATreeLaw_treePairPath (A := Set.univ) binary_critical
    binary_nondegenerate binary_stableDomain.isRealStableAttracted ha atTop_two_mul_succ
    univ_admissible
  simpa only [full_marks_law_eq binary_critical binary_nondegenerate univ_marks_mass,
    univ_marks_mass, ENNReal.toReal_one, div_one, Nat.floor_natCast] using h
example {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) : Tendsto
    (fun k => (leafTreeLaw binaryPMF (k + 1)).map
      (TailPair.treePairPath (fun n => Real.sqrt ((n : ℝ) / 2)) (2 * (k + 1)) a)) atTop
      (𝓝 ((excLaw 2).map (restrictPair ha.2.le))) := by
  have h := tendsto_zetaATreeLaw_treePairPath (A := {0}) binary_critical binary_nondegenerate
    binary_stableDomain.isRealStableAttracted ha atTop_succ (fun k =>
      (zetaAAdmissible_singleton_zero binaryPMF (k + 1)).mpr (leaf_admissible k))
  simp_rw [zetaATreeLaw_singleton_zero] at h
  rw [binary_mass_zero] at h
  simp_rw [binary_clock] at h
  exact h
example {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1)
    (_hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  exact tendsto_codingTriple_of_sizePair hc hne hB _ (eventually_ae_le_treeSize hqtop hq)
    (fun k => map_mirror_zetaATreeLaw μ A (q k))
    (fun a ha => tendsto_zetaATreeLaw_sizePair hc hne _hfc hB ha hqtop hq)
    (tendsto_zetaATreeLaw_rescaledLuka hc hne _hfc hB hqtop hq)
example {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) : Tendsto
    (fun k => (zetaATreeLaw binaryPMF {2} (k + 1)).map
      (TailPair.treePairPath (fun n => Real.sqrt ((n : ℝ) / 2)) (2 * (k + 1)) a)) atTop
      (𝓝 ((excLaw 2).map (restrictPair ha.2.le))) := by
  have h := tendsto_zetaATreeLaw_treePairPath (A := {2}) binary_critical
    binary_nondegenerate binary_stableDomain.isRealStableAttracted ha atTop_succ
    marked_admissible
  rw [binary_mass_two] at h
  simp_rw [binary_clock] at h
  exact h
example {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) : Tendsto
    (fun k => (exactTreeLaw binaryPMF (2 * k + 1)).map (GeneralAFunctional.sizePair
      (fun n => Real.sqrt ((n : ℝ) / 2)) a)) atTop
      (𝓝 ((excLaw 2).map (restrictPair ha.2.le))) := by
  have h := tendsto_zetaATreeLaw_sizePair (A := Set.univ) binary_critical binary_nondegenerate
    (fun hn => (hn binary_integrable_sq).elim) binary_stableDomain.isRealStableAttracted ha
    atTop_two_mul_succ univ_admissible
  simpa only [full_marks_law_eq binary_critical binary_nondegenerate univ_marks_mass] using h
example {ε : ℝ} (hε : 0 < ε) : Tendsto
    (fun k => (exactTreeLaw binaryPMF (2 * k + 1)).toMeasure.real
      {τ | ε < ExactContour.contourHeightError (fun n => Real.sqrt ((n : ℝ) / 2))
        (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  have h := tendsto_zetaATreeLaw_global_contour_error (A := {0, 2}) binary_critical
    binary_nondegenerate (fun h => (h binary_integrable_sq).elim)
    binary_stableDomain.isRealStableAttracted atTop_two_mul_succ full_admissible hε
  simpa only [full_marks_law_eq binary_critical binary_nondegenerate full_marks_mass] using h
example {ε : ℝ} (hε : 0 < ε) : Tendsto
    (fun k => (exactTreeLaw binaryPMF (2 * k + 1)).toMeasure.real
      {τ | ε < ExactContour.contourHeightError (fun n => Real.sqrt ((n : ℝ) / 2))
        (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  have h := tendsto_zetaATreeLaw_global_contour_error (A := Set.univ) binary_critical
    binary_nondegenerate (fun hn => (hn binary_integrable_sq).elim)
    binary_stableDomain.isRealStableAttracted atTop_two_mul_succ univ_admissible hε
  simpa only [full_marks_law_eq binary_critical binary_nondegenerate univ_marks_mass] using h
example {ε : ℝ} (hε : 0 < ε) : Tendsto
    (fun k => (zetaATreeLaw binaryPMF {2} (k + 1)).toMeasure.real
      {τ | ε < ExactContour.contourHeightError (fun n => Real.sqrt ((n : ℝ) / 2))
        (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  exact tendsto_zetaATreeLaw_global_contour_error (A := {2}) binary_critical
    binary_nondegenerate (fun _ => Or.inl (Set.finite_singleton 2))
    binary_stableDomain.isRealStableAttracted atTop_succ marked_admissible hε
example : ∀ᶠ k in atTop, ∀ᵐ τ ∂(zetaATreeLaw binaryPMF {2} (k + 1)).toMeasure,
    7 ≤ treeSize τ := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  filter_upwards [marked_size (k + 1)] with τ hτ
  rw [hτ]
  omega
example {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) : Tendsto
    (fun k => (exactTreeLaw binaryPMF (2 * k + 1)).map (GeneralAFunctional.sizePair
      (fun n => Real.sqrt ((n : ℝ) / 2)) a)) atTop
      (𝓝 ((excLaw 2).map (restrictPair ha.2.le))) := by
  have h := tendsto_zetaATreeLaw_sizePair (A := {0, 2}) binary_critical binary_nondegenerate
    (fun hn => (hn binary_integrable_sq).elim) binary_stableDomain.isRealStableAttracted ha
    atTop_two_mul_succ full_admissible
  simpa only [full_marks_law_eq binary_critical binary_nondegenerate full_marks_mass] using h
example {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) : Tendsto
    (fun k => (zetaATreeLaw binaryPMF {2} (k + 1)).map (GeneralAFunctional.sizePair
      (fun n => Real.sqrt ((n : ℝ) / 2)) a)) atTop
      (𝓝 ((excLaw 2).map (restrictPair ha.2.le))) := by
  exact tendsto_zetaATreeLaw_sizePair (A := {2}) binary_critical binary_nondegenerate
    (fun _ => Or.inl (Set.finite_singleton 2)) binary_stableDomain.isRealStableAttracted ha
    atTop_succ marked_admissible
example : ∀ᶠ k in atTop, ∀ᵐ τ ∂(zetaATreeLaw binaryPMF {2} (k + 1)).toMeasure,
    7 ≤ treeSize τ := by
  exact eventually_ae_le_treeSize atTop_succ marked_admissible 7

end
end BGWTest.ContourTransportNarrow
