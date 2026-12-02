/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeDensity
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMirror
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMarkTail
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.SupportLattice
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Attraction.StableDomainTail
import Mathlib.NumberTheory.ZetaValues
import BGW.LocallyFinite.SubcriticalSurvivalCriterionAux
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Consumer checks for marked densities, mirror symmetry and random size
-/

namespace BGWTest.TreeDensityMirrorNarrow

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
private abbrev leftFive : PlaneTree := PlaneTree.node [cherry, PlaneTree.leaf]
private abbrev rightFive : PlaneTree := PlaneTree.node [PlaneTree.leaf, cherry]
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

private theorem surviving_two_zero : IsSurvivingPrefix [2, 0] := by
  intro i hi
  have hi' : i ≤ 2 := by simpa using hi
  interval_cases i <;> norm_num

example : (zetaATreeLaw binaryPMF {2} 1).toMeasure.real
      (prefixCylinder [2].length [2]) = 1 ∧
    (zetaATreeLaw binaryPMF {2} 1).toMeasure.real
      (prefixCylinder [2, 0].length [2, 0]) = 1 ∧
    (tailTreeLaw binaryPMF 3).toMeasure.real
      (prefixCylinder [2, 0].length [2, 0]) = 1 / 2 := by
  have hn : ZetaAAdmissible binaryPMF {2} 1 :=
    admissible_of_fullTree {2} 1 1 (fullTree_marks 1)
  rw [zetaATreeLaw_prefixCylinder_real binaryPMF binary_critical binary_nondegenerate
      {2} [2] 1 hn surviving_two,
    zetaATreeLaw_prefixCylinder_real binaryPMF binary_critical binary_nondegenerate
      {2} [2, 0] 1 hn surviving_two_zero,
    tailPrefixMass binaryPMF binary_critical binary_nondegenerate rfl (by norm_num)
      surviving_two_zero (by rw [forest_tail_one_three]; norm_num)]
  have hm := binary_marked_mass_one
  have h2 := forest_tail_at_min 2
  have h1 := forest_tail_at_min 1
  have hs2 : prefixStack [2] = 2 := by decide
  have hs20 : prefixStack [2, 0] = 1 := by decide
  norm_num [degreeWeight, prefixRemainingMass, prefixMarks, Measure.real, hm,
    forest_tail_one_three, h1, h2, binary_two, binary_zero]
  rw [hs2, hs20, binary_forest_zero_two, binary_forest_zero_one]
  norm_num [h1]

example : (zetaATreeLaw binaryPMF {2} 1).toMeasure.real
      (prefixCylinder [2].length [2]) = markedPrefixDensity binaryPMF {2} 1 3 [2] *
        (tailTreeLaw binaryPMF 3).toMeasure.real (prefixCylinder [2].length [2]) ∧
    (zetaATreeLaw binaryPMF {2} 1).toMeasure.real
      (prefixCylinder [2, 0].length [2, 0]) = markedPrefixDensity binaryPMF {2} 1 3 [2, 0] *
        (tailTreeLaw binaryPMF 3).toMeasure.real (prefixCylinder [2, 0].length [2, 0]) := by
  have hn : ZetaAAdmissible binaryPMF {2} 1 :=
    admissible_of_fullTree {2} 1 1 (fullTree_marks 1)
  constructor
  · apply markedPrefixDensity_eq binaryPMF binary_critical binary_nondegenerate
      {2} [2] 1 3 hn (by norm_num) surviving_two
    have hs2 : prefixStack [2] = 2 := by decide
    norm_num [hs2, forest_tail_at_min]
  · apply markedPrefixDensity_eq binaryPMF binary_critical binary_nondegenerate
      {2} [2, 0] 1 3 hn (by norm_num) surviving_two_zero
    have hs20 : prefixStack [2, 0] = 1 := by decide
    norm_num [hs20, forest_tail_at_min]

example (t : PlaneTree) (hd : ∀ d ∈ t.degrees, d = 0 ∨ d = 2) {n : ℕ}
    (hn : treeACount {2} t = n) : t.size = 2 * n + 1 := by
  have full : FullBinary t := by
    clear hn n
    induction t with
    | node ts ih =>
        have hroot := hd ts.length (by simp [PlaneTree.degrees_node])
        rcases hroot with h0 | h2
        · rw [List.length_eq_zero_iff.mp h0]
          exact .leaf
        · obtain ⟨s, r, rfl⟩ := List.length_eq_two.mp h2
          apply FullBinary.node
          · apply ih s (by simp)
            intro d h
            apply hd d
            simp [PlaneTree.degrees_node, h]
          · apply ih r (by simp)
            intro d h
            apply hd d
            simp [PlaneTree.degrees_node, h]
  rw [fullBinary_size full, hn]

example (B : ℕ → ℝ) :
    sizePair B 1 (node [leaf, leaf]).toLocallyFinite =
      TailPair.treePairPath B 3 1 (node [leaf, leaf]).toLocallyFinite := by
  rw [sizePair, treeSize_toLocallyFinite]
  rfl

example (B : ℕ → ℝ) (τ : LocallyFinite.Tree) :
    sizePair B 1 τ =
      (PathTail.treePrefixPath B (treeSize τ) 1 τ,
        TailPair.treeHeightPath B (treeSize τ) 1 τ) := by
  rfl

private theorem marked_admissible_any (k : ℕ) : ZetaAAdmissible binaryPMF {2} k :=
  admissible_of_fullTree {2} k k (fullTree_marks k)

example (n : ℕ) : ∀ᵐ τ ∂(zetaATreeLaw binaryPMF {2} n).toMeasure,
    ∃ t : PlaneTree, t.toLocallyFinite = τ ∧ t.size = 2 * n + 1 := by
  have ha := marked_admissible_any n
  have hm := ae_finite_marks ha
  have hw : ∀ᵐ τ ∂(zetaATreeLaw binaryPMF {2} n).toMeasure, ∀ t : PlaneTree,
      τ = t.toLocallyFinite → binaryWeight t ≠ 0 := by
    rw [coe_zetaATreeLaw ha]
    exact (cond_absolutelyContinuous :
      (bienaymeLaw binaryPMF.toMeasure)[|zetaAEvent {2} n] ≪
        bienaymeLaw binaryPMF.toMeasure).ae_le
      (LeafLimitsGeneral.SupportLattice.ae_tree_weight_ne_zero binaryPMF)
  filter_upwards [hm, hw] with τ hτ hw
  obtain ⟨t, rfl, ht⟩ := hτ
  refine ⟨t, rfl, ?_⟩
  rw [fullBinary_size (fullBinary_of_weight (hw t rfl)), ht]

private theorem binary_ae_finite : ∀ᵐ τ ∂bienaymeLaw binaryPMF.toMeasure,
    LocallyFinite.FiniteVertices τ := by
  have hmean : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂binaryPMF.toMeasure) = 1 := by
    rw [lintegral_countable']
    have hc := binary_critical
    rw [IsCritical] at hc
    simpa only [PMF.toMeasure_apply_singleton binaryPMF _ (measurableSet_singleton _)] using hc
  have hne : binaryPMF.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton binaryPMF _ (measurableSet_singleton _)] using
      binary_nondegenerate
  exact ae_finiteVertices_bienaymeLaw binaryPMF.toMeasure hmean.le hne

private theorem null_single_one : binaryPMF.toMeasure {1} = 0 := by
  simpa only [PMF.toMeasure_apply_singleton binaryPMF _ (measurableSet_singleton _)] using
    binary_one

example : bienaymeLaw binaryPMF.toMeasure (zetaAEvent {1} 0) = 1 := by
  have hw : ∀ᵐ τ ∂bienaymeLaw binaryPMF.toMeasure, ∀ t : PlaneTree,
      τ = t.toLocallyFinite → binaryWeight t ≠ 0 := by
    rw [show (fun τ : LocallyFinite.Tree => ∀ t : PlaneTree,
      τ = t.toLocallyFinite → binaryWeight t ≠ 0) = (fun τ => ∀ t : PlaneTree,
      τ = t.toLocallyFinite → PlaneTree.weight (fun k => binaryPMF k) t ≠ 0) from rfl]
    exact LeafLimitsGeneral.SupportLattice.ae_tree_weight_ne_zero binaryPMF
  have he : zetaAEvent {1} 0 =ᵐ[bienaymeLaw binaryPMF.toMeasure] Set.univ := by
    rw [zetaAEvent_eq_finiteVertices]
    filter_upwards [binary_ae_finite, hw] with τ hτ hw
    apply propext
    simp only [Set.mem_univ, iff_true]
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff τ).mpr hτ
    have hf := fullBinary_of_weight (hw t rfl)
    have hc : treeACount {1} t = 0 := fullBinary_count_one hf
    exact ⟨t.finiteVertices_toLocallyFinite, by rw [zetaA_toLocallyFinite, hc]⟩
  rw [measure_congr he]
  simp

example : bienaymeLaw binaryPMF.toMeasure {PlaneTree.leaf.toLocallyFinite} = 1 / 2 := by
  rw [bienaymeLaw_toLocallyFinite]
  norm_num [PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
    PMF.toMeasure_apply_singleton, binary_zero]

example : ZetaAAdmissible binaryPMF {1} 0 :=
  admissible_of_fullTree {1} 0 0 (by
    change treeACount {1} PlaneTree.leaf = 0
    rw [count_leaf]
    norm_num)

example {n : ℕ} (hn : 1 ≤ n) : ¬ ZetaAAdmissible binaryPMF {1} n := by
  intro ha
  exact (measure_ne_zero_of_admissible binary_critical binary_nondegenerate hn ha) null_single_one

example {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible binaryPMF {1} (q k)) : False :=
  (measure_ne_zero_of_sequence binary_critical binary_nondegenerate hqtop hq) null_single_one

example : (zetaATreeLaw binaryPMF {1} 1 : Measure LocallyFinite.Tree) =
    Measure.dirac LocallyFinite.leaf := by
  apply zetaATreeLaw_of_not_admissible
  intro ha
  exact (measure_ne_zero_of_admissible binary_critical binary_nondegenerate (by omega) ha)
    null_single_one

example : (zetaATreeLaw binaryPMF {2} 2).toMeasure {leftFive.toLocallyFinite} =
    (zetaATreeLaw binaryPMF {2} 2).toMeasure {rightFive.toLocallyFinite} := by
  have hm := congrArg (fun ν : ProbabilityMeasure LocallyFinite.Tree =>
    ν.toMeasure {rightFive.toLocallyFinite}) (map_mirror_zetaATreeLaw binaryPMF {2} 2)
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply ExactContour.measurable_treeMirror (measurableSet_singleton _)] at hm
  have hp : ExactContour.treeMirror ⁻¹' {rightFive.toLocallyFinite} =
      {leftFive.toLocallyFinite} := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      calc
        τ = ExactContour.treeMirror (ExactContour.treeMirror τ) :=
          (ExactContour.treeMirror_treeMirror τ).symm
        _ = ExactContour.treeMirror rightFive.toLocallyFinite := congrArg _ h
        _ = leftFive.toLocallyFinite := by
          rw [ExactContour.treeMirror_toLocallyFinite]
          rfl
    · intro h
      rw [h, ExactContour.treeMirror_toLocallyFinite]
      rfl
  rw [hp] at hm
  exact hm

example : (zetaATreeLaw binaryPMF {1} 1).map ExactContour.treeMirror =
    zetaATreeLaw binaryPMF {1} 1 :=
  map_mirror_zetaATreeLaw binaryPMF {1} 1

example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw binaryPMF {2} (k + 1)).toMeasure.real
      {τ | ε < dist (1 / ((treeSize τ : ℝ) + 1)) 0}) atTop (𝓝 0) := by
  have hf : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have ht := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp ht
  have ht := probability_size_tendsto atTop_succ marked_admissible hf hε
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using ht

example : treeACount {2} leftFive = 2 ∧
    leftFive.size = 5 ∧ binaryWeight leftFive = 1 / 32 ∧
    leftFive ≠ rightFive ∧ leftFive.mirror = rightFive := by
  have hw : binaryWeight leftFive = (2 : ℝ≥0∞)⁻¹ ^ 5 := by
    simp [leftFive, cherry, binaryWeight, PlaneTree.weight_node, binary_zero, binary_two]
    ring
  refine ⟨by norm_num [leftFive, cherry, count_pair, count_leaf], by decide, ?_, ?_, rfl⟩
  · rw [hw]
    rw [← ENNReal.inv_pow]
    norm_num [div_eq_mul_inv]
  · intro h
    have hd := congrArg PlaneTree.degrees h
    norm_num [leftFive, rightFive, cherry, PlaneTree.leaf, PlaneTree.degrees_node] at hd

example : (zetaATreeLaw binaryPMF {2} 2).map ExactContour.treeMirror =
    zetaATreeLaw binaryPMF {2} 2 :=
  map_mirror_zetaATreeLaw binaryPMF {2} 2


/-- Normalizing constant of the reciprocal-square tail used to exercise the
infinite-variance qualification of marked size concentration. -/
private def reciprocalConstant : ℝ := 6 / Real.pi ^ 2

private theorem reciprocalConstant_pos : 0 < reciprocalConstant := by
  unfold reciprocalConstant
  positivity

private theorem reciprocalConstant_lt_one : reciprocalConstant < 1 := by
  unfold reciprocalConstant
  apply (div_lt_one (by positivity)).2
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

private def reciprocalTail (j : ℕ) : ℝ := reciprocalConstant * (1 / (j : ℝ) ^ 2)

private theorem reciprocalTail_nonneg (j : ℕ) : 0 ≤ reciprocalTail j :=
  mul_nonneg reciprocalConstant_pos.le (by positivity)

private theorem reciprocalTail_one : reciprocalTail 1 = reciprocalConstant := by
  simp [reciprocalTail]

private theorem reciprocalTail_lt (j : ℕ) (hj : 1 ≤ j) :
    reciprocalTail (j + 1) < reciprocalTail j := by
  unfold reciprocalTail
  apply mul_lt_mul_of_pos_left _ reciprocalConstant_pos
  have hpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hpos)
    (pow_lt_pow_left₀ hlt hpos.le (by norm_num))

private theorem reciprocalTail_summable : Summable reciprocalTail :=
  hasSum_zeta_two.summable.mul_left reciprocalConstant

private def reciprocalMass : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (1 - reciprocalConstant)
  | j + 1 => ENNReal.ofReal (reciprocalTail (j + 1) - reciprocalTail (j + 2))

private theorem reciprocalMass_of_pos {j : ℕ} (hj : 1 ≤ j) :
    reciprocalMass j = ENNReal.ofReal (reciprocalTail j - reciprocalTail (j + 1)) := by
  cases j with
  | zero => omega
  | succ j => rfl

private theorem reciprocalMass_tail {j : ℕ} (hj : 1 ≤ j) :
    ∑' n : ℕ, reciprocalMass (n + j) = ENNReal.ofReal (reciprocalTail j) := by
  have h1 := (summable_nat_add_iff (f := reciprocalTail) j).2 reciprocalTail_summable
  have h2 := (summable_nat_add_iff (f := reciprocalTail) (j + 1)).2 reciprocalTail_summable
  have hsum : (∑' n : ℕ, (reciprocalTail (n + j) - reciprocalTail (n + (j + 1)))) =
      reciprocalTail j := by
    rw [Summable.tsum_sub h1 h2]
    have hleft := reciprocalTail_summable.sum_add_tsum_nat_add j
    have hright := reciprocalTail_summable.sum_add_tsum_nat_add (j + 1)
    rw [Finset.sum_range_succ] at hright
    linarith
  rw [← hsum, ENNReal.ofReal_tsum_of_nonneg (fun n =>
    sub_nonneg.mpr (by simpa only [Nat.add_assoc] using
      (reciprocalTail_lt (n + j) (by omega)).le)) (h1.sub h2)]
  exact tsum_congr fun n => by rw [reciprocalMass_of_pos (by omega), Nat.add_assoc]

private def reciprocalPMF : PMF ℕ :=
  ⟨reciprocalMass, ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := 1),
      reciprocalMass_tail (j := 1) le_rfl, reciprocalTail_one]
    simp only [Finset.sum_range_one, reciprocalMass]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr reciprocalConstant_lt_one.le)
      reciprocalConstant_pos.le, sub_add_cancel, ENNReal.ofReal_one])⟩

private theorem reciprocalPMF_tail_ENNReal {j : ℕ} (hj : 1 ≤ j) :
    reciprocalPMF.toMeasure (Ici j) = ENNReal.ofReal (reciprocalTail j) := by
  rw [PMF.toMeasure_apply_eq_tsum]
  let f := (Ici j).indicator (fun d => reciprocalPMF d)
  change ∑' d, f d = _
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := j)]
  have hzero : ∑ d ∈ Finset.range j, f d = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    exact indicator_of_notMem (not_le_of_gt (Finset.mem_range.mp hd)) _
  have hs (n : ℕ) : f (n + j) = reciprocalMass (n + j) :=
    indicator_of_mem (show j ≤ n + j by omega) _
  simp only [hzero, hs, zero_add, reciprocalMass_tail hj]

private theorem reciprocalPMF_tail {j : ℕ} (hj : 1 ≤ j) :
    (reciprocalPMF.toMeasure (Ici j)).toReal = 6 / (Real.pi ^ 2 * (j : ℝ) ^ 2) := by
  rw [reciprocalPMF_tail_ENNReal hj, ENNReal.toReal_ofReal (reciprocalTail_nonneg _)]
  simp only [reciprocalTail, reciprocalConstant, div_mul_div_comm, mul_one]

private theorem reciprocalPMF_critical : IsCritical reciprocalPMF := by
  have hμ : offspringMean reciprocalPMF.toMeasure = 1 := by
    rw [offspringMean_eq_tsum_tail]
    have he (j : ℕ) : Ioi j = Ici (j + 1) := by ext k; exact Nat.succ_le_iff.symm
    simp_rw [he, reciprocalPMF_tail_ENNReal (Nat.succ_pos _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => reciprocalTail_nonneg (n + 1))
      ((summable_nat_add_iff 1).2 reciprocalTail_summable)]
    have hs : (∑' n : ℕ, reciprocalTail (n + 1)) = ∑' n, reciprocalTail n := by
      simpa only [Finset.sum_range_one, show reciprocalTail 0 = 0 by simp [reciprocalTail],
        zero_add] using reciprocalTail_summable.sum_add_tsum_nat_add 1
    rw [hs]
    simp only [reciprocalTail, tsum_mul_left, hasSum_zeta_two.tsum_eq]
    have hc : reciprocalConstant * (Real.pi ^ 2 / 6) = 1 := by
      unfold reciprocalConstant
      field_simp [Real.pi_pos.ne']
    rw [hc, ENNReal.ofReal_one]
  rwa [offspringMean_toMeasure] at hμ

private theorem reciprocalPMF_atom_zero : reciprocalPMF 0 ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (sub_pos.mpr reciprocalConstant_lt_one)).ne'

private theorem reciprocalPMF_atom_of_pos {j : ℕ} (hj : 1 ≤ j) : reciprocalPMF j ≠ 0 := by
  change reciprocalMass j ≠ 0
  rw [reciprocalMass_of_pos hj]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (reciprocalTail_lt j hj))).ne'

private theorem reciprocalPMF_nondegenerate : reciprocalPMF 1 ≠ 1 := by
  have hle : reciprocalPMF 1 ≤ ENNReal.ofReal reciprocalConstant := by
    change ENNReal.ofReal (reciprocalTail 1 - reciprocalTail 2) ≤ _
    rw [reciprocalTail_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (reciprocalTail_nonneg _))
  exact (hle.trans_lt (by simpa using
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 reciprocalConstant_lt_one)).ne

private theorem reciprocalPMF_infiniteVariance :
    ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw reciprocalPMF) := by
  intro h
  have hs := Scalar.summable_offspring_secondMoment
    (Attraction.memLp_offspring_of_integrable_sq h)
  have hshift := (summable_nat_add_iff 1).2 hs
  have hminor : Summable (fun n : ℕ => reciprocalConstant * (1 / ((n + 2 : ℕ) : ℝ))) := by
    apply hshift.of_nonneg_of_le (fun _ =>
      mul_nonneg reciprocalConstant_pos.le (by positivity))
    intro n
    change _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (reciprocalMass (n + 1)).toReal
    rw [reciprocalMass_of_pos (Nat.succ_pos n), ENNReal.toReal_ofReal
      (sub_nonneg.mpr (reciprocalTail_lt (n + 1) (Nat.succ_pos n)).le)]
    simp only [reciprocalTail, Nat.cast_add, Nat.cast_one]
    have hx : 0 < (n : ℝ) + 1 := by positivity
    have hy : 0 < (n : ℝ) + 2 := by positivity
    have he : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [he]
    have hb : (1 : ℝ) / ((n : ℝ) + 2) ≤
        ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) := by
      rw [show ((n : ℝ) + 1) ^ 2 *
          (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) =
          (2 * n + 3) / ((n : ℝ) + 2) ^ 2 by
        field_simp [hx.ne', hy.ne']
        ring]
      apply (le_div_iff₀ (sq_pos_of_pos hy)).2
      rw [show (1 : ℝ) / ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 by
        field_simp [hy.ne']]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ reciprocalConstant * (((n : ℝ) + 1) ^ 2 *
          (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hb reciprocalConstant_pos.le
      _ = _ := by ring
  have hi := hminor.mul_left reciprocalConstant⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ reciprocalConstant_pos.ne', one_mul] at hi
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hi)

private theorem reciprocalPMF_domain : ∃ B, StableDomain reciprocalPMF 2 B := by
  apply Attraction.exists_stableDomain_of_tail reciprocalPMF_critical
    reciprocalPMF_nondegenerate (by norm_num) (L := fun _ => reciprocalConstant)
    measurable_const (fun _ _ => reciprocalConstant_pos.le)
  · intro _ _
    change Tendsto (fun _ : ℝ => reciprocalConstant / reciprocalConstant) atTop (𝓝 1)
    simp only [div_self reciprocalConstant_pos.ne']
    exact tendsto_const_nhds
  · intro j hj
    rw [reciprocalPMF_tail hj, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, ← one_div,
      mul_comm (1 / (j : ℝ) ^ 2)]
    simp only [reciprocalConstant, div_mul_div_comm, mul_one]

private theorem reciprocal_fullTree_weight (k : ℕ) :
    PlaneTree.weight (fun d => reciprocalPMF d) (fullTree k) ≠ 0 := by
  induction k with
  | zero =>
      simpa [fullTree, PlaneTree.weight_node] using reciprocalPMF_atom_zero
  | succ k ih =>
      simpa [fullTree, PlaneTree.weight_node] using
        mul_ne_zero (reciprocalPMF_atom_of_pos (j := 2) (by omega))
          (mul_ne_zero ih reciprocalPMF_atom_zero)

private theorem reciprocal_zero_admissible (k : ℕ) :
    ZetaAAdmissible reciprocalPMF {0} (k + 1) := by
  rw [zetaAAdmissible_iff_measure_ne_zero reciprocalPMF reciprocalPMF_critical
    reciprocalPMF_nondegenerate,
    GeneralA.MarkedLaw.bienaymeLaw_zetaA_eq_tsum {0} reciprocalPMF_critical
      reciprocalPMF_nondegenerate]
  intro hz
  have ht := ENNReal.tsum_eq_zero.mp hz (fullTree k)
  rw [show PlaneTree.treeACount {0} (fullTree k) = k + 1 from fullTree_leaves k,
    ite_eq_left rfl] at ht
  exact reciprocal_fullTree_weight k ht

private def reciprocalChain : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [reciprocalChain k]

private theorem reciprocalChain_size (k : ℕ) : (reciprocalChain k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reciprocalChain, ih]; omega

private theorem reciprocal_size_admissible (k : ℕ) : Admissible reciprocalPMF (k + 1) := by
  apply (bienaymeLaw_sizeEvent_ne_zero_iff _ _).2
  refine ⟨reciprocalChain k, reciprocalChain_size k, ?_⟩
  simp_rw [fun d => reciprocalPMF.toMeasure_apply_singleton d (measurableSet_singleton d)]
  induction k with
  | zero =>
      simpa [reciprocalChain, PlaneTree.leaf, PlaneTree.weight_node] using
        reciprocalPMF_atom_zero
  | succ k ih =>
      simpa [reciprocalChain, PlaneTree.weight_node] using
        mul_ne_zero (reciprocalPMF_atom_of_pos (j := 1) le_rfl) ih

private theorem reciprocal_univ_admissible (k : ℕ) :
    ZetaAAdmissible reciprocalPMF Set.univ (k + 1) := by
  apply (zetaAAdmissible_iff_admissible reciprocalPMF_critical
    reciprocalPMF_nondegenerate (by simp) (k + 1)).2
  exact reciprocal_size_admissible k

example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw reciprocalPMF {0} (k + 1)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / (k + 1) -
        1 / (reciprocalPMF.toMeasure {0}).toReal|}) atTop (𝓝 0) := by
  have hfinite : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw reciprocalPMF) →
      ({0} : Set ℕ).Finite ∨ ({0} : Set ℕ)ᶜ.Finite :=
    fun _ => Or.inl (Set.finite_singleton 0)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_treeSize_div_marked (θ := 2) (A := {0}) (q := fun k => k + 1) (ε := ε)
      reciprocalPMF_critical reciprocalPMF_nondegenerate reciprocalPMF_domain hfinite
      atTop_succ reciprocal_zero_admissible hε)

example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw reciprocalPMF Set.univ (k + 1)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / (k + 1) -
        1 / (reciprocalPMF.toMeasure Set.univ).toReal|}) atTop (𝓝 0) := by
  have hcofinite : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw reciprocalPMF) →
      (Set.univ : Set ℕ).Finite ∨ (Set.univ : Set ℕ)ᶜ.Finite :=
    fun _ => Or.inr (by simp)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_treeSize_div_marked (θ := 2) (A := Set.univ) (q := fun k => k + 1) (ε := ε)
      reciprocalPMF_critical reciprocalPMF_nondegenerate reciprocalPMF_domain hcofinite
      atTop_succ reciprocal_univ_admissible hε)

example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw binaryPMF {0} (k + 1)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / (k + 1) -
        1 / (binaryPMF.toMeasure {0}).toReal|}) atTop (𝓝 0) ↔
    Tendsto (fun k => (leafTreeLaw binaryPMF (k + 1)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / (k + 1) - 1 / (binaryPMF 0).toReal|})
      atTop (𝓝 0) := by
  have hleaf (k : ℕ) : LeafAdmissible binaryPMF (k + 1) := by
    change bienaymeLaw binaryPMF.toMeasure (LeafConditioning.leafCountEvent (k + 1)) ≠ 0
    rw [← zetaAEvent_singleton_zero]
    exact admissible_of_fullTree {0} (k + 1) k (fullTree_leaves k)
  have hmarked (k : ℕ) : ZetaAAdmissible binaryPMF {0} (k + 1) :=
    (zetaAAdmissible_singleton_zero binaryPMF (k + 1)).2 (hleaf k)
  have hμ : (binaryPMF.toMeasure {0}).toReal = (binaryPMF 0).toReal := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have ht := tendsto_treeSize_div_marked binary_critical binary_nondegenerate
    ⟨fun n => Real.sqrt ((n : ℝ) / 2), binary_stableDomain⟩
    (fun _ => Or.inl (Set.finite_singleton 0)) atTop_succ hmarked hε
  have hl := BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf
    binary_critical binary_nondegenerate
    ⟨fun n => Real.sqrt ((n : ℝ) / 2), binary_stableDomain⟩ atTop_succ hleaf hε
  simp only [zetaATreeLaw_singleton_zero, hμ, Nat.cast_add, Nat.cast_one] at ht hl
  refine Iff.trans ?_ (iff_of_true ht hl)
  simp only [zetaATreeLaw_singleton_zero, hμ]

end
end BGWTest.TreeDensityMirrorNarrow
