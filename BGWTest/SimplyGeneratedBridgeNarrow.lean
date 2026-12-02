/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SimplyGenerated

/-!
# Narrow checks for simply generated size-conditioned trees

Concrete offspring laws check the finite normalizers, transported atoms, conditioned atoms, null
size events, and the absence of a measurable-space instance on finite plane trees.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.LocallyFinite

private theorem size_eq_one {t : PlaneTree} (ht : t.size = 1) : t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      have hs := PlaneTree.size_pos s
      omega

private theorem size_eq_two {t : PlaneTree} (ht : t.size = 2) :
    t = PlaneTree.node [PlaneTree.leaf] := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero] at ht
        have hs : s.size = 1 := by omega
        rw [size_eq_one hs]
      | cons u us =>
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        have hs := PlaneTree.size_pos s
        have hu := PlaneTree.size_pos u
        omega

private theorem size_eq_three {t : PlaneTree} (ht : t.size = 3) :
    t = PlaneTree.node [PlaneTree.node [PlaneTree.leaf]] ∨
      t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero] at ht
        have hs : s.size = 2 := by omega
        left
        rw [size_eq_two hs]
      | cons u us =>
        cases us with
        | nil =>
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero] at ht
          have hs : s.size = 1 := by
            have hs' := PlaneTree.size_pos s
            have hu := PlaneTree.size_pos u
            omega
          have hu : u.size = 1 := by
            have hs' := PlaneTree.size_pos s
            have hu' := PlaneTree.size_pos u
            omega
          right
          rw [size_eq_one hs, size_eq_one hu]
        | cons v vs =>
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          have hs := PlaneTree.size_pos s
          have hu := PlaneTree.size_pos u
          have hv := PlaneTree.size_pos v
          omega

private def leafCell : {t : PlaneTree // t.size = 1} := ⟨PlaneTree.leaf, by simp⟩
private def twoCell : {t : PlaneTree // t.size = 2} :=
  ⟨PlaneTree.node [PlaneTree.leaf], by simp⟩
private def pathCell : {t : PlaneTree // t.size = 3} :=
  ⟨PlaneTree.node [PlaneTree.node [PlaneTree.leaf]], by simp⟩
private def branchCell : {t : PlaneTree // t.size = 3} :=
  ⟨PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], by simp⟩

private theorem pathCell_ne_branchCell : pathCell ≠ branchCell := by
  intro h
  have h' := congrArg (fun t : {t : PlaneTree // t.size = 3} => t.1.rootDegree) h
  simp [pathCell, branchCell, PlaneTree.rootDegree] at h'

private theorem path_toLocallyFinite_ne_branch :
    pathCell.1.toLocallyFinite ≠ branchCell.1.toLocallyFinite :=
  fun h => pathCell_ne_branchCell (Subtype.ext (PlaneTree.toLocallyFinite_injective h))

open scoped Classical in
private theorem sizeThreeCell_univ :
    (Finset.univ : Finset {t : PlaneTree // t.size = 3}) =
      ({pathCell, branchCell} : Finset {t : PlaneTree // t.size = 3}) := by
  classical
  ext t
  simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases size_eq_three t.2 with ht | ht
  · exact Or.inl (show t = pathCell from Subtype.ext ht)
  · exact Or.inr (show t = branchCell from Subtype.ext ht)

private theorem sum_weight_size_one (q : ℕ → ℝ≥0∞) :
    ∑ t : {t : PlaneTree // t.size = 1}, PlaneTree.weight q t.1 = q 0 := by
  classical
  have huniv : (Finset.univ : Finset {t : PlaneTree // t.size = 1}) = {leafCell} := by
    ext t
    simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
    exact Subtype.ext (size_eq_one t.2)
  rw [huniv]
  simp [leafCell]

private theorem sum_weight_size_two (q : ℕ → ℝ≥0∞) :
    ∑ t : {t : PlaneTree // t.size = 2}, PlaneTree.weight q t.1 = q 1 * q 0 := by
  classical
  have huniv : (Finset.univ : Finset {t : PlaneTree // t.size = 2}) = {twoCell} := by
    ext t
    simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
    exact Subtype.ext (size_eq_two t.2)
  rw [huniv]
  simp [twoCell, PlaneTree.weight_node]

private theorem sum_weight_size_three (q : ℕ → ℝ≥0∞) :
    ∑ t : {t : PlaneTree // t.size = 3}, PlaneTree.weight q t.1 =
      q 1 * (q 1 * q 0) + q 2 * (q 0 * q 0) := by
  classical
  rw [sizeThreeCell_univ, Finset.sum_pair pathCell_ne_branchCell]
  simp [pathCell, branchCell, PlaneTree.weight_node]

private theorem weight_eq_zero_of_apply_zero_zero (q : ℕ → ℝ≥0∞) (hq : q 0 = 0)
    (t : PlaneTree) : PlaneTree.weight q t = 0 := by
  induction t with
  | node ts ih =>
    cases ts with
    | nil => simpa [PlaneTree.leaf, PlaneTree.weight_node] using hq
    | cons s ss => simp [PlaneTree.weight_node, ih s (by simp)]

private noncomputable def pZero : ℕ → ℝ≥0 := fun k => if k = 0 then 1 else 0
private noncomputable def muZero : Measure ℕ := Measure.dirac 0

private instance : IsProbabilityMeasure muZero := by
  unfold muZero
  infer_instance

private theorem muZero_singleton (k : ℕ) : muZero {k} = (pZero k : ℝ≥0∞) := by
  classical
  by_cases hk : k = 0 <;> simp [muZero, pZero, hk]

private noncomputable def pBranch : ℕ → ℝ≥0 := fun k =>
  if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0

private noncomputable def muBranch : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure muBranch := by
  constructor
  norm_num [muBranch]
  exact ENNReal.inv_two_add_inv_two

private theorem muBranch_singleton (k : ℕ) : muBranch {k} = (pBranch k : ℝ≥0∞) := by
  classical
  by_cases hk0 : k = 0
  · subst k
    norm_num [muBranch, pBranch]
  · by_cases hk2 : k = 2
    · subst k
      norm_num [muBranch, pBranch]
    · simp [muBranch, pBranch, hk0, hk2]

private noncomputable def pNonuniform : ℕ → ℝ≥0 := fun k =>
  if k = 0 then 1 / 2 else if k = 1 then 1 / 4 else if k = 2 then 1 / 4 else 0

private noncomputable def muNonuniform : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure muNonuniform := by
  constructor
  norm_num [muNonuniform]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

private theorem muNonuniform_singleton (k : ℕ) :
    muNonuniform {k} = (pNonuniform k : ℝ≥0∞) := by
  classical
  by_cases hk0 : k = 0
  · subst k
    norm_num [muNonuniform, pNonuniform]
  · by_cases hk1 : k = 1
    · subst k
      norm_num [muNonuniform, pNonuniform]
    · by_cases hk2 : k = 2
      · subst k
        norm_num [muNonuniform, pNonuniform]
      · simp [muNonuniform, pNonuniform, hk0, hk1, hk2]

private theorem normalizerZeroOne :
    ∑ t : {t : PlaneTree // t.size = 1},
      PlaneTree.weight (fun k => (pZero k : ℝ≥0∞)) t.1 = 1 := by
  rw [sum_weight_size_one]
  simp [pZero]

private theorem normalizerZeroOne_ne :
    ∑ t : {t : PlaneTree // t.size = 1},
      PlaneTree.weight (fun k => (pZero k : ℝ≥0∞)) t.1 ≠ 0 := by
  rw [normalizerZeroOne]
  exact one_ne_zero

private theorem normalizerBranchThree :
    ∑ t : {t : PlaneTree // t.size = 3},
      PlaneTree.weight (fun k => (pBranch k : ℝ≥0∞)) t.1 = 1 / 8 := by
  rw [sum_weight_size_three]
  norm_num [pBranch]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

private theorem normalizerBranchThree_ne :
    ∑ t : {t : PlaneTree // t.size = 3},
      PlaneTree.weight (fun k => (pBranch k : ℝ≥0∞)) t.1 ≠ 0 := by
  rw [normalizerBranchThree]
  norm_num

private theorem normalizerNonuniform :
    ∑ t : {t : PlaneTree // t.size = 3},
      PlaneTree.weight (fun k => (pNonuniform k : ℝ≥0∞)) t.1 = 3 / 32 := by
  rw [sum_weight_size_three]
  norm_num [pNonuniform]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (by norm_num [ENNReal.div_eq_inv_mul]; finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

private theorem normalizerNonuniform_ne :
    ∑ t : {t : PlaneTree // t.size = 3},
      PlaneTree.weight (fun k => (pNonuniform k : ℝ≥0∞)) t.1 ≠ 0 := by
  rw [normalizerNonuniform]
  norm_num

private theorem simplyGenerated_apply (q : ℕ → ℝ≥0) (n : ℕ)
    (h : ∑ t : {t : PlaneTree // t.size = n},
      PlaneTree.weight (fun k => (q k : ℝ≥0∞)) t.1 ≠ 0)
    (t : {t : PlaneTree // t.size = n}) :
    PlaneTree.simplyGeneratedPMF q n h t =
      PlaneTree.weight (fun k => (q k : ℝ≥0∞)) t.1 /
        ∑ s : {s : PlaneTree // s.size = n},
          PlaneTree.weight (fun k => (q k : ℝ≥0∞)) s.1 := by
  rw [PlaneTree.simplyGeneratedPMF, Probability.weightedFinitePMF_apply]

example : bienaymeLaw muZero (sizeEvent 1) = 1 := by
  rw [bienaymeLaw_sizeEvent_eq_sum_weight_coe muZero pZero muZero_singleton,
    normalizerZeroOne]

example : bienaymeLaw muZero (sizeEvent 1) ≠ 0 :=
  (bienaymeLaw_sizeEvent_ne_zero_iff_sum_weight_coe_ne_zero
    muZero pZero muZero_singleton 1).mpr normalizerZeroOne_ne

example : ((PlaneTree.simplyGeneratedPMF pZero 1 normalizerZeroOne_ne).map
    fun t => t.1.toLocallyFinite).toMeasure = (bienaymeLaw muZero)[|sizeEvent 1] :=
  map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
    muZero pZero muZero_singleton 1 normalizerZeroOne_ne

example : (PlaneTree.simplyGeneratedPMF pZero 1 normalizerZeroOne_ne).map
    (fun t => t.1.toLocallyFinite) = PMF.pure PlaneTree.leaf.toLocallyFinite := by
  have hsource : PlaneTree.simplyGeneratedPMF pZero 1 normalizerZeroOne_ne =
      PMF.pure leafCell := by
    apply PMF.ext
    intro t
    have ht : t = leafCell := Subtype.ext (size_eq_one t.2)
    subst t
    rw [simplyGenerated_apply, normalizerZeroOne]
    simp [leafCell, pZero]
  rw [hsource, PMF.pure_map]
  rfl

example : ((PlaneTree.simplyGeneratedPMF pZero 1 normalizerZeroOne_ne).map
    fun t => t.1.toLocallyFinite) PlaneTree.leaf.toLocallyFinite = 1 := by
  rw [show (PlaneTree.simplyGeneratedPMF pZero 1 normalizerZeroOne_ne).map
      (fun t => t.1.toLocallyFinite) = PMF.pure PlaneTree.leaf.toLocallyFinite from by
    have hsource : PlaneTree.simplyGeneratedPMF pZero 1 normalizerZeroOne_ne =
        PMF.pure leafCell := by
      apply PMF.ext
      intro t
      have ht : t = leafCell := Subtype.ext (size_eq_one t.2)
      subst t
      rw [simplyGenerated_apply, normalizerZeroOne]
      simp [leafCell, pZero]
    rw [hsource, PMF.pure_map]
    rfl]
  simp

example {t : PlaneTree} (ht : t.size = 3)
    (hw : PlaneTree.weight (fun k => (pBranch k : ℝ≥0∞)) t ≠ 0) :
    t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] := by
  rcases size_eq_three ht with rfl | rfl
  · exfalso
    apply hw
    norm_num [pBranch, PlaneTree.weight_node]
  · rfl

example : ∑ t : {t : PlaneTree // t.size = 1},
    PlaneTree.weight (fun k => (pBranch k : ℝ≥0∞)) t.1 = 1 / 2 := by
  rw [sum_weight_size_one]
  norm_num [pBranch]

example : ∑ t : {t : PlaneTree // t.size = 2},
    PlaneTree.weight (fun k => (pBranch k : ℝ≥0∞)) t.1 = 0 := by
  rw [sum_weight_size_two]
  norm_num [pBranch]

example : (PlaneTree.simplyGeneratedPMF pBranch 3 normalizerBranchThree_ne).map
    (fun t => t.1.toLocallyFinite) = PMF.pure branchCell.1.toLocallyFinite := by
  have hsource : PlaneTree.simplyGeneratedPMF pBranch 3 normalizerBranchThree_ne =
      PMF.pure branchCell := by
    apply PMF.ext
    intro t
    rw [simplyGenerated_apply, normalizerBranchThree]
    rcases size_eq_three t.2 with ht | ht
    · have ht' : t = pathCell := Subtype.ext ht
      subst t
      norm_num [pathCell, branchCell, pBranch, PlaneTree.weight_node,
        pathCell_ne_branchCell]
    · have ht' : t = branchCell := Subtype.ext ht
      subst t
      norm_num [branchCell, pBranch, PlaneTree.weight_node]
      apply (ENNReal.toReal_eq_toReal_iff'
        (by
          apply ENNReal.div_ne_top
          · finiteness
          · norm_num) (by norm_num)).mp
      simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv]
      norm_num
  rw [hsource, PMF.pure_map]

example : ((PlaneTree.simplyGeneratedPMF pBranch 3 normalizerBranchThree_ne).map
    fun t => t.1.toLocallyFinite).toMeasure = (bienaymeLaw muBranch)[|sizeEvent 3] :=
  map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
    muBranch pBranch muBranch_singleton 3 normalizerBranchThree_ne

private noncomputable def nonuniformPush : PMF Tree :=
  (PlaneTree.simplyGeneratedPMF pNonuniform 3 normalizerNonuniform_ne).map
    fun t => t.1.toLocallyFinite

example : nonuniformPush.toMeasure {pathCell.1.toLocallyFinite} = 1 / 3 := by
  classical
  rw [nonuniformPush, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, sizeThreeCell_univ, Finset.sum_pair pathCell_ne_branchCell]
  rw [ite_eq_left rfl, ite_eq_right path_toLocallyFinite_ne_branch, add_zero,
    simplyGenerated_apply, normalizerNonuniform]
  norm_num [pathCell, pNonuniform, PlaneTree.weight_node]
  apply (ENNReal.toReal_eq_toReal_iff'
    (by
      apply ENNReal.div_ne_top
      · finiteness
      · norm_num) (by norm_num)).mp
  simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

example : nonuniformPush.toMeasure {branchCell.1.toLocallyFinite} = 2 / 3 := by
  classical
  rw [nonuniformPush, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, sizeThreeCell_univ, Finset.sum_pair pathCell_ne_branchCell]
  rw [ite_eq_right (Ne.symm path_toLocallyFinite_ne_branch), ite_eq_left rfl, zero_add,
    simplyGenerated_apply, normalizerNonuniform]
  norm_num [branchCell, pNonuniform, PlaneTree.weight_node]
  apply (ENNReal.toReal_eq_toReal_iff'
    (by
      apply ENNReal.div_ne_top
      · finiteness
      · norm_num) (by norm_num [ENNReal.div_eq_inv_mul]; finiteness)).mp
  simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

example : (bienaymeLaw muNonuniform)[|sizeEvent 3] {pathCell.1.toLocallyFinite} = 1 / 3 := by
  rw [cond_sizeEvent_singleton, bienaymeLaw_sizeEvent_eq_sum_weight_coe
    muNonuniform pNonuniform muNonuniform_singleton, normalizerNonuniform]
  norm_num [pathCell, pNonuniform, muNonuniform_singleton, PlaneTree.weight_node]
  apply (ENNReal.toReal_eq_toReal_iff'
    (by
      apply ENNReal.div_ne_top
      · finiteness
      · norm_num) (by norm_num)).mp
  simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

example : (bienaymeLaw muNonuniform)[|sizeEvent 3] {branchCell.1.toLocallyFinite} = 2 / 3 := by
  rw [cond_sizeEvent_singleton, bienaymeLaw_sizeEvent_eq_sum_weight_coe
    muNonuniform pNonuniform muNonuniform_singleton, normalizerNonuniform]
  norm_num [branchCell, pNonuniform, muNonuniform_singleton, PlaneTree.weight_node]
  apply (ENNReal.toReal_eq_toReal_iff'
    (by
      apply ENNReal.div_ne_top
      · finiteness
      · norm_num) (by norm_num [ENNReal.div_eq_inv_mul]; finiteness)).mp
  simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

example : nonuniformPush.toMeasure = (bienaymeLaw muNonuniform)[|sizeEvent 3] :=
  map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
    muNonuniform pNonuniform muNonuniform_singleton 3 normalizerNonuniform_ne

example : nonuniformPush.toMeasure {(PlaneTree.node [PlaneTree.leaf]).toLocallyFinite} = 0 := by
  rw [nonuniformPush, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply]
  have hnone : ∀ t : {t : PlaneTree // t.size = 3},
      (PlaneTree.node [PlaneTree.leaf]).toLocallyFinite ≠ t.1.toLocallyFinite := by
    intro t ht
    have heq := PlaneTree.toLocallyFinite_injective ht
    have hsize := congrArg PlaneTree.size heq
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, PlaneTree.size_leaf, Nat.add_zero, t.2] at hsize
    omega
  simp [hnone]

example : (bienaymeLaw muNonuniform)[|sizeEvent 3]
    {(PlaneTree.node [PlaneTree.leaf]).toLocallyFinite} = 0 := by
  rw [cond_sizeEvent_singleton]
  simp

example : nonuniformPush.toMeasure {pathCell.1.toLocallyFinite} =
    (bienaymeLaw muNonuniform)[|sizeEvent 3] {pathCell.1.toLocallyFinite} := by
  rw [nonuniformPush, map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
    muNonuniform pNonuniform muNonuniform_singleton 3 normalizerNonuniform_ne]

example : ∑ t : {t : PlaneTree // t.size = 2},
    PlaneTree.weight (fun k => (pZero k : ℝ≥0∞)) t.1 = 0 := by
  rw [sum_weight_size_two]
  norm_num [pZero]

example : bienaymeLaw muZero (sizeEvent 2) = 0 := by
  rw [bienaymeLaw_sizeEvent_eq_sum_weight_coe muZero pZero muZero_singleton,
    sum_weight_size_two]
  norm_num [pZero]

example : ¬bienaymeLaw muZero (sizeEvent 2) ≠ 0 := by
  rw [bienaymeLaw_sizeEvent_ne_zero_iff_sum_weight_coe_ne_zero
    muZero pZero muZero_singleton, sum_weight_size_two]
  norm_num [pZero]

example (q : ℕ → ℝ≥0∞) (hq : q 0 = 0) (t : PlaneTree) : PlaneTree.weight q t = 0 :=
  weight_eq_zero_of_apply_zero_zero q hq t

example : bienaymeLaw muZero (sizeEvent 0) = 0 := by
  rw [sizeEvent_zero, measure_empty]

example : ∑ t : {t : PlaneTree // t.size = 0},
    PlaneTree.weight (fun k => (pZero k : ℝ≥0∞)) t.1 = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  exact (PlaneTree.size_pos t.1).ne' t.2 |>.elim

example : ¬bienaymeLaw muZero (sizeEvent 0) ≠ 0 := by
  rw [bienaymeLaw_sizeEvent_ne_zero_iff_sum_weight_coe_ne_zero
    muZero pZero muZero_singleton]
  apply not_not_intro
  apply Finset.sum_eq_zero
  intro t ht
  exact (PlaneTree.size_pos t.1).ne' t.2 |>.elim

example : Type := by
  fail_if_success exact (inferInstance : MeasurableSpace BGW.PlaneTree)
  exact Unit

end BGW.LocallyFinite
