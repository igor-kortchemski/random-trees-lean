/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.ConditionedSupremumTail
import BGW.StableTrees.Scalar.FiniteVariance

/-! # Fair-binary checks of the walk, coding, width and maximum-degree bounds -/

namespace BGWTest.WidthTailNarrow

open BGW BGW.StableTrees BGW.StableTrees.Scalar
open BGW.LocallyFinite hiding leaf
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The critical binary offspring law, with mass `1/2` at zero and at two. -/
private noncomputable def criticalBinaryPMF : PMF ℕ :=
  let p : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hp : p ≤ 1 := by
    dsimp [p]
    norm_num
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b 2 0)

private theorem criticalBinary_apply_zero : criticalBinaryPMF 0 = 2⁻¹ := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem criticalBinary_apply_one : criticalBinaryPMF 1 = 0 := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem criticalBinary_apply_two : criticalBinaryPMF 2 = 2⁻¹ := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem criticalBinary_eq_zero {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2) :
    criticalBinaryPMF n = 0 := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply, hn0, hn2]

private theorem criticalBinary_mem_support {n : ℕ} (hn : criticalBinaryPMF n ≠ 0) :
    n = 0 ∨ n = 2 := by
  by_contra h
  push Not at h
  exact hn (criticalBinary_eq_zero h.1 h.2)

/-- The critical binary offspring law is critical. -/
private theorem criticalBinary_critical : IsCritical criticalBinaryPMF := by
  rw [IsCritical, tsum_eq_sum (s := {0, 2})]
  · norm_num [criticalBinary_apply_zero, criticalBinary_apply_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rw [criticalBinary_eq_zero hb.1 hb.2, mul_zero]

private theorem criticalBinary_nondegenerate : criticalBinaryPMF 1 ≠ 1 := by
  rw [criticalBinary_apply_one]
  exact zero_ne_one

/-- The critical binary offspring law has lattice span two. -/
private theorem criticalBinary_latticeSpan :
    latticeSpan criticalBinaryPMF = 2 := by
  have h0 : criticalBinaryPMF 0 ≠ 0 := by rw [criticalBinary_apply_zero]; norm_num
  have h2 : criticalBinaryPMF 2 ≠ 0 := by rw [criticalBinary_apply_two]; norm_num
  have hd2 : (latticeSpan criticalBinaryPMF : ℤ) ∣ 2 := by
    simpa using latticeSpan_dvd criticalBinaryPMF h2 h0
  have hsub : Ideal.span (supportDiffs criticalBinaryPMF) ≤ Ideal.span {(2 : ℤ)} := by
    rw [Ideal.span_le]
    rintro x ⟨i, j, hi, hj, rfl⟩
    rcases criticalBinary_mem_support hi with rfl | rfl <;>
      rcases criticalBinary_mem_support hj with rfl | rfl <;> simp
  have hg : (2 : ℤ) ∣ Submodule.IsPrincipal.generator
      (Ideal.span (supportDiffs criticalBinaryPMF)) := by
    rw [← Ideal.mem_span_singleton]
    exact hsub (Submodule.IsPrincipal.generator_mem _)
  have h2d : (2 : ℤ) ∣ latticeSpan criticalBinaryPMF := by
    rw [latticeSpan_eq_natAbs_generator, Int.natCast_natAbs]
    exact (dvd_abs _ _).2 hg
  apply Nat.dvd_antisymm
  · exact_mod_cast hd2
  · exact_mod_cast h2d

private theorem criticalBinary_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 criticalBinaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [ae_toMeasure_ne_zero] with n hn
  rcases criticalBinary_mem_support hn with rfl | rfl <;> norm_num

open BGW.PlaneTree (node leaf)

private theorem binary_toMeasure : criticalBinaryPMF.toMeasure =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 := by
  apply Measure.ext_of_singleton
  intro j
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rcases eq_or_ne j 0 with rfl | h0
  · simp [criticalBinary_apply_zero]
  rcases eq_or_ne j 2 with rfl | h2
  · simp [criticalBinary_apply_two]
  simp [criticalBinary_eq_zero h0 h2, Ne.symm h0, Ne.symm h2]

private theorem binary_stepLaw : stepLaw criticalBinaryPMF =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 := by
  let f := fun j : ℕ => (j : ℤ) - 1
  have hf : Measurable f := measurable_of_countable _
  rw [stepLaw, binary_toMeasure, Measure.map_add _ _ hf]
  simp only [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]
  rfl

private theorem integral_binary_stepLaw (f : ℤ → ℝ) :
    (∫ z, f z ∂stepLaw criticalBinaryPMF) = f (-1) / 2 + f 1 / 2 := by
  rw [binary_stepLaw, integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  all_goals
    apply (integrable_dirac (by finiteness)).smul_measure
    finiteness

private theorem binary_secondMoment :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw criticalBinaryPMF) = 1 := by
  rw [integral_binary_stepLaw]
  norm_num

private theorem binary_laplace (s : ℝ) :
    Attraction.TransformConvergence.stepLaplace (stepLaw criticalBinaryPMF) s = Real.cosh s := by
  rw [Attraction.TransformConvergence.stepLaplace, integral_binary_stepLaw, Real.cosh_eq]
  simp only [Int.cast_neg, Int.cast_one, mul_neg, neg_neg, mul_one]
  ring

private theorem binary_stableDomain :
    StableDomain criticalBinaryPMF 2 (fun n : ℕ => Real.sqrt ((n : ℝ) / 2)) := by
  have h := stableDomain_of_finiteVariance criticalBinary_critical criticalBinary_nondegenerate
    criticalBinary_finiteVariance
  rw [binary_secondMoment, Real.sqrt_one] at h
  convert h using 1
  funext n
  rw [Real.sqrt_div (by positivity : 0 ≤ (n : ℝ))]
  ring

private abbrev cherry : PlaneTree := node [leaf, leaf]
private abbrev leftFive : PlaneTree := node [cherry, leaf]
private abbrev rightFive : PlaneTree := node [leaf, cherry]
private abbrev seven : PlaneTree := node [cherry, cherry]

private theorem cherry_width : cherry.treeWidth = 2 := by
  simp [PlaneTree.treeWidth, PlaneTree.treeHeight_eq_vertices_sup, PlaneTree.vertices_node,
    Finset.range_add_one, Finset.sup_insert, PlaneTree.generationSize_node_succ]

private theorem leftFive_width : leftFive.treeWidth = 2 := by
  simp [PlaneTree.leaf, PlaneTree.treeWidth, PlaneTree.treeHeight_eq_vertices_sup,
    PlaneTree.vertices_node, Finset.range_add_one, Finset.sup_insert,
    PlaneTree.generationSize_node_succ]

private theorem rightFive_width : rightFive.treeWidth = 2 := by
  simp [PlaneTree.leaf, PlaneTree.treeWidth, PlaneTree.treeHeight_eq_vertices_sup,
    PlaneTree.vertices_node, Finset.range_add_one, Finset.sup_insert,
    PlaneTree.generationSize_node_succ]

private theorem seven_width : seven.treeWidth = 4 := by
  simp [PlaneTree.treeWidth, PlaneTree.treeHeight_eq_vertices_sup, PlaneTree.vertices_node,
    Finset.range_add_one, Finset.sup_insert, PlaneTree.generationSize_node_succ]

private theorem cherry_degree : cherry.maxDegree = 2 := by decide

private theorem leaf_width : leaf.treeWidth = 1 := PlaneTree.treeWidth_leaf

private theorem seven_degree : seven.maxDegree = 2 := by decide

private theorem seven_lex :
    seven.size = 7 ∧ seven.lukasiewicz 2 = 2 ∧ ∀ i ≤ 7, seven.lukasiewicz i ≤ 2 := by
  refine ⟨by decide, by decide, fun i hi => ?_⟩
  interval_cases i <;> decide

private theorem seven_bfs :
    seven.size = 7 ∧ seven.breadthFirstWalk 3 = 3 ∧
      ∀ i ≤ 7, seven.breadthFirstWalk i ≤ 3 := by
  refine ⟨by decide, by decide, fun i hi => ?_⟩
  interval_cases i <;> decide

private noncomputable abbrev binaryTreeLaw := bienaymeLaw criticalBinaryPMF.toMeasure
private noncomputable abbrev binaryWeight := PlaneTree.weight (fun d => criticalBinaryPMF d)

private theorem binaryWeight_eq (t : PlaneTree) :
    PlaneTree.weight (fun d => criticalBinaryPMF.toMeasure {d}) t = binaryWeight t := by
  congr
  funext d
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

private theorem binary_positive_shape {t : PlaneTree} (ht : binaryWeight t ≠ 0) :
    t = leaf ∨ ∃ s r, t = node [s, r] ∧ binaryWeight s ≠ 0 ∧ binaryWeight r ≠ 0 := by
  cases t with
  | node ts =>
    rw [binaryWeight, PlaneTree.weight_node, mul_ne_zero_iff] at ht
    rcases criticalBinary_mem_support ht.1 with h0 | h2
    · exact Or.inl (by rw [List.length_eq_zero_iff.mp h0]; rfl)
    · obtain ⟨s, r, rfl⟩ := List.length_eq_two.mp h2
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        mul_ne_zero_iff] at ht
      exact Or.inr ⟨s, r, rfl, ht.2.1, ht.2.2⟩

private theorem binary_positive_size {t : PlaneTree} (ht : binaryWeight t ≠ 0) :
    t = leaf ∨ 3 ≤ t.size := by
  rcases binary_positive_shape ht with ht | ⟨s, r, rfl, -, -⟩
  · exact Or.inl ht
  · right
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    have hs := s.size_pos
    have hr := r.size_pos
    omega

private theorem binary_positive_one {t : PlaneTree} (ht : binaryWeight t ≠ 0) (hn : t.size = 1) :
    t = leaf :=
  (binary_positive_size ht).resolve_right (by omega)

private theorem binary_positive_three {t : PlaneTree} (ht : binaryWeight t ≠ 0)
    (hn : t.size = 3) : t = cherry := by
  rcases binary_positive_shape ht with rfl | ⟨s, r, rfl, hs, hr⟩
  · simp at hn
  · simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hn
    have hsp := s.size_pos
    have hrp := r.size_pos
    rw [binary_positive_one hs (by omega), binary_positive_one hr (by omega)]

private theorem binary_positive_five {t : PlaneTree} (ht : binaryWeight t ≠ 0)
    (hn : t.size = 5) : t = leftFive ∨ t = rightFive := by
  rcases binary_positive_shape ht with rfl | ⟨s, r, rfl, hs, hr⟩
  · simp at hn
  · simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hn
    rcases binary_positive_size hs with rfl | hsp
    · exact Or.inr (by
        rw [binary_positive_three hr (by simp only [PlaneTree.size_leaf] at hn; omega)])
    · have hrp := r.size_pos
      exact Or.inl (by rw [binary_positive_three hs (by omega), binary_positive_one hr (by omega)])

private theorem binary_restrict_size (n : ℕ) (S : Finset PlaneTree)
    (hsize : ∀ t ∈ S, PlaneTree.size t = n)
    (hsupp : ∀ t : PlaneTree, t.size = n → binaryWeight t ≠ 0 → t ∈ S) :
    binaryTreeLaw.restrict (sizeEvent n) =
      ∑ t ∈ S, binaryWeight t • Measure.dirac t.toLocallyFinite := by
  classical
  ext A hA
  have hM := hA.inter (measurableSet_sizeEvent n)
  have hsub : A ∩ sizeEvent n ⊆ {T | FiniteVertices T} := fun _ h => h.2.1
  have hrestrict : binaryTreeLaw (A ∩ sizeEvent n) =
      (binaryTreeLaw.restrict {T | FiniteVertices T}) (A ∩ sizeEvent n) := by
    rw [Measure.restrict_apply hM, Set.inter_eq_left.mpr hsub]
  rw [Measure.restrict_apply hA, hrestrict, bienaymeLaw_restrict_finiteVertices,
    Measure.sum_apply _ hM, tsum_eq_sum (s := S), Measure.finsetSum_apply]
  · apply Finset.sum_congr rfl
    intro t ht
    have hn := (toLocallyFinite_mem_sizeEvent_iff t n).2 (hsize _ ht)
    simp only [Measure.smul_apply, Measure.dirac_apply' _ hM, Measure.dirac_apply' _ hA,
      binaryWeight_eq, Set.indicator_apply, Set.mem_inter_iff, hn, and_true]
  · intro t ht
    by_cases hn : t.size = n
    · have hz : binaryWeight t = 0 := by
        by_contra hw
        exact ht (hsupp _ hn hw)
      simp [binaryWeight_eq, hz]
    · have hnot : t.toLocallyFinite ∉ sizeEvent n :=
        fun h => hn ((toLocallyFinite_mem_sizeEvent_iff t n).1 h)
      simp [Measure.smul_apply, Measure.dirac_apply' _ hM, hnot]

private theorem binary_restrict_one :
    binaryTreeLaw.restrict (sizeEvent 1) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac leaf.toLocallyFinite := by
  classical
  rw [binary_restrict_size 1 {leaf} (by simp)
    (fun t ht hw => Finset.mem_singleton.mpr (binary_positive_one hw ht))]
  simp [binaryWeight, criticalBinary_apply_zero]

private theorem binary_restrict_two : binaryTreeLaw.restrict (sizeEvent 2) = 0 := by
  rw [binary_restrict_size 2 ∅ (by simp)
    (fun t ht hw => ?_)]
  · simp
  · rcases binary_positive_size hw with rfl | hh
    · simp at ht
    · omega

private theorem binary_restrict_three : binaryTreeLaw.restrict (sizeEvent 3) =
    ((2 : ℝ≥0∞)⁻¹) ^ 3 • Measure.dirac cherry.toLocallyFinite := by
  classical
  rw [binary_restrict_size 3 {cherry} (by simp)
    (fun t ht hw => Finset.mem_singleton.mpr (binary_positive_three hw ht))]
  have hweight : binaryWeight cherry = ((2 : ℝ≥0∞)⁻¹) ^ 3 := by
    simp [binaryWeight, PlaneTree.weight_node, criticalBinary_apply_zero, criticalBinary_apply_two]
    ring
  simp [hweight]

private theorem binary_restrict_five : binaryTreeLaw.restrict (sizeEvent 5) =
    ((2 : ℝ≥0∞)⁻¹) ^ 5 •
      (Measure.dirac leftFive.toLocallyFinite + Measure.dirac rightFive.toLocallyFinite) := by
  have hne : leftFive ≠ rightFive := by
    intro he
    exact (by decide : leftFive.degrees ≠ rightFive.degrees) (congrArg PlaneTree.degrees he)
  classical
  have hnot : leftFive ∉ ({rightFive} : Finset PlaneTree) :=
    fun h => hne (Finset.mem_singleton.mp h)
  rw [binary_restrict_size 5 {leftFive, rightFive} (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide)
    (fun t ht hw => by simpa using binary_positive_five hw ht)]
  have hl : binaryWeight leftFive = ((2 : ℝ≥0∞)⁻¹) ^ 5 := by
    simp [binaryWeight, PlaneTree.weight_node, criticalBinary_apply_zero, criticalBinary_apply_two]
    ring
  have hr : binaryWeight rightFive = ((2 : ℝ≥0∞)⁻¹) ^ 5 := by
    simp [binaryWeight, PlaneTree.weight_node, criticalBinary_apply_zero, criticalBinary_apply_two]
    ring
  rw [Finset.sum_insert hnot, Finset.sum_singleton, hl, hr, smul_add]

private theorem binary_size_one : binaryTreeLaw (sizeEvent 1) = (2 : ℝ≥0∞)⁻¹ := by
  have h := congrArg (fun ν : Measure Tree => ν Set.univ) binary_restrict_one
  simpa [Measure.restrict_apply, Measure.smul_apply] using h

private theorem binary_size_two : binaryTreeLaw (sizeEvent 2) = 0 := by
  have h := congrArg (fun ν : Measure Tree => ν Set.univ) binary_restrict_two
  simpa [Measure.restrict_apply] using h

private theorem binary_size_three : binaryTreeLaw (sizeEvent 3) = ((2 : ℝ≥0∞)⁻¹) ^ 3 := by
  have h := congrArg (fun ν : Measure Tree => ν Set.univ) binary_restrict_three
  simpa [Measure.restrict_apply, Measure.smul_apply] using h

private theorem binary_size_five :
    binaryTreeLaw (sizeEvent 5) = ((2 : ℝ≥0∞)⁻¹) ^ 5 * 2 := by
  have h := congrArg (fun ν : Measure Tree => ν Set.univ) binary_restrict_five
  rw [mul_two]
  simpa [Measure.restrict_apply, Measure.smul_apply] using h

private theorem half_ne_zero : (2 : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (by norm_num)

private theorem binary_cond_one :
    (binaryTreeLaw[|sizeEvent 1]) = Measure.dirac leaf.toLocallyFinite := by
  rw [ProbabilityTheory.cond, binary_size_one, binary_restrict_one, smul_smul,
    ENNReal.inv_mul_cancel half_ne_zero (by finiteness), one_smul]

private theorem binary_cond_two : (binaryTreeLaw[|sizeEvent 2]) = 0 :=
  cond_sizeEvent_eq_zero _ binary_size_two

private theorem binary_cond_three :
    (binaryTreeLaw[|sizeEvent 3]) = Measure.dirac cherry.toLocallyFinite := by
  rw [ProbabilityTheory.cond, binary_size_three, binary_restrict_three, smul_smul,
    ENNReal.inv_mul_cancel (pow_ne_zero _ half_ne_zero) (by finiteness), one_smul]

private theorem binary_cond_five : (binaryTreeLaw[|sizeEvent 5]) =
    (2 : ℝ≥0∞)⁻¹ •
      (Measure.dirac leftFive.toLocallyFinite + Measure.dirac rightFive.toLocallyFinite) := by
  rw [ProbabilityTheory.cond, binary_size_five, binary_restrict_five, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ half_ne_zero)) (Or.inl (by finiteness))]
  calc
    _ = (2 : ℝ≥0∞)⁻¹ *
        ((((2 : ℝ≥0∞)⁻¹) ^ 5)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ 5) := by
      ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (pow_ne_zero _ half_ne_zero) (by finiteness), mul_one]

private theorem binary_admissible_one : binaryTreeLaw (sizeEvent 1) ≠ 0 := by
  rw [binary_size_one]
  exact half_ne_zero

private theorem binary_admissible_three : binaryTreeLaw (sizeEvent 3) ≠ 0 := by
  rw [binary_size_three]
  exact pow_ne_zero _ half_ne_zero

private theorem binary_admissible_five : binaryTreeLaw (sizeEvent 5) ≠ 0 := by
  rw [binary_size_five]
  exact mul_ne_zero (pow_ne_zero _ half_ne_zero) (by norm_num)

private theorem binary_admissible_seven : binaryTreeLaw (sizeEvent 7) ≠ 0 := by
  apply (bienaymeLaw_sizeEvent_ne_zero_iff _ _).mpr
  refine ⟨seven, by decide, ?_⟩
  rw [binaryWeight_eq]
  simp [binaryWeight, PlaneTree.weight_node, criticalBinary_apply_zero, criticalBinary_apply_two]

private theorem tree_dirac_real (t : PlaneTree) (A : Set PlaneTree) :
    (Measure.dirac t.toLocallyFinite).real (PlaneTree.toLocallyFinite '' A) =
      A.indicator (1 : PlaneTree → ℝ) t := by
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) :=
    ((Set.to_countable A).image _).measurableSet
  have he : t.toLocallyFinite ∈ PlaneTree.toLocallyFinite '' A ↔ t ∈ A := by
    constructor
    · rintro ⟨s, hs, hst⟩
      exact (PlaneTree.toLocallyFinite_injective hst) ▸ hs
    · exact fun ht => ⟨t, ht, rfl⟩
  by_cases ht : t ∈ A <;>
    simp [measureReal_def, Measure.dirac_apply' _ hA, ht, he]

private theorem tree_three_real (A : Set PlaneTree) (h : cherry ∈ A) :
    (binaryTreeLaw[|sizeEvent 3]).real (PlaneTree.toLocallyFinite '' A) = 1 := by
  rw [binary_cond_three, tree_dirac_real, Set.indicator_of_mem h]
  rfl

private theorem tree_five_real (A : Set PlaneTree) :
    (binaryTreeLaw[|sizeEvent 5]).real (PlaneTree.toLocallyFinite '' A) =
      (A.indicator (1 : PlaneTree → ℝ) leftFive + A.indicator 1 rightFive) / 2 := by
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) :=
    ((Set.to_countable A).image _).measurableSet
  rw [binary_cond_five, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change ((2 : ℝ≥0∞)⁻¹).toReal *
    ((Measure.dirac leftFive.toLocallyFinite).real (PlaneTree.toLocallyFinite '' A) +
      (Measure.dirac rightFive.toLocallyFinite).real (PlaneTree.toLocallyFinite '' A)) = _
  simp only [tree_dirac_real, ENNReal.toReal_inv, ENNReal.toReal_ofNat, div_eq_inv_mul]

private theorem bfs_walk_mass_eq (n : ℕ) (x : ℝ) :
    ((Measure.pi fun _ : Fin n => criticalBinaryPMF.toMeasure)[|countExcursions n]).real
        {ω | ∃ i ≤ n, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)} =
      (binaryTreeLaw[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite ''
          {t | ∃ i ≤ t.size, x ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)}) :=
  by
    let ν := Measure.pi fun _ : Fin n => criticalBinaryPMF.toMeasure
    let A : Set PlaneTree :=
      {t | ∃ i ≤ t.size, x ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)}
    let E : Set (Fin n → ℕ) :=
      {ω | ∃ i ≤ n, x ≤ ((((stepWord ω).take i).sum : ℤ) : ℝ)}
    let B : Set (Fin n → ℕ) :=
      stepWord ⁻¹' ((fun t : PlaneTree => PlaneForest.breadthFirstIncrements [t]) '' A)
    have hevent {t : PlaneTree} {ω : Fin n → ℕ}
        (he : PlaneForest.breadthFirstIncrements [t] = stepWord ω) : ω ∈ E ↔ t ∈ A := by
      have hlen := congrArg List.length he
      rw [PlaneTree.length_breadthFirstIncrements_singleton] at hlen
      have hn : t.size = n := hlen.trans List.length_ofFn
      constructor
      · rintro ⟨i, hi, hx⟩
        have hi' := hi.trans_eq hn.symm
        exact ⟨i, hi', by rwa [PlaneTree.breadthFirstWalk_eq_sum t i hi', he]⟩
      · rintro ⟨i, hi, hx⟩
        exact ⟨i, hi.trans_eq hn, by rwa [← he, ← PlaneTree.breadthFirstWalk_eq_sum t i hi]⟩
    have hset : countExcursions n ∩ E = countExcursions n ∩ B := by
      ext ω
      constructor
      · rintro ⟨hb, hE⟩
        have hex := (PlaneTree.isTreeExcursion_iff_existsUnique_breadthFirst _).mp hb
        obtain ⟨t, ht, -⟩ := hex
        exact ⟨hb, ⟨t, (hevent ht).mp hE, ht⟩⟩
      · rintro ⟨hb, t, ht, he⟩
        exact ⟨hb, (hevent he).mpr ht⟩
    have hm := (Set.to_countable (countExcursions n)).measurableSet
    change (ν[|countExcursions n]).real E = (binaryTreeLaw[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite '' A)
    rw [measureReal_def, measureReal_def,
      ← cond_pi_countExcursions_breadthFirst_tree_event criticalBinaryPMF.toMeasure (n := n) A,
      ← cond_inter_self hm E ν, ← cond_inter_self hm B ν, hset]

private theorem binary_ae_walk_lower (n : ℕ) :
    ∀ᵐ v ∂walkVecLaw criticalBinaryPMF n, ∀ i : Fin n, (-1 : ℤ) ≤ v i := by
  have h : ∀ᵐ z : ℤ ∂stepLaw criticalBinaryPMF, (-1 : ℤ) ≤ z := by
    rw [ae_iff]
    simpa only [not_le] using Attraction.stepLaw_lt_neg_one criticalBinaryPMF
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval
    (μ := fun _ : Fin n => stepLaw criticalBinaryPMF) i).quasiMeasurePreserving.ae h

private theorem binary_stepLaw_neg_one :
    stepLaw criticalBinaryPMF {-1} = (2 : ℝ≥0∞)⁻¹ := by
  simp [binary_stepLaw]

private theorem free_one_at_one :
    (walkVecLaw criticalBinaryPMF 1).real
        {v | ∃ k ≤ 1, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -1} = 1 / 2 := by
  have hE : {v : Fin 1 → ℤ |
      ∃ k ≤ 1, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -1} =ᵐ[
      walkVecLaw criticalBinaryPMF 1] {fun _ => (-1 : ℤ)} := by
    filter_upwards [binary_ae_walk_lower 1] with v hv
    simp only [Set.mem_singleton_iff]
    apply propext
    constructor
    · rintro ⟨k, hk, hcut⟩
      have hk' : k = 1 := by
        by_contra hn
        have : k = 0 := by omega
        norm_num [this] at hcut
      subst k
      have h : (v 0 : ℝ) ≤ -1 := by simpa [List.ofFn_succ] using hcut
      norm_cast at h
      funext i
      fin_cases i
      exact le_antisymm h (hv 0)
    · rintro rfl
      exact ⟨1, le_rfl, by norm_num [List.ofFn_succ]⟩
  rw [measureReal_def, measure_congr hE, walkVecLaw_singleton, Fin.prod_univ_one,
    binary_stepLaw_neg_one]
  norm_num

private theorem free_two_at_two :
    (walkVecLaw criticalBinaryPMF 2).real
        {v | ∃ k ≤ 2, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -2} = 1 / 4 := by
  have hE : {v : Fin 2 → ℤ |
      ∃ k ≤ 2, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -2} =ᵐ[
      walkVecLaw criticalBinaryPMF 2] {fun _ => (-1 : ℤ)} := by
    filter_upwards [binary_ae_walk_lower 2] with v hv
    simp only [Set.mem_singleton_iff]
    apply propext
    constructor
    · rintro ⟨k, hk, hcut⟩
      have h0 := hv 0
      have h1 := hv 1
      interval_cases k
      · norm_num at hcut
      · have h : (v 0 : ℝ) ≤ -2 := by simpa [List.ofFn_succ] using hcut
        norm_cast at h
        omega
      · have h : ((v 0 + v 1 : ℤ) : ℝ) ≤ -2 := by
          simpa [List.ofFn_succ, show (Fin.succ (0 : Fin 1) : Fin 2) = 1 by decide] using hcut
        norm_cast at h
        have hz0 : v 0 = -1 := by omega
        have hz1 : v 1 = -1 := by omega
        funext i
        fin_cases i
        · exact hz0
        · exact hz1
    · rintro rfl
      exact ⟨2, le_rfl, by norm_num [List.ofFn_succ]⟩
  rw [measureReal_def, measure_congr hE, walkVecLaw_singleton, Fin.prod_univ_two,
    binary_stepLaw_neg_one]
  norm_num

private theorem free_one_at_zero :
    (walkVecLaw criticalBinaryPMF 1).real
        {v | ∃ k ≤ 1, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ 0} = 1 := by
  have he : {v : Fin 1 → ℤ | ∃ k ≤ 1, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ 0} =
      Set.univ := Set.eq_univ_of_forall fun _ => ⟨0, by omega, by simp⟩
  rw [he, probReal_univ]

private theorem sqrt_two_mul_sqrt_half : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
  rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

private theorem threshold_normalization (x : ℝ) {s : ℝ} (hs : 0 < s) :
    x / Real.sqrt s * Real.sqrt s = x :=
  div_mul_cancel₀ _ (Real.sqrt_pos.2 hs).ne'

private theorem width_five_at_three :
    (binaryTreeLaw[|sizeEvent 5]).real
      (PlaneTree.toLocallyFinite ''
        {t | (3 / Real.sqrt (5 / 2)) * Real.sqrt (5 / 2) ≤ (t.treeWidth : ℝ)}) = 0 := by
  rw [threshold_normalization 3 (by norm_num), tree_five_real]
  simp [leftFive_width, rightFive_width]

private theorem mass_five_width_two :
    (binaryTreeLaw[|sizeEvent 5]).real
      (PlaneTree.toLocallyFinite '' {t | (2 : ℝ) ≤ (t.treeWidth : ℝ)}) = 1 := by
  rw [tree_five_real]
  norm_num [Set.indicator_apply, leftFive_width, rightFive_width]

private theorem mass_five_lex_two :
    (binaryTreeLaw[|sizeEvent 5]).real
      (PlaneTree.toLocallyFinite ''
        {t | ∃ i ≤ t.size, (2 : ℝ) ≤ ((t.lukasiewicz i : ℤ) : ℝ)}) = 1 / 2 := by
  rw [tree_five_real]
  have hl : leftFive ∈
      {t : PlaneTree | ∃ i ≤ t.size, (2 : ℝ) ≤ (t.lukasiewicz i : ℝ)} :=
    ⟨2, by decide, by norm_num [show leftFive.lukasiewicz 2 = 2 by decide]⟩
  have hr : rightFive ∉
      {t : PlaneTree | ∃ i ≤ t.size, (2 : ℝ) ≤ (t.lukasiewicz i : ℝ)} := by
    rintro ⟨i, hi, hh⟩
    have hle : i ≤ 5 := hi
    have hmax : rightFive.lukasiewicz i ≤ 1 := by interval_cases i <;> decide
    norm_cast at hh
    omega
  rw [Set.indicator_of_mem hl, Set.indicator_of_notMem hr]
  norm_num

private theorem mass_five_bfs_two :
    (binaryTreeLaw[|sizeEvent 5]).real
      (PlaneTree.toLocallyFinite ''
        {t | ∃ i ≤ t.size, (2 : ℝ) ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)}) = 1 / 2 := by
  rw [tree_five_real]
  have hl : leftFive ∈
      {t : PlaneTree | ∃ i ≤ t.size, (2 : ℝ) ≤ (t.breadthFirstWalk i : ℝ)} :=
    ⟨2, by decide, by norm_num [show leftFive.breadthFirstWalk 2 = 2 by decide]⟩
  have hr : rightFive ∉
      {t : PlaneTree | ∃ i ≤ t.size, (2 : ℝ) ≤ (t.breadthFirstWalk i : ℝ)} := by
    rintro ⟨i, hi, hh⟩
    have hle : i ≤ 5 := hi
    have hmax : rightFive.breadthFirstWalk i ≤ 1 := by interval_cases i <;> decide
    norm_cast at hh
    omega
  rw [Set.indicator_of_mem hl, Set.indicator_of_notMem hr]
  norm_num

private theorem mass_three_lex_one :
    (binaryTreeLaw[|sizeEvent 3]).real
      (PlaneTree.toLocallyFinite ''
        {t | ∃ i ≤ t.size, (1 : ℝ) ≤ ((t.lukasiewicz i : ℤ) : ℝ)}) = 1 :=
  tree_three_real _ ⟨1, by decide, by norm_num [show cherry.lukasiewicz 1 = 1 by decide]⟩

private theorem mass_three_bfs_one :
    (binaryTreeLaw[|sizeEvent 3]).real
      (PlaneTree.toLocallyFinite ''
        {t | ∃ i ≤ t.size, (1 : ℝ) ≤ ((t.breadthFirstWalk i : ℤ) : ℝ)}) = 1 :=
  tree_three_real _ ⟨1, by decide, by norm_num [show cherry.breadthFirstWalk 1 = 1 by decide]⟩

private theorem exponent_pos : (0 : ℝ) < 3 / 2 := by norm_num
private theorem exponent_lt : (3 : ℝ) / 2 < 2 / (2 - 1) := by norm_num

private theorem binary_width_tail :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      1 ≤ C₁ * Real.exp (-C₂ * (2 / Real.sqrt (3 / 2)) ^ (3 / 2 : ℝ)) ∧
      1 ≤ C₁ * Real.exp (-C₂ * (Real.sqrt 2) ^ (3 / 2 : ℝ)) ∧
      1 ≤ C₁ * Real.exp (-C₂ * (2 / Real.sqrt (5 / 2)) ^ (3 / 2 : ℝ)) ∧
      1 ≤ C₁ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ :=
    exists_exactSizeWidth_tail_bounds binary_stableDomain exponent_pos exponent_lt
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_, ?_, ?_⟩
  · have h := htail 3 (2 / Real.sqrt (3 / 2)) binary_admissible_three (by positivity)
    rw [Nat.cast_ofNat, threshold_normalization 2 (by norm_num), tree_three_real] at h
    · exact h
    · change (2 : ℝ) ≤ (cherry.treeWidth : ℝ)
      simp [cherry_width]
  · have h := htail 1 (Real.sqrt 2) binary_admissible_one (by positivity)
    rw [Nat.cast_one, sqrt_two_mul_sqrt_half,
      binary_cond_one, tree_dirac_real] at h
    simpa [Set.indicator_apply, leaf_width] using h
  · have h := htail 5 (2 / Real.sqrt (5 / 2)) binary_admissible_five (by positivity)
    simpa only [Nat.cast_ofNat, threshold_normalization 2 (by norm_num : 0 < (5 : ℝ) / 2),
      mass_five_width_two] using h
  · have h := htail 1 0 binary_admissible_one le_rfl
    have hl : leaf ∈ {t : PlaneTree | (0 : ℝ) ≤ (t.treeWidth : ℝ)} := by
      change (0 : ℝ) ≤ (leaf.treeWidth : ℝ)
      positivity
    simpa only [zero_mul, binary_cond_one, tree_dirac_real, Set.indicator_of_mem hl, Pi.one_apply,
      Real.zero_rpow exponent_pos.ne', mul_zero, Real.exp_zero, mul_one] using h

private theorem binary_coding_tail :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ((1 / 2 : ℝ) ≤ C₁ * Real.exp (-C₂ * (2 / Real.sqrt (5 / 2)) ^ (3 / 2 : ℝ)) ∧
        (1 / 2 : ℝ) ≤ C₁ * Real.exp (-C₂ * (2 / Real.sqrt (5 / 2)) ^ (3 / 2 : ℝ))) ∧
      (1 ≤ C₁ * Real.exp (-C₂ * (1 / Real.sqrt (3 / 2)) ^ (3 / 2 : ℝ)) ∧
        1 ≤ C₁ * Real.exp (-C₂ * (1 / Real.sqrt (3 / 2)) ^ (3 / 2 : ℝ))) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ :=
    exists_exactSizeCodingSupremum_tail_bounds binary_stableDomain exponent_pos exponent_lt
  have h₅ := htail 5 (2 / Real.sqrt (5 / 2)) binary_admissible_five (by positivity)
  have h₃ := htail 3 (1 / Real.sqrt (3 / 2)) binary_admissible_three (by positivity)
  exact ⟨C₁, C₂, hC₁, hC₂, by
    simpa only [Nat.cast_ofNat, threshold_normalization 2 (by norm_num : 0 < (5 : ℝ) / 2),
      mass_five_lex_two, mass_five_bfs_two] using h₅, by
    simpa only [Nat.cast_ofNat, threshold_normalization 1 (by norm_num : 0 < (3 : ℝ) / 2),
      mass_three_lex_one, mass_three_bfs_one] using h₃⟩

private theorem binary_degree_tail :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      1 ≤ C₁ * Real.exp (-C₂ * (2 / Real.sqrt (3 / 2)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ :=
    exists_exactSizeMaxDegree_tail_bounds binary_stableDomain exponent_pos exponent_lt
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  have h := htail 3 (2 / Real.sqrt (3 / 2)) binary_admissible_three (by positivity)
  rw [Nat.cast_ofNat, threshold_normalization 2 (by norm_num), tree_three_real] at h
  · exact h
  · change (2 : ℝ) ≤ (cherry.maxDegree : ℝ)
    simp [cherry_degree]

private theorem binary_conditioned_walk_tail :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (1 / 2 : ℝ) ≤ C₁ * Real.exp (-C₂ * (2 / Real.sqrt (5 / 2)) ^ (3 / 2 : ℝ)) ∧
      1 ≤ C₁ * Real.exp (-C₂ * (1 / Real.sqrt (3 / 2)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ :=
    exists_conditionedWalkSupremum_tail_bounds binary_stableDomain exponent_pos exponent_lt
  have h₅ := htail 5 (2 / Real.sqrt (5 / 2)) binary_admissible_five (by positivity)
  have h₃ := htail 3 (1 / Real.sqrt (3 / 2)) binary_admissible_three (by positivity)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, threshold_normalization 2 (by norm_num : 0 < (5 : ℝ) / 2),
      bfs_walk_mass_eq, mass_five_bfs_two] using h₅
  · simpa only [Nat.cast_ofNat, threshold_normalization 1 (by norm_num : 0 < (3 : ℝ) / 2),
      bfs_walk_mass_eq, mass_three_bfs_one] using h₃

private theorem binary_free_walk_tail :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (1 / 2 : ℝ) ≤ C₁ * Real.exp (-C₂ * (Real.sqrt 2) ^ (3 / 2 : ℝ)) ∧
      (1 / 4 : ℝ) ≤ C₁ * Real.exp (-C₂ * (2 : ℝ) ^ (3 / 2 : ℝ)) ∧
      1 ≤ C₁ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ :=
    exists_walkMinimum_tail_bounds binary_stableDomain exponent_pos exponent_lt
  have h₁ := htail 1 (Real.sqrt 2) le_rfl (by positivity)
  have h₂ := htail 2 2 (by omega) (by positivity)
  have h₀ := htail 1 0 le_rfl le_rfl
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_one, sqrt_two_mul_sqrt_half, free_one_at_one] using h₁
  · have he : Real.sqrt ((2 : ℝ) / 2) = 1 := by norm_num
    simpa only [Nat.cast_ofNat, he, mul_one, free_two_at_two] using h₂
  · simpa only [zero_mul, neg_zero, free_one_at_zero, Real.zero_rpow exponent_pos.ne',
      Real.exp_zero, mul_one, mul_zero] using h₀

private theorem binary_laplace_bound :
    ∃ K : ℝ, 0 < K ∧ Real.cosh (Real.sqrt 2) - 1 ≤ K ∧ 2 * (Real.cosh 1 - 1) ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_natCast_mul_stepLaplace_sub_one_le binary_stableDomain
  have h₁ := hbound 1 le_rfl
  have h₂ := hbound 2 (by omega)
  have he : 1 / Real.sqrt (1 / 2) = Real.sqrt 2 :=
    (div_eq_iff (Real.sqrt_pos.2 (by norm_num)).ne').2 sqrt_two_mul_sqrt_half.symm
  have he₂ : Real.sqrt ((2 : ℝ) / 2) = 1 := by norm_num
  refine ⟨K, hK, ?_, ?_⟩
  · simpa only [Nat.cast_one, he, binary_laplace, one_mul] using h₁
  · simpa only [Nat.cast_ofNat, he₂, div_one, binary_laplace] using h₂

example : True := by
  fail_if_success have _inst : MeasurableSpace BGW.PlaneTree := inferInstance
  trivial

end BGWTest.WidthTailNarrow
