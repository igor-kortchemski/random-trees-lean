/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.SizeLocalLimit

/-! Numerical fixed-depth examples and regression checks for size-conditioned local convergence. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology BigOperators

namespace BGWTest.SizeLocalLimitNarrow

open BGW.Spine

/-- The depth-one ordered star with two children. -/
private def twoChildStar : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

/-- The ordered depth-two test tree, of size five with two frontier vertices. -/
private def depthTwoTree : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]]

/-- The critical binary offspring law, with mass `1/2` at zero and at two. -/
private noncomputable def criticalBinaryPMF : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2) (1 / 2)) (by
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).map
    (fun b => cond b 2 0)

private theorem leaf_size : PlaneTree.leaf.size = 1 := by decide
private theorem leaf_generation : PlaneTree.leaf.generationSize 1 = 0 := by decide

private theorem poisson_two_toReal :
    (ENNReal.ofReal (Real.exp (-1) / 2)).toReal = Real.exp (-1) / 2 :=
  ENNReal.toReal_ofReal (by positivity)

private theorem star_size : twoChildStar.size = 3 := by decide
private theorem star_generation : twoChildStar.generationSize 1 = 2 := by decide
private theorem deep_size : depthTwoTree.size = 5 := by decide
private theorem deep_generation : depthTwoTree.generationSize 2 = 2 := by decide

private theorem leaf_depthOne_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    bienaymeLaw μ {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} = μ {0} := by
  let E : Fin 0 → Set LocallyFinite.Tree := Fin.elim0
  have he : {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} =
      childrenEvent 0 E := by
    rw [show PlaneTree.leaf = PlaneTree.node [] from rfl,
      truncate_succ_eq_childrenEvent]
    congr 1
    funext i
    exact Fin.elim0 i
  rw [he, bienaymeLaw_childrenEvent μ 0 E (fun i => Fin.elim0 i)]
  simp

private theorem star_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    bienaymeLaw μ {T : LocallyFinite.Tree | truncate 1 T = twoChildStar} = μ {2} := by
  let E : Fin 2 → Set LocallyFinite.Tree := fun _ =>
    {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf}
  have he : {T : LocallyFinite.Tree | truncate 1 T = twoChildStar} = childrenEvent 2 E := by
    rw [show twoChildStar = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] from rfl,
      truncate_succ_eq_childrenEvent]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [he, bienaymeLaw_childrenEvent μ 2 E (fun i => measurableSet_truncate_eq 0 _)]
  simp only [E]
  rw [show {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ by
    ext T; simp [truncate, PlaneTree.leaf]]
  simp

private theorem deep_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    bienaymeLaw μ {T : LocallyFinite.Tree | truncate 2 T = depthTwoTree} =
      μ {2} * μ {0} * μ {2} := by
  let E : Fin 2 → Set LocallyFinite.Tree := fun i =>
    if i = 0 then {T | truncate 1 T = PlaneTree.leaf}
    else {T | truncate 1 T = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]}
  have he : {T : LocallyFinite.Tree | truncate 2 T = depthTwoTree} = childrenEvent 2 E := by
    rw [show depthTwoTree = PlaneTree.node
      [PlaneTree.leaf, PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]] from rfl,
      truncate_succ_eq_childrenEvent]
    congr 1
    funext i
    fin_cases i <;> simp [E]
  rw [he, bienaymeLaw_childrenEvent μ 2 E (fun i => by
    dsimp [E]
    split_ifs <;> exact measurableSet_truncate_eq 1 _)]
  rw [Fin.prod_univ_two]
  dsimp [E]
  rw [leaf_depthOne_mass]
  change μ {2} * (μ {0} * bienaymeLaw μ
    {T : LocallyFinite.Tree | truncate 1 T = twoChildStar}) = μ {2} * μ {0} * μ {2}
  rw [star_mass, mul_assoc]

private theorem cond_toReal (k : ℕ) (t : PlaneTree) (r : ℕ) :
    ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (t.size - t.generationSize k + r)]
      {T : LocallyFinite.Tree | truncate k T = t}).toReal =
      (bienaymeLaw (poissonMeasure 1) {T : LocallyFinite.Tree | truncate k T = t}).toReal *
        ((forestWeight (fun d => poissonMeasure 1 {d}) (t.generationSize k) r).toReal /
          (bienaymeLaw (poissonMeasure 1)
            (sizeEvent (t.size - t.generationSize k + r))).toReal) := by
  rw [cond_apply (measurableSet_sizeEvent _), Set.inter_comm,
    bienaymeLaw_truncate_inter_sizeEvent]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

private theorem binary_zero : criticalBinaryPMF.toMeasure {0} = 1 / 2 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [criticalBinaryPMF, PMF.map_apply, tsum_fintype]

private theorem binary_two : criticalBinaryPMF.toMeasure {2} = 1 / 2 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [criticalBinaryPMF, PMF.map_apply, tsum_fintype]

private theorem binary_forest_two :
    forestWeight (fun d => criticalBinaryPMF.toMeasure {d}) 2 2 = 1 / 4 := by
  have h := natCast_mul_forestWeight_eq_pi criticalBinaryPMF.toMeasure
    (ℓ := 2) (by decide) 2
  have hs : countForestBridges 2 2 = {fun _ : Fin 2 => 0} := by
    ext ω
    constructor
    · intro h
      change ω 0 + ω 1 + 2 = 2 at h
      have hz : ω 0 + ω 1 = 0 := Nat.add_right_cancel (show ω 0 + ω 1 + 2 = 0 + 2 by
        simpa using h)
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp hz
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · intro h
      have h0 : ω 0 = 0 := congrFun h 0
      have h1 : ω 1 = 0 := congrFun h 1
      change ω 0 + ω 1 + 2 = 2
      rw [h0, h1]
  rw [hs, Measure.pi_singleton] at h
  have hr := congrArg ENNReal.toReal h
  rw [binary_zero] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Fin.prod_univ_two] at hr
  norm_num at hr ⊢
  have hfin : ((2 : ℕ) : ℝ≥0∞) *
      forestWeight (fun d => criticalBinaryPMF.toMeasure {d}) 2 2 ≠ ⊤ := by
    rw [h, Fin.prod_univ_two]
    exact ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have hne : forestWeight (fun d => criticalBinaryPMF.toMeasure {d}) 2 2 ≠ ⊤ :=
    (ENNReal.lt_top_of_mul_ne_top_right hfin (by norm_num)).ne
  apply (ENNReal.toReal_eq_toReal_iff' hne (by finiteness)).mp
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv]
  linarith

private theorem cond_sizeThree_star :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent 3]
      {T : LocallyFinite.Tree | truncate 1 T = twoChildStar} = 1 / 3 := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [show (3 : ℕ) = twoChildStar.size - twoChildStar.generationSize 1 + 2 by decide]
  rw [cond_toReal 1 twoChildStar 2, star_mass, star_generation, star_size,
    forestWeight_poisson_one (by omega) (by omega),
    bienaymeLaw_poisson_one_sizeEvent_toReal (by omega)]
  norm_num [poissonMeasure_singleton]
  norm_num [Nat.factorial, poissonMeasure_singleton, poisson_two_toReal,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_inv]
  rw [show (-3 : ℝ) = -1 + -2 by norm_num, Real.exp_add]
  field_simp
  ring

/-- At size three, the conditioned mass of the depth-one two-child-star fibre is `1/3`. -/
private theorem twoChildStar_sizeThree :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent 3]
      {T : LocallyFinite.Tree | truncate 1 T = twoChildStar} = 1 / 3 := cond_sizeThree_star

/-- The arbitrary-law factorization at the two-child star gives mass `1/8` for the critical
binary law at residual-forest size two. -/
private theorem twoChildStar_criticalBinary_factorization :
    bienaymeLaw criticalBinaryPMF.toMeasure
        ({T : LocallyFinite.Tree | truncate 1 T = twoChildStar} ∩
          sizeEvent (twoChildStar.size - twoChildStar.generationSize 1 + 2)) = 1 / 8 := by
  rw [bienaymeLaw_truncate_inter_sizeEvent, star_mass, star_generation,
    binary_two, binary_forest_two]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

/-- The exact Poisson(1) forest-weight formula at `j = r = 2` gives `e⁻²`. -/
private theorem forestWeight_poisson_one_two_two :
    (forestWeight (fun d => poissonMeasure 1 {d}) 2 2).toReal = Real.exp (-2) := by
  rw [forestWeight_poisson_one (by omega) (by omega)]
  norm_num

/-- The Kesten mass of the depth-one two-child-star fibre is `e⁻¹`. -/
private theorem twoChildStar_treeLaw :
    treeLaw (poissonMeasure 1)
      (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one])
      {T : LocallyFinite.Tree | truncate 1 T = twoChildStar} =
        ENNReal.ofReal (Real.exp (-1)) := by
  rw [generation_density_critical (poissonMeasure 1)
    (by simp [offspringMean_poisson_one]) (by simp [offspringMean_poisson_one])
    offspringMean_poisson_one, star_generation, star_mass]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp only [poissonMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  norm_num [Nat.factorial, poisson_two_toReal,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  field_simp

/-- The atom-form limit at the depth-one two-child star is `e⁻¹`. -/
private theorem twoChildStar_limit :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate 1 T = twoChildStar}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-1)))) := by
  simpa only [twoChildStar_treeLaw] using
    tendsto_cond_sizeEvent_truncate_poisson_one 1 twoChildStar

/-- The singleton-set form gives the same depth-one star limit as the atom-form theorem. -/
private theorem twoChildStar_mem_limit :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate 1 T ∈ ({twoChildStar} : Set PlaneTree)}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-1)))) := by
  simpa only [Set.mem_singleton_iff, twoChildStar_treeLaw] using
    tendsto_cond_sizeEvent_truncate_mem_poisson_one 1 ({twoChildStar} : Set PlaneTree)

/-- At size five, the conditioned mass of the ordered depth-two test fibre is `6/125`. -/
private theorem depthTwoTree_sizeFive :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent 5]
      {T : LocallyFinite.Tree | truncate 2 T = depthTwoTree} = 6 / 125 := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [show (5 : ℕ) = depthTwoTree.size - depthTwoTree.generationSize 2 + 2 by decide]
  rw [cond_toReal 2 depthTwoTree 2, deep_mass, deep_generation, deep_size,
    forestWeight_poisson_one (by omega) (by omega),
    bienaymeLaw_poisson_one_sizeEvent_toReal (by omega)]
  norm_num [poissonMeasure_singleton, poisson_two_toReal,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [show (-5 : ℝ) = -1 + -1 + -1 + -2 by norm_num, Real.exp_add, Real.exp_add,
    Real.exp_add]
  field_simp
  ring

/-- The Kesten mass of the ordered depth-two test fibre is `e⁻³ / 2`. -/
private theorem depthTwoTree_treeLaw :
    treeLaw (poissonMeasure 1)
      (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one])
      {T : LocallyFinite.Tree | truncate 2 T = depthTwoTree} =
        ENNReal.ofReal (Real.exp (-3)) / 2 := by
  rw [generation_density_critical (poissonMeasure 1)
    (by simp [offspringMean_poisson_one]) (by simp [offspringMean_poisson_one])
    offspringMean_poisson_one, deep_generation, deep_mass]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp only [poissonMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  norm_num [Nat.factorial, poisson_two_toReal,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [show (-3 : ℝ) = -1 + -1 + -1 by norm_num, Real.exp_add, Real.exp_add]
  field_simp

/-- The atom-form limit at the ordered depth-two test tree is `e⁻³ / 2`. -/
private theorem depthTwoTree_limit :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate 2 T = depthTwoTree}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-3)) / 2)) := by
  simpa only [depthTwoTree_treeLaw] using
    tendsto_cond_sizeEvent_truncate_poisson_one 2 depthTwoTree

/-- At depth zero the root-only fibre has conditioned mass one at every positive size. -/
private theorem depthZero_root_mass (n : ℕ) (hn : 1 ≤ n) :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = 1 := by
  rw [show {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ by
    ext T; simp [truncate, PlaneTree.leaf]]
  exact @measure_univ _ _ ((bienaymeLaw (poissonMeasure 1))[|sizeEvent n])
    (isProbabilityMeasure_cond_sizeEvent (poissonMeasure 1)
      (ne_of_gt (bienaymeLaw_poisson_one_sizeEvent_pos hn)))

/-- The root-only depth-zero fibre has Kesten mass one. -/
private theorem depthZero_root_treeLaw :
    treeLaw (poissonMeasure 1)
      (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one])
      {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = 1 := by
  rw [show {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ by
    ext T; simp [truncate, PlaneTree.leaf]]
  exact measure_univ

/-- A nontrivial tree cannot be a depth-zero truncation, so the depth-zero star fibre is empty at
every conditioning size, including size zero. -/
private theorem depthZero_star_impossible (n : ℕ) :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate 0 T = twoChildStar} = 0 := by
  rw [show {T : LocallyFinite.Tree | truncate 0 T = twoChildStar} =
      (∅ : Set LocallyFinite.Tree) by
    ext T; simp [truncate, twoChildStar, PlaneTree.ext_iff, PlaneTree.leaf]]
  simp

/-- At size one, the depth-one leaf fibre has conditioned mass one. -/
private theorem depthOneLeaf_sizeOne :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent 1]
      {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  change ((bienaymeLaw (poissonMeasure 1))[|sizeEvent
    (PlaneTree.leaf.size - PlaneTree.leaf.generationSize 1 + 0)]
    {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf}).toReal = 1
  rw [cond_toReal 1 PlaneTree.leaf 0,
    leaf_depthOne_mass, leaf_generation, leaf_size, BGW.forestWeight_zero]
  norm_num [bienaymeLaw_poisson_one_sizeEvent_toReal, poissonMeasure_singleton,
    ENNReal.toReal_inv, Real.exp_neg]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- At every size at least two, the depth-one leaf fibre has conditioned mass zero. -/
private theorem depthOneLeaf_largerSizes {n : ℕ} (hn : 2 ≤ n) :
    (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} = 0 := by
  rw [show n = PlaneTree.leaf.size - PlaneTree.leaf.generationSize 1 + (n - 1) by
    simp [leaf_generation]; omega]
  rw [cond_apply (measurableSet_sizeEvent _), Set.inter_comm,
    bienaymeLaw_truncate_inter_sizeEvent, leaf_generation, BGW.forestWeight_zero,
    ite_eq_right (by omega : n - 1 ≠ 0)]
  simp

/-- The depth-one leaf has Kesten mass zero, since every special root has at least one child. -/
private theorem depthOneLeaf_treeLaw :
    treeLaw (poissonMeasure 1)
      (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one])
      {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} = 0 := by
  rw [generation_density_critical (poissonMeasure 1)
    (by simp [offspringMean_poisson_one]) (by simp [offspringMean_poisson_one])
    offspringMean_poisson_one]
  rw [leaf_generation]
  simp

end BGWTest.SizeLocalLimitNarrow
