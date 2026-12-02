/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.PoissonCayley

/-!
# Narrow checks for the Cayley inputs

These consumer examples check the elementary pair-mass formula at small sizes, the relabelling
identity, and the collision atoms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open BGW.Combinatorics.CayleyPairDistance
open scoped BGW.Combinatorics.CayleyPairDistance

example : ∑ j ∈ Finset.Ico 1 2, cayleyPairMass 2 j = 1 := by
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, cayleyPairMass,
    Nat.descFactorial]

example : ∑ j ∈ Finset.Ico 1 3, cayleyPairMass 3 j = 1 := by
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, cayleyPairMass,
    Nat.descFactorial]

example : ∑ j ∈ Finset.Ico 1 4, cayleyPairMass 4 j = 1 := by
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, cayleyPairMass,
    Nat.descFactorial]

example : (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 × Fin 2)))
    {x | x.1 = x.2} = (2 : ℝ≥0∞)⁻¹ := by
  simpa using uniformOfFinset_univ_diag_eq_inv (n := 2) (by omega)

example : (Measure.uniformOfFinset (Finset.univ : Finset (Fin 3 × Fin 3)))
    {x | x.1 = x.2} = (3 : ℝ≥0∞)⁻¹ := by
  simpa using uniformOfFinset_univ_diag_eq_inv (n := 3) (by omega)

example : (uniformRootedCayleyLaw 2).map relabelRootToZero = uniformCayleyLaw 2 := by
  exact map_relabelRootToZero_uniformRootedCayleyLaw (by omega)

example : iidScaledCayleyDistanceLaw 2 {0} = (2 : ℝ≥0∞)⁻¹ := by
  simpa using iidScaledCayleyDistanceLaw_zero (n := 2) (by omega)

open scoped BGW.Combinatorics

/-! ## Exact pair laws -/

example : cayleyPairDistanceLaw 2 0 1 = Measure.dirac 1 := by
  rw [cayleyPairDistanceLaw_eq_sum (by norm_num) 0 1 (by decide)]
  norm_num [cayleyPairMass]

example : cayleyPairDistanceLaw 3 0 1 =
    ENNReal.ofReal (2 / 3) • Measure.dirac 1 + ENNReal.ofReal (1 / 3) • Measure.dirac 2 := by
  rw [cayleyPairDistanceLaw_eq_sum (by norm_num) 0 1 (by decide),
    show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  norm_num [cayleyPairMass, Nat.descFactorial]

example : cayleyPairDistanceLaw 3 0 2 {2} = ENNReal.ofReal (1 / 3) := by
  rw [cayleyPairDistanceLaw_apply_singleton (by norm_num) 0 2 (by decide)]
  norm_num [cayleyPairMass, Nat.descFactorial]

example : ∑ j ∈ Finset.Ico 1 2, cayleyPairMass 2 j = 1 := sum_cayleyPairMass (by norm_num)

example : ∑ j ∈ Finset.Ico 1 3, cayleyPairMass 3 j = 1 := sum_cayleyPairMass (by norm_num)

example : ∑ j ∈ Finset.Ico 1 4, cayleyPairMass 4 j = 1 := sum_cayleyPairMass (by norm_num)

/-! ## Equality in the inverse-distance bound at `n = 3`, `δ = 1 / √3` -/

example : ∫ T in {T | scaledCayleyDistance T (0 : Fin 3) 1 ≤ 1 / Real.sqrt 3},
    scaledInverseDistance T (0 : Fin 3) 1 ∂uniformCayleyLaw 3 = 2 * (1 / Real.sqrt 3) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let g : ℕ → ℝ := fun d =>
    if (d : ℝ) / Real.sqrt 3 ≤ 1 / Real.sqrt 3 then ((d : ℝ) / Real.sqrt 3)⁻¹ else 0
  have hfun : ({T | scaledCayleyDistance T (0 : Fin 3) 1 ≤ 1 / Real.sqrt 3} :
      Set (BGW.Combinatorics.LabelledTree 3)).indicator
        (fun T => scaledInverseDistance T (0 : Fin 3) 1) =
      fun T => g (T.1.dist 0 1) := by
    funext T
    by_cases h : (T.1.dist 0 1 : ℝ) / Real.sqrt 3 ≤ 1 / Real.sqrt 3
    · rw [Set.indicator_of_mem (show T ∈ {T | scaledCayleyDistance T (0 : Fin 3) 1 ≤
        1 / Real.sqrt 3} from h)]
      simp only [g, h, ↓reduceIte, scaledInverseDistance, scaledCayleyDistance, Nat.cast_ofNat]
    · rw [Set.indicator_of_notMem (show T ∉ {T | scaledCayleyDistance T (0 : Fin 3) 1 ≤
        1 / Real.sqrt 3} from h)]
      simp only [g, h, ↓reduceIte]
  rw [← integral_indicator MeasurableSet.of_discrete, hfun,
    ← integral_map (φ := fun T : BGW.Combinatorics.LabelledTree 3 => T.1.dist 0 1) (f := g)
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  change ∫ d, g d ∂cayleyPairDistanceLaw 3 0 1 = _
  rw [cayleyPairDistanceLaw_eq_sum (by norm_num) 0 1 (by decide),
    integral_finsetSum_measure fun d _ =>
      (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
    show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by norm_num),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hm1 : cayleyPairMass 3 1 = 2 / 3 := by norm_num [cayleyPairMass]
  have hm2 : cayleyPairMass 3 2 = 1 / 3 := by norm_num [cayleyPairMass, Nat.descFactorial]
  have hg1 : g 1 = Real.sqrt 3 := by simp [g]
  have hlt : ¬ (2 : ℝ) / Real.sqrt 3 ≤ 1 / Real.sqrt 3 := by
    rw [div_le_div_iff_of_pos_right hs]
    norm_num
  have hg2 : g 2 = 0 := by
    simp only [g]
    split_ifs with hc
    · exact absurd (by exact_mod_cast hc) hlt
    · rfl
  rw [hm1, hm2, hg1, hg2, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero, eq_comm, mul_one_div, div_eq_iff hs.ne']
  nlinarith [hs2]

/-! ## The iid law at `n = 2` -/

example : iidScaledCayleyDistanceLaw 2 {1 / Real.sqrt 2} = (2 : ℝ≥0∞)⁻¹ := by
  have hdist : ∀ (T : BGW.Combinatorics.LabelledTree 2) (i j : Fin 2), i ≠ j →
      T.1.dist i j = 1 := by
    intro T i j hij
    obtain ⟨p, hp, hpl⟩ := T.2.connected.exists_path_of_dist i j
    have h1 := hp.length_lt
    have h0 : T.1.dist i j ≠ 0 := fun h => hij (T.2.connected.dist_eq_zero_iff.mp h)
    rw [Fintype.card_fin] at h1
    omega
  have hs : 0 < Real.sqrt 2 := by positivity
  let f : BGW.Combinatorics.LabelledTree 2 × (Fin 2 × Fin 2) → ℝ :=
    fun x => scaledCayleyDistance x.1 x.2.1 x.2.2
  have hpre : f ⁻¹' {1 / Real.sqrt 2} = {x | x.2.1 = x.2.2}ᶜ := by
    ext ⟨T, i, j⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, f,
      scaledCayleyDistance]
    by_cases hij : i = j
    · subst hij
      simp [hs.ne]
    · rw [hdist T i j hij]
      simp [hij]
  have hpre0 : f ⁻¹' {0} = {x | x.2.1 = x.2.2} := by
    ext ⟨T, i, j⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, f,
      scaledCayleyDistance]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [hdist T i j hij]
      simp [hij, hs.ne']
  have h0 := iidScaledCayleyDistanceLaw_zero (n := 2) (by norm_num)
  rw [iidScaledCayleyDistanceLaw, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.singleton _)] at h0 ⊢
  change _ = (2 : ℝ≥0∞)⁻¹
  change (_ : Measure _) (f ⁻¹' {0}) = _ at h0
  rw [hpre0] at h0
  change (_ : Measure _) (f ⁻¹' {1 / Real.sqrt 2}) = _
  have hU : Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 × Fin 2)) Set.univ = 1 := by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by simp) (by simp)
  have hC : uniformCayleyLaw 2 Set.univ = 1 :=
    (isProbabilityMeasure_uniformCayleyLaw (n := 2) (by norm_num)).measure_univ
  rw [hpre, measure_compl MeasurableSet.of_discrete (by rw [h0]; simp), h0,
    ← Set.univ_prod_univ, Measure.prod_prod, hU, hC, one_mul]
  norm_num [ENNReal.one_sub_inv_two]

/-! ## The Rayleigh limit at zero -/

example : Filter.Tendsto (fun n : ℕ =>
    (scaledCayleyPairDistanceLaw (n + 2) (0 : Fin (n + 2)) (1 : Fin (n + 2))
      {y | 0 < y}).toReal) Filter.atTop (nhds 1) := by
  simpa using tendsto_cayleyPairDistance_rayleigh 0 le_rfl

/-! ## Root relabelling on the path `0 – 1 – 2` with root label `1` -/

example :
    let T : BGW.Combinatorics.LabelledTree 3 :=
      ⟨SimpleGraph.pathGraph 3, SimpleGraph.isTree_pathGraph_add_one 2⟩
    (relabelRootToZero (T, (1 : Fin 3))).1.Adj 0 1 ∧
      (relabelRootToZero (T, (1 : Fin 3))).1.Adj 0 2 ∧
      ¬ (relabelRootToZero (T, (1 : Fin 3))).1.Adj 1 2 := by
  intro T
  simp only [T, relabelRootToZero, SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj]
  decide

/-! ## The Poisson correspondence at small sizes -/

open BGW.Combinatorics.PoissonCayley

example : IsProbabilityMeasure (conditionedPoissonCayleyLaw 1) := by
  rw [conditionedPoissonCayleyLaw_eq_uniform]
  exact isProbabilityMeasure_uniformCayleyLaw le_rfl

example : IsProbabilityMeasure (conditionedPoissonCayleyLaw 2) := by
  rw [conditionedPoissonCayleyLaw_eq_uniform]
  exact isProbabilityMeasure_uniformCayleyLaw (by norm_num)

/-- The Poisson relabelling identity at `n = 2`. -/
example : (conditionedPoissonRootedCayleyLaw 2).map relabelRootToZero =
    conditionedPoissonCayleyLaw 2 := by
  rw [conditionedPoissonRootedCayleyLaw_eq_uniformRooted,
    map_relabelRootToZero_uniformRootedCayleyLaw (by norm_num),
    conditionedPoissonCayleyLaw_eq_uniform]

/-- The randomized root of the conditioned Poisson labelling at `n = 2` is `0` with probability
one half. -/
example : conditionedPoissonRootedCayleyLaw 2 {y | y.2 = 0} = (2 : ℝ≥0∞)⁻¹ := by
  have h1 : Fintype.card (BGW.Combinatorics.LabelledTree 2) = 1 :=
    BGW.Combinatorics.card_labelledTree (by norm_num)
  have hT : ∀ T T' : BGW.Combinatorics.LabelledTree 2, T = T' :=
    Fintype.card_le_one_iff.mp h1.le
  let T0 : BGW.Combinatorics.LabelledTree 2 :=
    ⟨SimpleGraph.pathGraph 2, SimpleGraph.isTree_pathGraph_add_one 1⟩
  rw [conditionedPoissonRootedCayleyLaw_eq_uniformRooted, uniformRootedCayleyLaw,
    Measure.uniformOfFinset_apply]
  rw [Finset.card_eq_one.mpr ⟨(T0, 0), ?_⟩, Finset.card_univ, Fintype.card_prod, h1,
    Fintype.card_fin]
  · norm_num
  · ext ⟨T, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun h => ⟨hT _ _, h⟩, fun h => h.2⟩

/-! ## Forgetting the plane order on concrete labelled plane trees -/

open BGW BGW.PlaneTree

/-- Depth-first labelling of a plane tree of size `n`. -/
private noncomputable def dfsLabel {n : ℕ} (t : {t : PlaneTree // t.size = n}) :
    t.1.Vertex ≃ Fin n :=
  t.1.dfsEquiv.symm.trans (finCongr t.2)

private theorem dfsLabel_symm_val {n : ℕ} (t : {t : PlaneTree // t.size = n}) (i : Fin n) :
    ((dfsLabel t).symm i).1 =
      t.1.vertices[i.1]'(by rw [length_vertices, t.2]; exact i.2) := by
  rw [dfsLabel, Equiv.symm_trans_apply, Equiv.symm_symm, dfsEquiv_apply_val]
  rfl

private theorem dfsLabel_root {n : ℕ} (t : {t : PlaneTree // t.size = n}) :
    dfsLabel t (BGW.ContinuumTrees.FiniteTree.root t.1) =
      ⟨0, by rw [← t.2]; exact t.1.size_pos⟩ := by
  apply (dfsLabel t).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [dfsLabel_symm_val]
  have h := dfsEquiv_zero_val t.1
  rw [dfsEquiv_apply_val] at h
  exact h.symm

/-- The depth-first labelling followed by a root-fixing permutation. -/
private noncomputable def dfsLabelled {n : ℕ} (t : {t : PlaneTree // t.size = n}) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ⟨0, hn⟩ = ⟨0, hn⟩) : LabelledPlaneTree n :=
  ⟨t, (dfsLabel t).trans σ, by rw [Equiv.trans_apply, dfsLabel_root]; exact hσ⟩

private theorem adj_dfsLabelled {n : ℕ} (t : {t : PlaneTree // t.size = n}) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ⟨0, hn⟩ = ⟨0, hn⟩) (i j : Fin n) :
    (forgetPlaneOrder (dfsLabelled t hn σ hσ)).1.Adj i j ↔
      i ≠ j ∧
        ((∃ k, t.1.vertices[(σ.symm j).1]'(by rw [length_vertices, t.2]; exact (σ.symm j).2) =
            t.1.vertices[(σ.symm i).1]'(by rw [length_vertices, t.2]; exact (σ.symm i).2) ++
              [k]) ∨
          ∃ k, t.1.vertices[(σ.symm i).1]'(by rw [length_vertices, t.2]; exact (σ.symm i).2) =
            t.1.vertices[(σ.symm j).1]'(by rw [length_vertices, t.2]; exact (σ.symm j).2) ++
              [k]) := by
  rw [forgetPlaneOrder_adj, vertexGraph_adj_iff]
  exact Iff.and ((dfsLabelled t hn σ hσ).2.1.symm.injective.ne_iff) Iff.rfl

/-- The one-edge plane tree. -/
private noncomputable def edgeTree : {t : PlaneTree // t.size = 2} := ⟨node [leaf], by simp⟩

/-- The path with three vertices, rooted at an endpoint. -/
private noncomputable def pathTree : {t : PlaneTree // t.size = 3} :=
  ⟨node [node [leaf]], by simp⟩

/-- The unique root-fixed labelling of the one-edge tree gives the edge `0 – 1`. -/
example : (forgetPlaneOrder
    (dfsLabelled edgeTree (by norm_num) (Equiv.refl _) (Equiv.refl_apply _))).1.Adj 0 1 := by
  refine (adj_dfsLabelled _ _ _ _ _ _).mpr ?_
  simp [edgeTree]

/-- The depth-first root-fixed labelling of the path gives the edges `0 – 1` and `1 – 2`. -/
example :
    (forgetPlaneOrder
      (dfsLabelled pathTree (by norm_num) (Equiv.refl _) (Equiv.refl_apply _))).1.Adj 0 1 ∧
    (forgetPlaneOrder
      (dfsLabelled pathTree (by norm_num) (Equiv.refl _) (Equiv.refl_apply _))).1.Adj 1 2 ∧
    ¬ (forgetPlaneOrder
      (dfsLabelled pathTree (by norm_num) (Equiv.refl _) (Equiv.refl_apply _))).1.Adj 0 2 := by
  refine ⟨(adj_dfsLabelled _ _ _ _ _ _).mpr ?_, (adj_dfsLabelled _ _ _ _ _ _).mpr ?_,
    fun h => ?_⟩
  · simp [pathTree]
  · simp [pathTree]
  · have := (adj_dfsLabelled _ _ _ _ _ _).mp h
    simp [pathTree] at this

/-- The other root-fixed labelling of the path gives the edges `0 – 2` and `2 – 1`. -/
example :
    (forgetPlaneOrder (dfsLabelled pathTree (by norm_num) (Equiv.swap 1 2)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)))).1.Adj 0 2 ∧
    (forgetPlaneOrder (dfsLabelled pathTree (by norm_num) (Equiv.swap 1 2)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)))).1.Adj 1 2 ∧
    ¬ (forgetPlaneOrder (dfsLabelled pathTree (by norm_num) (Equiv.swap 1 2)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)))).1.Adj 0 1 := by
  refine ⟨(adj_dfsLabelled _ _ _ _ _ _).mpr ?_, (adj_dfsLabelled _ _ _ _ _ _).mpr ?_,
    fun h => ?_⟩
  · simp [pathTree, Equiv.swap_apply_def]
  · simp [pathTree]
  · have := (adj_dfsLabelled _ _ _ _ _ _).mp h
    simp [pathTree, Equiv.swap_apply_def] at this
