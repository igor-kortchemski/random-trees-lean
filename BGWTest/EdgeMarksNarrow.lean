/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.FiniteExploration
import BGW.Spine.EdgeMarkLocalLimit

/-!
# Narrow regression tests for edge marks

These examples test empty permutations, rectangle masses on chains and stars, their limits, the
Poisson(1) marked local limit, and stabilization or failure of stabilization for a two-child
argmin.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval

namespace BGWTest.EdgeMarksNarrow

open BGW.Spine

/-- The ordered depth-one star with two children. -/
private def twoChildStar : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

/-- The two-edge unary chain, whose three vertices have addresses `[]`, `[0]`, and `[0, 0]`. -/
private def twoEdgeChain : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]

/-- A unary chain with `n` non-root vertices. -/
private def chain : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | n + 1 => PlaneTree.node [chain n]

/-- A root star with `n` ordered leaf children. -/
private def rootStar (n : ℕ) : PlaneTree :=
  PlaneTree.node (List.replicate n PlaneTree.leaf)

/-- The two-dimensional test rectangle with thresholds `1/2` and `1/3`. -/
private def thresholdRectangle : Set (Fin 2 → ℝ) :=
  {z | z 0 ≤ 1 / 2 ∧ z 1 ≤ 1 / 3}

/-- A continuous expectation under the leaf uniform order is evaluation at the zero raw field.
This exercises the empty permutation without repeating its point-mass law verbatim. -/
private theorem leaf_empty_permutation (f : PlaneEdgeMarks ℝ → ℝ) (hf : Continuous f) :
    ∫ ℓ, f ℓ ∂(uniformEdgeOrderLaw PlaneTree.leaf).toMeasure = f 0 := by
  rw [uniformEdgeOrderLaw_leaf, integral_dirac' f 0 hf.stronglyMeasurable]

private theorem chain_size (n : ℕ) : (chain n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain, PlaneTree.size_node, ih, Nat.add_comm]

private theorem rootStar_size (n : ℕ) : (rootStar n).size = n + 1 := by
  simp [rootStar, PlaneTree.size_node, PlaneTree.leaf, Nat.add_comm]

private def firstTwo (T : PlaneTree) (hT : 3 ≤ T.size) : Fin 2 ↪ Fin (T.size - 1) :=
  Fin.castLEEmb (by omega)

private theorem firstTwo_addr {T : PlaneTree} (h : 3 ≤ T.size)
    (i : Fin 2) {u : List ℕ} (hu : T.vertices.tail[i.val]? = some u) :
    nonRootDfsAddress T (firstTwo T h i) = u := by
  let j : Fin T.vertices.tail.length := Fin.cast (by simp) (firstTwo T h i)
  have hj : j.val = i.val := rfl
  apply Option.some.inj
  calc
    some (nonRootDfsAddress T (firstTwo T h i)) = T.vertices.tail[j.val]? :=
      (List.getElem?_eq_getElem j.isLt).symm
    _ = some u := hj ▸ hu

private theorem chain_addr0 (n : ℕ) (h : 3 ≤ (chain (n + 2)).size) :
    nonRootDfsAddress (chain (n + 2)) (firstTwo _ h 0) = [0] := by
  apply firstTwo_addr
  change (chain (n + 2)).vertices.tail[0]? = some [0]
  rw [show chain (n + 2) = PlaneTree.node [PlaneTree.node [chain n]] from rfl]
  simp [List.mapIdx_cons]

private theorem chain_addr1 (n : ℕ) (h : 3 ≤ (chain (n + 2)).size) :
    nonRootDfsAddress (chain (n + 2)) (firstTwo _ h 1) = [0, 0] := by
  apply firstTwo_addr
  change (chain (n + 2)).vertices.tail[1]? = some [0, 0]
  rw [show chain (n + 2) = PlaneTree.node [PlaneTree.node [chain n]] from rfl]
  cases chain n with
  | node ts => simp [List.mapIdx_cons]

private theorem star_addr0 (n : ℕ) (h : 3 ≤ (rootStar (n + 2)).size) :
    nonRootDfsAddress (rootStar (n + 2)) (firstTwo _ h 0) = [0] := by
  apply firstTwo_addr
  change (rootStar (n + 2)).vertices.tail[0]? = some [0]
  simp [rootStar, List.replicate_succ, List.mapIdx_cons]

private theorem star_addr1 (n : ℕ) (h : 3 ≤ (rootStar (n + 2)).size) :
    nonRootDfsAddress (rootStar (n + 2)) (firstTwo _ h 1) = [1] := by
  apply firstTwo_addr
  change (rootStar (n + 2)).vertices.tail[1]? = some [1]
  simp [rootStar, List.replicate_succ, List.mapIdx_cons]

private theorem measurableSet_thresholdRectangle : MeasurableSet thresholdRectangle :=
  (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_le (measurable_pi_apply 1) measurable_const)

private theorem raw_two_marks {T : PlaneTree}
    (e : Fin 2 ↪ Fin (T.size - 1)) {u v : List ℕ}
    (hu : nonRootDfsAddress T (e 0) = u) (hv : nonRootDfsAddress T (e 1) = v) :
    (uniformEdgeOrderLaw T).toMeasure {ℓ | ℓ u ≤ 1 / 2 ∧ ℓ v ≤ 1 / 3} =
      (uniformEdgeOrderMarginalLaw T e).toMeasure thresholdRectangle := by
  let : MeasurableSpace (Equiv.Perm (Fin (T.size - 1))) := ⊤
  let R (π : Equiv.Perm (Fin (T.size - 1))) (i : Fin 2) : ℝ :=
    (((π (e i)).val + 1 : ℕ) : ℝ) / T.size
  let A : Set (PlaneEdgeMarks ℝ) := {ℓ | ℓ u ≤ 1 / 2 ∧ ℓ v ≤ 1 / 3}
  have hA : MeasurableSet A :=
    (measurableSet_le (measurable_pi_apply u) measurable_const).inter
      (measurableSet_le (measurable_pi_apply v) measurable_const)
  have hℓ : Measurable (uniformEdgeOrderMarks T) := by
    intro _ _
    exact MeasurableSpace.measurableSet_top
  have hR : Measurable R := by
    intro _ _
    exact MeasurableSpace.measurableSet_top
  change Measure.map (uniformEdgeOrderMarks T) (uniformOn Set.univ) A =
    Measure.map R (uniformOn Set.univ) thresholdRectangle
  rw [Measure.map_apply hℓ hA, Measure.map_apply hR measurableSet_thresholdRectangle]
  congr 1
  ext π
  change uniformEdgeOrderMarks T π u ≤ 1 / 2 ∧ uniformEdgeOrderMarks T π v ≤ 1 / 3 ↔
    R π 0 ≤ 1 / 2 ∧ R π 1 ≤ 1 / 3
  rw [← hu, ← hv, uniformEdgeOrderMarks_nonRootDfsAddress, uniformEdgeOrderMarks_nonRootDfsAddress]

private theorem sizeThree_threshold_zero (T : PlaneTree) (hs : T.size = 3)
    (e : Fin 2 ↪ Fin (T.size - 1)) :
    (uniformEdgeOrderMarginalLaw T e).toMeasure thresholdRectangle = 0 := by
  let : MeasurableSpace (Equiv.Perm (Fin (T.size - 1))) := ⊤
  let g (π : Equiv.Perm (Fin (T.size - 1))) (i : Fin 2) : ℝ :=
    (((π (e i)).val + 1 : ℕ) : ℝ) / T.size
  change (Measure.map g (uniformOn Set.univ)) thresholdRectangle = 0
  rw [Measure.map_apply (by intro _ _; exact MeasurableSpace.measurableSet_top)
    measurableSet_thresholdRectangle]
  have hempty : g ⁻¹' thresholdRectangle = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun π hπ => ?_
    change g π 0 ≤ 1 / 2 ∧ g π 1 ≤ 1 / 3 at hπ
    simp only [g, hs, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hπ
    have h0 : (π (e 0)).val < 1 := by
      by_contra! h
      have hr : (1 : ℝ) ≤ (π (e 0)).val := by exact_mod_cast h
      linarith [hπ.1]
    have h1 : (π (e 1)).val < 1 := by
      by_contra! h
      have hr : (1 : ℝ) ≤ (π (e 1)).val := by exact_mod_cast h
      linarith [hπ.2]
    have heq : π (e 0) = π (e 1) := Fin.ext (by omega)
    exact (by decide : (0 : Fin 2) ≠ 1) (e.injective (π.injective heq))
  rw [hempty, measure_empty]

/-- At full size three, both chain constraints require rank one. -/
private theorem chain_sizeThree_rectangle_zero :
    (uniformEdgeOrderLaw twoEdgeChain).toMeasure
      {ℓ | ℓ [0] ≤ 1 / 2 ∧ ℓ [0, 0] ≤ 1 / 3} = 0 := by
  let e := firstTwo twoEdgeChain (by decide)
  exact (raw_two_marks (u := [0]) (v := [0, 0]) e rfl rfl).trans
    (sizeThree_threshold_zero twoEdgeChain rfl e)

/-- The same rank-one collision occurs on the two root edges of the three-vertex star. -/
private theorem star_sizeThree_rectangle_zero :
    (uniformEdgeOrderLaw twoChildStar).toMeasure
      {ℓ | ℓ [0] ≤ 1 / 2 ∧ ℓ [1] ≤ 1 / 3} = 0 := by
  let e := firstTwo twoChildStar (by decide)
  exact (raw_two_marks (u := [0]) (v := [1]) e rfl rfl).trans
    (sizeThree_threshold_zero twoChildStar rfl e)

private theorem unitIid_threshold_null_frontier :
    (unitIidMarginalLaw 2).toMeasure (frontier thresholdRectangle) = 0 := by
  have hclosed : IsClosed thresholdRectangle :=
    (isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_le (continuous_apply 1) continuous_const)
  let U : Set (Fin 2 → ℝ) := {z | z 0 < 1 / 2 ∧ z 1 < 1 / 3}
  have hU : IsOpen U := (isOpen_lt (continuous_apply 0) continuous_const).inter
    (isOpen_lt (continuous_apply 1) continuous_const)
  have hsub : U ⊆ thresholdRectangle := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  let : NullSingletonClass unitMarkLaw.toMeasure := ⟨unitMarkLaw_measure_singleton⟩
  apply measure_mono_null (t := {z | z 0 = 1 / 2} ∪ {z | z 1 = 1 / 3})
  · intro z hz
    rw [frontier, hclosed.closure_eq] at hz
    by_contra hc
    apply hz.2 (interior_maximal hsub hU _)
    exact ⟨lt_of_le_of_ne hz.1.1 (fun h => hc (Or.inl h)),
      lt_of_le_of_ne hz.1.2 (fun h => hc (Or.inr h))⟩
  · exact measure_union_null (Measure.pi_hyperplane (fun _ => unitMarkLaw.toMeasure) 0 _)
      (Measure.pi_hyperplane (fun _ => unitMarkLaw.toMeasure) 1 _)

private theorem unitIid_threshold_value :
    ((unitIidMarginalLaw 2).toMeasure thresholdRectangle).toReal = 1 / 6 := by
  let a : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  have hA : thresholdRectangle =
      Set.univ.pi (fun i : Fin 2 => Set.Iic (if i = 0 then (1 : ℝ) / 2 else 1 / 3)) := by
    ext z
    simp only [thresholdRectangle, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Iic, Fin.forall_fin_two, ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  change (Measure.pi (fun _ : Fin 2 => unitMarkLaw.toMeasure) thresholdRectangle).toReal = _
  rw [hA, Measure.pi_pi, Fin.prod_univ_two]
  simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rw [unitMarkLaw_apply measurableSet_Iic, unitMarkLaw_apply measurableSet_Iic]
  change ((volume (Set.Iic a)) * (volume (Set.Iic b)) : ℝ≥0∞).toReal = _
  rw [unitInterval.volume_Iic, unitInterval.volume_Iic, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  norm_num [a, b]

private theorem tendsto_thresholdMass (T : ℕ → PlaneTree)
    (hT : Tendsto (fun n => (T n).size) atTop atTop)
    (e : ∀ n, Fin 2 ↪ Fin ((T n).size - 1)) :
    Tendsto (fun n => ((uniformEdgeOrderMarginalLaw (T n) (e n)).toMeasure
      thresholdRectangle).toReal) atTop (𝓝 (1 / 6)) := by
  rw [← unitIid_threshold_value]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_uniformEdgeOrderMarginalLaw T 2 hT e) unitIid_threshold_null_frontier)

/-- The two-edge threshold mass tends to `1/6` along unary chains. -/
private theorem chain_rectangle_limit :
    Tendsto (fun n : ℕ => ((uniformEdgeOrderLaw (chain (n + 3))).toMeasure
      {ℓ | ℓ [0] ≤ 1 / 2 ∧ ℓ [0, 0] ≤ 1 / 3}).toReal) atTop (𝓝 (1 / 6)) := by
  let e (n : ℕ) := firstTwo (chain (n + 3)) (by rw [chain_size]; omega)
  have hsize : Tendsto (fun n => (chain (n + 3)).size) atTop atTop := by
    simpa only [chain_size, Nat.add_assoc] using tendsto_add_atTop_nat 4
  apply (tendsto_thresholdMass (fun n => chain (n + 3)) hsize e).congr
  intro n
  exact congrArg ENNReal.toReal
    (raw_two_marks (e n) (chain_addr0 (n + 1) _) (chain_addr1 (n + 1) _)).symm

/-- The same marginal limit holds for the first two edges of growing root stars. -/
private theorem star_rectangle_limit :
    Tendsto (fun n : ℕ => ((uniformEdgeOrderLaw (rootStar (n + 2))).toMeasure
      {ℓ | ℓ [0] ≤ 1 / 2 ∧ ℓ [1] ≤ 1 / 3}).toReal) atTop (𝓝 (1 / 6)) := by
  let e (n : ℕ) := firstTwo (rootStar (n + 2)) (by rw [rootStar_size]; omega)
  have hsize : Tendsto (fun n => (rootStar (n + 2)).size) atTop atTop := by
    simpa only [rootStar_size, Nat.add_assoc] using tendsto_add_atTop_nat 3
  apply (tendsto_thresholdMass (fun n => rootStar (n + 2)) hsize e).congr
  intro n
  exact congrArg ENNReal.toReal
    (raw_two_marks (e n) (star_addr0 n _) (star_addr1 n _)).symm

private theorem poisson_one_star_cylinder :
    (treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one])
      {T : Tree | truncate 1 T = twoChildStar}).toReal = Real.exp (-1) := by
  have heq : {T : Tree | truncate 1 T = twoChildStar} = degree ⁻¹' {2} := by
    rw [twoChildStar, truncate_succ_eq_childrenEvent 0]
    ext T
    simp [childrenEvent, truncate]
  rw [heq, ← Measure.map_apply continuous_degree.measurable (measurableSet_singleton _),
    treeLaw_map_degree, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    sizeBiased_apply, offspringMean_poisson_one, div_one, ENNReal.toReal_mul]
  change 2 * (poissonMeasure 1).real {2} = Real.exp (-1)
  rw [poissonMeasure_real_singleton]
  norm_num [Nat.factorial]
  ring

private theorem poisson_one_positive_size (m : ℕ) :
    IsProbabilityMeasure (bienaymeLaw (poissonMeasure 1))[|sizeEvent (m + 1)] :=
  cond_isProbabilityMeasure (ne_of_gt (bienaymeLaw_poisson_one_sizeEvent_pos (by omega)))

/-- The joint Poisson(1) two-child cylinder and threshold mass tends to `exp (-1) / 6`. -/
private theorem poisson_one_star_joint_limit :
    Tendsto (fun m : ℕ => ∫ T, Set.indicator {T : Tree | truncate 1 T = twoChildStar}
      (fun T =>
        open scoped Classical in
        if hT : FiniteVertices T ∧ truncate 1 T = twoChildStar then
          let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
          ((uniformEdgeOrderLaw S).toMeasure
            {ℓ | planeEdgeMarkVector twoChildStar ℓ ∈ thresholdRectangle}).toReal
        else
          0) T
      ∂(bienaymeLaw (poissonMeasure 1))[|sizeEvent (m + 1)]) atTop
      (𝓝 (Real.exp (-1) / 6)) := by
  have h := (tendsto_cond_sizeEvent_uniformEdgeOrder_set_poisson_one 1 twoChildStar
    thresholdRectangle measurableSet_thresholdRectangle
    unitIid_threshold_null_frontier).comp (tendsto_add_atTop_nat 1)
  rw [poisson_one_star_cylinder] at h
  change Tendsto _ atTop
    (𝓝 (Real.exp (-1) * ((unitIidMarginalLaw 2).toMeasure thresholdRectangle).toReal)) at h
  rw [unitIid_threshold_value] at h
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using! h

/-- The canonical two-child locally finite tree with selected real values on its root edges. All
other raw coordinates have junk value zero. -/
private def markedTwoChild (a b : ℝ) : EdgeMarkedTree ℝ :=
  (twoChildStar.toLocallyFinite,
    fun u => if u = [1] then a else if u = [2] then b else 0)

/-- A varying two-child mark sequence with distinct ordered limits `1/3 < 1/2`. Before `n = 5`
the second root edge is the argmin; from `n = 5`, when the two marks tie, it is the first root
edge, so eventual stabilization is non-trivial. -/
private def varyingTwoChild (n : ℕ) : EdgeMarkedTree ℝ :=
  markedTwoChild (1 / 3 + 1 / (n + 1 : ℝ)) (1 / 2)

/-- Select the smaller of the two positive root-edge marks. -/
private def rootArgmin (ℓ : EdgeMarks ℝ) : Address :=
  if ℓ [1] ≤ ℓ [2] then [1] else [2]

/-- The two-child marked limit whose first root edge has the smaller mark. -/
private def stableMarkedTwoChild : EdgeMarkedTree ℝ :=
  markedTwoChild (1 / 3) (1 / 2)

/-- The two-child argmin is determined by the depth-one shape and the two strict comparisons on
its genuine root edges. -/
private theorem stable_twoChildArgmin_determinedWithin :
    DeterminedWithin (fun x => rootArgmin x.2) stableMarkedTwoChild 1 {[1], [2]} := by
  constructor
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · refine ⟨by simp, ?_⟩
      simp [stableMarkedTwoChild, markedTwoChild, twoChildStar, truncate]
    · refine ⟨by simp, ?_⟩
      simp [stableMarkedTwoChild, markedTwoChild, twoChildStar, truncate]
  · intro y hy horder
    have hlt : y.2 [1] < y.2 [2] := by
      have h := horder [1] (by simp) [2] (by simp)
      exact h.mp (by norm_num [stableMarkedTwoChild, markedTwoChild])
    have hstable : stableMarkedTwoChild.2 [1] ≤ stableMarkedTwoChild.2 [2] := by
      norm_num [stableMarkedTwoChild, markedTwoChild]
    simp [rootArgmin, hlt.le, hstable]

/-- The varying two-child argmin is eventually the first root edge. The proof must apply
`eventually_obs_eq_of_determinedWithin` to `stable_twoChildArgmin_determinedWithin`. -/
private theorem stable_twoChildArgmin_eventually :
    ∀ᶠ n : ℕ in atTop, rootArgmin (varyingTwoChild n).2 = [1] := by
  have hroot : rootArgmin stableMarkedTwoChild.2 = [1] := by
    norm_num [rootArgmin, stableMarkedTwoChild, markedTwoChild]
  rw [← hroot]
  apply eventually_obs_eq_of_determinedWithin stable_twoChildArgmin_determinedWithin
    (x := varyingTwoChild)
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · change Tendsto (fun n : ℕ => 1 / 3 + 1 / (n + 1 : ℝ)) atTop (𝓝 (1 / 3))
      have hterm : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
        convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
          (tendsto_add_atTop_nat 1) using 1;
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add hterm
    · change Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))
      exact tendsto_const_nhds
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [stableMarkedTwoChild,
      markedTwoChild]
  · exact Filter.Eventually.of_forall fun n => rfl

/-- The real mark retained by the stable two-child argmin converges to `1/3`. The proof must apply
`tendsto_retained_mark_of_determinedWithin` to `stable_twoChildArgmin_determinedWithin`. -/
private theorem stable_twoChildArgmin_mark_limit :
    Tendsto (fun n : ℕ => (varyingTwoChild n).2 (rootArgmin (varyingTwoChild n).2))
      atTop (𝓝 (1 / 3)) := by
  have hval : stableMarkedTwoChild.2 (rootArgmin stableMarkedTwoChild.2) = 1 / 3 := by
    norm_num [rootArgmin, stableMarkedTwoChild, markedTwoChild]
  rw [← hval]
  apply tendsto_retained_mark_of_determinedWithin stable_twoChildArgmin_determinedWithin
    (x := varyingTwoChild)
  · norm_num [stableMarkedTwoChild, markedTwoChild, rootArgmin]
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · change Tendsto (fun n : ℕ => 1 / 3 + 1 / (n + 1 : ℝ)) atTop (𝓝 (1 / 3))
      have hterm : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
        convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
          (tendsto_add_atTop_nat 1) using 1;
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add hterm
    · change Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))
      exact tendsto_const_nhds
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [stableMarkedTwoChild,
      markedTwoChild]
  · exact Filter.Eventually.of_forall fun n => rfl

/-- A tied sequence alternating around `1/2`, with no fixed tie-breaking bias. -/
private def oscillatingTwoChild (n : ℕ) : EdgeMarkedTree ℝ :=
  markedTwoChild (1 / 2 + (-1 : ℝ) ^ n / (n + 2 : ℝ)) (1 / 2)

/-- On both root edges, the oscillating sequence converges to the tied two-child tree. The first
error has norm `1 / (n + 2)`, the second coordinate is constant, and the shapes agree by
definition. -/
private theorem oscillatingTwoChild_tendsto_on_edges :
    Tendsto (fun n => (oscillatingTwoChild n).2 [1]) atTop
      (𝓝 ((markedTwoChild (1 / 2) (1 / 2)).2 [1])) ∧
    Tendsto (fun n => (oscillatingTwoChild n).2 [2]) atTop
      (𝓝 ((markedTwoChild (1 / 2) (1 / 2)).2 [2])) ∧
    ∀ n, (oscillatingTwoChild n).1 = (markedTwoChild (1 / 2) (1 / 2)).1 := by
  have hterm : Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1;
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat]
  have hosc : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / (n + 2 : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => 1 / (n + 2 : ℝ)) _ hterm
    intro n
    rw [norm_div, norm_pow]
    simp [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)]
  refine ⟨?_, tendsto_const_nhds, fun _ => rfl⟩
  change Tendsto (fun n : ℕ => 1 / 2 + (-1 : ℝ) ^ n / (n + 2 : ℝ)) atTop (𝓝 (1 / 2))
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hosc

/-- The tied, oscillating two-child argmin does not stabilize at any address. -/
private theorem oscillating_twoChildArgmin_not_eventually_constant :
    ¬ ∃ a : Address, ∀ᶠ n : ℕ in atTop, rootArgmin (oscillatingTwoChild n).2 = a := by
  rintro ⟨a, ha⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  have heven := hN (2 * N) (by omega)
  have hodd := hN (2 * N + 1) (by omega)
  have hepow : (-1 : ℝ) ^ (2 * N) = 1 := by
    rw [pow_mul]
    norm_num
  have hopow : (-1 : ℝ) ^ (2 * N + 1) = -1 := by
    rw [pow_succ, hepow]
    norm_num
  have hec : ¬(2 * (N : ℝ) + 2) ≤ 0 := by
    have hpos : (0 : ℝ) < 2 * N + 2 := by positivity
    linarith
  have hoc : (-1 : ℝ) / (2 * N + 1 + 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  simp [rootArgmin, oscillatingTwoChild, markedTwoChild, hepow, hec] at heven
  simp [rootArgmin, oscillatingTwoChild, markedTwoChild, hopow, hoc] at hodd
  have hp : ([1] : Address) = [2] := hodd.trans heven.symm
  simp at hp

/-- The tied two-child limit does not satisfy the pairwise-distinctness premise of
`eventually_sameOrderOn`; no tie-breaking rule is inserted. -/
private theorem tied_twoChild_fails_distinctness :
    ¬ ∀ u ∈ ({[1], [2]} : Finset Address), ∀ v ∈ ({[1], [2]} : Finset Address),
      u ≠ v → (markedTwoChild (1 / 2) (1 / 2)).2 u ≠
        (markedTwoChild (1 / 2) (1 / 2)).2 v := by
  intro h
  have hne := h [1] (by simp) [2] (by simp) (by simp)
  exact hne (by simp [markedTwoChild])

end BGWTest.EdgeMarksNarrow

end
