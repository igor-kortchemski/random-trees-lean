/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.RootModifiedResidualWalk
import BGW.Laminations.SimplyGeneratedNoncrossingTree
import BGW.StableTrees.Attraction.StableDomainTail

/-!
# Narrow consumer for root-modified noncrossing trees
-/

@[expose] public section

namespace BGW.Laminations

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.LocallyFinite BGW.Skorokhod BGW.StableTrees
open BGW.Combinatorics.NonCrossingTree
open scoped Classical ENNReal BigOperators Topology

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

attribute [local instance] noncrossingTreeMeasurableSpace
  noncrossingTreeDiscreteMeasurableSpace

/-- In a two-leaf root star the first, left singleton child is selected. -/
private theorem dominantRootSubtree_star_two :
    dominantRootSubtree (.node [PlaneTree.leaf, PlaneTree.leaf]) = PlaneTree.leaf := by
  rfl

/-- The singleton has empty dominant prefix and suffix. -/
private theorem dominantRootResiduals_leaf :
    dominantRootPrefix PlaneTree.leaf = [] ∧ dominantRootSuffix PlaneTree.leaf = [] := by
  exact ⟨rfl, rfl⟩

/-- The star decomposition has empty prefix, suffix `[leaf]` and word `[1, -1, -1]`. -/
private theorem dominantRootConcat_star_two :
    dominantRootPrefix (.node [PlaneTree.leaf, PlaneTree.leaf]) = [] ∧
      dominantRootSuffix (.node [PlaneTree.leaf, PlaneTree.leaf]) = [PlaneTree.leaf] ∧
      (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]).increments = [1, -1, -1] := by
  exact ⟨rfl, rfl, rfl⟩

/-- In a tie between distinct three-vertex children, the first child (the chain) is selected. -/
private theorem dominantRootSubtree_equalSize_chain_star :
    dominantRootSubtree (.node [
      PlaneTree.node [PlaneTree.node [PlaneTree.leaf]],
      PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]]) =
        PlaneTree.node [PlaneTree.node [PlaneTree.leaf]] := by
  rfl

/-- The critical binary offspring law supported on zero and two, each with mass `1 / 2`. -/
private def criticalBinaryOffspringFixture : PMF ℕ :=
  (PMF.ofFintype (fun _ : Bool => 1 / 2) (by
    norm_num [Fintype.sum_bool]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))).map
    (fun b => bif b then 2 else 0)

private theorem criticalBinaryOffspringFixture_apply (k : ℕ) :
    criticalBinaryOffspringFixture k = if k = 0 ∨ k = 2 then 1 / 2 else 0 := by
  classical
  rw [criticalBinaryOffspringFixture, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases h0 : k = 0
  · subst k
    simp
  by_cases h2 : k = 2
  · subst k
    simp
  · simp [h0, h2]

private theorem isCritical_criticalBinaryOffspringFixture :
    IsCritical criticalBinaryOffspringFixture := by
  unfold IsCritical
  rw [tsum_eq_single 2]
  · rw [criticalBinaryOffspringFixture_apply]
    norm_num
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  · intro k hk
    by_cases h0 : k = 0
    · subst k
      simp
    · rw [criticalBinaryOffspringFixture_apply,
        ite_eq_right (fun h => h.elim h0 hk), mul_zero]

private theorem criticalBinaryOffspringFixture_one_ne_one :
    criticalBinaryOffspringFixture 1 ≠ 1 := by
  rw [criticalBinaryOffspringFixture_apply]
  norm_num

private theorem memLp_two_criticalBinaryOffspringFixture :
    MemLp (fun j : ℕ => (j : ℝ)) 2 criticalBinaryOffspringFixture.toMeasure := by
  have hsupp : ∀ᵐ k ∂criticalBinaryOffspringFixture.toMeasure,
      k ∈ criticalBinaryOffspringFixture.support := by
    rw [ae_iff]
    rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    exact Set.disjoint_left.mpr fun _ hs hsc => hsc hs
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2 ?_
  filter_upwards [hsupp] with k hk
  have hk' : k = 0 ∨ k = 2 := by
    by_contra hn
    have hz : criticalBinaryOffspringFixture k = 0 := by
      rw [criticalBinaryOffspringFixture_apply, ite_eq_right hn]
    exact (criticalBinaryOffspringFixture.mem_support_iff k).mp hk hz
  rcases hk' with rfl | rfl <;> norm_num

/-- The finite-variance normalizer supplied by `Scalar.stableDomain_of_finiteVariance`. -/
private def criticalBinaryNorming (n : ℕ) : ℝ :=
  (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw criticalBinaryOffspringFixture) /
    Real.sqrt 2) * Real.sqrt n

private def criticalBinaryTree : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => .node [PlaneTree.leaf, criticalBinaryTree k]

private theorem size_criticalBinaryTree (k : ℕ) :
    (criticalBinaryTree k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [criticalBinaryTree, ih, Nat.mul_add]
    omega

private theorem weight_criticalBinaryTree_ne_zero (k : ℕ) :
    PlaneTree.weight (fun d => criticalBinaryOffspringFixture.toMeasure {d})
      (criticalBinaryTree k) ≠ 0 := by
  let w (d : ℕ) := criticalBinaryOffspringFixture.toMeasure {d}
  have h0 : w 0 ≠ 0 := by
    dsimp [w]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      criticalBinaryOffspringFixture_apply]
    norm_num
  have h2 : w 2 ≠ 0 := by
    dsimp [w]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      criticalBinaryOffspringFixture_apply]
    norm_num
  change PlaneTree.weight w (criticalBinaryTree k) ≠ 0
  induction k with
  | zero => simpa [criticalBinaryTree] using h0
  | succ k ih =>
    change PlaneTree.weight w (.node [PlaneTree.leaf, criticalBinaryTree k]) ≠ 0
    rw [PlaneTree.weight_node]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, PlaneTree.weight_leaf, mul_one]
    exact mul_ne_zero h2 (mul_ne_zero h0 ih)

private theorem rootModified_criticalBinary_sizeEvent_ne_zero {k : ℕ} (hk : 0 < k) :
    rootModifiedLaw (PMF.pure 1).toMeasure criticalBinaryOffspringFixture.toMeasure
      (sizeEvent (2 * k)) ≠ 0 := by
  have hmass : BGW.LocallyFinite.bienaymeLaw criticalBinaryOffspringFixture.toMeasure
      (sizeEvent (2 * k - 1)) ≠ 0 :=
    (BGW.LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff _ _).mpr
      ⟨criticalBinaryTree (k - 1), by
        rw [size_criticalBinaryTree]
        omega, weight_criticalBinaryTree_ne_zero (k - 1)⟩
  rw [show 2 * k = (2 * k - 1) + 1 by omega,
    BGW.LocallyFinite.rootModifiedLaw_sizeEvent_succ, tsum_eq_single 1]
  · simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.pure_apply, ↓reduceIte, one_mul]
    rw [← BGW.LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent] at hmass
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hmass
  · intro L hL
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [hL]

/-- Non-vacuous narrow-consumer instance of [KortchemskiMarzouk2015] at `α = 3 / 2`.
A stricter witness is used:
root law `δ₁`, ordinary law with no atom at one, and both random-size and full-walk limits.
In particular, the two supports are disjoint, neither support contains the other, and no support
inclusion is added as a hypothesis. -/
example :
    ∃ (μ : PMF ℕ) (B : ℕ → ℝ),
      StableDomain μ (3 / 2) B ∧ Attraction.Aperiodic μ ∧ μ 1 = 0 ∧
      Tendsto (fun n => (rootModifiedPlaneTreeLaw (PMF.pure 1).toMeasure μ n).map (fun t =>
        stepPath (dominantRootSubtree t).increments (B (dominantRootSubtree t).size))) atTop
        (𝓝 (levyExcLaw (3 / 2))) ∧
      Tendsto (fun n => (rootModifiedPlaneTreeLaw (PMF.pure 1).toMeasure μ n).map (fun t =>
        stepPath t.increments (B n))) atTop (𝓝 (levyExcLaw (3 / 2))) := by
  let θ : ℝ := 3 / 2
  let T : ℕ → ℝ := fun n => ((max 2 (n + 1) : ℕ) : ℝ) ^ (-θ)
  let D : ℕ → ℝ := fun n => T n - T (n + 1)
  have hT (n : ℕ) : 0 < T n := Real.rpow_pos_of_pos (by positivity) _
  have hD (n : ℕ) : 0 ≤ D n := by
    apply sub_nonneg.mpr
    apply Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num [θ])
    exact_mod_cast (max_le_max_left 2 (show n + 1 ≤ n + 1 + 1 by omega))
  have hD0 : D 0 = 0 := by
    change ((2 : ℕ) : ℝ) ^ (-θ) - ((2 : ℕ) : ℝ) ^ (-θ) = 0
    exact sub_self _
  have hTs : Summable T := by
    have h := Real.summable_nat_rpow.mpr (show -θ < -1 by norm_num [θ])
    apply (summable_nat_add_iff 1).mp
    exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-θ)) 2).mpr h).congr
      fun n => by
        change ((n + 2 : ℕ) : ℝ) ^ (-θ) = ((max 2 (n + 1 + 1) : ℕ) : ℝ) ^ (-θ)
        rw [max_eq_right (show 2 ≤ n + 1 + 1 by omega),
          show n + 1 + 1 = n + 2 by omega]
  let Z : ℝ := ∑' n, T n
  have hZ0 : T 0 ≤ Z := hTs.le_tsum 0 (fun n _ => (hT n).le)
  have hZ : 0 < Z := (hT 0).trans_le hZ0
  have hs (j : ℕ) : HasSum (fun n => D (n + j)) (T j) := by
    have h1 := (summable_nat_add_iff j).mpr hTs
    have h2 := (summable_nat_add_iff (j + 1)).mpr hTs
    have hdiff : Summable (fun n => D (n + j)) := by
      simpa only [D, Nat.add_assoc, Pi.sub_apply] using h1.sub h2
    apply (hdiff.hasSum_iff_tendsto_nat).mpr
    have htel (N : ℕ) : (∑ n ∈ Finset.range N, D (n + j)) = T j - T (N + j) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [D, show N + 1 + j = N + j + 1 by omega]
        ring
    simp_rw [htel]
    simpa using (tendsto_const_nhds (x := T j)).sub
      (hTs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat j))
  have hw : HasSum (fun n : ℕ => ((n : ℝ) + 1) * D n) Z := by
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun n => mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (hD n)) _).mpr ?_
    have htel (N : ℕ) : (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * D n) =
        (∑ n ∈ Finset.range N, T n) - (N : ℝ) * T N := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        simp only [D, Nat.cast_succ]
        ring
    simp_rw [htel]
    have hb : Tendsto (fun n : ℕ => (n : ℝ) * T n) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop (show 0 < θ - 1 by norm_num [θ])).comp
        (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
          tendsto_natCast_atTop_atTop)
      refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hT n).le)
        ?_ hp
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold T
      rw [max_eq_right (show 2 ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have he : -(θ - 1) = 1 + -θ := by ring
      simp only [Function.comp_apply]
      rw [he, Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg hpos.le _)
    simpa only [sub_zero] using hTs.hasSum.tendsto_sum_nat.sub hb
  let W : ℕ → ℝ≥0∞
    | 0 => ENNReal.ofReal (Z - T 0)
    | n + 1 => ENNReal.ofReal (D n)
  have hW : ∑' k, W k = ENNReal.ofReal Z := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    change ENNReal.ofReal (Z - T 0) + ∑' n, ENNReal.ofReal (D n) = _
    have ht : HasSum D (T 0) := by simpa only [Nat.add_zero] using hs 0
    rw [← ENNReal.ofReal_tsum_of_nonneg hD ht.summable, ht.tsum_eq,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hZ0) (hT 0).le, sub_add_cancel]
  let μ := PMF.normalize W (by rw [hW]; exact (ENNReal.ofReal_pos.mpr hZ).ne')
      (by rw [hW]; exact ENNReal.ofReal_ne_top)
  have hμ (n : ℕ) :
      μ (n + 1) = ENNReal.ofReal (D n) * (ENNReal.ofReal Z)⁻¹ := by
    rw [PMF.normalize_apply, hW]
  have h1 : μ 1 = 0 := by rw [hμ 0, hD0, ENNReal.ofReal_zero, zero_mul]
  have hc : IsCritical μ := by
    unfold IsCritical
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, hμ, ← mul_assoc,
      ENNReal.tsum_mul_right]
    have hterm (n : ℕ) : ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (D n) =
        ENNReal.ofReal (((n : ℝ) + 1) * D n) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num)]
      simp
    simp only [hterm]
    have hnonneg (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * D n := mul_nonneg (by positivity) (hD n)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hw.summable, hw.tsum_eq]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top
  have hne : μ 1 ≠ 1 := by simp [h1]
  have hap : Attraction.Aperiodic μ := by
    apply (Attraction.aperiodic_iff_latticeSpan_eq_one hc hne).mpr
    have hd (n : ℕ) (hn : 1 ≤ n) : μ (n + 1) ≠ 0 := by
      rw [hμ]
      apply mul_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      apply sub_pos.mpr
      unfold T
      rw [max_eq_right (show 2 ≤ n + 1 by omega),
        max_eq_right (show 2 ≤ n + 1 + 1 by omega)]
      apply Real.rpow_lt_rpow_of_neg (by positivity) ?_ (by norm_num [θ])
      exact_mod_cast (show n + 1 < n + 1 + 1 by omega)
    apply Nat.dvd_one.mp
    apply Int.natCast_dvd_natCast.mp
    have h2 := Scalar.latticeSpan_dvd_of_ne_zero hc hne (hd 1 (by omega))
    have h3 := Scalar.latticeSpan_dvd_of_ne_zero hc hne (hd 2 (by omega))
    simpa using Int.dvd_sub h3 h2
  let L : ℝ → ℝ := fun x => if x = 1 then T 0 / Z else 1 / Z
  have hL : BGW.Analysis.RegularVariation.SlowlyVarying L := by
    intro c hc'
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max 1 (1 / c))] with x hx
    have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
    have hcx : 1 < c * x := by
      have ht := (div_lt_iff₀ hc').mp ((le_max_right _ _).trans_lt hx)
      linarith
    simp [L, hx1.ne', hcx.ne', hZ.ne']
  have htail (j : ℕ) (hj : 1 ≤ j) :
      (μ.toMeasure (Ici j)).toReal = (j : ℝ) ^ (-θ) * L j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have htail' : μ.toMeasure (Ici (k + 1)) = ∑' n : ℕ, μ (n + k + 1) := by
      let e : ℕ ≃ Ici (k + 1) :=
        ⟨fun n => ⟨n + k + 1, show k + 1 ≤ n + k + 1 by omega⟩,
          fun n => n - (k + 1),
          fun n => by change n + k + 1 - (k + 1) = n; omega,
          fun n => Subtype.ext (by
            have hn : k + 1 ≤ (n : ℕ) := n.2
            change (n : ℕ) - (k + 1) + k + 1 = n
            omega)⟩
      rw [PMF.toMeasure_apply_eq_tsum, ← tsum_subtype]
      exact e.tsum_eq _ |>.symm
    rw [htail', tsum_congr (fun n => hμ (n + k)), ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n => hD (n + k)) (hs k).summable,
      (hs k).tsum_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hT k).le, ENNReal.toReal_ofReal hZ.le]
    cases k with
    | zero => simp [L, div_eq_mul_inv]
    | succ k =>
      have hk : ((k + 1 + 1 : ℕ) : ℝ) ≠ 1 := by exact_mod_cast (by omega : k + 1 + 1 ≠ 1)
      change T (k + 1) * Z⁻¹ = ((k + 1 + 1 : ℕ) : ℝ) ^ (-θ) * L ((k + 1 + 1 : ℕ) : ℝ)
      have he : L ((k + 1 + 1 : ℕ) : ℝ) = 1 / Z := ite_eq_right hk
      rw [he, one_div]
      change ((max 2 (k + 1 + 1) : ℕ) : ℝ) ^ (-θ) * Z⁻¹ = _
      rw [max_eq_right (show 2 ≤ k + 1 + 1 by omega)]
  have hLm : Measurable L := measurable_const.piecewise (measurableSet_singleton 1)
    measurable_const
  obtain ⟨B, hB⟩ := Attraction.exists_stableDomain_of_tail hc hne
    (show 1 < θ ∧ θ ≤ 2 by norm_num [θ]) hLm (fun x _ => by dsimp [L]; split <;> positivity)
    hL htail
  have hmean : offspringMean (PMF.pure 1).toMeasure = 1 := by
    rw [offspringMean, lintegral_countable']
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      simp [hk]
  have hm0 : offspringMean (PMF.pure 1).toMeasure ≠ 0 := by simp [hmean]
  have hmfin : offspringMean (PMF.pure 1).toMeasure ≠ ⊤ := by simp [hmean]
  exact ⟨μ, B, hB, hap, h1,
    tendsto_dominantRootSubtree_stepPath_randomSize μ hB hap hm0 hmfin,
    tendsto_rootModifiedPlaneTree_stepPath μ hB hap hm0 hmfin⟩

/-- The periodic binary consumer is non-vacuous: its finite-variance stable-domain premise is
proved rather than assumed, and the positive-mass filter contains every positive even size. -/
example :
    StableDomain criticalBinaryOffspringFixture 2 criticalBinaryNorming ∧
      (∀ k : ℕ, 0 < k →
        rootModifiedLaw (PMF.pure 1).toMeasure criticalBinaryOffspringFixture.toMeasure
          (sizeEvent (2 * k)) ≠ 0) ∧
      Tendsto (fun n =>
        (rootModifiedPlaneTreeLaw (PMF.pure 1).toMeasure criticalBinaryOffspringFixture n).map
          (fun t => stepPath (dominantRootSubtree t).increments
            (criticalBinaryNorming (dominantRootSubtree t).size)))
        (atTop ⊓ 𝓟 {n | rootModifiedLaw (PMF.pure 1).toMeasure
          criticalBinaryOffspringFixture.toMeasure (sizeEvent n) ≠ 0})
        (𝓝 (levyExcLaw 2)) ∧
      Tendsto (fun n =>
        (rootModifiedPlaneTreeLaw (PMF.pure 1).toMeasure criticalBinaryOffspringFixture n).map
          (fun t => stepPath t.increments (criticalBinaryNorming n)))
        (atTop ⊓ 𝓟 {n | rootModifiedLaw (PMF.pure 1).toMeasure
          criticalBinaryOffspringFixture.toMeasure (sizeEvent n) ≠ 0})
        (𝓝 (levyExcLaw 2)) := by
  have hstable : StableDomain criticalBinaryOffspringFixture 2 criticalBinaryNorming := by
    exact Scalar.stableDomain_of_finiteVariance isCritical_criticalBinaryOffspringFixture
      criticalBinaryOffspringFixture_one_ne_one memLp_two_criticalBinaryOffspringFixture
  have hmean : offspringMean (PMF.pure 1).toMeasure = 1 := by
    rw [offspringMean, lintegral_countable']
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      simp [hk]
  have hm0 : offspringMean (PMF.pure 1).toMeasure ≠ 0 := by simp [hmean]
  have hmfin : offspringMean (PMF.pure 1).toMeasure ≠ ⊤ := by simp [hmean]
  exact ⟨hstable, fun _ hk => rootModified_criticalBinary_sizeEvent_ne_zero hk,
    tendsto_dominantRootSubtree_stepPath_randomSize_admissible
      criticalBinaryOffspringFixture hstable hm0 hmfin,
    tendsto_rootModifiedPlaneTree_stepPath_admissible
      criticalBinaryOffspringFixture hstable hm0 hmfin⟩

/-- Consumer instantiation with no relation between the root and ordinary supports. -/
example {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {n m : ℕ}
    (hm : Admissible μ m)
    (hpos : (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree)
      {t | largestRootSubtreeSize t = m} ≠ 0) :
    ((rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree)[|
      {t | largestRootSubtreeSize t = m}]).map dominantRootSubtree =
        (BGW.Looptrees.exactPlaneTreeLaw μ m : Measure PlaneTree) := by
  exact cond_dominantRootSubtree_rootModifiedPlaneTreeLaw μ hm hpos

/-- The bind identity is instantiated at sizes one and four, and the shifted sequence has the
Brownian-triangulation limit. -/
example :
    ((uniformNoncrossingTreeCompactLaw 1 (Nat.succ_pos 0) :
        Measure (NonemptyCompacts ClosedDisk)) =
      (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring 1 : Measure PlaneTree).bind (fun t =>
          (uniformEmbeddingLaw (Nat.succ_pos 0) t).map noncrossingTreeCompacts)) ∧
    ((uniformNoncrossingTreeCompactLaw 4 (Nat.succ_pos 3) :
        Measure (NonemptyCompacts ClosedDisk)) =
      (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring 4 : Measure PlaneTree).bind (fun t =>
          (uniformEmbeddingLaw (Nat.succ_pos 3) t).map noncrossingTreeCompacts)) ∧
    Tendsto (fun n => uniformNoncrossingTreeCompactLaw (n + 1) (Nat.succ_pos n)) atTop
      (𝓝 brownianTriangulationLaw) := by
  exact ⟨uniformNoncrossingTreeCompactLaw_eq_bind 1 (Nat.succ_pos 0),
    uniformNoncrossingTreeCompactLaw_eq_bind 4 (Nat.succ_pos 3),
    tendsto_uniformNoncrossingTreeCompactLaw⟩

end

end BGW.Laminations
