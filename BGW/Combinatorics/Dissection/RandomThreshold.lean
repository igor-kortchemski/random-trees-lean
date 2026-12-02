/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Rerooting
public import BGW.Combinatorics.Dissection.SpineDeviation
public import Mathlib.Analysis.Real.Sqrt
import BGW.StableTrees.OffspringMean
import BGW.StableTrees.CriticalSupport
import all BGW.Combinatorics.Dissection.RandomThresholdAuxPairs
import all BGW.Combinatorics.Dissection.RandomThresholdAuxConditional
import all BGW.Combinatorics.Dissection.RandomThresholdAuxWord
import all BGW.Combinatorics.Dissection.RandomThresholdAuxAddress
import all BGW.Combinatorics.Dissection.RandomThresholdAuxTransfer
import all BGW.Combinatorics.Dissection.RandomThresholdAuxRate
import all BGW.Combinatorics.Dissection.RandomThresholdAuxDenominator

/-!
# Random-threshold control and its GH consequence

This module defines the planted-tree diameter and the [CurienHaasKortchemski2015] random threshold,
    proves diameter
invariance under retained-point rerooting, and develops the unconditioned, conditioned, all-pairs,
and Gromov–Hausdorff exponential controls around the geometric center `meanGeodesicIncrement`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open scoped BigOperators ENNReal Topology
open BGW.LocallyFinite
open BGW.MetricMeasure

namespace BGW.Combinatorics.Dissection

/-- Graph-metric diameter of the full planted vertex space.. -/
def plantedDiam (t : PlantedTree) : ℝ := Metric.diam (Set.univ : Set t.1.Vertex)

/-- The threshold from [CurienHaasKortchemski2015] at polygon size `N`, using the full planted
vertex diameter. At `N = 0` the square-root term is zero. At `ε = 0` the threshold is zero; for
`ε < 0` it is nonpositive, so the deviation events below hold at every vertex. Intended estimates
assume `0 < ε`; `N` is a free polygon size.. -/
def diameterRandomThreshold (ε : ℝ) (N : ℕ) (t : PlantedTree) : ℝ :=
  ε * max (plantedDiam t) (Real.sqrt N)

/-- Every planted vertex depth is bounded by the planted graph diameter.. -/
theorem length_le_plantedDiam (t : PlantedTree) (v : t.1.Vertex) :
    (v.1.length : ℝ) ≤ plantedDiam t := by
  let r : t.1.Vertex := ⟨[], BGW.PlaneTree.isVertex_nil t.1⟩
  rw [← BGW.PlaneTree.graphDist_root]
  exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
    (Set.mem_univ r) (Set.mem_univ v)

/-- Fixed-leaf rerooting preserves the full planted diameter. This is the threshold computation
rule under the third coordinate of `rerootedJointTripleLaw_eq_rootLeafTripleLaw`.. -/
theorem plantedDiam_leafOnlyReroot {n : ℕ} (t : LeafOnlyTree n)
    (l : PlantedLeafPoint (plantTree t.1)) :
    plantedDiam (plantTree (leafOnlyReroot t l).1) = plantedDiam (plantTree t.1) := by
  rw [plantedDiam, plantedDiam, plantTree_leafOnlyReroot]
  let e := BGW.PlaneTree.rerootVertexEquiv (plantTree t.1).1 l.1.1
  have he : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [PlaneTree.dist_vertex_eq_graphDist]
    simp only [e, BGW.PlaneTree.rerootVertexEquiv_apply,
      BGW.PlaneTree.graphDist_rerootAddress]
  change Metric.diam (Set.univ : Set
    ((plantTree t.1).1.reroot l.1.1).Vertex) = _
  rw [← e.surjective.range_eq]
  exact he.diam_range

/-- The geometric center from [CurienHaasKortchemski2015] is positive under criticality and no
unary offspring. This supplies the positive scale in `utile`(ii); the source-facing estimates
retain their positive exponential-moment hypothesis separately.. -/
theorem meanGeodesicIncrement_pos (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0) :
    0 < meanGeodesicIncrement μ.toMeasure := by
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hc : BGW.StableTrees.IsCritical μ :=
    (BGW.StableTrees.isCritical_iff_offspringMean_eq_one μ).2 hmean
  have hμ0ne : μ.toMeasure {0} ≠ 0 := by
    simpa only [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using
      _root_.BGW.StableTrees.IsCritical.apply_zero_ne_zero hc hne
  have hμ0 : 0 < (μ.toMeasure {0}).toReal :=
    ENNReal.toReal_pos hμ0ne (measure_ne_top _ _)
  have hele : offspringEvenMass μ.toMeasure ≤ ∑' k, μ k := by
    rw [offspringEvenMass]
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      (ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun i : ℕ => 2 * i) (fun i j hij => by dsimp at hij; omega) (fun k => μ k))
  rw [PMF.tsum_coe] at hele
  have hefin : offspringEvenMass μ.toMeasure ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hele
  have hepos : 0 < (offspringEvenMass μ.toMeasure).toReal := by
    apply ENNReal.toReal_pos _ hefin
    rw [offspringEvenMass_eq_add]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.2 hμ0ne) bot_le)
  have hμ0le : (μ 0).toReal ≤ (offspringEvenMass μ.toMeasure).toReal := by
    apply ENNReal.toReal_mono hefin
    rw [offspringEvenMass_eq_add, PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]
    exact le_add_of_nonneg_right bot_le
  have hden : 0 < 2 * (offspringEvenMass μ.toMeasure).toReal - (μ 0).toReal := by linarith
  rw [meanGeodesicIncrement]
  apply div_pos _ (by norm_num)
  exact add_pos_of_nonneg_of_pos (ProbabilityTheory.variance_nonneg _ _)
    (div_pos (mul_pos hμ0 hepos) (by
      simpa only [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using hden))

open RandomThresholdAux in
/-- The fixed-generation expected matching count equals the corresponding spinal cylinder mass. -/
private theorem ancestralWord_expectation (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    {h : ℕ} (w : Fin h → BGW.Spine.SpineStep) :
    (∑' t : PlaneTree, bienaymeLaw μ.toMeasure {t.toLocallyFinite} *
      (Nat.card {u : t.Vertex // u.1 = wordAddress w ∧
        ∀ i : Fin h, t.degreeAt (u.1.take i) = (w i).1.1} : ℝ≥0∞)) =
      spinalPathMeasure μ.toMeasure hmean {steps | ∀ i : Fin h, steps i = w i} := by
  calc
    _ = bienaymeLaw μ.toMeasure (finiteTreeEvent (realizes w)) := by
      rw [finiteTreeEvent_mass]
      apply tsum_congr
      intro t
      rw [bienaymeLaw_toLocallyFinite, card_ancestralWord]
      by_cases ht : realizes w t <;> simp [ht]
    _ = ∏ i, μ (w i).1.1 := ancestralWord_product μ hmean hμ1 w
    _ = _ := by
      rw [spinalPathMeasure_cylinder]
      apply Finset.prod_congr rfl
      intro i _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        BGW.Spine.spineStepLaw_apply, hmean, div_one,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

open RandomThresholdAux in
private theorem ancestralWord_mass (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    {h : ℕ} (w : Fin h → BGW.Spine.SpineStep) :
    bienaymeLaw μ.toMeasure (finiteTreeEvent (realizes w)) =
      spinalPathMeasure μ.toMeasure hmean {steps | ∀ i : Fin h, steps i = w i} := by
  rw [← ancestralWord_expectation μ hmean hμ1 w, finiteTreeEvent_mass]
  apply tsum_congr
  intro t
  rw [bienaymeLaw_toLocallyFinite, card_ancestralWord]
  by_cases ht : realizes w t <;> simp [ht]

private theorem spinal_sum_monotone (s : ℕ → BGW.Spine.SpineStep) :
    Monotone (spinalExplorationSum s) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [spinalExplorationSum, explorationSum, Finset.sum_range_succ]
  omega

open RandomThresholdAux in
/-- [CurienHaasKortchemski2015], equation `eq:u11`: under the unconditioned Bienaymé law, some
planted vertex has exploration-height deviation at least the random diameter/square-root threshold
with `oe(N)` probability. Here `N` is a free polygon-size parameter, not an asserted leaf count of
`t`.
Criticality, no unary offspring and a positive exponential moment are retained.. -/
theorem exploration_rootDeviation_le_exp (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧ ∀ N : ℕ,
      (bienaymeLaw μ.toMeasure).real
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
          ∃ u : (plantTree t).1.Vertex,
            diameterRandomThreshold ε N (plantTree t) ≤
              |(explorationHeight (plantTree t).1 u.1 : ℝ) -
                meanGeodesicIncrement μ.toMeasure * (u.1.length : ℝ)|) ≤
        C * Real.exp (-c * (N : ℝ) ^ a) := by
  let c := meanGeodesicIncrement μ.toMeasure
  let ν := spinalPathMeasure μ.toMeasure hmean
  let Q := fun (N : ℕ) (t : PlaneTree) =>
    ∃ u : (plantTree t).1.Vertex,
      diameterRandomThreshold ε N (plantTree t) ≤
        |(explorationHeight (plantTree t).1 u.1 : ℝ) - c * (u.1.length : ℝ)|
  have hc : 0 < c := meanGeodesicIncrement_pos μ hmean hμ1
  have hμ1' : μ.toMeasure {1} = 0 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using hμ1
  obtain ⟨B, M, hB, hM, hdev⟩ :=
    spinal_explorationSum_exp_deviation μ.toMeasure hmean hμ1' hexp (half_pos hε)
  let b := B / 2
  let q := ENNReal.ofReal (Real.exp (-b))
  have hb : 0 < b := half_pos hB
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  let _ : IsProbabilityMeasure ν := by
    unfold ν spinalPathMeasure
    infer_instance
  have hν : ∀ A, ν A ≠ ∞ := fun _ => measure_ne_top _ _
  have hlarge : ∀ᶠ N : ℕ in atTop,
      (bienaymeLaw μ.toMeasure).real (finiteTreeEvent (Q N)) ≤
        ((1 - q)⁻¹).toReal * Real.exp (-b * (N : ℝ) ^ (1 / 4 : ℝ)) := by
    filter_upwards [exploration_cutoff hε hc.le hM, fourth_root_large 1] with N hcut hN
    let x := (N : ℝ) ^ (1 / 4 : ℝ)
    let m := ⌈x⌉₊
    let A : ℕ → Set (ℕ → BGW.Spine.SpineStep) := fun h =>
      {s | ε / 2 ≤ |(spinalExplorationSum s (max h m) : ℝ) / (max h m : ℕ) - c|}
    let P := fun (h : ℕ) (w : Fin h → AncestralStep) =>
      ∀ s : ℕ → AncestralStep, (∀ i : Fin h, s i = w i) → s ∈ A h
    let E : ℕ → Set Tree := fun h =>
      finiteTreeEvent fun t => ∃ w : Fin h → AncestralStep, realizes w t ∧ P h w
    have hsubset : finiteTreeEvent (Q N) ⊆ ⋃ h, E h := by
      rintro T ⟨t, rfl, u, hu⟩
      have hNs : 0 < (N : ℝ) := by
        by_contra! h
        have hle : N ≤ 0 := by exact_mod_cast h
        have hz : N = 0 := Nat.eq_zero_of_le_zero hle
        norm_num [hz] at hN
      have hpos : 0 < diameterRandomThreshold ε N (plantTree t) :=
        mul_pos hε ((Real.sqrt_pos.2 hNs).trans_le (le_max_right _ _))
      obtain ⟨v, hv, hv'⟩ := exists_unplanted_address u.2 (by
        intro hz
        rw [hz, explorationHeight_nil] at hu
        simp at hu
        exact hpos.not_ge hu)
      obtain ⟨w, hw, hr⟩ := exists_realizes_address hv'
      refine Set.mem_iUnion.mpr ⟨v.length, t, rfl, w, hr, ?_⟩
      intro s hs
      have hheight := plant_exploration_eq hr s hs
      rw [hw, ← hv] at hheight
      change explorationHeight (plantTree t).1 u.1 = spinalExplorationSum s v.length at hheight
      have hlen : u.1.length = v.length + 1 := by rw [hv]; simp
      have hlow : ε * max ((v.length : ℝ) + 1) (Real.sqrt N) ≤
          |(spinalExplorationSum s v.length : ℝ) - c * ((v.length : ℝ) + 1)| := by
        calc
          _ ≤ diameterRandomThreshold ε N (plantTree t) :=
            mul_le_mul_of_nonneg_left
              (max_le_max (by simpa only [hlen, Nat.cast_add, Nat.cast_one] using
                length_le_plantedDiam (plantTree t) u) le_rfl) hε.le
          _ ≤ _ := by
            simpa only [hlen, Nat.cast_add, Nat.cast_one, hheight] using hu
      exact hcut.2 v.length (spinalExplorationSum s) (spinal_sum_monotone s) hlow
    have hm : M ≤ m := hcut.1
    have hE (h : ℕ) : bienaymeLaw μ.toMeasure (E h) ≤
        ENNReal.ofReal (Real.exp (-b * x)) * q ^ h := by
      have hA := word_event_le ν (ancestralWord_mass μ hmean hμ1) (P h) (A h)
        (fun _ hp => hp)
      have hd := hdev (max h m) (hm.trans (le_max_right _ _))
      have hm' : x ≤ (m : ℝ) := Nat.le_ceil _
      have he : -B * (max h m : ℕ) ≤ -b * x + h * (-b) := by
        have h₁ : (h : ℝ) ≤ (max h m : ℕ) := by exact_mod_cast le_max_left h m
        have h₂ : (m : ℝ) ≤ (max h m : ℕ) := by exact_mod_cast le_max_right h m
        dsimp [b]
        nlinarith [mul_nonneg hB.le (sub_nonneg.mpr h₁),
          mul_nonneg hB.le (sub_nonneg.mpr (hm'.trans h₂))]
      calc
        _ ≤ ν (A h) := hA
        _ = ENNReal.ofReal ((ν (A h)).toReal) := (ENNReal.ofReal_toReal (hν _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-B * (max h m : ℕ))) := ENNReal.ofReal_le_ofReal hd
        _ ≤ _ := by
          dsimp only [q]
          rw [← ENNReal.ofReal_pow (Real.exp_nonneg _) h, ← ENNReal.ofReal_mul (by positivity),
            ← Real.exp_nat_mul, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he)
    have hsum : bienaymeLaw μ.toMeasure (finiteTreeEvent (Q N)) ≤
        ∑' h, ENNReal.ofReal (Real.exp (-b * x)) * q ^ h :=
      (measure_mono hsubset).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum hE))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at hsum
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne')) hsum).trans_eq (by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm])
  have hC : 0 < ((1 - q)⁻¹).toReal :=
    ENNReal.toReal_pos
      (ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne')
  obtain ⟨C, hC, hbound⟩ := extend_positive_rate hC hb
    (fun n => (n : ℝ) ^ (1 / 4 : ℝ))
    (fun i j hij => Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) (by norm_num))
    (P := fun N r => (bienaymeLaw μ.toMeasure).real (finiteTreeEvent (Q N)) ≤ r)
    (fun _ {_ _} h₁ h₂ => h₂.trans h₁) (fun _ => measureReal_le_one) hlarge
  exact ⟨1 / 4, C, b, by norm_num, hC, hb, hbound⟩

/-- Conditional form of [CurienHaasKortchemski2015], equation `eq:u1`, before absorbing the
denominator into `oe(n)`. The center `c` is arbitrary; the source estimate instantiates it by
`meanGeodesicIncrement μ.toMeasure`. The threshold on the left uses `ε`, the unconditioned event on the right
uses `ε / 2`, and `2 / ε ≤ sqrt (n + 1)` absorbs the unit dissection-height approximation. The
denominator is the leaf-only normalizer, not the geometrically scaled dissection normalizer. Its
positivity is assumed explicitly because a positive face normalizer does not imply it..
-/
theorem dissection_rootExists_cond_le (μ : PMF ℕ) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (hden : 0 < leafOnlyNormalizer μ n)
    (hN : 2 / ε ≤ Real.sqrt (n + 1)) :
    (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
      ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
        diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
          |((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|} ≤
      (bienaymeLaw μ.toMeasure
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
          ∃ u : (plantTree t).1.Vertex,
            diameterRandomThreshold (ε / 2) (n + 1) (plantTree t) ≤
              |(explorationHeight (plantTree t).1 u.1 : ℝ) -
                c * (u.1.length : ℝ)|)) /
        leafOnlyNormalizer μ n := by
  simpa only [diameterRandomThreshold, plantedDiam, Nat.cast_add, Nat.cast_one] using
    dissection_rootExists_cond_le_of_normalizer_pos μ c hε hn h hden hN

/-- The random-threshold root-to-all-pairs estimate from [CurienHaasKortchemski2015],
equation `eq:reroot`. Both sides use exactly the same planted diameter and polygon-size square
root. The proof takes a first moment over ordered pairs, transports a uniform pair through
`rerootedJointTripleLaw_eq_rootLeafTripleLaw` and rewrites the third-coordinate diameter by
`plantedDiam_leafOnlyReroot`. The factor is `N ^ 2`, not the separate fixed-scalar `N ^ 3`-sample
coverage estimate of `dissection_allPairs_probability_le`.. -/
theorem dissection_allPairs_le_sq_rootExists (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c ε : ℝ) :
    let probRoot := (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
      ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
        diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
          |((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|}
    let probAll := (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
      ∃ u v : Fin (n + 1),
        diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
          |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist
              ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
              ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|}
    probAll ≤ (((n + 1 : ℕ) : ℝ≥0∞) ^ 2) * probRoot := by
  let d : LeafOnlyTree n → ℝ := fun t => ε * max (plantedDiam (plantTree t.1))
    (Real.sqrt (n + 1))
  have hd : ∀ (t : LeafOnlyTree n) (l : PlantedLeafPoint (plantTree t.1)),
      d (leafOnlyReroot t l) = d t := by
    intro t l
    simp only [d, plantedDiam_leafOnlyReroot]
  dsimp only
  simpa only [d, diameterRandomThreshold, randomRootBad, val_clockwiseMirroredDualLeafTree,
    Nat.cast_add, Nat.cast_one] using
    le_trans (allPairs_le_sq_root_core hn h c d hd)
      (mul_le_mul_right (jointRandomBad_le_root hn h c d) _)

open RandomThresholdAux in
/-- [CurienHaasKortchemski2015], Lemma `lem:controle`: the probability of an ordered-leaf-pair
distortion at least the same random diameter/square-root threshold is `oe(n + 1)` along admissible
sizes. Its proof combines `dissection_allPairs_le_sq_rootExists`, the conditioned root estimate and a
polynomial lower bound for the conditioning denominator. Both structural comparisons are
instantiated with `c := meanGeodesicIncrement μ.toMeasure`.. -/
theorem allPairs_distortion_probability_le_stretchedExp (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (h : 0 < clockwiseDissectionNormalizer μ n),
        ((clockwiseDissectionPMF μ n h).toOuterMeasure {D |
          ∃ u v : Fin (n + 1),
            diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
              |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
                meanGeodesicIncrement μ.toMeasure * ((BGW.PlaneTree.graphDist
                  ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
                  ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|}).toReal ≤
          C * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ a) := by
  let center := meanGeodesicIncrement μ.toMeasure
  let B : ∀ (n : ℕ) (hn : 2 ≤ n), Set (ClockwiseDissection (n + 1)) := fun n hn =>
    {D | ∃ u v : Fin (n + 1),
      diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
        |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
          center * ((BGW.PlaneTree.graphDist
            ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
            ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|}
  let P : ℕ → ℝ → Prop := fun n r =>
    ∀ (hn : 2 ≤ n) (h : 0 < clockwiseDissectionNormalizer μ n),
      ((clockwiseDissectionPMF μ n h).toOuterMeasure (B n hn)).toReal ≤ r
  have hc := (BGW.StableTrees.isCritical_iff_offspringMean_eq_one μ).2 hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  obtain ⟨a, C, c, ha, hC, hc', hroot⟩ :=
    exploration_rootDeviation_le_exp μ hmean hμ1 hexp (half_pos hε)
  obtain ⟨d, hd, hden⟩ := eventually_leafNormalizer_lower μ hc hμ1 hexp
  have hsucc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hguard : ∀ᶠ n : ℕ in atTop, 2 / ε ≤ Real.sqrt (n + 1) :=
    (Real.tendsto_sqrt_atTop.comp hsucc).eventually_ge_atTop _
  have hpower : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ a) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_rpow_atTop ha).comp hsucc
  have habsorb : ∀ᶠ n : ℕ in atTop,
      (((n + 1 : ℕ) : ℝ) ^ (7 / 2 : ℝ)) *
        Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ) ^ a) ≤ 1 := by
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((7 / 2) / a)
      (c / 2) (half_pos hc')).comp hpower).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [ht] with n hn
    simpa only [← Real.rpow_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)),
      mul_div_cancel₀ _ ha.ne', Function.comp_def] using hn
  have hlarge : ∀ᶠ n : ℕ in atTop, P n
      ((C / d) * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ) ^ a)) := by
    filter_upwards [hguard, hden, habsorb] with n hg hlower hab
    intro hn h
    have hpos := leafNormalizer_pos μ hc hne hn h
    have hposR := ENNReal.toReal_pos hpos.ne' (leafOnlyNormalizer_ne_top μ n)
    have hl := hlower hpos
    have hcond := dissection_rootExists_cond_le μ center hε hn h hpos hg
    have hall := (dissection_allPairs_le_sq_rootExists μ hn h center ε).trans
      (mul_le_mul_right hcond _)
    have hbound := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.div_ne_top (measure_ne_top _ _) hpos.ne')) hall
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_div] at hbound
    let x := ((n + 1 : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    change _ ≤ x ^ 2 * (_ / (leafOnlyNormalizer μ n).toReal) at hbound
    refine hbound.trans ?_
    have hpoly : 1 / (leafOnlyNormalizer μ n).toReal ≤ x ^ (3 / 2 : ℝ) / d := by
      apply (div_le_div_iff₀ hposR hd).2
      simp only [one_mul]
      exact hl.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (by dsimp [x]; exact_mod_cast Nat.le_succ n) (by norm_num)) hposR.le)
    calc
      _ ≤ x ^ 2 * ((C * Real.exp (-c * x ^ a)) * (x ^ (3 / 2 : ℝ) / d)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul (hroot (n + 1)) hpoly (by positivity) (by positivity)
      _ = ((C / d) * Real.exp (-(c / 2) * x ^ a)) *
          (x ^ (7 / 2 : ℝ) * Real.exp (-(c / 2) * x ^ a)) := by
        have he : Real.exp (-c * x ^ a) =
            Real.exp (-(c / 2) * x ^ a) * Real.exp (-(c / 2) * x ^ a) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [he, show (7 / 2 : ℝ) = (2 : ℕ) + (3 / 2 : ℝ) by norm_num,
          Real.rpow_add hx, Real.rpow_natCast]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hab
  obtain ⟨D, hD, hfinal⟩ := extend_positive_rate (div_pos hC hd) (half_pos hc')
    (fun n => ((n + 1 : ℕ) : ℝ) ^ a)
    (fun i j hij => Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij) ha.le)
    (P := P) (fun _ {_ _} h₁ h₂ hn h => (h₂ hn h).trans h₁)
    (fun n hn h => by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (outerMeasure_le_one (clockwiseDissectionPMF μ n h) (B n hn))) hlarge
  exact ⟨a, D, c / 2, ha, hD, half_pos hc', hfinal⟩

/-- [CurienHaasKortchemski2015], Proposition `utile`(ii): the scaled-dissection/leaf-space GH
distance is unlikely to reach the same random threshold. The positive geometric center is derived
by
`meanGeodesicIncrement_pos`, so no extra scale hypothesis is needed.. -/
theorem ghDist_dissection_plantedLeafSpace_probability_le_stretchedExp (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (h : 0 < clockwiseDissectionNormalizer μ n),
        let cgeo : Set.Ioi (0 : ℝ) :=
          ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
        ((clockwiseDissectionPMF μ n h).toOuterMeasure {D |
          letI := (ClockwiseDissection.graph_connected hn D).metricSpace
          diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
            GromovHausdorff.ghDist (Fin (n + 1))
              (ScaledMetric cgeo
                (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)))}).toReal ≤
          C * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ a) := by
  obtain ⟨a, C, c, ha, hC, hc, hbound⟩ :=
    allPairs_distortion_probability_le_stretchedExp μ hmean hμ1 hexp (show 0 < 2 * ε by positivity)
  refine ⟨a, C, c, ha, hC, hc, ?_⟩
  intro n hn h
  dsimp only
  let cgeo : Set.Ioi (0 : ℝ) :=
    ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
  calc
    _ ≤ ((clockwiseDissectionPMF μ n h).toOuterMeasure {D |
        ∃ u v : Fin (n + 1),
          diameterRandomThreshold (2 * ε) (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
            |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
              meanGeodesicIncrement μ.toMeasure * ((BGW.PlaneTree.graphDist
                ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
                ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|}).toReal := by
      apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
        (outerMeasure_le_one _ _))
      apply (clockwiseDissectionPMF μ n h).toOuterMeasure.mono
      intro D hD
      let _ := (ClockwiseDissection.graph_connected hn D).metricSpace
      change diameterRandomThreshold ε (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
        GromovHausdorff.ghDist (Fin (n + 1)) (ScaledMetric cgeo
          (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))) at hD
      have hp := ghDist_clockwiseDissection_le_boundaryDistortion hn D cgeo
      have hdist : diameterRandomThreshold (2 * ε) (n + 1)
          (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤ clockwiseBoundaryDistortion hn D cgeo := by
        have hh := hD.trans hp
        rw [diameterRandomThreshold, mul_assoc]
        rw [diameterRandomThreshold] at hh
        linarith
      obtain ⟨uv, _, huv⟩ :=
        Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1) × Fin (n + 1)))
          (fun uv : Fin (n + 1) × Fin (n + 1) =>
            |((ClockwiseDissection.graph hn D).dist uv.1 uv.2 : ℝ) -
              (cgeo : ℝ) * dist (clockwiseVertexEquivPlantedDualLeaf hn D uv.1)
                (clockwiseVertexEquivPlantedDualLeaf hn D uv.2)|)
      refine ⟨uv.1, uv.2, ?_⟩
      rw [clockwiseBoundaryDistortion, huv] at hdist
      simpa only [cgeo, PlantedLeafPoint.dist_eq,
        BGW.PlaneTree.dist_vertex_eq_graphDist] using hdist
    _ ≤ C * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ a) := hbound n hn h


end BGW.Combinatorics.Dissection
