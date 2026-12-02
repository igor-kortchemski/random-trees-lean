/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.StableConvergence
import BGW.Looptrees.LoopHeight
import BGW.StableTrees.BrownianExcursion
import BGW.Skorokhod.Continuous
import all BGW.StableTrees.ExactContourCompact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Bounds on the exact-size walk and height used by Gaussian looptrees
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Classical
open BGW.PlaneTree BGW.StableTrees BGW.Skorokhod BGW.StableTrees.DiscreteForest

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

namespace BGW.Looptrees

private def PathBounds (M δ η : ℝ) (f : unitInterval → ℝ) : Prop :=
  (∀ t, |f t| ≤ M) ∧ ∀ s t : unitInterval, |(s : ℝ) - t| ≤ δ → |f s - f t| ≤ η

private theorem compact_path_bounds (K : Set C(unitInterval, ℝ)) (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ M > 0, ∃ δ > 0, ∀ f ∈ K, PathBounds M δ η f := by
  obtain ⟨M, hM, hb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hm⟩ := ExactContour.compact_oscillation (a := 1) K hK hη
  refine ⟨M, hM, δ, hδ, fun f hf => ⟨?_, hm f hf⟩⟩
  intro t
  rw [← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm f t).trans (hb f hf)

private theorem ae_exact_plane_size {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactPlaneTreeLaw μ n : Measure PlaneTree), τ.size = n := by
  change ∀ᵐ τ ∂Measure.map finiteTreeOrLeaf (exactTreeLaw μ n : Measure _), τ.size = n
  apply (ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable
    (MeasurableSet.of_discrete : MeasurableSet {τ : PlaneTree | τ.size = n})).2
  filter_upwards [ae_exactTreeLaw_finite_size hn] with τ ht using ht.2

private theorem eventually_real_closed_lt {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (h : Tendsto P atTop (𝓝 Q)) {F : Set X} (hF : IsClosed F)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (Q : Measure X) F ≤ ENNReal.ofReal (ε / 2)) :
    ∀ᶠ k in atTop, (P k : Measure X).real F < ε := by
  have hlt := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF).trans_lt
    (hsmall.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)))
  filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
  have hr := (ENNReal.toReal_lt_toReal (measure_ne_top (P k : Measure X) F)
    ENNReal.ofReal_ne_top).2 hk
  rwa [ENNReal.toReal_ofReal hε.le] at hr

private theorem eventually_walk_bounds {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M > 0, ∃ δ > 0, ∀ᶠ k in atTop,
      (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | ¬ PathBounds M δ η (stepPath τ.increments (B (q k)))} < ε := by
  let L := BGW.ContinuumTrees.VervaatBridge.law
  let scale : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun f => Real.sqrt 2 • f
  have hscale : Continuous scale := by dsimp [scale]; fun_prop
  obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := (L : Measure C(unitInterval, ℝ))))
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨M, hM, δ, hδ, hKbound⟩ := compact_path_bounds (scale '' K) (hK.image hscale)
    (half_pos hη)
  let G : Set (D 1 ℝ) := {x | PathBounds (M + η) δ η x}
  let F := (interior G)ᶜ
  have hF : IsClosed F := isOpen_interior.isClosed_compl
  have hmem (f : C(unitInterval, ℝ)) (hf : f ∈ K) :
      ofContinuous (scale f) ∈ interior G := by
    rw [mem_interior_iff_mem_nhds]
    have ht := tendsto_iSup_dist_of_tendsto_ofContinuous
      (f := scale f) (tendsto_id (x := 𝓝 (ofContinuous (scale f))))
    filter_upwards [ht.eventually_lt_const (show 0 < η / 4 by positivity)] with x hx
    have hclose (t : unitInterval) : |x t - scale f t| < η / 4 := by
      rw [← Real.dist_eq]
      have hle := le_ciSup
        (bddAbove_range_dist x (ofContinuous (scale f)) (OrderIso.refl _)) t
      exact hle.trans_lt hx
    have hb := hKbound (scale f) ⟨f, hf, rfl⟩
    refine ⟨?_, ?_⟩
    · intro t
      linarith [abs_sub_abs_le_abs_sub (x t) (scale f t), hb.1 t, hclose t]
    · intro s t hst
      have h1 := abs_sub_le (x s) (scale f s) (x t)
      have h2 := abs_sub_le (scale f s) (scale f t) (x t)
      rw [abs_sub_comm (scale f t) (x t)] at h2
      linarith [hclose s, hclose t, hb.2 s t hst]
  have hlimmass : (levyExcLaw 2 : Measure (D 1 ℝ)) F ≤ ENNReal.ofReal (ε / 2) := by
    rw [BrownianIdentification.levyExcLaw_two]
    change Measure.map (ofContinuous ∘ scale) (L : Measure _) F ≤ _
    rw [Measure.map_apply (lipschitzWith_one_ofContinuous.continuous.comp hscale).measurable
      hF.measurableSet]
    have hsub : (ofContinuous ∘ scale) ⁻¹' F ⊆ Kᶜ := by
      intro f hf hKf
      exact hf (hmem f hKf)
    exact (measure_mono hsub).trans (hmass _ (mem_singleton _))
  refine ⟨M + η, by positivity, δ, hδ, ?_⟩
  filter_upwards [eventually_real_closed_lt (tendsto_exactPlaneTree_stepPath h hqtop hq)
    hF hε hlimmass] with k hk
  rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply measurable_from_top
    hF.measurableSet] at hk
  have hsub : {τ : PlaneTree | ¬ PathBounds (M + η) δ η (stepPath τ.increments (B (q k)))} ⊆
      (fun τ : PlaneTree => stepPath τ.increments (B (q k))) ⁻¹' F := by
    intro τ hτ hi
    exact hτ (interior_subset (s := G) hi)
  exact (measureReal_mono hsub).trans_lt hk

private theorem eventually_height_bounds {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M > 0, ∃ δ > 0, ∀ k : ℕ,
      (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | ¬ PathBounds M δ η
          (TailPair.treeHeightPath B (q k) 1 τ.toLocallyFinite)} < ε := by
  let P k := ExactContour.exactHeightContourLaw μ B (q k) (hq k)
  let Q := (excLaw 2).map (fun p => (p.2, p.2))
  have hcompact : IsCompact (insert Q (range P)) :=
    (ExactContour.tendsto_exactHeightContourLaw h hqtop hq).isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure (S := insert Q (range P))
    (by rwa [hcompact.isClosed.closure_eq])
  obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨M, hM, δ, hδ, hKbound⟩ := compact_path_bounds (Prod.fst '' K)
    (hK.image continuous_fst) hη
  refine ⟨M, hM, δ, hδ, fun k => ?_⟩
  have hk : (P k : Measure _).real Kᶜ ≤ ε / 2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hmass (P k).toMeasure ⟨P k, mem_insert_of_mem _ (mem_range_self k), rfl⟩)
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at hh
  change ((exactTreeLaw μ (q k) : Measure _).map
    (ExactContour.heightContourPath B (q k))).real Kᶜ ≤ ε / 2 at hk
  rw [map_measureReal_apply (ExactContour.measurable_heightContourPath _ _)
    hK.measurableSet.compl] at hk
  rw [exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
  apply lt_of_le_of_lt _ (hk.trans_lt (half_lt_self hε))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_exactTreeLaw_finite_size (hq k)] with τ ht hbad hgood
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr ht.1
  exact hbad (by
    rw [finiteTreeOrLeaf_toLocallyFinite]
    exact hKbound _ ⟨_, hgood, rfl⟩)

private def heightNodeTime (τ : PlaneTree) (i : ℕ) (hi : i ≤ τ.size) : unitInterval :=
  ⟨(i : ℝ) / τ.size, by positivity,
    (div_le_one (by exact_mod_cast τ.size_pos)).2 (by exact_mod_cast hi)⟩

private theorem heightNodeTime_dist (τ : PlaneTree) {i j : ℕ}
    (hi : i ≤ τ.size) (hj : j ≤ τ.size) :
    |(heightNodeTime τ i hi : ℝ) - heightNodeTime τ j hj| =
      |(i : ℝ) - j| / τ.size := by
  change |(i : ℝ) / τ.size - (j : ℝ) / τ.size| = _
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) τ.size)]

private theorem stepPath_heightNodeTime (τ : PlaneTree) (b : ℝ) {i : ℕ} (hi : i ≤ τ.size) :
    stepPath τ.increments b (heightNodeTime τ i hi) = (τ.lukasiewicz i : ℝ) / b := by
  have hsize : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  change (((τ.increments.take ⌊(τ.increments.length : ℝ) * ((i : ℝ) / τ.size)⌋₊).sum :
    ℤ) : ℝ) / b = _
  rw [length_increments, show (τ.size : ℝ) * (i / (τ.size : ℝ)) = i by field_simp,
    Nat.floor_natCast]
  rfl

private theorem treeHeightPath_heightNodeTime (B : ℕ → ℝ) (τ : PlaneTree)
    {i : ℕ} (hi : i ≤ τ.size) :
    TailPair.treeHeightPath B τ.size 1 τ.toLocallyFinite (heightNodeTime τ i hi) =
      (B τ.size / τ.size) * τ.heightSeq i := by
  have hsize : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  erw [TailPair.treeHeightPath_toLocallyFinite]
  change (B τ.size / τ.size) * τ.heightLin ((τ.size : ℝ) * (i / τ.size)) = _
  rw [show (τ.size : ℝ) * (i / (τ.size : ℝ)) = i by field_simp, heightLin_natCast]

private theorem maxDegree_increment (τ : PlaneTree) :
    ∃ i, i < τ.size ∧
      τ.lukasiewicz (i + 1) - τ.lukasiewicz i = (τ.maxDegree : ℤ) - 1 := by
  have hd : τ.maxDegree ∈ τ.degrees :=
    BGW.Probability.WordStatistics.listMaxDegree_mem (by
      rw [← List.length_pos_iff, length_degrees]
      exact τ.size_pos)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hd
  have hsize : i < τ.size := by simpa only [length_degrees] using hi
  have hinc : i < τ.increments.length := by simpa only [length_increments] using hsize
  refine ⟨i, hsize, ?_⟩
  unfold PlaneTree.lukasiewicz
  rw [List.sum_take_succ _ _ hinc]
  have he' : τ.increments[i] = (τ.maxDegree : ℤ) - 1 := by
    simp only [PlaneTree.increments, List.getElem_map, he]
  omega

end BGW.Looptrees
