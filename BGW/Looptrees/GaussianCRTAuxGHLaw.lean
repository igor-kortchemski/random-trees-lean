/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.GaussianCRTAuxGHLimit
import BGW.Looptrees.GaussianIdentification
import BGW.Probability.SkorokhodLift
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.ContinuousEmbedding
import BGW.Skorokhod.PolishTightness
import BGW.StableTrees.ExactContourJoint
import BGW.StableTrees.StableProcessLimits
import BGW.StableTrees.SurvivalScale
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# GH convergence from the Gaussian joint path law

The countable-tree lift retains the exact tree law while coupling the continuous paths and
the vanishing normalized maximum degree. The deterministic distortion estimate then applies.
-/

open BGW.PlaneTree BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.StableTrees.ExactContour
open BGW.StableTrees.TailPair BGW.ContinuumTrees BGW.ContinuumTrees.Coding GromovHausdorff
open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Topology

namespace BGW.Looptrees

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

private theorem tendsto_exactLoopGH_of_paths
    {μ : PMF ℕ} {B : ℕ → ℝ} (h : StableDomain μ 2 B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k))
    {a : ℝ} (ha : 0 ≤ a)
    (hpath : Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        loopHeightPath B (q k) (finiteTreeOrLeaf τ)))) atTop
      (𝓝 ((excLaw 2).map (fun p => (p.2, p.2, a • p.2))))) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ, ⟨B (q k), norming_pos_of_admissible h (hq k)⟩))) atTop
      (𝓝 ((excLaw 2).map (fun p => toGHSpace (Coding.Space (a • p.2))))) := by
  let P k := exactPlaneTreeLaw μ (q k)
  let CPath := C(unitInterval, ℝ)
  let : PolishSpace CPath :=
    (BGW.Skorokhod.isClosedEmbedding_ofContinuous (T := 1) (E := ℝ)).polishSpace
  let F k (τ : PlaneTree) : CPath × CPath × CPath :=
    (treeContourPath B (q k) 1 τ.toLocallyFinite,
      treeHeightPath B (q k) 1 τ.toLocallyFinite, loopHeightPath B (q k) τ)
  let D k (τ : PlaneTree) := (τ.maxDegree : ℝ) / B (q k)
  let Q : ProbabilityMeasure ((CPath × CPath × CPath) × ℝ) :=
    (excLaw 2).map (fun p => ((p.2, p.2, a • p.2), (0 : ℝ)))
  have hF k : Measurable (F k) := measurable_from_top
  have hD k : Measurable (D k) := measurable_from_top
  have hseq k : (P k).map (F k) = (exactTreeLaw μ (q k)).map (fun τ =>
      (treeContourPath B (q k) 1 τ, treeHeightPath B (q k) 1 τ,
        loopHeightPath B (q k) (finiteTreeOrLeaf τ))) := by
    apply Subtype.ext
    change (Measure.map finiteTreeOrLeaf (exactTreeLaw μ (q k)).toMeasure).map (F k) = _
    rw [Measure.map_map (hF k) measurable_finiteTreeOrLeaf]
    apply Measure.map_congr
    filter_upwards [ae_exactTreeLaw_finite_size (hq k)] with τ hτ
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff τ).mpr hτ.1
    simp only [Function.comp_apply, finiteTreeOrLeaf_toLocallyFinite, F]
    rfl
  have htail (ε : ℝ) (hε : 0 < ε) : Tendsto (fun k =>
      (P k : Measure PlaneTree).real {τ | ε < dist (D k τ) 0}) atTop (𝓝 0) := by
    convert tendsto_exactMaxDegree_div_norming h hqtop hq hε using 1
    funext k
    congr 1
    ext τ
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, D]
    have hpos := norming_pos_of_admissible h (hq k)
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le), lt_div_iff₀ hpos]
  have hpath' : Tendsto (fun k => (P k).map (F k)) atTop
      (𝓝 ((excLaw 2).map (fun p => (p.2, p.2, a • p.2)))) :=
    hpath.congr' (Eventually.of_forall fun k => (hseq k).symm)
  have hJ := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P hF hD hpath' htail
  have hQ : (((excLaw 2).map (fun p => (p.2, p.2, a • p.2))).map
      (fun x => (x, (0 : ℝ)))) = Q := by
    apply Subtype.ext
    exact Measure.map_map (measurable_id.prodMk measurable_const)
      (measurable_snd.prodMk (measurable_snd.prodMk (measurable_snd.const_smul a)))
  rw [hQ] at hJ
  let G k (τ : PlaneTree) := (F k τ, D k τ)
  have hG k : Measurable (G k) := (hF k).prodMk (hD k)
  obtain ⟨T, X, Y, hT, hX, hY, hLaw, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P G hG Q hJ
  have htLaw (k : ℕ) : Measure.map (T k) (volume : Measure unitInterval) = (P k : Measure _) := by
    have hm : Measurable (fun c : PlaneTree => (c, G k c)) := measurable_id.prodMk (hG k)
    have hh := congrArg (Measure.map Prod.fst) (hLaw k)
    rw [Measure.map_map measurable_fst ((hT k).prodMk (hX k)),
      Measure.map_map measurable_fst hm] at hh
    change Measure.map (T k) volume = Measure.map id (P k : Measure _) at hh
    rwa [Measure.map_id] at hh
  have hsize (k : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval), (T k ω).size = q k := by
    apply ae_of_ae_map (hT k).aemeasurable (p := fun τ => τ.size = q k)
    rw [htLaw k]
    exact (ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable MeasurableSet.of_discrete).2
      ((ae_exactTreeLaw_finite_size (hq k)).mono fun _ hτ => hτ.2)
  have hYshape : ∀ᵐ ω ∂(volume : Measure unitInterval),
      (Y ω).1.2.1 = (Y ω).1.1 ∧ (Y ω).1.2.2 = a • (Y ω).1.1 ∧ (Y ω).2 = 0 := by
    let S := {y : (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) × ℝ |
      y.1.2.1 = y.1.1 ∧ y.1.2.2 = a • y.1.1 ∧ y.2 = 0}
    have hS : MeasurableSet S := by
      apply MeasurableSet.inter
      · exact measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurable_fst.comp measurable_fst)
      · exact (measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_fst))
          ((measurable_fst.comp measurable_fst).const_smul a)).inter
          (measurableSet_eq_fun measurable_snd measurable_const)
    change ∀ᵐ ω ∂(volume : Measure unitInterval), Y ω ∈ S
    apply ae_of_ae_map hY.aemeasurable (p := fun y => y ∈ S)
    rw [hYlaw]
    apply (ae_map_iff
      ((measurable_snd.prodMk (measurable_snd.prodMk (measurable_snd.const_smul a))).prodMk
        measurable_const).aemeasurable hS).2
    exact ae_of_all _ fun _ => ⟨rfl, rfl, rfl⟩
  let ψ (y : (C(unitInterval, ℝ) × C(unitInterval, ℝ) × C(unitInterval, ℝ)) × ℝ) :=
    toGHSpace (Coding.Space (a • y.1.1))
  have hψ : Measurable ψ := lipschitzWith_two_toGHSpace.continuous.measurable.comp
    ((measurable_fst.comp measurable_fst).const_smul a)
  let U k (τ : PlaneTree) :=
    scaledLoopGH (τ, ⟨B (q k), norming_pos_of_admissible h (hq k)⟩)
  have hU k : Measurable (U k) := measurable_scaledLoopGH_maps.2.comp
    (measurable_id.prodMk measurable_const)
  have hlim : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun k => U k (T k ω)) atTop (𝓝 (ψ (Y ω))) := by
    filter_upwards [hconv, ae_all_iff.mpr hsize, hYshape] with ω hω hs hy
    have hB k : 0 < B (T k ω).size := by
      rw [hs k]
      exact norming_pos_of_admissible h (hq k)
    have hN : Tendsto (fun k => (T k ω).size) atTop atTop := by simpa only [hs] using hqtop
    have hc := hω.2.fst_nhds.fst_nhds
    have hh := hω.2.fst_nhds.snd_nhds.fst_nhds
    have hl := hω.2.fst_nhds.snd_nhds.snd_nhds
    have hd := hω.2.snd_nhds
    simp only [hω.1, G, F, D, hy.1, hy.2.1, hy.2.2] at hc hh hl hd
    simpa only [U, ψ, hs] using tendsto_scaledLoopGH_of_paths (fun k => T k ω) B hB hN
      ((Survival.tendsto_B_atTop h).comp hN) ((Survival.tendsto_B_div_n h).comp hN)
      ha (Y ω).1.1 (by simp only [hs]; exact hc) (by simp only [hs]; exact hh)
      (by simpa only [hs] using hl) (by simpa only [hs] using hd)
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have hweak := tendsto_probabilityMeasure_map_of_ae_tendsto V
    (fun k => (hU k).comp (hT k)) (hψ.comp hY) hlim
  have hfinite k : V.map (U k ∘ T k) =
      (exactTreeLaw μ (q k)).map (U k ∘ finiteTreeOrLeaf) := by
    apply Subtype.ext
    change Measure.map (U k ∘ T k) (volume : Measure unitInterval) =
      Measure.map (U k ∘ finiteTreeOrLeaf) (exactTreeLaw μ (q k)).toMeasure
    rw [← Measure.map_map (hU k) (hT k), htLaw k]
    exact Measure.map_map (hU k) measurable_finiteTreeOrLeaf
  have htarget : V.map (ψ ∘ Y) =
      (excLaw 2).map (fun p => toGHSpace (Coding.Space (a • p.2))) := by
    apply Subtype.ext
    change Measure.map (ψ ∘ Y) (volume : Measure unitInterval) =
      Measure.map (fun p => toGHSpace (Coding.Space (a • p.2))) (excLaw 2).toMeasure
    rw [← Measure.map_map hψ hY, hYlaw]
    exact Measure.map_map hψ
      ((measurable_snd.prodMk (measurable_snd.prodMk (measurable_snd.const_smul a))).prodMk
        measurable_const)
  rw [htarget] at hweak
  exact hweak.congr' (Eventually.of_forall hfinite)

end BGW.Looptrees
