/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.GaussianCRTAuxVertex
import BGW.Skorokhod.Continuous
import BGW.StableTrees.ExactPair
import Mathlib.Tactic.FieldSimp

/-!
# Walk and height agreement on strict prefixes

The exact pair limit is supported on the continuous diagonal in the Gaussian case.
-/

open BGW.PlaneTree BGW.Skorokhod BGW.StableTrees BGW.StableTrees.DiscreteForest
open BGW.StableTrees.PathTail BGW.StableTrees.TailPair BGW.ContinuumTrees
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace BGW.Looptrees

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

private theorem exactPlaneTreeLaw_real_eq {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n)
    (A : BGW.LocallyFinite.Tree → Prop) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree).real {t | A t.toLocallyFinite} =
      (exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).real {τ | A τ} := by
  change (Measure.map finiteTreeOrLeaf (exactTreeLaw μ n : Measure _)).real _ = _
  rw [map_measureReal_apply measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
  apply measureReal_congr
  filter_upwards [ae_exactTreeLaw_finite_size hn] with τ hτ
  obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
  simp only [mem_preimage, mem_ofPred_eq, finiteTreeOrLeaf_toLocallyFinite]

private theorem treePrefixPath_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size)
    {a : ℝ≥0} (hi : (LeafMeasure.idxTime τ.size i : ℝ) ≤ a) :
    treePrefixPath B τ.size a τ.toLocallyFinite
        ⟨LeafMeasure.idxTime τ.size i, (LeafMeasure.idxTime τ.size i).2.1, hi⟩ =
      (τ.lukasiewicz i : ℝ) / B τ.size := by
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  rw [treePrefixPath, realStepPath_apply]
  change BGW.Probability.RealWalk.partialSum (treeIncrementSeq τ.toLocallyFinite)
    ⌊(τ.size : ℝ) * (LeafMeasure.idxTime τ.size i : ℝ)⌋₊ / B τ.size = _
  rw [coe_idxTime_fin, show (τ.size : ℝ) * ((i : ℝ) / τ.size) = i by field_simp,
    Nat.floor_natCast]
  simp only [BGW.Probability.RealWalk.partialSum, treeIncrementSeq,
    ExactPrefix.treeIncrements_toLocallyFinite, ExactPrefix.sum_range_getD]
  rfl

private theorem treeHeightPath_prefix_idxTime (B : ℕ → ℝ) (τ : PlaneTree) (i : Fin τ.size)
    {a : ℝ≥0} (ha : a ≤ 1) (hi : (LeafMeasure.idxTime τ.size i : ℝ) ≤ a) :
    treeHeightPath B τ.size a τ.toLocallyFinite
        ⟨LeafMeasure.idxTime τ.size i, (LeafMeasure.idxTime τ.size i).2.1, hi⟩ =
      treeHeightPath B τ.size 1 τ.toLocallyFinite (LeafMeasure.idxTime τ.size i) := by
  have h := congrArg Prod.snd (ExactPair.restrictPair_treePairPath B τ.size ha τ.toLocallyFinite)
  exact (congrArg (fun f : C(Icc (0 : ℝ) (a : ℝ), ℝ) =>
    f ⟨LeafMeasure.idxTime τ.size i, (LeafMeasure.idxTime τ.size i).2.1, hi⟩) h).symm

private theorem mem_interior_prefix_close {T : ℝ} {η : ℝ} (hη : 0 < η)
    (z : D T ℝ × C(Icc (0 : ℝ) T, ℝ)) (hz : ∀ t, z.2 t = z.1 t) :
    z ∈ interior {w : D T ℝ × C(Icc (0 : ℝ) T, ℝ) | ∀ t, |w.1 t - w.2 t| ≤ η} := by
  rw [mem_interior_iff_mem_nhds]
  have he : z.1 = ofContinuous z.2 := by
    apply BGW.Skorokhod.ext
    intro t
    exact (hz t).symm
  have hfst : Tendsto Prod.fst (𝓝 z) (𝓝 (ofContinuous z.2)) :=
    he ▸ continuous_fst.continuousAt
  have hf := (tendsto_iSup_dist_of_tendsto_ofContinuous hfst).eventually_lt_const (half_pos hη)
  have hs : Tendsto (fun w : D T ℝ × C(Icc (0 : ℝ) T, ℝ) => dist w.2 z.2)
      (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun w : D T ℝ × C(Icc (0 : ℝ) T, ℝ) => dist w.2 z.2) :=
      continuous_snd.dist continuous_const
    simpa only [dist_self] using hc.continuousAt.tendsto (x := z)
  filter_upwards [hf, hs.eventually_lt_const (half_pos hη)] with w hw hws
  intro t
  rw [← Real.dist_eq]
  have hw' : dist (w.1 t) (z.2 t) ≤ ⨆ u, dist (w.1 u) (z.2 u) :=
    le_ciSup (bddAbove_range_dist w.1 (ofContinuous z.2) (OrderIso.refl _)) t
  have hs' : dist (z.2 t) (w.2 t) ≤ dist w.2 z.2 :=
    (dist_comm _ _).trans_le ((ContinuousMap.dist_le dist_nonneg).1 le_rfl t)
  have hs'' := hs'.trans_lt hws
  have hw'' := hw'.trans_lt hw
  exact (dist_triangle _ (z.2 t) _).trans (by linarith)

private theorem eventually_exactPair_prefix_close {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ¬ ∀ t, |(treePairPath B (q k) a τ.toLocallyFinite).1 t -
        (treePairPath B (q k) a τ.toLocallyFinite).2 t| ≤ η} < ρ := by
  let X := D (a : ℝ) ℝ × C(Icc (0 : ℝ) (a : ℝ), ℝ)
  let G : Set X := {z | ∀ t, |z.1 t - z.2 t| ≤ η}
  let F := (interior G)ᶜ
  have hF : IsClosed F := isOpen_interior.isClosed_compl
  have ha₁ : a ≤ 1 := ha.2.le
  have hzero : ((excLaw 2).map (restrictPair ha₁) : Measure X) F = 0 := by
    change Measure.map (restrictPair ha₁) (excLaw 2).toMeasure F = 0
    refine (Measure.map_apply (μ := (excLaw 2).toMeasure)
      (measurable_restrictPair ha₁) hF.measurableSet).trans
        (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [excLaw_height_eq_path_two] with z hz
    intro hzF
    apply hzF
    apply mem_interior_prefix_close hη
    intro t
    exact hz ⟨t, t.2.1, t.2.2.trans (by exact_mod_cast ha₁)⟩
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (ExactPair.tendsto_exactPairLaw_prefix h hqtop hq a ha) hF
  rw [hzero] at hlim
  have hlt := hlim.trans_lt (ENNReal.ofReal_pos.mpr hρ)
  filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
  have hk' := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hk
  rw [ENNReal.toReal_ofReal hρ.le] at hk'
  change ((exactTreeLaw μ (q k) : Measure _).map (treePairPath B (q k) a)).real F < ρ at hk'
  rw [map_measureReal_apply (measurable_treePairPath B (q k) a) hF.measurableSet] at hk'
  rw [exactPlaneTreeLaw_real_eq (hq k) (fun τ =>
    ¬ ∀ t, |(treePairPath B (q k) a τ).1 t - (treePairPath B (q k) a τ).2 t| ≤ η)]
  refine lt_of_le_of_lt (measureReal_mono ?_) hk'
  intro τ hbad hgood
  exact hbad (interior_subset hgood)

end BGW.Looptrees
