/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.GaussianCRTAuxPrefix
import BGW.Skorokhod.PolishTightness
import BGW.StableTrees.ExactContourJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# From sampled rank errors to uniform path errors

The two continuous path moduli spread a large error to an interval of independent sample times.
The walk and height agree asymptotically on the strict prefix containing that interval.
-/

open BGW.PlaneTree BGW.StableTrees BGW.StableTrees.DiscreteForest
open BGW.StableTrees.ExactContour BGW.StableTrees.PathTail BGW.StableTrees.TailPair
open BGW.ContinuumTrees Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace BGW.Looptrees

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

private theorem eventually_exactHeight_bounds {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ M > 0, ∃ δ > 0, ∀ k,
      (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | ¬ (∀ t, |treeHeightPath B (q k) 1 τ.toLocallyFinite t| ≤ M) ∨
          ¬ ∀ s t : unitInterval, |(s : ℝ) - t| ≤ δ →
            |treeHeightPath B (q k) 1 τ.toLocallyFinite s -
              treeHeightPath B (q k) 1 τ.toLocallyFinite t| ≤ η} < ρ := by
  let P k := exactHeightContourLaw μ B (q k) (hq k)
  let Q := (excLaw 2).map (fun p => (p.2, p.2))
  have hcompact : IsCompact (insert Q (range P)) :=
    (tendsto_exactHeightContourLaw h hqtop hq).isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure (S := insert Q (range P))
    (by rwa [hcompact.isClosed.closure_eq])
  obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (ENNReal.ofReal (ρ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hρ))
  let L := Prod.fst '' K
  have hL : IsCompact L := hK.image continuous_fst
  obtain ⟨M, hM, hbound⟩ := hL.isBounded.exists_pos_norm_le
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have heval : Continuous (fun p : L × unitInterval => p.1.val p.2) := by fun_prop
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous heval) η hη
  refine ⟨M, hM, d / 2, half_pos hd, fun k => ?_⟩
  have hm : (P k : Measure _).real Kᶜ ≤ ρ / 2 := by
    have hx := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hmass (P k).toMeasure ⟨P k, mem_insert_of_mem _ (mem_range_self k), rfl⟩)
    rwa [ENNReal.toReal_ofReal (half_pos hρ).le] at hx
  change ((exactTreeLaw μ (q k) : Measure _).map
    (heightContourPath B (q k))).real Kᶜ ≤ ρ / 2 at hm
  rw [map_measureReal_apply (measurable_heightContourPath _ _) hK.measurableSet.compl] at hm
  have hp := (exactPlaneTreeLaw_real_eq (hq k)
    (fun τ => heightContourPath B (q k) τ ∈ Kᶜ)).trans_le hm
  refine lt_of_le_of_lt (measureReal_mono ?_) (hp.trans_lt (half_lt_self hρ))
  intro τ hτ hgood
  let f : C(unitInterval, ℝ) := treeHeightPath B (q k) 1 τ.toLocallyFinite
  have hf : f ∈ L := ⟨_, hgood, rfl⟩
  rcases hτ with hbad | hbad
  · apply hbad
    intro t
    rw [← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm f t).trans (hbound _ hf)
  · apply hbad
    intro s t hst
    have hdist : dist ((⟨f, hf⟩ : L), s) ((⟨f, hf⟩ : L), t) < d := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      exact hst.trans_lt (half_lt_self hd)
    have hinc : dist (f s) (f t) < η := hmod hdist
    exact (Real.dist_eq (f s) (f t) ▸ hinc).le

private theorem exists_sample_interval {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4)
    (x : unitInterval) :
    ∃ u v : unitInterval, (v : ℝ) - u = d ∧
      ∀ s ∈ Icc u v, (s : ℝ) ≤ 1 - d ∧ |(x : ℝ) - s| ≤ 2 * d := by
  let u : unitInterval := ⟨min x.val (1 - 2 * d),
    le_min x.2.1 (by linarith), (min_le_left _ _).trans x.2.2⟩
  let v : unitInterval := ⟨u.val + d, by linarith [u.2.1],
    by have hu : u.val ≤ 1 - 2 * d := min_le_right _ _; linarith⟩
  refine ⟨u, v, by change u.val + d - u.val = d; ring, ?_⟩
  intro s hs
  have hs₁ : u.val ≤ s.val := hs.1
  have hs₂ : s.val ≤ u.val + d := hs.2
  have hu₁ : u.val ≤ 1 - 2 * d := min_le_right _ _
  have hu₂ : u.val ≤ x.val := min_le_left _ _
  have hu₃ : x.val - 2 * d ≤ u.val :=
    le_min (by linarith) (by linarith [x.2.2])
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem sample_interval_subset_residual (B : ℕ → ℝ) (τ : PlaneTree)
    {b r ε η d : ℝ} (hB : 0 < B τ.size) (hε : 0 < ε) (hd : 0 < d) (hd' : d ≤ 1 / 4)
    (hmesh : 1 / (τ.size : ℝ) ≤ d) {a : ℝ≥0} (ha : (a : ℝ) = 1 - d)
    (ha' : a ≤ 1)
    (hη : (1 + |1 / 2 + b * r|) * η ≤ ε / 2)
    (hloop : loopHeightOscillation B τ.size (3 * d) τ ≤ η)
    (hheight : ∀ s t : unitInterval, |(s : ℝ) - t| ≤ 3 * d →
      |treeHeightPath B τ.size 1 τ.toLocallyFinite s -
        treeHeightPath B τ.size 1 τ.toLocallyFinite t| ≤ η)
    (hprefix : ∀ t, |(treePairPath B τ.size a τ.toLocallyFinite).1 t -
      (treePairPath B τ.size a τ.toLocallyFinite).2 t| ≤ ε / 4)
    (hscale : ∀ t, |(b * ((τ.size : ℝ) / (B τ.size) ^ 2 - r)) *
      treeHeightPath B τ.size 1 τ.toLocallyFinite t| ≤ ε / 8)
    (hbad : ε < dist (loopHeightPath B τ.size τ)
      ((1 / 2 + b * r) • treeHeightPath B τ.size 1 τ.toLocallyFinite)) :
    d ≤ (volume : Measure unitInterval).real {s |
      let i : Fin τ.size := ⟨LeafMeasure.rank τ.size s, LeafMeasure.rank_lt _ τ.size_pos s⟩
      ε / 8 * B τ.size <
        |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 - b * (τ.height i : ℝ)|} := by
  classical
  let H : C(unitInterval, ℝ) := treeHeightPath B τ.size 1 τ.toLocallyFinite
  let L := loopHeightPath B τ.size τ
  let c := 1 / 2 + b * r
  have hlarge : ε < dist L (c • H) := hbad
  obtain ⟨x, hx⟩ := not_forall.mp (fun h => (not_le_of_gt hlarge)
    ((ContinuousMap.dist_le hε.le).2 h))
  have hx' : ε < |L x - c * H x| := by
    simpa only [Real.dist_eq, ContinuousMap.smul_apply, smul_eq_mul] using lt_of_not_ge hx
  obtain ⟨u, v, huv, hinterval⟩ := exists_sample_interval hd hd' x
  have hvol : (volume : Measure unitInterval).real (Icc u v) = d := by
    rw [measureReal_def, unitInterval.volume_Icc, huv, ENNReal.toReal_ofReal hd.le]
  rw [← hvol]
  refine measureReal_mono ?_ (measure_ne_top (volume : Measure unitInterval) _)
  intro s hs
  let i : Fin τ.size := ⟨LeafMeasure.rank τ.size s, LeafMeasure.rank_lt _ τ.size_pos s⟩
  let t := LeafMeasure.idxTime τ.size i
  obtain ⟨hsa, hxs⟩ := hinterval s hs
  have ht' : (t : ℝ) ≤ (s : ℝ) := by
    rw [coe_idxTime_fin]
    have hn : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
    exact (div_le_iff₀ hn).mpr (by
      simpa only [i, Fin.val_mk, mul_comm] using
        (LeafMeasure.rank_cell_bounds τ.size τ.size_pos s).1)
  have ht : (t : ℝ) ≤ a := ht'.trans (ha ▸ hsa)
  have hts : |(t : ℝ) - s| ≤ d := by
    rw [coe_idxTime_fin]
    exact (LeafMeasure.abs_rank_div_sub_time_le _ τ.size_pos s).trans hmesh
  have hxt : |(x : ℝ) - t| ≤ 3 * d := by
    have htri := abs_sub_le (x : ℝ) (s : ℝ) (t : ℝ)
    rw [abs_sub_comm (s : ℝ) (t : ℝ)] at htri
    linarith
  let p : Icc (0 : ℝ) (a : ℝ) := ⟨t, t.2.1, ht⟩
  have hw_eq : (treePairPath B τ.size a τ.toLocallyFinite).1 p =
      (τ.lukasiewicz i : ℝ) / B τ.size := treePrefixPath_idxTime B τ i ht
  have hh_eq : (treePairPath B τ.size a τ.toLocallyFinite).2 p = H t :=
    treeHeightPath_prefix_idxTime B τ i ha' ht
  have hwalk := hprefix p
  rw [hw_eq, hh_eq] at hwalk
  have hL : |L x - L t| ≤ η :=
    (abs_loopHeightPath_sub_le_loopHeightOscillation B τ.size (3 * d) τ hxt).trans hloop
  have hH : |H x - H t| ≤ η := hheight x t hxt
  change ε / 8 * B τ.size <
    |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 - b * (τ.height i : ℝ)|
  by_contra! hres
  have hn : (τ.size : ℝ) ≠ 0 := by exact_mod_cast τ.size_pos.ne'
  have heq : L t - c * H t =
      ((loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
        b * (τ.height i : ℝ)) / B τ.size +
      ((τ.lukasiewicz i : ℝ) / B τ.size - H t) / 2 +
      (b * ((τ.size : ℝ) / (B τ.size) ^ 2 - r)) * H t := by
    have hlt : L t = (1 / B τ.size) * loopHeight τ i := loopHeightPath_idxTime B τ i
    have hht : H t = (B τ.size / τ.size) * τ.height i := treeHeightPath_idxTime B τ i
    rw [hlt, hht]
    dsimp only [c]
    field_simp [hn, hB.ne']
    ring
  have hr₁ : |((loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
      b * (τ.height i : ℝ)) / B τ.size| ≤ ε / 8 := by
    rw [abs_div, abs_of_pos hB]
    exact (div_le_iff₀ hB).2 hres
  have hr₂ : |((τ.lukasiewicz i : ℝ) / B τ.size - H t) / 2| ≤ ε / 8 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_iff₀ (by norm_num)).2 (by linarith)
  have hr₃ : |(b * ((τ.size : ℝ) / (B τ.size) ^ 2 - r)) * H t| ≤ ε / 8 := hscale t
  have hnode : |L t - c * H t| ≤ 3 * (ε / 8) := by
    rw [heq]
    exact (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add hr₁ hr₂)) hr₃).trans
        (by linarith only))
  have htri : |L x - c * H x| ≤ |L x - L t| + |L t - c * H t| + |c| * |H x - H t| := by
    rw [show L x - c * H x = (L x - L t) + (L t - c * H t) + c * (H t - H x) by ring]
    calc
      _ ≤ |(L x - L t) + (L t - c * H t)| + |c * (H t - H x)| := abs_add_le _ _
      _ ≤ |L x - L t| + |L t - c * H t| + |c * (H t - H x)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by rw [abs_mul, abs_sub_comm (H t) (H x)]
  have hcH := mul_le_mul_of_nonneg_left hH (abs_nonneg c)
  have hsum : η + |c| * η ≤ ε / 2 := by dsimp [c]; linarith only [hη]
  linarith only [hx', htri, hL, hcH, hnode, hsum, hε]

end BGW.Looptrees
