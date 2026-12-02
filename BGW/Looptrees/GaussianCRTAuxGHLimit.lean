/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.GaussianCRTAuxDistortion
import all BGW.Looptrees.GaussianCRTAuxVertex
import BGW.ContinuumTrees.LeafMeasure
import BGW.Looptrees.GaussianHeight
import BGW.StableTrees.ExactContourPaths
import Mathlib.Tactic.Linarith

/-!
# Deterministic Gaussian GH convergence

Uniform contour, height and loop-height limits on the same sequence of trees give a
single limiting coding path when the scaled maximum degree vanishes.
-/

open BGW.PlaneTree BGW.StableTrees BGW.StableTrees.ExactContour BGW.StableTrees.TailPair
open BGW.ContinuumTrees BGW.ContinuumTrees.Coding BGW.MetricMeasure GromovHausdorff
open Filter Set Topology
open scoped Topology

namespace BGW.Looptrees

private theorem normalizedHeight_le_pathNorm (B : ℕ → ℝ) (τ : PlaneTree) :
    B τ.size / τ.size * τ.treeHeight ≤
      ‖treeHeightPath B τ.size 1 τ.toLocallyFinite‖ := by
  let _ : Nonempty (Fin τ.size) := ⟨⟨0, τ.size_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max τ.height
  have hmax : τ.height i = τ.treeHeight :=
    le_antisymm (Finset.le_sup (Finset.mem_univ i)) (Finset.sup_le fun j _ => hi j)
  rw [← hmax, ← treeHeightPath_idxTime]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (ContinuousMap.norm_coe_le_norm _ _))

private theorem tendsto_scaledLoopGH_of_paths
    (τ : ℕ → PlaneTree) (B : ℕ → ℝ) (hB : ∀ k, 0 < B (τ k).size)
    (hn : Tendsto (fun k => (τ k).size) atTop atTop)
    (hBtop : Tendsto (fun k => B (τ k).size) atTop atTop)
    (hBn : Tendsto (fun k => B (τ k).size / (τ k).size) atTop (𝓝 0))
    {a : ℝ} (ha : 0 ≤ a) (f : C(unitInterval, ℝ))
    (hC : Tendsto (fun k => treeContourPath B (τ k).size 1 (τ k).toLocallyFinite) atTop (𝓝 f))
    (hH : Tendsto (fun k => treeHeightPath B (τ k).size 1 (τ k).toLocallyFinite) atTop (𝓝 f))
    (hL : Tendsto (fun k => loopHeightPath B (τ k).size (τ k)) atTop (𝓝 (a • f)))
    (hD : Tendsto (fun k => ((τ k).maxDegree : ℝ) / B (τ k).size) atTop (𝓝 0)) :
    Tendsto (fun k => scaledLoopGH (τ k, ⟨B (τ k).size, hB k⟩))
      atTop (𝓝 (toGHSpace (Coding.Space (a • f)))) := by
  let g := a • f
  let c k : Ioi (0 : ℝ) := reciprocalScale (B (τ k).size) (hB k)
  let b k : ℝ := a * (B (τ k).size / (τ k).size)
  let C k : C(unitInterval, ℝ) := treeContourPath B (τ k).size 1 (τ k).toLocallyFinite
  let H k : C(unitInterval, ℝ) := treeHeightPath B (τ k).size 1 (τ k).toLocallyFinite
  have hC' : Tendsto C atTop (𝓝 f) := hC
  have hH' : Tendsto H atTop (𝓝 f) := hH
  let E k := ‖loopHeightPath B (τ k).size (τ k) - a • H k‖
  let P k := ‖b k • (τ k).contourFunction - g‖
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hL.sub (hH'.const_smul a)).norm
  have hP : Tendsto P atTop (𝓝 0) := by
    have hp0 : Tendsto (fun k => dist (b k • (τ k).contourFunction) (a • C k))
        atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg)
        (g := fun k => a * (2 * |B (τ k).size / (τ k).size|)) _
        (by simpa only [abs_zero, mul_zero] using (hBn.abs.const_mul 2).const_mul a)
      intro k
      apply (ContinuousMap.dist_le (by positivity)).mpr
      intro s
      have hp := abs_treeContourPath_sub_contourFunction_le B (τ k) rfl s
      rw [Real.dist_eq, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        smul_eq_mul, smul_eq_mul]
      change |(a * (B (τ k).size / (τ k).size)) * (τ k).contourFunction s - a * C k s| ≤ _
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg ha, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hp ha
    have hp1 : Tendsto (fun k => dist (a • C k) g) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hC'.const_smul a)
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [add_zero] using hp0.add hp1)
    intro k
    change ‖b k • (τ k).contourFunction - g‖ ≤ _
    rw [← dist_eq_norm]
    exact dist_triangle (b k • (τ k).contourFunction) (a • C k) g
  have hc : Tendsto (fun k => (c k : ℝ)) atTop (𝓝 0) := by
    simpa only [c, reciprocalScale, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp hBtop
  have hninv : Tendsto (fun k => ((τ k).size : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hclockError : Tendsto (fun k => ‖H k‖ * (c k : ℝ) + 3 * ((τ k).size : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hH'.norm.mul hc).add (hninv.const_mul 3)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 8) (by positivity)
  filter_upwards [hn.eventually_ge_atTop 2,
    hclockError.eventually_lt_const (half_pos hη),
    hE.eventually_lt_const (show 0 < ε / 8 by positivity),
    hP.eventually_lt_const (show 0 < ε / 8 by positivity),
    hD.eventually_lt_const (show 0 < ε / 8 by positivity),
    hc.eventually_lt_const (show 0 < ε / 8 by positivity)] with k hk hclock he hp hd hck
  have hN : (0 : ℝ) < (τ k).size := by exact_mod_cast (τ k).size_pos
  have hdenom : ((τ k).size : ℝ) ≤ 2 * (((τ k).size - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show (τ k).size ≤ 2 * ((τ k).size - 1) by omega)
  have hheight := normalizedHeight_le_pathNorm B (τ k)
  have hdepth : ((τ k).treeHeight : ℝ) / (2 * (((τ k).size - 1 : ℕ) : ℝ)) ≤
      ‖H k‖ * (c k : ℝ) := by
    apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN hdenom).trans
    calc
      _ = (B (τ k).size / (τ k).size * (τ k).treeHeight) * (c k : ℝ) := by
        change _ = _ * (1 / B (τ k).size)
        field_simp [(hB k).ne', hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hheight (c k).property.le
  have hd' : (c k : ℝ) * (τ k).maxDegree < ε / 8 := by
    change (1 / B (τ k).size) * (τ k).maxDegree < _
    rwa [one_div_mul_eq_div]
  have hdist := ghDist_loop_codedTree_le_of_vertex_error (τ k) (c k) (b k)
    (mul_nonneg ha (div_nonneg (hB k).le hN.le))
    g (E := E k) (P := P k) (η := η / 2) (M := ε / 8)
  have hgood := hdist (by
    intro i
    have heval := ContinuousMap.norm_coe_le_norm
      (loopHeightPath B (τ k).size (τ k) - a • H k) (LeafMeasure.idxTime (τ k).size i)
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at heval
    change |loopHeightPath B (τ k).size (τ k) _ -
      a * treeHeightPath B (τ k).size 1 (τ k).toLocallyFinite _| ≤ _ at heval
    rw [loopHeightPath_idxTime, treeHeightPath_idxTime, ← mul_assoc] at heval
    exact heval) le_rfl (by
      intro s
      have htime := abs_vertexTime_loopCodingIndex_sub_le (τ k) hk s
      rw [div_eq_mul_inv (3 : ℝ)] at htime
      linarith only [htime, hdepth, hclock]) (by
        intro s t hst
        have hs : dist s t < η :=
          (show dist s t ≤ η / 2 from hst).trans_lt (half_lt_self hη)
        simpa only [Real.dist_eq] using (hosc hs).le)
  change ghDist (ScaledMetric (c k) (LoopPoint (τ k))) (Coding.Space g) < ε
  exact hgood.trans_lt (by linarith only [he, hp, hd', hck, hε])

end BGW.Looptrees
