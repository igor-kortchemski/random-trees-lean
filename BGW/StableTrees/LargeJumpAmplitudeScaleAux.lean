/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LargeJumpAmplitudeRestartAux
import BGW.StableTrees.ExcursionLifetimeScaling
import Mathlib.Topology.MetricSpace.Dilation

/-! Scaling of the first half-open block of a stable path. -/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.LargeJumpAmplitude

private lemma physicalJumpSize_scale {θ : ℝ} (c : Ioi (0 : ℝ)) (f : DLoc)
    {s : ℝ≥0} (hs : 0 < s) :
    physicalJumpSize (scaleLoc θ c f) s =
      (c : ℝ) ^ (1 / θ) * physicalJumpSize f (s / (c : ℝ).toNNReal) := by
  let d := (c : ℝ).toNNReal
  have hd : 0 < d := Real.toNNReal_pos.mpr c.2
  have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have ht : Tendsto (fun t : ℝ≥0 => t / d) (𝓝[<] s) (𝓝[<] (s / d)) :=
    (continuous_id.div_const d).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => (div_lt_div_iff_of_pos_right hd).mpr h)
  have hleft : Function.leftLim (scaleLoc θ c f).1 s =
      (c : ℝ) ^ (1 / θ) * Function.leftLim f.1 (s / d) := by
    apply tendsto_nhds_unique ((scaleLoc θ c f).2.tendsto_nhdsLT_leftLim s)
    exact tendsto_const_nhds.mul ((f.2.tendsto_nhdsLT_leftLim (s / d)).comp ht)
  rw [physicalJumpSize, physicalJumpSize, hleft]
  change _ * f.1 (s / d) - _ = _
  rw [mul_sub]

private lemma restartTime_scale_one {θ : ℝ} (c : Ioi (0 : ℝ)) (f : DLoc)
    {b : ℝ≥0} (hb : restartTime f 1 1 = (b : ℝ≥0∞)) :
    restartTime (scaleLoc θ c f) ((c : ℝ) ^ (1 / θ)) 1 =
      (((c : ℝ).toNNReal * b : ℝ≥0) : ℝ≥0∞) := by
  let d := (c : ℝ).toNNReal
  let r := (c : ℝ) ^ (1 / θ)
  have hd : 0 < d := Real.toNNReal_pos.mpr c.2
  have hr : 0 < r := Real.rpow_pos_of_pos c.2 _
  have hj := restartNextTime_attained one_pos f 0 (show restartTime f 1 1 ≠ ⊤ by
    rw [hb]; exact ENNReal.coe_ne_top)
  change 0 < restartTime f 1 1 ∧ 1 < physicalJumpSize f (restartTime f 1 1).toNNReal at hj
  rw [hb, ENNReal.coe_pos, ENNReal.toNNReal_coe] at hj
  change (⨅ s ∈ {s : ℝ≥0 | (0 : ℝ≥0∞) < (s : ℝ≥0∞) ∧
    r < physicalJumpSize (scaleLoc θ c f) s}, (s : ℝ≥0∞)) = ((d * b : ℝ≥0) : ℝ≥0∞)
  apply le_antisymm
  · apply iInf_le_of_le (d * b)
    have hpos : 0 < d * b := mul_pos hd hj.1
    have hbig : r < physicalJumpSize (scaleLoc θ c f) (d * b) := by
      rw [physicalJumpSize_scale c f hpos]
      change r < r * physicalJumpSize f (d * b / d)
      rw [mul_comm d b, mul_div_cancel_right₀ _ hd.ne']
      simpa only [mul_one] using mul_lt_mul_of_pos_left hj.2 hr
    exact iInf_le_of_le ⟨ENNReal.coe_pos.mpr hpos, hbig⟩ le_rfl
  · apply le_iInf fun s => le_iInf fun hs => ?_
    have hs₀ : 0 < s := ENNReal.coe_pos.mp hs.1
    have hjump := hs.2
    rw [physicalJumpSize_scale c f hs₀] at hjump
    change r < r * physicalJumpSize f (s / d) at hjump
    have hlarge : 1 < physicalJumpSize f (s / d) :=
      (mul_lt_mul_iff_of_pos_left hr).1 (by simpa only [mul_one] using hjump)
    have hle : restartTime f 1 1 ≤ ((s / d : ℝ≥0) : ℝ≥0∞) :=
      iInf_le_of_le (s / d) (iInf_le_of_le
        ⟨ENNReal.coe_pos.mpr (div_pos hs₀ hd), hlarge⟩ le_rfl)
    rw [hb, ENNReal.coe_le_coe] at hle
    exact ENNReal.coe_le_coe.mpr (by
      rw [mul_comm d b]
      exact (le_div_iff₀ hd).1 hle)

private lemma restartAmplitude_scale_zero {θ : ℝ} (c : Ioi (0 : ℝ)) (f : DLoc)
    (hf : restartTime f 1 1 < ⊤) :
    restartAmplitude (scaleLoc θ c f) ((c : ℝ) ^ (1 / θ)) 0 =
      (c : ℝ) ^ (1 / θ) * restartAmplitude f 1 0 := by
  let b := (restartTime f 1 1).toNNReal
  let d := (c : ℝ).toNNReal
  let r := (c : ℝ) ^ (1 / θ)
  have hd : 0 < d := Real.toNNReal_pos.mpr c.2
  have hr : 0 < r := Real.rpow_pos_of_pos c.2 _
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hdist (x y : ℝ) : dist (r * x) (r * y) = (R : ℝ) * dist x y := by
    change dist (r * x) (r * y) = r * dist x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr]
  let F : ℝ →ᵈ ℝ := Dilation.mkOfDistEq (fun x => r * x) ⟨R, NNReal.coe_ne_zero.mp hr.ne', hdist⟩
  have hratio : Dilation.ratio F = R :=
    (Dilation.ratio_unique_of_dist_ne_zero (f := F) (x := (0 : ℝ)) (y := 1)
      (by simp) (hdist 0 1)).symm
  have hset : (scaleLoc θ c f).1 '' Ico 0 (d * b) = F '' (f.1 '' Ico 0 b) := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨f.1 (t / d), ⟨t / d, ⟨bot_le, (div_lt_iff₀ hd).2
        (by simpa only [mul_comm b d] using ht.2)⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t * d, ⟨bot_le, ?_⟩, ?_⟩
      · rw [mul_comm d b]
        exact mul_lt_mul_of_pos_right ht.2 hd
      · change r * f.1 (t * d / d) = r * f.1 t
        rw [mul_div_cancel_right₀ _ hd.ne']
  have hb : restartTime f 1 1 = (b : ℝ≥0∞) := (ENNReal.coe_toNNReal hf.ne).symm
  simp only [restartAmplitude, show ∀ (g : DLoc) (u : ℝ), restartTime g u 0 = 0 from
    fun _ _ => rfl, ENNReal.toNNReal_zero, restartTime_scale_one c f hb,
    ENNReal.toNNReal_coe]
  change Metric.diam ((scaleLoc θ c f).1 '' Ico 0 (d * b)) =
    r * Metric.diam (f.1 '' Ico 0 b)
  rw [hset, Dilation.diam_image, hratio]
  rfl

/-- Tails at a scaled cutoff agree with the corresponding tails at the unit cutoff. -/
theorem measureReal_restartAmplitude_scale {θ ε y : ℝ} (hθ : 1 < θ ∧ θ < 2) (hε : 0 < ε) :
    (stableLocalLaw θ : Measure DLoc).real
      {f | ε ^ (1 / θ) * y < restartAmplitude f (ε ^ (1 / θ)) 0} =
    (stableLocalLaw θ : Measure DLoc).real {f | y < restartAmplitude f 1 0} := by
  let P : Measure DLoc := stableLocalLaw θ
  let c : Ioi (0 : ℝ) := ⟨ε, hε⟩
  let r := ε ^ (1 / θ)
  have hr : 0 < r := Real.rpow_pos_of_pos hε _
  change (P {f | r * y < restartAmplitude f r 0}).toReal =
    (P {f | y < restartAmplitude f 1 0}).toReal
  congr 1
  calc
    _ = P (scaleLoc θ c ⁻¹' {f | r * y < restartAmplitude f r 0}) := by
      rw [← Measure.map_apply (measurable_scaleLoc θ c)
        (measurableSet_lt measurable_const (measurable_restartAmplitude hr 0)),
        map_scaleLoc_stableLocalLaw ⟨hθ.1, hθ.2.le⟩]
    _ = _ := by
      apply measure_congr
      filter_upwards [ae_restartTime_lt_top hθ one_pos 1] with f hf
      have he := restartAmplitude_scale_zero (θ := θ) c f hf
      apply propext
      change r * y < restartAmplitude (scaleLoc θ c f) r 0 ↔ y < restartAmplitude f 1 0
      change restartAmplitude (scaleLoc θ c f) r 0 = r * restartAmplitude f 1 0 at he
      rw [he, mul_lt_mul_iff_of_pos_left hr]

end BGW.StableTrees.LargeJumpAmplitude
