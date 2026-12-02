/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxPath
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxPath
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxOneJump
public import Mathlib.Probability.UniformOn
import BGW.Probability.WeakConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Discrete uniform times and total-variation perturbations

The unit interval supplies both the continuous uniform time and its discretization.  This file
proves the reference one-jump limit and a general weak-convergence transfer by total variation.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.RandomJumpBridge

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators
open BGW.Skorokhod

noncomputable section

/-- Rounding a unit uniform selects a discrete rank, with its last fiber convention at one. -/
private def gridIndex (n : ℕ) (hn : 0 < n) (u : unitInterval) : Fin n :=
  if h : ⌊(n : ℝ) * (u : ℝ)⌋₊ < n then ⟨_, h⟩ else ⟨0, hn⟩

/-- Away from the right endpoint, rounding is exactly the natural floor. -/
private theorem gridIndex_val {n : ℕ} (hn : 0 < n) {u : unitInterval} (hu : (u : ℝ) < 1) :
    (gridIndex n hn u).val = ⌊(n : ℝ) * (u : ℝ)⌋₊ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) * (u : ℝ) < n := by nlinarith [u.2.1]
  have h : ⌊(n : ℝ) * (u : ℝ)⌋₊ < n :=
    (Nat.floor_lt (mul_nonneg hnR.le u.2.1)).2 hlt
  simp [gridIndex, h]

/-- The rounded rank is measurable. -/
private theorem measurable_gridIndex (n : ℕ) (hn : 0 < n) : Measurable (gridIndex n hn) := by
  let g (k : ℕ) : Fin n := if h : k < n then ⟨k, h⟩ else ⟨0, hn⟩
  exact (Measurable.of_discrete (f := g)).comp
    ((measurable_const.mul measurable_subtype_coe).nat_floor)

/-- Rounding pushes Lebesgue measure to the uniform law on `Fin n`. -/
private theorem map_gridIndex (n : ℕ) (hn : 0 < n) :
    Measure.map (gridIndex n hn) volume = uniformOn Set.univ := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (measurable_gridIndex n hn) (measurableSet_singleton _)]
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  let a : unitInterval := ⟨(i.val : ℝ) / n, div_nonneg (by positivity) hnR.le,
    (div_le_iff₀ hnR).2 (by linarith)⟩
  let b : unitInterval := ⟨((i.val : ℝ) + 1) / n, by positivity,
    (div_le_iff₀ hnR).2 (by simpa using hi)⟩
  have ha : ∀ᵐ u : unitInterval ∂volume, (u : ℝ) < 1 := by
    have hne : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu
    exact lt_of_le_of_ne u.2.2 (fun he => hu (Subtype.ext he))
  have he : (gridIndex n hn ⁻¹' {i}) =ᵐ[(volume : Measure unitInterval)] Set.Ico a b := by
    filter_upwards [ha] with u hu
    apply propext
    change gridIndex n hn u = i ↔ (a : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (b : ℝ)
    rw [← Fin.val_eq_val, gridIndex_val hn hu, Nat.floor_eq_iff (mul_nonneg hnR.le u.2.1)]
    dsimp [a, b]
    rw [div_le_iff₀ hnR, lt_div_iff₀ hnR, mul_comm (u : ℝ)]
  rw [measure_congr he, unitInterval.volume_Ico]
  change ENNReal.ofReal (((i.val : ℝ) + 1) / n - (i.val : ℝ) / n) = _
  rw [← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hnR]
  simp

/-- The right endpoint of the rounded grid cell, totalized by zero at `n = 0`. -/
private def gridTime (n : ℕ) (u : unitInterval) : ℝ :=
  if hn : 0 < n then (((gridIndex n hn u : ℕ) : ℝ) + 1) / n else 0

/-- The total grid time simplifies at positive `n`. -/
private theorem gridTime_of_pos {n : ℕ} (hn : 0 < n) (u : unitInterval) :
    gridTime n u = (((gridIndex n hn u : ℕ) : ℝ) + 1) / n := dite_eq_left hn

/-- The total grid time is measurable. -/
private theorem measurable_gridTime (n : ℕ) : Measurable (gridTime n) := by
  unfold gridTime
  split_ifs with hn
  · have hval : Measurable (fun u => (gridIndex n hn u).val) :=
      (measurable_of_countable _).comp (measurable_gridIndex n hn)
    exact (((MeasurableEmbedding.natCast (α := ℝ)).measurable.comp hval).add_const 1).div_const _
  · exact measurable_const

/-- The discretized right endpoint is within one mesh of the sample. -/
private theorem dist_gridTime {n : ℕ} (hn : 0 < n) (u : unitInterval) (hu : (u : ℝ) < 1) :
    dist (gridTime n u) (u : ℝ) ≤ 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gridTime_of_pos hn, gridIndex_val hn hu, Real.dist_eq]
  let k : ℝ := ⌊(n : ℝ) * (u : ℝ)⌋₊
  have hklo : k ≤ (n : ℝ) * (u : ℝ) := Nat.floor_le (mul_nonneg hnR.le u.2.1)
  have hkhi : (n : ℝ) * (u : ℝ) < k + 1 := Nat.lt_floor_add_one _
  have hfield : (k + 1) / n - (u : ℝ) = (k + 1 - (u : ℝ) * n) / n := by
    field_simp
  rw [hfield, abs_le]
  have hinv : (1 / (n : ℝ)) * n = 1 := by field_simp
  constructor
  · apply (le_div_iff₀ hnR).2
    nlinarith [mul_comm (u : ℝ) (n : ℝ)]
  · apply (div_le_iff₀ hnR).2
    nlinarith [mul_comm (u : ℝ) (n : ℝ)]

private theorem ae_unitInterval_mem_Ioo :
    ∀ᵐ u : unitInterval ∂volume, (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hzero : ∀ᵐ u : unitInterval ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  have hone : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hzero, hone] with u hu0 hu1
  exact ⟨lt_of_le_of_ne u.2.1 (fun he => hu0 (Subtype.ext he.symm)),
    lt_of_le_of_ne u.2.2 (fun he => hu1 (Subtype.ext he))⟩

/-- The discretized one-jump laws converge to the continuous uniform one-jump law. -/
private theorem tendsto_grid_oneJump_integrals {a : ℕ → ℝ} {κ : ℝ}
    (ha : Tendsto a atTop (𝓝 κ)) (f : BoundedContinuousFunction (D 1 ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ u : unitInterval,
      f (oneJumpPath (a n) (gridTime n u))) atTop
      (𝓝 (∫ ω, f ω ∂(oneJumpBridgeLaw κ : Measure (D 1 ℝ)))) := by
  have hlim : ∀ᵐ u : unitInterval ∂volume, Tendsto (fun n =>
      f (oneJumpPath (a n) (gridTime n u))) atTop (𝓝 (f (oneJumpPath κ u))) := by
    filter_upwards [ae_unitInterval_mem_Ioo] with u hu
    have ht : Tendsto (fun n => gridTime n u) atTop (𝓝 (u : ℝ)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact dist_gridTime hn u hu.2
    have hp : Tendsto (fun n => (a n, gridTime n u)) atTop (𝓝 (κ, (u : ℝ))) :=
      ha.prodMk_nhds ht
    exact f.continuous.continuousAt.tendsto.comp
      ((continuousAt_oneJumpPath_joint κ u hu).tendsto.comp hp)
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun u : unitInterval => f (oneJumpPath (a n) (gridTime n u))) volume :=
    (f.continuous.measurable.comp ((measurable_oneJumpPath (a n)).comp
      (measurable_gridTime n))).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ u : unitInterval ∂volume,
      ‖f (oneJumpPath (a n) (gridTime n u))‖ ≤ ‖f‖ :=
    Eventually.of_forall fun u => f.norm_coe_le_norm _
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) hmeas
    (integrable_const ‖f‖) hbound hlim
  have hint : (∫ ω, f ω ∂(oneJumpBridgeLaw κ : Measure (D 1 ℝ))) =
      ∫ u : unitInterval, f (oneJumpPath κ u) ∂volume := by
    rw [oneJumpBridgeLaw_toMeasure]
    exact integral_map ((measurable_oneJumpPath κ).comp measurable_subtype_coe).aemeasurable
      f.continuous.aestronglyMeasurable
  rw [hint]
  exact hDCT

/-- Weak convergence is stable under vanishing total variation on general underlying spaces. -/
private theorem levyProkhorovDist_le_tvDist_randomJumpBridge {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    levyProkhorovDist P Q ≤ tvDist P Q := by
  apply levyProkhorovDist_le_of_forall_le P Q tvDist_nonneg
  intro ε B hε hB
  have hr : P.real B ≤ Q.real B + ε :=
    (measureReal_le_add_tvDist P Q B hB).trans (add_le_add (le_refl _) hε.le)
  have hε' : 0 < ε := tvDist_nonneg.trans_lt hε
  have hmass := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add measureReal_nonneg hε'.le,
    measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P B),
    ENNReal.ofReal_toReal (measure_ne_top Q B)] at hmass
  exact hmass.trans (add_le_add (measure_mono (Metric.self_subset_thickening hε' B)) le_rfl)

private theorem tendsto_probabilityMeasure_of_tvDist {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P Q : ℕ → ProbabilityMeasure E) (R : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 R))
    (hd : Tendsto (fun n => tvDist (P n : Measure E) (Q n : Measure E)) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 R) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  have hRe : Tendsto (fun n => e (Q n)) atTop (𝓝 (e R)) :=
    e.continuous.continuousAt.tendsto.comp hQ
  have hdLP : Tendsto (fun n => levyProkhorovDist (P n : Measure E) (Q n : Measure E))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hd
    filter_upwards [] with n
    exact levyProkhorovDist_le_tvDist_randomJumpBridge (P n : Measure E) (Q n : Measure E)
  have he : Tendsto (fun n => dist (e (P n)) (e (Q n))) atTop (𝓝 0) := by
    exact hdLP
  have hclose : Tendsto (fun n => e (P n)) atTop (𝓝 (e R)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (e (P n)) (e (Q n)) (e R))
      (by simpa only [add_zero] using he.add (tendsto_iff_dist_tendsto_zero.mp hRe))
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    e.symm.continuous.continuousAt.tendsto.comp hclose

end

end BGW.Probability.OneLargeJump.RandomJumpBridge
