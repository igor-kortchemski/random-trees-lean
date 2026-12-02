/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import BGW.Probability.ExponentialRace

/-!
# Clock estimates on a fixed sequence of states
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace BGW.Probability.JumpHold

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private theorem ae_expClocks_pos :
    ∀ᵐ h ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1), ∀ i, 0 < h i := by
  apply ae_all_iff.mpr
  intro i
  have he : (Measure.infinitePi fun _ : ℕ => expMeasure 1).map (fun h => h i)
      = expMeasure 1 := Measure.infinitePi_map_eval _ _
  have hpos : ∀ᵐ x ∂expMeasure 1, 0 < x :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr (by
      rw [expMeasure_Ioi_of_nonneg one_pos le_rfl]
      norm_num)
  rw [← he] at hpos
  exact (ae_map_iff (f := fun h : ℕ → ℝ => h i) (measurable_pi_apply i).aemeasurable
    (measurableSet_Ioi (a := (0 : ℝ)))).mp hpos

private theorem ae_unboundedClockVisits {P : ℕ → Prop} (hP : ∃ᶠ i in atTop, P i) :
    ∀ᵐ h ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1),
      ∃ᶠ i in atTop, P i ∧ 1 < h i := by
  obtain ⟨φ, hφ, hPφ⟩ := extraction_of_frequently_atTop hP
  let μ := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let S (n : ℕ) : Set (ℕ → ℝ) := (fun h => h (φ n)) ⁻¹' Ioi 1
  have hm (n : ℕ) : MeasurableSet (S n) := (measurable_pi_apply _) measurableSet_Ioi
  have hind : iIndepFun (fun (i : ℕ) (h : ℕ → ℝ) => h i) μ :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hs : iIndepSet S μ := by
    refine (hind.precomp hφ.injective).iIndep.iIndepSets'.iIndepSet_of_mem
      (fun n => ?_) hm
    exact ⟨Ioi 1, measurableSet_Ioi, rfl⟩
  have hmass (n : ℕ) : μ (S n) = ENNReal.ofReal (Real.exp (-1)) := by
    change μ ((fun h => h (φ n)) ⁻¹' Ioi 1) = _
    dsimp only [μ]
    rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi,
      Measure.infinitePi_map_eval, expMeasure_Ioi_of_nonneg one_pos zero_le_one]
    simp
  have hsum : (∑' n, μ (S n)) = ⊤ := by
    simp_rw [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have hae : ∀ᵐ h ∂μ, h ∈ limsup S atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr
      (measure_limsup_eq_one hm hs hsum)
  filter_upwards [hae] with h hh
  rw [mem_limsup_iff_frequently_mem, frequently_atTop] at hh
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, hclock⟩ := hh N
  exact ⟨φ n, hn.trans hφ.le_apply, hPφ n, hclock⟩

private theorem ae_escape_of_finiteHoldingSum (z : ℕ → WithTop ℝ) (g : ℕ → ℝ≥0∞)
    (b : ℕ) {C : ℝ≥0} (hC : ∀ n, z n ≤ ((b : ℝ) : WithTop ℝ) → g n ≤ C) :
    ∀ᵐ h ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1),
      (∑' n, ENNReal.ofReal (h n) / g n) ≠ ⊤ →
      ∀ᶠ n in atTop, ((b : ℝ) : WithTop ℝ) < z n := by
  by_cases hz : ∀ᶠ n in atTop, ((b : ℝ) : WithTop ℝ) < z n
  · exact Filter.Eventually.of_forall fun _ _ => hz
  have hv : ∃ᶠ i in atTop, z i ≤ ((b : ℝ) : WithTop ℝ) := by
    simpa only [Filter.Frequently, not_le] using hz
  filter_upwards [ae_unboundedClockVisits hv] with h hh hsum
  have he : (0 : ℝ≥0∞) < 1 / (C : ℝ≥0∞) :=
    ENNReal.div_pos one_ne_zero ENNReal.coe_ne_top
  have hsmall : ∀ᶠ n in atTop, ENNReal.ofReal (h n) / g n < 1 / (C : ℝ≥0∞) :=
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum) (Iio_mem_nhds he)
  refine False.elim (hh (hsmall.mono ?_))
  intro n hn ⟨hz', hh'⟩
  exact not_lt_of_ge (calc
    1 / (C : ℝ≥0∞) ≤ ENNReal.ofReal (h n) / C :=
      ENNReal.div_le_div_right (by simpa using ENNReal.ofReal_le_ofReal hh'.le) _
    _ ≤ ENNReal.ofReal (h n) / g n := ENNReal.div_le_div_left (hC n hz') _) hn

end BGW.Probability.JumpHold
