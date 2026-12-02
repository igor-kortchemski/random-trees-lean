/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrated identity for right-derivative graph pairs -/

open Filter MeasureTheory Set Topology
open scoped NNReal Topology ZeroAtInfty

namespace BGW.Probability.Levy.LevyFellerConstruction

open BGW.Probability.Feller

private def IsGraphPair (S : C0FellerSemigroup ℝ) (f g : C₀(ℝ, ℝ)) : Prop :=
  Tendsto (fun h : ℝ => h⁻¹ • (S.op h.toNNReal f - f)) (𝓝[>] 0) (𝓝 g)

private theorem orbit_zero (S : C0FellerSemigroup ℝ) (f : C₀(ℝ, ℝ)) :
    S.op 0 f = f := by
  rw [S.op_zero]
  rfl

private theorem continuous_realOrbit (S : C0FellerSemigroup ℝ) (f : C₀(ℝ, ℝ)) :
    Continuous (fun t : ℝ => S.op t.toNNReal f) :=
  (S.stronglyContinuous f).comp (by fun_prop)

private theorem IsGraphPair.hasDerivWithinAt {S : C0FellerSemigroup ℝ}
    {f g : C₀(ℝ, ℝ)} (h : IsGraphPair S f g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => S.op s.toNNReal f) (S.op t.toNNReal g) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have htend : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun s : ℝ => s - t) := continuous_id.sub continuous_const
      have hct : ContinuousAt (fun s : ℝ => s - t) t := hc.continuousAt
      simpa using hct.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have H := ((S.op t.toNNReal).continuous.tendsto g).comp (h.comp htend)
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, slope, map_smul, map_sub]
  have hin : (s - t).toNNReal + t.toNNReal = s.toNNReal := by
    apply NNReal.eq
    simp [sub_nonneg.mpr hs.le, ht, ht.trans hs.le]
  rw [← S.op_add, hin, vsub_eq_sub]

private theorem IsGraphPair.integral_orbit {S : C0FellerSemigroup ℝ}
    {f g : C₀(ℝ, ℝ)} (h : IsGraphPair S f g) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in 0..t, S.op s.toNNReal g = S.op t.toNNReal f - f := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (continuous_realOrbit S f).continuousOn]
  · simp [orbit_zero]
  · intro s hs
    rw [min_eq_left ht, max_eq_right ht] at hs
    exact h.hasDerivWithinAt hs.1.le
  · exact (continuous_realOrbit S g).intervalIntegrable 0 t

private theorem graphPair_of_integral {S : C0FellerSemigroup ℝ} {f g : C₀(ℝ, ℝ)}
    (h : ∀ t : ℝ, 0 < t →
      ∫ s in 0..t, S.op s.toNNReal g = S.op t.toNNReal f - f) :
    IsGraphPair S f g := by
  let F : ℝ → C₀(ℝ, ℝ) := fun t => ∫ s in 0..t, S.op s.toNNReal g
  have hF : HasDerivAt F g 0 := by
    simpa [F, orbit_zero] using intervalIntegral.integral_hasDerivAt_right
      ((continuous_realOrbit S g).intervalIntegrable 0 0)
      (continuous_realOrbit S g).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_realOrbit S g).continuousAt
  refine hF.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [F, intervalIntegral.integral_same, zero_add, sub_zero]
  rw [h t ht]

private theorem graphPair_limit {S : C0FellerSemigroup ℝ}
    {u v : ℕ → C₀(ℝ, ℝ)} {f g : C₀(ℝ, ℝ)}
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 g))
    (hpair : ∀ n, IsGraphPair S (u n) (v n)) :
    IsGraphPair S f g := by
  apply graphPair_of_integral
  intro t ht
  have hnorm (n : ℕ) :
      ‖(∫ s in 0..t, S.op s.toNNReal (v n)) - ∫ s in 0..t, S.op s.toNNReal g‖
        ≤ ‖v n - g‖ * |t - 0| := by
    rw [← intervalIntegral.integral_sub ((continuous_realOrbit S _).intervalIntegrable 0 t)
      ((continuous_realOrbit S _).intervalIntegrable 0 t)]
    simp_rw [← map_sub]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ =>
      ((S.op s.toNNReal).le_opNorm _).trans (by
        simpa using mul_le_mul_of_nonneg_right (S.contractive s.toNNReal) (norm_nonneg _)))
  have hlim : Tendsto (fun n => ∫ s in 0..t, S.op s.toNNReal (v n)) atTop
      (𝓝 (∫ s in 0..t, S.op s.toNNReal g)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _) hnorm ?_
    simpa using ((hv.sub (tendsto_const_nhds (x := g))).norm.mul_const |t - 0|)
  have hright := (((S.op t.toNNReal).continuous.tendsto f).comp hu).sub hu
  have hlim' : Tendsto (fun n => S.op t.toNNReal (u n) - u n) atTop
      (𝓝 (∫ s in 0..t, S.op s.toNNReal g)) :=
    hlim.congr' (Eventually.of_forall fun n => (hpair n).integral_orbit ht.le)
  exact tendsto_nhds_unique hlim' hright

end BGW.Probability.Levy.LevyFellerConstruction
