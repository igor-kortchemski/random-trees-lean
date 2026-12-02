/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.ParameterOneAux
import BGW.Looptrees.ParameterOneAuxBlocks
import BGW.Looptrees.ParameterOneAuxWindow
import BGW.Skorokhod.ExchangeableBlockBridge
public import BGW.StableTrees.UnitExcursionLawBasic
import BGW.StableTrees.ExcursionLocalTransfer
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The parameter-one bridge limit and its Vervaat transfer -/

open BGW.Skorokhod BGW.StableTrees MeasureTheory Filter Set Topology
open scoped Topology

namespace BGW.Looptrees.ParameterOneAuxBridge

private theorem tendsto_stableBridgeLaw_at_one
    (hwindow : ∀ ε > 0, Tendsto
      (fun θ => (stableBridgeLaw θ : Measure (D 1 ℝ)).real (bridgeWindowEvent ε))
      (𝓝[>] (1 : ℝ)) (𝓝 1)) :
    Tendsto stableBridgeLaw (𝓝[>] (1 : ℝ)) (𝓝 uniformSingleJumpLaw) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hvalid : ∀ᶠ k in atTop, 1 < q k ∧ q k ≤ 2 := by
    filter_upwards [hq.eventually self_mem_nhdsWithin,
      (hq.mono_right nhdsWithin_le_nhds).eventually_lt_const (by norm_num : (1 : ℝ) < 2)]
      with k hk hk'
    exact ⟨hk, hk'.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hvalid
  apply (tendsto_add_atTop_iff_nat N).mp
  have hq' := hq.comp (tendsto_add_atTop_nat N)
  have hindex (k : ℕ) : 1 < q (k + N) ∧ q (k + N) ≤ 2 := hN _ (Nat.le_add_left N k)
  apply tendsto_uniformSingleJumpLaw_of_exchangeableBlocks
    (fun k => stableBridgeLaw (q (k + N)))
  · intro k
    exact (stableBridgeLaw_endpoints (hindex k)).mono fun _ hb => ⟨hb.1, hb.2.1⟩
  · intro k n π
    exact ParameterOneAuxBlocks.stableBridgeLaw_physicalRecenteredBlocks_perm (hindex k) n π
  · intro ε hε
    exact (hwindow ε hε).comp hq'

private theorem exists_aligned_of_dist_lt {b : D 1 ℝ} {s : unitInterval} {e : ℝ}
    (h : dist b (singleJumpBridge s) < e / 2) :
    ∃ r : unitInterval, |(r : ℝ) - s| < e / 2 ∧
      ∀ t : unitInterval, |b t - ((if r ≤ t then 1 else 0) - (t : ℝ))| ≤ e := by
  let g := singleJumpBridge s
  let : Nonempty (TimeChange 1) := ⟨OrderIso.refl _⟩
  rw [dist_eq_j1Dist, j1Dist] at h
  obtain ⟨σ, hσ⟩ := exists_lt_of_ciInf_lt h
  have hd (t : unitInterval) : |(σ t : ℝ) - t| < e / 2 := by
    have hb : BddAbove (range fun u : unitInterval => |(σ u : ℝ) - u|) := by
      exact ⟨1, by rintro _ ⟨u, rfl⟩; exact TimeChange.abs_sub_le σ zero_le_one u⟩
    exact (le_ciSup hb t).trans_lt ((max_lt_iff.mp hσ).1)
  have hp (t : unitInterval) : |b t - g (σ t)| < e / 2 := by
    rw [← Real.dist_eq]
    exact (le_ciSup (bddAbove_range_dist b g σ) t).trans_lt ((max_lt_iff.mp hσ).2)
  let r := σ.symm s
  refine ⟨r, ?_, fun t => ?_⟩
  · simpa [r, abs_sub_comm] using hd r
  · have hj : s ≤ σ t ↔ r ≤ t := by
      have hl : σ r = s := σ.apply_symm_apply _
      rw [← hl, σ.le_iff_le]
    have heq : b t - ((if r ≤ t then 1 else 0) - (t : ℝ)) =
        (b t - g (σ t)) - ((σ t : ℝ) - (t : ℝ)) := by
      rw [show g (σ t) = _ from singleJumpBridge_apply s (σ t)]
      simp only [hj]
      ring
    rw [heq]
    exact ((abs_sub _ _).trans_lt (by linarith [hd t, hp t])).le

/-- Stable excursions place asymptotically zero mass on measurable events excluded by a
sufficiently accurate aligned single-jump approximation. -/
public theorem tendsto_stableExcursionLaw_bad_at_one
    (htail : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ e > 0,
      Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
        {f | e < ⨆ t : unitInterval, if a ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0})
        (𝓝[>] (1 : ℝ)) (𝓝 0))
    {B : Set (D 1 ℝ)} (hB : MeasurableSet B) {η : ℝ} (hη : 0 < η)
    (hgood : ∀ (f : D 1 ℝ) (s : unitInterval) (e : ℝ),
      0 ≤ e → e ≤ η → 0 < (s : ℝ) →
      (∀ t : unitInterval, |f t - ((if s ≤ t then 1 else 0) - (t : ℝ))| ≤ e) → f ∉ B) :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real B)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hlim := tendsto_stableBridgeLaw_at_one
    (fun ε hε => ParameterOneAuxWindow.tendsto_stableBridgeLaw_window_at_one htail hε)
  let e (s : unitInterval) := min (η / 2) ((s : ℝ) / 4)
  let U := ⋃ s : {s : unitInterval // 0 < (s : ℝ)},
    Metric.ball (singleJumpBridge s.1) (e s.1 / 2)
  have hU : IsOpen U := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have he (s : unitInterval) (hs : 0 < (s : ℝ)) : 0 < e s :=
    lt_min (by positivity) (by positivity)
  have hnull : (uniformSingleJumpLaw : Measure (D 1 ℝ)) Uᶜ = 0 := by
    rw [uniformSingleJumpLaw_toMeasure,
      Measure.map_apply measurable_singleJumpBridge hU.isClosed_compl.measurableSet]
    apply measure_mono_null (t := {0})
    · intro s hs
      by_contra hn
      have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (by
        intro h
        exact hn (by simpa only [mem_singleton_iff] using Subtype.ext h.symm))
      apply hs
      exact mem_iUnion.mpr ⟨⟨s, hs0⟩, Metric.mem_ball_self (half_pos (he s hs0))⟩
    · exact measure_singleton _
  have hfront : (uniformSingleJumpLaw : Measure (D 1 ℝ)) (frontier Uᶜ) = 0 :=
    measure_mono_null (hU.isClosed_compl.frontier_subset) hnull
  have htend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
  rw [hnull] at htend
  have hreal : Tendsto (fun θ => (stableBridgeLaw θ : Measure (D 1 ℝ)).real Uᶜ)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hθa hθb
  have hθ : 1 < θ ∧ θ ≤ 2 := ⟨hθa, hθb.le⟩
  rw [← VervaatIto.map_vervaatD_stableBridgeLaw hθ, measureReal_def,
    Measure.map_apply measurable_vervaatD hB, ← measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [stableBridgeLaw_endpoints hθ, stableBridgeLaw_ae_minimum hθ]
    with b hb hmin
  intro hbad hbU
  obtain ⟨s, hs⟩ := mem_iUnion.mp hbU
  obtain ⟨r, hrs, halign⟩ := exists_aligned_of_dist_lt (Metric.mem_ball.mp hs)
  have he0 := (he s.1 s.2).le
  have hsmall : 2 * e s.1 < (r : ℝ) := by
    linarith [(abs_lt.mp hrs).1, min_le_right (η / 2) ((s.1 : ℝ) / 4)]
  obtain ⟨v, hv, _, hpath⟩ := ParameterOneAux.exists_aligned_vervaat_error b r he0 hsmall
    (hb.2.1.trans hb.1.symm) hmin.2.2.1.continuousWithinAt.leftLim_eq halign
  exact hgood _ v _ (by positivity)
    (by linarith [min_le_left (η / 2) ((s.1 : ℝ) / 4)]) hv hpath hbad

end BGW.Looptrees.ParameterOneAuxBridge

