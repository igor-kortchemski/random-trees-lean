/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.ContinuumTrees.BrownianD
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Elementary path-law estimates for the moving-bridge limit

Measurability of deterministic drift, almost-sure time continuity, and a terminal-window
continuity argument for the Brownian bridge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod

/-- Subtracting a deterministic linear drift is measurable on evaluation sigma-algebras. -/
theorem measurable_driftPath (c : ℝ) : Measurable (driftPath c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (driftPath c)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤
    (inferInstance : MeasurableSpace (D 1 ℝ))
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ (by norm_num) (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have hm : Measurable (fun x : D 1 ℝ => x t - c * (t : ℝ)) :=
    (measurable_eval t).sub measurable_const
  exact hm.comap_le

theorem driftPath_apply (c : ℝ) (x : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    driftPath c x t = x t - c * (t : ℝ) := rfl

theorem continuousAt_driftPath_apply {c : ℝ} {x : D 1 ℝ}
    {t : Set.Icc (0 : ℝ) 1} (hx : ContinuousAt x t) :
    ContinuousAt (driftPath c x) t := by
  apply ContinuousAt.sub hx
  exact (continuous_const.mul continuous_subtype_val).continuousAt

/-- For a càdlàg path, continuity at a time is detected by its left limit. -/
theorem continuousAt_iff_leftLim_eq (x : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    ContinuousAt x t ↔ Function.leftLim x t = x t := by
  constructor
  · intro h
    exact h.continuousWithinAt.leftLim_eq
  · intro h
    apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto x (𝓝[<] t) (𝓝 (x t))
      rw [← h]
      exact (isCadlag x).tendsto_nhdsLT_leftLim t
    · exact (isCadlag x).isRightContinuous t

/-- The standard bridge has small terminal windows with arbitrarily large probability. -/
theorem exists_bridge_terminalWindow {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      (BGW.ContinuumTrees.BrownianD.bridgeD 1 : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  let P : Measure (D 1 ℝ) := BGW.ContinuumTrees.BrownianD.bridgeD 1
  let δ : ℕ → ℝ := fun k => 1 / (k + 2 : ℝ)
  let A : ℕ → Set (D 1 ℝ) := fun k => windowExceed (1 - δ k) ε
  let e : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδlt (k : ℕ) : δ k < 1 := by
    dsimp [δ]
    apply div_lt_one (by positivity) |>.2
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hAmeas (k : ℕ) : MeasurableSet (A k) := by
    apply measurableSet_windowExceed
    · exact sub_nonneg.mpr (hδlt k).le
    · exact sub_le_self _ (hδ k).le
  have hanti : Antitone A := by
    intro j k hjk x hx
    rcases hx with ⟨t, ht, hxt⟩
    have hδle : δ k ≤ δ j := by
      dsimp [δ]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hjk 2
    exact ⟨t, (sub_le_sub_left hδle 1).trans ht, hxt⟩
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    norm_num [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc] at h
    simpa only [δ, one_div] using h
  have hinter : P (⋂ k, A k) = 0 := by
    have hzero : (⋂ k, A k) ⊆ {x | x e ≠ 0} ∪
        {x | x ∉ Set.range (ofContinuous : C(Set.Icc (0 : ℝ) 1, ℝ) → D 1 ℝ)} := by
      intro x hx
      by_cases he : x e = 0
      · by_cases hr : x ∈ Set.range (ofContinuous :
          C(Set.Icc (0 : ℝ) 1, ℝ) → D 1 ℝ)
        · exfalso
          obtain ⟨g, rfl⟩ := hr
          have hxmem (k : ℕ) : ofContinuous g ∈ A k := Set.mem_iInter.mp hx k
          choose t ht hxt using hxmem
          have htlim : Tendsto t atTop (𝓝 e) := by
            apply tendsto_subtype_rng.mpr
            have hlow : Tendsto (fun k => 1 - δ k) atTop (𝓝 (1 : ℝ)) := by
              simpa using tendsto_const_nhds.sub hδlim
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
              (fun k => ht k) (fun k => (t k).property.2)
          have hlim : Tendsto (fun k => g (t k)) atTop (𝓝 (g e)) :=
            g.continuous.continuousAt.tendsto.comp htlim
          change g e = 0 at he
          rw [he] at hlim
          have habs : Tendsto (fun k => |g (t k)|) atTop (𝓝 0) := by
            simpa using hlim.abs
          have hev : ∀ᶠ k in atTop, |g (t k)| < ε := habs.eventually (gt_mem_nhds hε)
          obtain ⟨k, hk, hkt⟩ := (hev.and (Eventually.of_forall hxt)).exists
          exact (not_lt_of_ge hkt.le) hk
        · exact Or.inr hr
      · exact Or.inl he
    apply measure_mono_null hzero
    have hend : P {x | x e ≠ 0} = 0 := by
      have ha : ∀ᵐ x ∂P, x e = 0 :=
        (BGW.ContinuumTrees.BrownianD.ae_endpoints_bridgeD 1).mono fun x hx => hx.2
      exact ae_iff.mp ha
    have hrange : P (Set.range (ofContinuous :
        C(Set.Icc (0 : ℝ) 1, ℝ) → D 1 ℝ))ᶜ = 0 := by
      exact ae_iff.mp (BGW.ContinuumTrees.BrownianD.ae_mem_range_ofContinuous_bridgeD 1)
    exact measure_union_null hend hrange
  have hlim : Tendsto (fun k => P (A k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := A)
      (fun k => (hAmeas k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rwa [hinter] at h
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨δ k, ⟨hδ k, hδlt k⟩, hk⟩

end BGW.Probability.BridgeConvergence
