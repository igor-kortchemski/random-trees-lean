/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHStable
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHSummableGeneral
import all BGW.Skorokhod.ReverseIncrements
import BGW.StableTrees.StableBridgeAt

/-!
# Jump-square summability of endpoint stable bridges

Prefix absolute continuity controls the first half. Endpoint-relative reversal controls the
second half, with terminal pinning accounting for the jump lost by reversal at time zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Topology
open BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

open BGW.StableTrees

private noncomputable def jumpSq {T : ℝ} (f : D T ℝ)
    (t : Set.Icc (0 : ℝ) T) : ℝ :=
  (f t - Function.leftLim f t) ^ 2

private noncomputable def zeroTime (T : ℝ) (hT : 0 ≤ T) : Set.Icc (0 : ℝ) T :=
  ⟨0, le_rfl, hT⟩

private theorem zeroTime_isBot (T : ℝ) (hT : 0 ≤ T) : IsBot (zeroTime T hT) := by
  intro t
  exact t.2.1

private noncomputable def lastTime (T : ℝ) (hT : 0 ≤ T) : Set.Icc (0 : ℝ) T :=
  ⟨T, hT, le_rfl⟩

private noncomputable def prefixTime {a T : ℝ} (h : a ≤ T)
    (t : Set.Icc (0 : ℝ) a) : Set.Icc (0 : ℝ) T :=
  ⟨t, t.2.1, t.2.2.trans h⟩

private theorem prefixTime_injective {a T : ℝ} (h : a ≤ T) :
    Function.Injective (prefixTime h) := by
  intro s t hst
  apply Subtype.ext
  exact congrArg (fun u : Set.Icc (0 : ℝ) T => (u : ℝ)) hst

private theorem leftLim_prefixTime {a T : ℝ} (h : a ≤ T) (ha : 0 ≤ a)
    (f : D T ℝ) (t : Set.Icc (0 : ℝ) a) :
    Function.leftLim (restrict h f) t = Function.leftLim f (prefixTime h t) := by
  by_cases ht : t = zeroTime a ha
  · subst t
    rw [leftLim_eq_of_isBot (zeroTime_isBot a ha)]
    have hbot : IsBot (prefixTime h (zeroTime a ha)) := by
      intro u
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot]
    rfl
  · have ht0 : zeroTime a ha < t := lt_of_le_of_ne (zeroTime_isBot a ha t) (Ne.symm ht)
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨zeroTime a ha, ht0⟩
    apply leftLim_eq_of_tendsto
    apply ((isCadlag f).tendsto_nhdsLT_leftLim (prefixTime h t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (prefixTime h : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) T) :=
      Continuous.subtype_mk continuous_subtype_val _
    refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hs

private theorem jumpSq_restrict {a T : ℝ} (h : a ≤ T) (ha : 0 ≤ a)
    (f : D T ℝ) (t : Set.Icc (0 : ℝ) a) :
    jumpSq (restrict h f) t = jumpSq f (prefixTime h t) := by
  simp only [jumpSq]
  rw [leftLim_prefixTime h ha f t]
  rfl

private noncomputable def reverseTime {T : ℝ} (u : Set.Icc (0 : ℝ) T) :
    Set.Icc (0 : ℝ) T :=
  ⟨T - u, sub_nonneg.mpr u.2.2, sub_le_self T u.2.1⟩

private theorem leftLim_reverseIncrements_of_ne_zero {T : ℝ} (hT : 0 ≤ T)
    (f : D T ℝ) {u : Set.Icc (0 : ℝ) T} (hu : u ≠ zeroTime T hT) :
    Function.leftLim (reverseIncrements hT f) u = f (lastTime T hT) - f (reverseTime u) := by
  have hu0 : zeroTime T hT < u := lt_of_le_of_ne (zeroTime_isBot T hT u) (Ne.symm hu)
  let _ : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨zeroTime T hT, hu0⟩
  apply leftLim_eq_of_tendsto
  have hc : Continuous (reverseTime : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T) :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  have hrev : Tendsto (reverseTime) (𝓝[<] u) (𝓝[>] reverseTime u) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact sub_lt_sub_left hv T
  have hleft := BGW.Skorokhod.tendsto_leftLim_nhdsGT
    ((isCadlag f).isRightContinuous (reverseTime u)).tendsto |>.comp hrev
  exact tendsto_const_nhds.sub hleft

private theorem jumpSq_reverseIncrements_of_ne_zero {T : ℝ} (hT : 0 ≤ T)
    (f : D T ℝ) {u : Set.Icc (0 : ℝ) T} (hu : u ≠ zeroTime T hT) :
    jumpSq (reverseIncrements hT f) u = jumpSq f (reverseTime u) := by
  simp only [jumpSq]
  rw [leftLim_reverseIncrements_of_ne_zero hT f hu, reverseIncrements_apply]
  change (f (lastTime T hT) - Function.leftLim f (reverseTime u) -
    (f (lastTime T hT) - f (reverseTime u))) ^ 2 = _
  ring

private theorem summable_jumpSq_ae_stableProcessLaw_prefix {α : ℝ}
    (hα : 1 < α ∧ α < 2) {a : ℝ≥0} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᵐ f : D (a : ℝ) ℝ ∂(stableProcessLaw α (a : ℝ) : Measure (D (a : ℝ) ℝ)),
      Summable (fun t => jumpSq f t) := by
  have hu : ∀ᵐ f : D 1 ℝ ∂(stableProcessLaw α 1 : Measure (D 1 ℝ)),
      Summable (fun t => jumpSq f t) := by
    simpa only [jumpSq, pathJump] using summable_pathJump_sq_ae_stableProcessLaw_aux hα
  have hmap := BGW.StableTrees.map_restrict_stableProcessLaw (T := 1)
    ⟨hα.1, hα.2.le⟩ (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ))
    (by exact_mod_cast ha1.le : (a : ℝ) ≤ 1)
  rw [← hmap]
  have hmeas : MeasurableSet {f : D (a : ℝ) ℝ | Summable (fun t => jumpSq f t)} := by
    simpa only [jumpSq, cadlagJump] using measurableSet_summable_cadlagJump_sq a
  apply (ae_map_iff (BGW.Skorokhod.measurable_restrict (by exact_mod_cast ha1.le :
    (a : ℝ) ≤ 1)).aemeasurable hmeas).2
  filter_upwards [hu] with f hf
  have hc := hf.comp_injective (prefixTime_injective (a := (a : ℝ)) (T := 1)
    (by exact_mod_cast ha1.le : (a : ℝ) ≤ 1))
  exact hc.congr fun t => (jumpSq_restrict (by exact_mod_cast ha1.le :
    (a : ℝ) ≤ 1) (by exact_mod_cast ha.le : (0 : ℝ) ≤ (a : ℝ)) f t).symm

private noncomputable def half : ℝ≥0 := 1 / 2

private theorem half_pos : 0 < half := by norm_num [half]

private theorem half_lt_one : half < 1 := by norm_num [half]

private theorem half_pos_real : (0 : ℝ) < (half : ℝ) := by exact_mod_cast half_pos

private theorem half_lt_one_real : (half : ℝ) < 1 := by exact_mod_cast half_lt_one

private theorem half_le_one_real : (half : ℝ) ≤ 1 := half_lt_one_real.le

private noncomputable def halfUnit : unitInterval :=
  ⟨(half : ℝ), half_pos_real.le, half_lt_one_real.le⟩

private noncomputable def suffixTime (t : ↥((Set.Iic halfUnit : Set unitInterval)ᶜ)) :
    Set.Icc (0 : ℝ) (half : ℝ) :=
  ⟨1 - (t.1 : ℝ), sub_nonneg.mpr t.1.2.2, by
    have ht : halfUnit < t.1 := lt_of_not_ge t.2
    change (half : ℝ) < (t.1 : ℝ) at ht
    dsimp [half] at ht ⊢
    norm_num at ht ⊢
    linarith⟩

private theorem suffixTime_injective : Function.Injective suffixTime := by
  intro s t hst
  apply Subtype.ext
  apply Subtype.ext
  have := congrArg Subtype.val hst
  dsimp [suffixTime] at this
  linarith

private theorem summable_jumpSq_of_halves {f : D 1 ℝ}
    (ht : jumpSq f (lastTime 1 zero_le_one) = 0)
    (hf : Summable fun t : Set.Icc (0 : ℝ) (half : ℝ) =>
      jumpSq (restrict half_le_one_real f) t)
    (hr : Summable fun t : Set.Icc (0 : ℝ) (half : ℝ) =>
      jumpSq (restrict half_le_one_real
        (reverseIncrements zero_le_one f)) t) :
    Summable (fun t : unitInterval => jumpSq f t) := by
  have hfirst : Summable (fun t : Set.Iic halfUnit => jumpSq f t) := by
    let i : Set.Iic halfUnit → Set.Icc (0 : ℝ) (half : ℝ) :=
      fun t => ⟨t.1, t.1.2.1, t.2⟩
    have hi : Function.Injective i := by
      intro s t hst
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun u : Set.Icc (0 : ℝ) (half : ℝ) => (u : ℝ)) hst
    have hc := hf.comp_injective hi
    exact hc.congr fun t => jumpSq_restrict half_le_one_real half_pos.le f (i t)
  have hsecond : Summable (fun t : ↥((Set.Iic halfUnit : Set unitInterval)ᶜ) =>
      jumpSq f t) := by
    have hc := hr.comp_injective suffixTime_injective
    apply hc.congr
    intro t
    change jumpSq (restrict half_le_one_real (reverseIncrements zero_le_one f))
      (suffixTime t) = jumpSq f t.1
    rw [jumpSq_restrict half_le_one_real half_pos.le]
    by_cases ht1 : t.1 = 1
    · have hu : prefixTime (a := (half : ℝ)) (T := 1) half_le_one_real (suffixTime t) =
        zeroTime 1 zero_le_one := by
        apply Subtype.ext
        simp [suffixTime, prefixTime, zeroTime, ht1]
      rw [hu]
      simp only [jumpSq]
      rw [leftLim_eq_of_isBot (zeroTime_isBot 1 zero_le_one)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have htval : t.1 = lastTime 1 zero_le_one := by
        apply Subtype.ext
        simpa [lastTime] using congrArg (fun u : unitInterval => (u : ℝ)) ht1
      rw [htval]
      exact ht.symm
    · have hu : prefixTime (a := (half : ℝ)) (T := 1) half_le_one_real (suffixTime t) ≠
        zeroTime 1 zero_le_one := by
        intro hu
        have hval := congrArg (fun u : unitInterval => (u : ℝ)) hu
        dsimp [prefixTime, suffixTime, zeroTime] at hval
        have hreal : (t.1 : ℝ) = 1 := (sub_eq_zero.mp hval).symm
        exact ht1 (Subtype.ext hreal)
      rw [jumpSq_reverseIncrements_of_ne_zero zero_le_one f hu]
      congr 1
      apply Subtype.ext
      dsimp [reverseTime, prefixTime, suffixTime]
      ring
  exact summable_subtype_and_compl.mp ⟨hfirst, hsecond⟩

private theorem summable_pathJump_sq_ae_stableBridgeAtLaw_aux {α : ℝ}
    (hα : 1 < α ∧ α < 2) (lam : ℝ) :
    ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw α lam : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2) := by
  have hp := summable_jumpSq_ae_stableProcessLaw_prefix hα half_pos half_lt_one
  have hAC : (stableBridgeAtLaw α lam : Measure (D 1 ℝ)).map
      (restrict half_le_one_real) ≪
      (stableProcessLaw α (half : ℝ) : Measure (D (half : ℝ) ℝ)) := by
    rw [BGW.StableTrees.map_restrict_stableBridgeAtLaw ⟨hα.1, hα.2.le⟩ lam
      half_pos_real half_lt_one_real]
    exact withDensity_absolutelyContinuous _ _
  have hpre := ae_of_ae_map
    (BGW.Skorokhod.measurable_restrict half_le_one_real).aemeasurable (hAC.ae_le hp)
  have hrevMap : ∀ᵐ f : D 1 ℝ ∂((stableBridgeAtLaw α lam : Measure (D 1 ℝ)).map
      (reverseIncrements zero_le_one)), Summable fun t : Set.Icc (0 : ℝ) (half : ℝ) =>
        jumpSq (restrict half_le_one_real f) t := by
    rw [BGW.StableTrees.map_reverseIncrements_stableBridgeAtLaw ⟨hα.1, hα.2.le⟩ lam]
    exact hpre
  have hrev := ae_of_ae_map (measurable_reverseIncrements zero_le_one).aemeasurable hrevMap
  filter_upwards [hpre, hrev,
    BGW.StableTrees.stableBridgeAtLaw_endpoints ⟨hα.1, hα.2.le⟩ lam] with f hf hr he
  have ht : jumpSq f (lastTime 1 zero_le_one) = 0 := by
    simp [jumpSq, lastTime, he.2.1, he.2.2]
  exact summable_jumpSq_of_halves ht hf hr

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
