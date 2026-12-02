/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpStopping
public import BGW.Skorokhod.MeasurableExtrema

/-!
# Measurable enumeration of jumps

A finite-horizon path is extended by a constant to a local path, the jump stopping-time
cover is transported back to the unit interval, and joint left limits are shown measurable.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical NNReal

namespace BGW.Skorokhod

/-- Constant extension to local paths; explicit construction adapted from the private
DLoc.extendPath. -/
def extendToDLoc (T : ℝ≥0) (f : D (T : ℝ) ℝ) : DLoc := by
  let κ : ℝ≥0 → Set.Icc (0 : ℝ) (T : ℝ) := fun u =>
    ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩
  have hκ : Continuous κ := Continuous.subtype_mk
    (continuous_subtype_val.min continuous_const) fun u => ⟨le_min u.2 T.2, min_le_right _ _⟩
  refine ⟨fun u => f (κ u), ?_⟩
  constructor
  · intro t
    by_cases ht : (t : ℝ) < T
    · have hmap : MapsTo κ (Set.Ioi t) (Set.Ioi (κ t)) := by
        intro u hu
        change (t : ℝ) < (u : ℝ) at hu
        change (κ t : ℝ) < (κ u : ℝ)
        simp only [κ, min_eq_left ht.le]
        exact (lt_min_iff.mpr ⟨hu, ht⟩)
      exact f.2.isRightContinuous (κ t) |>.comp
        hκ.continuousAt.continuousWithinAt hmap
    · have htT : T ≤ (t : ℝ) := le_of_not_gt ht
      have hconst : ∀ u ∈ Set.Ioi t, κ u = κ t := by
        intro u hu
        change (t : ℝ) < (u : ℝ) at hu
        apply Subtype.ext
        simp [κ, min_eq_right htT, min_eq_right (htT.trans hu.le)]
      exact tendsto_nhdsWithin_congr (fun u hu => congrArg f (hconst u hu).symm)
        tendsto_const_nhds
  · intro t
    by_cases ht : (t : ℝ) ≤ T
    · have hmap : MapsTo κ (Set.Iio t) (Set.Iio (κ t)) := by
        intro u hu
        change (u : ℝ) < (t : ℝ) at hu
        have huT : (u : ℝ) ≤ T := hu.le.trans ht
        change (κ u : ℝ) < (κ t : ℝ)
        simp only [κ, min_eq_left huT, min_eq_left ht]
        exact hu
      obtain ⟨l, hl⟩ := f.2.tendsto_nhdsLT (κ t)
      have hκleft : Tendsto κ (𝓝[Set.Iio t] t) (𝓝[Set.Iio (κ t)] (κ t)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hκ.continuousAt, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hmap hu
      exact ⟨l, hl.comp hκleft⟩
    · have htT : T < t := by exact_mod_cast (lt_of_not_ge ht)
      have hev : ∀ᶠ u in 𝓝[Set.Iio t] t, T < u :=
        (eventually_gt_nhds htT).filter_mono nhdsWithin_le_nhds
      have hconst : ∀ u : ℝ≥0, T < u → κ u = κ t := by
        intro u hu
        apply Subtype.ext
        have hu' : (T : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.le
        simp [κ, min_eq_right hu', min_eq_right (show (T : ℝ) ≤ (t : ℝ) from htT.le)]
      have hfg : (fun u : ℝ≥0 => f (κ u)) =ᶠ[𝓝[Set.Iio t] t]
          fun _ => f (κ t) := by
        filter_upwards [hev] with u hu
        exact congrArg f (hconst u hu)
      exact ⟨f (κ t), (tendsto_congr' hfg).2 tendsto_const_nhds⟩



/-- Restricting a constant extension to its original horizon recovers the compact path. -/
theorem restrict_extendToDLoc (T : ℝ≥0) (f : D (T : ℝ) ℝ) :
    DLoc.restrict T (extendToDLoc T f) = f := by
  ext t
  change f ⟨min (t : ℝ) (T : ℝ), _⟩ = f t
  congr 1
  exact Subtype.ext (min_eq_left t.2.2)

/-- Constant extension is measurable in the evaluation sigma algebra. -/
theorem measurable_extendToDLoc (T : ℝ≥0) : Measurable (extendToDLoc T) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (extendToDLoc T)
    (⨆ t, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (BGW.Skorokhod.measurable_eval (E := ℝ)
    ⟨min (t : ℝ) T, le_min t.2 T.2, min_le_right _ _⟩).comap_le

/-- Fixed choice of JumpStopping's covering family, repeats allowed. -/
def localJumpTimeCover (n : ℕ) : DLoc → WithTop ℝ≥0 :=
  (Classical.choose exists_jumpStoppingTimes) n

/-- Ambient measurability of the stopping-time cover, not just filtration measurability. -/
theorem localJumpTimeCover_spec :
    (∀ n, Measurable (localJumpTimeCover n)) ∧
    ∀ (f : DLoc) (t : ℝ≥0), 0 < t → f.1 t ≠ Function.leftLim f.1 t →
      ∃ n, localJumpTimeCover n f = (t : WithTop ℝ≥0) := by
  exact ⟨fun n => (Classical.choose_spec exists_jumpStoppingTimes).1 n |>.measurable',
    (Classical.choose_spec exists_jumpStoppingTimes).2⟩

/-- Clamp finite local times to [0,1]; top is handled before this map. -/
def clampUnitTime (u : ℝ≥0) : unitInterval :=
  ⟨min (u : ℝ) 1, le_min u.2 zero_le_one, min_le_right _ _⟩

/-- Total measurable jump cover for finite-horizon paths. Top becomes zero and
finite times above one clamp to one; these values need not be jumps. -/
def unitJumpTimeCover (n : ℕ) (f : D 1 ℝ) : unitInterval :=
  clampUnitTime ((localJumpTimeCover n (extendToDLoc 1 f)).untopD 0)

private theorem leftLim_extendToDLoc (f : D 1 ℝ) (t : unitInterval) (ht : 0 < t) :
    Function.leftLim (extendToDLoc 1 f).1 ⟨t, t.2.1⟩ = Function.leftLim f t := by
  let κ : ℝ≥0 → unitInterval := clampUnitTime
  have hc : Continuous κ :=
    (continuous_subtype_val.min continuous_const).subtype_mk _
  have he : κ ⟨t, t.2.1⟩ = t := by
    apply Subtype.ext
    exact min_eq_left t.2.2
  have hmap : MapsTo κ (Iio (⟨t, t.2.1⟩ : ℝ≥0)) (Iio t) := by
    intro u hu
    change min (u : ℝ) 1 < (t : ℝ)
    exact (min_le_left _ _).trans_lt hu
  have hlim : Tendsto κ (𝓝[Iio (⟨t, t.2.1⟩ : ℝ≥0)] ⟨t, t.2.1⟩) (𝓝[Iio t] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h := hc.tendsto (⟨t, t.2.1⟩ : ℝ≥0)
      rw [he] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hmap hu
  have ht' : (0 : ℝ≥0) < ⟨t, t.2.1⟩ := ht
  have hne : NeBot (𝓝[Iio (⟨t, t.2.1⟩ : ℝ≥0)] (⟨t, t.2.1⟩ : ℝ≥0)) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht'⟩
  exact tendsto_nhds_unique' hne
    ((extendToDLoc 1 f).2.tendsto_nhdsLT_leftLim (⟨t, t.2.1⟩ : ℝ≥0))
    (((isCadlag f).tendsto_nhdsLT_leftLim t).comp hlim)

/-- Every jump, including a terminal jump, is covered; a jump at zero is impossible
under the subtype left-limit convention. -/
theorem unitJumpTimeCover_spec :
    (∀ n, Measurable (unitJumpTimeCover n)) ∧
    ∀ (f : D 1 ℝ) (t : unitInterval), f t ≠ Function.leftLim f t →
      ∃ n, unitJumpTimeCover n f = t := by
  constructor
  · intro n
    have hc : Continuous clampUnitTime :=
      (continuous_subtype_val.min continuous_const).subtype_mk _
    exact hc.measurable.comp ((localJumpTimeCover_spec.1 n).comp
      (measurable_extendToDLoc 1) |>.untopD 0)
  · intro f t hj
    have ht : 0 < t := by
      by_contra h
      have he : t = 0 := le_antisymm (le_of_not_gt h) (by exact t.2.1)
      subst t
      exact hj (leftLim_eq_of_isBot (fun b : unitInterval => b.2.1)).symm
    have hv : (extendToDLoc 1 f).1 ⟨t, t.2.1⟩ = f t := by
      dsimp [extendToDLoc]
      congr 1
      exact Subtype.ext (min_eq_left t.2.2)
    obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 (extendToDLoc 1 f) ⟨t, t.2.1⟩ ht
      (by rwa [leftLim_extendToDLoc f t ht, hv])
    refine ⟨n, ?_⟩
    change clampUnitTime ((localJumpTimeCover n (extendToDLoc 1 f)).untopD 0) = t
    rw [show localJumpTimeCover n (extendToDLoc 1 f) = _ from hn]
    apply Subtype.ext
    exact min_eq_left t.2.2

private def leftApprox (n : ℕ) (t : unitInterval) : unitInterval :=
  ⟨max 0 ((t : ℝ) - 1 / (n + 1 : ℝ)), le_max_left _ _,
    max_le zero_le_one ((sub_le_self _ (by positivity)).trans t.2.2)⟩

private theorem continuous_leftApprox (n : ℕ) : Continuous (leftApprox n) :=
  (continuous_const.max (continuous_subtype_val.sub continuous_const)).subtype_mk _

private theorem leftApprox_tendsto (t : unitInterval) :
    Tendsto (fun n => leftApprox n t) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  have h := (tendsto_const_nhds (x := (t : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh := (tendsto_const_nhds (x := (0 : ℝ))).max h
  simpa [leftApprox, max_eq_right t.2.1] using hh

private theorem leftApprox_eval_tendsto (f : D 1 ℝ) (t : unitInterval) :
    Tendsto (fun n => f (leftApprox n t)) atTop (𝓝 (Function.leftLim f t)) := by
  by_cases ht : t = 0
  · subst t
    have hz : ∀ n, leftApprox n 0 = 0 := by
      intro n
      apply Subtype.ext
      simp [leftApprox]
      positivity
    rw [leftLim_eq_of_isBot (a := (0 : unitInterval)) (fun b => b.2.1)]
    simp only [hz]
    exact tendsto_const_nhds
  · have hpos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1
      (fun h => ht (Subtype.ext h.symm))
    apply ((isCadlag f).tendsto_nhdsLT_leftLim t).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨leftApprox_tendsto t, Eventually.of_forall fun n => ?_⟩
    change max 0 ((t : ℝ) - 1 / (n + 1 : ℝ)) < (t : ℝ)
    exact max_lt hpos (sub_lt_self _ (by positivity))

/-- Joint left-limit evaluation, including the time-zero convention.
See [CurienKortchemski2014], l. 332. -/
theorem measurable_unitLeftLim :
    Measurable (fun p : D 1 ℝ × unitInterval => Function.leftLim p.1 p.2) := by
  apply measurable_of_tendsto_metrizable
    (fun n => BGW.Skorokhod.measurable_eval₂.comp
      (measurable_fst.prodMk ((continuous_leftApprox n).measurable.comp measurable_snd)))
  exact tendsto_pi_nhds.mpr fun p => leftApprox_eval_tendsto p.1 p.2

end BGW.Skorokhod
