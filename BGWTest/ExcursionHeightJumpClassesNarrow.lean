/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.ExcursionHeightJumpClasses
import BGW.Skorokhod.ExitPartition
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Order.Interval.Set.Infinite

/-!
# Narrow deterministic and client checks for excursion height classes

The pulse path is zero before `1/4`, one on `[1/4,3/4)`, and zero afterwards. The height rises
linearly to one at `1/4`, is one on `[1/4,3/4]`, and decreases linearly to zero at time one.
Degenerate fixtures distinguish reversed-window, immediate-infimum, and empty-hitting-set
conventions. The final two examples exercise the public stochastic interfaces.
-/

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open BGW.Skorokhod

namespace BGWTest.ExcursionHeightJumpClassesNarrow

open BGW.StableTrees

private noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num⟩

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num⟩

private noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by norm_num⟩

private noncomputable def pulseIncrements (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 2 then -1 else 0

private noncomputable def persistentPulseIncrements (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

/-- A concrete pulse with a positive jump at `1/4` and a return at `3/4`. (F; narrow) -/
private noncomputable def pulsePath : D 1 ℝ :=
  realStepPath 1 4 1 pulseIncrements

/-- A continuous height with nondegenerate plateau exactly `[1/4,3/4]`. (F; narrow) -/
private noncomputable def plateauHeight : C(unitInterval, ℝ) :=
  ⟨fun t => min (4 * (t : ℝ)) (min 1 (4 * (1 - (t : ℝ)))), by fun_prop⟩

private noncomputable def persistentPulsePath : D 1 ℝ :=
  realStepPath 1 4 1 persistentPulseIncrements

private noncomputable def zeroUnitPath : D 1 ℝ :=
  ⟨fun _ => 0, continuous_const.isCadlag⟩

/-- A continuous unit bump vanishing at both pulse-window endpoints. -/
private noncomputable def interiorBump : C(unitInterval, ℝ) :=
  ⟨fun t => 16 * ((t : ℝ) - 1 / 4) * (3 / 4 - (t : ℝ)), by fun_prop⟩

/-- The pulse height with a strict interior excess above its endpoint height. -/
private noncomputable def bumpedPulseHeight : C(unitInterval, ℝ) :=
  ⟨fun t => plateauHeight t + interiorBump t, by fun_prop⟩

/-- The pulse walk with the same continuous interior bump. -/
private noncomputable def bumpedPulsePath : D 1 ℝ :=
  ⟨fun t => pulsePath t + interiorBump t,
    (isCadlag pulsePath).add interiorBump.continuous.isCadlag⟩

/-- An equal-height valley used to reject height-equality-only class membership. -/
private noncomputable def valleyHeight : C(unitInterval, ℝ) :=
  ⟨fun t => -interiorBump t, by fun_prop⟩

private theorem quarter_lt_half : quarter < half := by
  change (1 / 4 : ℝ) < 1 / 2
  norm_num

private theorem half_lt_threeQuarters : half < threeQuarters := by
  change (1 / 2 : ℝ) < 3 / 4
  norm_num

private theorem quarter_lt_threeQuarters : quarter < threeQuarters :=
  quarter_lt_half.trans half_lt_threeQuarters

private theorem partialSum_pulse_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    BGW.Probability.RealWalk.partialSum pulseIncrements n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [BGW.Probability.RealWalk.partialSum_add]
  have hb : BGW.Probability.RealWalk.blockSum pulseIncrements 3 k = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [pulseIncrements, ite_eq_right (by omega : 3 + i ≠ 0),
      ite_eq_right (by omega : 3 + i ≠ 2)]
  rw [hb]
  norm_num [BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ, pulseIncrements]

private theorem partialSum_pulse (n : ℕ) :
    BGW.Probability.RealWalk.partialSum pulseIncrements n =
      if n = 0 then 0 else if n < 3 then 1 else 0 := by
  by_cases h0 : n = 0
  · subst n
    norm_num [BGW.Probability.RealWalk.partialSum]
  by_cases h3 : n < 3
  · rw [ite_eq_right h0, ite_eq_left h3]
    have hn : n = 1 ∨ n = 2 := by omega
    rcases hn with rfl | rfl <;>
      norm_num [BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ, pulseIncrements]
  · rw [ite_eq_right h0, ite_eq_right h3]
    exact partialSum_pulse_of_three_le (le_of_not_gt h3)

private theorem pulse_apply_of_floor (t : unitInterval) :
    pulsePath t = if ⌊4 * (t : ℝ)⌋₊ = 0 then 0 else if ⌊4 * (t : ℝ)⌋₊ < 3 then 1 else 0 := by
  rw [pulsePath, realStepPath_apply, partialSum_pulse]
  norm_num

private theorem pulse_eq_zero_of_lt_quarter {t : unitInterval} (ht : t < quarter) :
    pulsePath t = 0 := by
  have ht' : (t : ℝ) < 1 / 4 := ht
  have hf : ⌊4 * (t : ℝ)⌋₊ < 1 := by
    apply (Nat.floor_lt (mul_nonneg (by norm_num) t.2.1)).mpr
    norm_num at ht' ⊢
    linarith
  rw [pulse_apply_of_floor, ite_eq_left (by omega)]

private theorem pulse_eq_one_of_mem {t : unitInterval}
    (hta : quarter ≤ t) (htb : t < threeQuarters) : pulsePath t = 1 := by
  have hnonneg : 0 ≤ 4 * (t : ℝ) := mul_nonneg (by norm_num) t.2.1
  have hlow : 1 ≤ ⌊4 * (t : ℝ)⌋₊ := by
    apply Nat.le_floor
    change (1 / 4 : ℝ) ≤ (t : ℝ) at hta
    norm_num at hta ⊢
    linarith
  have hhigh : ⌊4 * (t : ℝ)⌋₊ < 3 := by
    apply (Nat.floor_lt hnonneg).mpr
    change (t : ℝ) < 3 / 4 at htb
    norm_num at htb ⊢
    linarith
  rw [pulse_apply_of_floor, ite_eq_right (by omega), ite_eq_left hhigh]

private theorem pulse_eq_zero_of_threeQuarters_le {t : unitInterval}
    (ht : threeQuarters ≤ t) : pulsePath t = 0 := by
  have hf : 3 ≤ ⌊4 * (t : ℝ)⌋₊ := by
    apply Nat.le_floor
    change (3 / 4 : ℝ) ≤ (t : ℝ) at ht
    norm_num at ht ⊢
    linarith
  rw [pulse_apply_of_floor, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem leftLim_pulse {t : unitInterval} (ht : 0 < t) :
    Function.leftLim pulsePath t =
      BGW.Probability.RealWalk.partialSum pulseIncrements
        (⌈4 * (t : ℝ)⌉ - 1).toNat := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto (h := hne)
  have hm : Tendsto (fun s : unitInterval => 4 * (s : ℝ)) (𝓝[<] t)
      (𝓝[<] (4 * (t : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (by norm_num)
  have hf := (tendsto_floor_left_pure_ceil_sub_one (4 * (t : ℝ))).comp hm
  have hlim := (tendsto_pure_nhds (fun z : ℤ =>
    BGW.Probability.RealWalk.partialSum pulseIncrements z.toNat)
      (⌈4 * (t : ℝ)⌉ - 1)).comp hf
  have heq : (pulsePath : unitInterval → ℝ) = fun s : unitInterval =>
      BGW.Probability.RealWalk.partialSum pulseIncrements ⌊4 * (s : ℝ)⌋₊ := by
    funext s
    change realStepPath 1 4 1 pulseIncrements s =
      BGW.Probability.RealWalk.partialSum pulseIncrements ⌊4 * (s : ℝ)⌋₊
    simpa only [div_one, Nat.cast_ofNat] using
      realStepPath_apply (T := 1) (n := 4) (b := 1) (ω := pulseIncrements) s
  rw [heq]
  simpa only [Function.comp_def, Int.floor_toNat] using hlim

private theorem leftLim_pulse_quarter : Function.leftLim pulsePath quarter = 0 := by
  rw [leftLim_pulse (by change (0 : ℝ) < 1 / 4; norm_num)]
  norm_num [BGW.Probability.RealWalk.partialSum, quarter]

private theorem leftLim_pulse_half : Function.leftLim pulsePath half = 1 := by
  rw [leftLim_pulse (by change (0 : ℝ) < 1 / 2; norm_num)]
  norm_num [BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ, pulseIncrements, half]

private theorem pulse_jump_quarter : pathJump pulsePath quarter = 1 := by
  rw [pathJump, leftLim_pulse_quarter, pulse_eq_one_of_mem le_rfl quarter_lt_threeQuarters,
    sub_zero]


private theorem partialSum_persistentPulse (n : ℕ) :
    BGW.Probability.RealWalk.partialSum persistentPulseIncrements n =
      if n = 0 then 0 else 1 := by
  classical
  by_cases hn : n = 0
  · subst n
    rfl
  · rw [ite_eq_right hn]
    rw [BGW.Probability.RealWalk.partialSum, Finset.sum_eq_single 0]
    · simp [persistentPulseIncrements]
    · intro b _ hb
      simp [persistentPulseIncrements, hb]
    · simp [Finset.mem_range, Nat.pos_of_ne_zero hn]

private theorem persistentPulse_apply_of_floor (t : unitInterval) :
    persistentPulsePath t = if ⌊4 * (t : ℝ)⌋₊ = 0 then 0 else 1 := by
  rw [persistentPulsePath, realStepPath_apply, partialSum_persistentPulse]
  norm_num

private theorem persistentPulse_eq_one_of_quarter_lt {t : unitInterval}
    (ht : quarter < t) : persistentPulsePath t = 1 := by
  have hnonneg : 0 ≤ 4 * (t : ℝ) := mul_nonneg (by norm_num) t.2.1
  have hlow : 1 ≤ ⌊4 * (t : ℝ)⌋₊ := by
    apply Nat.le_floor
    change (1 / 4 : ℝ) < (t : ℝ) at ht
    norm_num at ht ⊢
    linarith
  rw [persistentPulse_apply_of_floor, ite_eq_right (by omega)]

private theorem leftLim_persistentPulse {t : unitInterval} (ht : 0 < t) :
    Function.leftLim persistentPulsePath t =
      BGW.Probability.RealWalk.partialSum persistentPulseIncrements
        (⌈4 * (t : ℝ)⌉ - 1).toNat := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto (h := hne)
  have hm : Tendsto (fun s : unitInterval => 4 * (s : ℝ)) (𝓝[<] t)
      (𝓝[<] (4 * (t : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (by norm_num)
  have hf := (tendsto_floor_left_pure_ceil_sub_one (4 * (t : ℝ))).comp hm
  have hlim := (tendsto_pure_nhds (fun z : ℤ =>
    BGW.Probability.RealWalk.partialSum persistentPulseIncrements z.toNat)
      (⌈4 * (t : ℝ)⌉ - 1)).comp hf
  have heq : (persistentPulsePath : unitInterval → ℝ) = fun s : unitInterval =>
      BGW.Probability.RealWalk.partialSum persistentPulseIncrements ⌊4 * (s : ℝ)⌋₊ := by
    funext s
    change realStepPath 1 4 1 persistentPulseIncrements s =
      BGW.Probability.RealWalk.partialSum persistentPulseIncrements ⌊4 * (s : ℝ)⌋₊
    simpa only [div_one, Nat.cast_ofNat] using
      realStepPath_apply (T := 1) (n := 4) (b := 1) (ω := persistentPulseIncrements) s
  rw [heq]
  simpa only [Function.comp_def, Int.floor_toNat] using hlim

private theorem leftLim_persistentPulse_quarter :
    Function.leftLim persistentPulsePath quarter = 0 := by
  rw [leftLim_persistentPulse (by change (0 : ℝ) < 1 / 4; norm_num)]
  norm_num [BGW.Probability.RealWalk.partialSum, quarter]

private theorem plateau_eq_one_iff (t : unitInterval) :
    plateauHeight t = 1 ↔ t ∈ Set.Icc quarter threeQuarters := by
  change min (4 * (t : ℝ)) (min 1 (4 * (1 - (t : ℝ)))) = 1 ↔
    (1 / 4 : ℝ) ≤ t ∧ (t : ℝ) ≤ 3 / 4
  constructor
  · intro h
    have h1 : 1 ≤ 4 * (t : ℝ) := by
      calc
        1 = min (4 * (t : ℝ)) (min 1 (4 * (1 - (t : ℝ)))) := h.symm
        _ ≤ 4 * (t : ℝ) := min_le_left _ _
    have h2 : 1 ≤ 4 * (1 - (t : ℝ)) := by
      calc
        1 = min (4 * (t : ℝ)) (min 1 (4 * (1 - (t : ℝ)))) := h.symm
        _ ≤ min 1 (4 * (1 - (t : ℝ))) := min_le_right _ _
        _ ≤ 4 * (1 - (t : ℝ)) := min_le_right _ _
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ 4 * (1 - (t : ℝ))),
      min_eq_right (by linarith : (1 : ℝ) ≤ 4 * (t : ℝ))]

private theorem plateau_nonneg (t : unitInterval) : 0 ≤ plateauHeight t := by
  change 0 ≤ min (4 * (t : ℝ)) (min 1 (4 * (1 - (t : ℝ))))
  exact le_min (mul_nonneg (by norm_num) t.2.1)
    (le_min (by norm_num) (mul_nonneg (by norm_num) (sub_nonneg.mpr t.2.2)))

private theorem plateau_le_one (t : unitInterval) : plateauHeight t ≤ 1 := by
  exact (min_le_right _ _).trans (min_le_left _ _)

private theorem plateau_lt_one_of_not_mem {t : unitInterval}
    (ht : t ∉ Set.Icc quarter threeQuarters) : plateauHeight t < 1 := by
  exact lt_of_le_of_ne (plateau_le_one t) (fun h => ht ((plateau_eq_one_iff t).mp h))

private theorem pulse_windowInf {r : unitInterval} (hr : r ∈ Set.Icc quarter threeQuarters) :
    unitWindowInf pulsePath quarter r = pulsePath r := by
  by_cases hrt : r < threeQuarters
  · rw [pulse_eq_one_of_mem hr.1 hrt]
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨quarter, ⟨?_, ?_⟩, pulse_eq_one_of_mem le_rfl quarter_lt_threeQuarters⟩
      · exact le_rfl
      · exact hr.1
    · rintro x ⟨u, hu, rfl⟩
      have huq : quarter ≤ u := hu.1
      have hur : u ≤ r := hu.2
      rw [pulse_eq_one_of_mem huq (hur.trans_lt hrt)]
  · have hre : r = threeQuarters := le_antisymm hr.2 (le_of_not_gt hrt)
    subst r
    rw [pulse_eq_zero_of_threeQuarters_le le_rfl]
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨threeQuarters, ⟨quarter_lt_threeQuarters.le, le_rfl⟩,
        pulse_eq_zero_of_threeQuarters_le le_rfl⟩
    · rintro x ⟨u, hu, rfl⟩
      rcases lt_or_ge u threeQuarters with hut | hut
      · rw [pulse_eq_one_of_mem hu.1 hut]
        norm_num
      · rw [pulse_eq_zero_of_threeQuarters_le hut]

private theorem pulse_zero_return_set :
    Subtype.val '' {u : unitInterval | (0 : unitInterval) < u ∧
      zeroUnitPath u ≤ Function.leftLim zeroUnitPath 0} = Set.Ioc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu, _⟩, rfl⟩
    exact ⟨hu, u.2.2⟩
  · intro hx
    refine ⟨⟨x, (show (0 : ℝ) ≤ x from le_trans (by norm_num) hx.1.le), hx.2⟩,
      ⟨hx.1, ?_⟩, rfl⟩
    rw [leftLim_eq_of_isBot (fun b : unitInterval => b.2.1)]
    rfl

private theorem pulse_half_return_set :
    Subtype.val '' {u : unitInterval | half < u ∧
      pulsePath u ≤ Function.leftLim pulsePath half} = Set.Ioc (half : ℝ) 1 := by
  rw [leftLim_pulse_half]
  ext x
  constructor
  · rintro ⟨u, ⟨hu, _⟩, rfl⟩
    exact ⟨hu, u.2.2⟩
  · intro hx
    let u : unitInterval := ⟨x, le_trans half.2.1 hx.1.le, hx.2⟩
    have hu : half < u := hx.1
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rcases lt_or_ge u threeQuarters with hut | hut
    · rw [pulse_eq_one_of_mem (le_of_lt (quarter_lt_half.trans hu)) hut]
    · rw [pulse_eq_zero_of_threeQuarters_le hut]
      norm_num

private theorem no_immediate_return {Z : D 1 ℝ} {s : unitInterval}
    (hset : Subtype.val '' {u : unitInterval | s < u ∧
      Z u ≤ Function.leftLim Z s} = Set.Ioc (s : ℝ) 1) (hs : (s : ℝ) < 1) :
    ¬ ∃ b : unitInterval, IsUnitFirstReturn Z s b := by
  rintro ⟨b, hsb, hb⟩
  rw [hset, csInf_Ioc hs] at hb
  have hbs : b = s := Subtype.ext hb
  subst b
  exact lt_irrefl _ hsb

/-- The pulse realizes a positive jump, its prescribed first return, and an interval height
class, rather than a finite or diagonal class. (F; narrow) -/
private theorem pulse_jump_return_class :
    pathJump pulsePath quarter = 1 ∧
      IsUnitFirstReturn pulsePath quarter threeQuarters ∧
        excursionHeightClass plateauHeight quarter = Set.Icc quarter threeQuarters := by
  refine ⟨pulse_jump_quarter, ⟨quarter_lt_threeQuarters, ?_⟩, ?_⟩
  · have hleast : IsLeast (Subtype.val '' {u : unitInterval | quarter < u ∧
        pulsePath u ≤ Function.leftLim pulsePath quarter}) (threeQuarters : ℝ) := by
      constructor
      · refine ⟨threeQuarters, ⟨quarter_lt_threeQuarters, ?_⟩, rfl⟩
        rw [leftLim_pulse_quarter, pulse_eq_zero_of_threeQuarters_le le_rfl]
      · rintro x ⟨u, ⟨hau, hu⟩, rfl⟩
        change (3 / 4 : ℝ) ≤ u
        by_contra h
        have hut : u < threeQuarters := lt_of_not_ge h
        rw [leftLim_pulse_quarter, pulse_eq_one_of_mem hau.le hut] at hu
        norm_num at hu
    exact hleast.csInf_eq.symm
  · ext t
    change (plateauHeight t = plateauHeight quarter ∧
      ∀ r ∈ Set.uIcc quarter t, plateauHeight quarter ≤ plateauHeight r) ↔
        t ∈ Set.Icc quarter threeQuarters
    have hHq : plateauHeight quarter = 1 := (plateau_eq_one_iff quarter).mpr
      ⟨le_rfl, quarter_lt_threeQuarters.le⟩
    constructor
    · rintro ⟨ht, _⟩
      exact (plateau_eq_one_iff t).mp (ht.trans hHq)
    · intro ht
      have hHt : plateauHeight t = 1 := (plateau_eq_one_iff t).mpr ht
      refine ⟨hHt.trans hHq.symm, ?_⟩
      intro r hr
      rw [hHq]
      apply le_of_eq
      rw [Set.uIcc_of_le ht.1] at hr
      exact ((plateau_eq_one_iff r).mpr ⟨hr.1, hr.2.trans ht.2⟩).symm

/-- The pulse class is infinite and contains three distinct times and a positive jump. (F;
narrow) -/
private theorem pulse_class_infinite_three_times_jump :
    Set.Infinite (excursionHeightClass plateauHeight quarter) ∧
      half ∈ excursionHeightClass plateauHeight quarter ∧
      threeQuarters ∈ excursionHeightClass plateauHeight quarter ∧
      quarter ∈ excursionHeightClass plateauHeight quarter ∧
      half ≠ quarter ∧ threeQuarters ≠ quarter ∧ half ≠ threeQuarters ∧
        0 < pathJump pulsePath quarter := by
  rw [pulse_jump_return_class.2.2]
  exact ⟨Set.Icc_infinite quarter_lt_threeQuarters,
    ⟨quarter_lt_half.le, half_lt_threeQuarters.le⟩,
    ⟨quarter_lt_threeQuarters.le, le_rfl⟩, ⟨le_rfl, quarter_lt_threeQuarters.le⟩,
    ne_of_gt quarter_lt_half, ne_of_gt quarter_lt_threeQuarters,
    ne_of_lt half_lt_threeQuarters, by rw [pulse_jump_quarter]; norm_num⟩

/-- The concrete jump satisfies the full record characterization and both exterior-drop
clauses; in particular the right-drop test is not vacuous since `3/4 < 1`. (F; narrow) -/
private theorem pulse_records_and_drops :
    plateauHeight quarter = 1 ∧
      (∀ r ∈ Set.Icc quarter threeQuarters,
        plateauHeight quarter ≤ plateauHeight r ∧
          (plateauHeight r = plateauHeight quarter ↔
            pulsePath r = unitWindowInf pulsePath quarter r)) ∧
      (∀ l < quarter, ∃ v ∈ Set.Icc l quarter, plateauHeight v < plateauHeight quarter) ∧
      (∀ r > threeQuarters,
        ∃ v ∈ Set.Icc threeQuarters r, plateauHeight v < plateauHeight quarter) := by
  have hHq : plateauHeight quarter = 1 := (plateau_eq_one_iff quarter).mpr
    ⟨le_rfl, quarter_lt_threeQuarters.le⟩
  refine ⟨hHq, ?_, ?_, ?_⟩
  · intro r hr
    have hHr : plateauHeight r = 1 := (plateau_eq_one_iff r).mpr hr
    rw [hHq, hHr, pulse_windowInf hr]
    exact ⟨le_rfl, by simp⟩
  · intro l hl
    refine ⟨l, ⟨le_rfl, hl.le⟩, plateau_lt_one_of_not_mem ?_ |>.trans_eq hHq.symm⟩
    intro hmem
    exact (not_lt_of_ge hmem.1) hl
  · intro r hr
    refine ⟨r, ⟨hr.le, le_rfl⟩, plateau_lt_one_of_not_mem ?_ |>.trans_eq hHq.symm⟩
    intro hmem
    exact (not_lt_of_ge hmem.2) hr

private theorem empty_window_zero_return_and_zero_class :
    unitWindowInf zeroUnitPath 2 1 = 0 ∧
      (¬ ∃ b : unitInterval, IsUnitFirstReturn zeroUnitPath 0 b) ∧
      (¬ ∃ b : unitInterval, IsUnitFirstReturn pulsePath half b) ∧
      (¬ ∃ b : unitInterval, IsUnitFirstReturn zeroUnitPath 1 b) ∧
        excursionHeightClass (0 : C(unitInterval, ℝ)) 0 = Set.univ := by
  refine ⟨?_, no_immediate_return pulse_zero_return_set (by norm_num),
    no_immediate_return pulse_half_return_set (by change (1 / 2 : ℝ) < 1; norm_num), ?_, ?_⟩
  · have he : {t : unitInterval | (t : ℝ) ∈ Set.Icc (2 : ℝ) 1} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro ht
      linarith [t.2.2]
    rw [unitWindowInf, he, Set.image_empty, Real.sInf_empty]
  · rintro ⟨b, hb, _⟩
    exact (not_lt_of_ge b.2.2) hb
  · ext t
    simp [excursionHeightClass]


/-- Reversing the pulse window changes its nonempty infimum `1` to the empty-infimum value `0`. -/
private theorem pulse_reversed_window :
    unitWindowInf pulsePath (half : ℝ) (quarter : ℝ) = 0 ∧
      unitWindowInf pulsePath (quarter : ℝ) (half : ℝ) = 1 := by
  constructor
  · have he : {t : unitInterval | (t : ℝ) ∈ Set.Icc (half : ℝ) (quarter : ℝ)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro ht
      change (1 / 2 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 4 at ht
      linarith only [ht.1, ht.2]
    rw [unitWindowInf, he, Set.image_empty, Real.sInf_empty]
  · rw [pulse_windowInf ⟨quarter_lt_half.le, half_lt_threeQuarters.le⟩,
      pulse_eq_one_of_mem quarter_lt_half.le half_lt_threeQuarters]

/-- The persistent pulse has no first return after its upward jump: its hitting set is empty. -/
private theorem persistentPulse_no_return :
    ¬ ∃ b : unitInterval, IsUnitFirstReturn persistentPulsePath quarter b := by
  have he : Subtype.val '' {u : unitInterval | quarter < u ∧
      persistentPulsePath u ≤ Function.leftLim persistentPulsePath quarter} = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, ⟨hu, hvalue⟩, rfl⟩
    rw [leftLim_persistentPulse_quarter, persistentPulse_eq_one_of_quarter_lt hu] at hvalue
    norm_num at hvalue
  rintro ⟨b, hqb, hb⟩
  rw [he, Real.sInf_empty] at hb
  change (1 / 4 : ℝ) < (b : ℝ) at hqb
  rw [hb] at hqb
  norm_num at hqb

/-- The interior bump gives strict height and walk excess over their initial endpoint and running
infimum respectively, so the record test cannot be replaced by height equality. -/
private theorem bumpedPulse_strict_excess :
    plateauHeight quarter < bumpedPulseHeight half ∧
      unitWindowInf bumpedPulsePath (quarter : ℝ) (half : ℝ) < bumpedPulsePath half := by
  have hHq : plateauHeight quarter = 1 := (plateau_eq_one_iff quarter).mpr
    ⟨le_rfl, quarter_lt_threeQuarters.le⟩
  have hHh : plateauHeight half = 1 := (plateau_eq_one_iff half).mpr
    ⟨quarter_lt_half.le, half_lt_threeQuarters.le⟩
  have hbq : interiorBump quarter = 0 := by
    norm_num [interiorBump, quarter]
  have hbh : interiorBump half = 1 := by
    norm_num [interiorBump, half]
  have hZq : bumpedPulsePath quarter = 1 := by
    change pulsePath quarter + interiorBump quarter = 1
    rw [pulse_eq_one_of_mem le_rfl quarter_lt_threeQuarters, hbq, add_zero]
  have hZh : bumpedPulsePath half = 2 := by
    change pulsePath half + interiorBump half = 2
    rw [pulse_eq_one_of_mem quarter_lt_half.le half_lt_threeQuarters, hbh]
    norm_num
  constructor
  · change plateauHeight quarter < plateauHeight half + interiorBump half
    rw [hHq, hHh, hbh]
    norm_num
  · have hle : unitWindowInf bumpedPulsePath (quarter : ℝ) (half : ℝ) ≤
        bumpedPulsePath quarter := by
      apply csInf_le ((isBounded_range bumpedPulsePath).bddBelow.mono
        (Set.image_subset_range _ _))
      exact ⟨quarter, ⟨le_rfl, quarter_lt_half.le⟩, rfl⟩
    rw [hZq] at hle
    rw [hZh]
    linarith

/-- Equal endpoint heights do not suffice for class membership when the intervening height is
strictly smaller. -/
private theorem valleyHeight_equal_endpoints_not_mem :
    valleyHeight threeQuarters = valleyHeight quarter ∧
      valleyHeight half < valleyHeight quarter ∧
      threeQuarters ∉ excursionHeightClass valleyHeight quarter := by
  have hvq : valleyHeight quarter = 0 := by
    norm_num [valleyHeight, interiorBump, quarter]
  have hvh : valleyHeight half = -1 := by
    norm_num [valleyHeight, interiorBump, half]
  have hv3 : valleyHeight threeQuarters = 0 := by
    norm_num [valleyHeight, interiorBump, threeQuarters]
  refine ⟨hv3.trans hvq.symm, hvh.trans_lt (by rw [hvq]; norm_num), ?_⟩
  intro hmem
  have hhalf : half ∈ Set.uIcc quarter threeQuarters := by
    rw [Set.uIcc_of_le quarter_lt_threeQuarters.le]
    exact ⟨quarter_lt_half.le, half_lt_threeQuarters.le⟩
  have hge := hmem.2 half hhalf
  rw [hvq, hvh] at hge
  norm_num at hge

/-- Host client at `θ = 3/2`, `u = 1`, and `n = 0`: finiteness discharges the guard and the same
stopped event provides exploration restart, continuous-height support, and the top atom. -/
example :
    let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f 1 (0 + 1)
    ∀ᵐ f ∂(stableLocalLaw (3 / 2) : Measure DLoc),
      S f < ⊤ →
        (∀ r : ℝ≥0,
          exploration (3 / 2) f ((S f).toNNReal + r) =
            concatAbove
              (eraseMass (ENNReal.ofReal (-(futureInf (DLoc.shiftAt S f) r 0)))
                (exploration (3 / 2) f (S f).toNNReal))
              (exploration (3 / 2) (DLoc.shiftAt S f) r)) ∧
        (∀ r : ℝ≥0,
          (topHeight (exploration (3 / 2) f ((S f).toNNReal + r)) : ℝ) =
            heightLoc (3 / 2) f ((S f).toNNReal + r)) ∧
        exploration (3 / 2) f (S f).toNNReal
            {(heightLoc (3 / 2) f (S f).toNNReal).toNNReal} =
          ENNReal.ofReal (physicalJumpSize f (S f).toNNReal) := by
  filter_upwards [ae_largeJumpTime_exploration_restart
      (θ := 3 / 2) (by norm_num) (u := 1) (by norm_num) 0,
    ae_largeJumpTime_lt_top (θ := 3 / 2) (u := 1) (by norm_num) (by norm_num) 1] with
      f hrestart hfinite
  intro _
  exact hrestart hfinite

/-- Client carrier check at `θ = 3/2`: the same event and the same `b` include first return,
infinitude, the record equivalence, and both exterior drops. -/
example : ∀ᵐ p : D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) ∂(excLaw (3 / 2)).toMeasure,
    (∀ u : unitInterval,
      (∃ s ∈ excursionHeightClass p.2 u,
        ∃ t ∈ excursionHeightClass p.2 u, s ≠ t ∧ s ≠ u ∧ t ≠ u) →
        ∃ a ∈ excursionHeightClass p.2 u, 0 < pathJump p.1 a) ∧
      ∀ a : unitInterval, 0 < pathJump p.1 a →
        ∃ b : unitInterval,
          IsUnitFirstReturn p.1 a b ∧
            Set.Infinite (excursionHeightClass p.2 a) ∧
            (∀ r ∈ Set.Icc a b, p.2 a ≤ p.2 r ∧
              (p.2 r = p.2 a ↔ p.1 r = unitWindowInf p.1 a r)) ∧
            (∀ l < a, ∃ v ∈ Set.Icc l a, p.2 v < p.2 a) ∧
            (∀ r > b, ∃ v ∈ Set.Icc b r, p.2 v < p.2 a) := by
  filter_upwards [ae_excursionHeight_jumpClasses (θ := 3 / 2) (by norm_num)] with p hp
  exact ⟨hp.1, fun a ha => hp.2 a ha⟩

end BGWTest.ExcursionHeightJumpClassesNarrow
