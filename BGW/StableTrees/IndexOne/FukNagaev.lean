/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.FukNagaev
public import BGW.StableTrees.IndexOne.Tail

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative-tail Fuk–Nagaev adapter

This module converts the strict-tail regular-variation interface of an index-one step law into
truncated first- and second-moment bounds, and then applies the generic non-asymptotic
Fuk–Nagaev estimate. The truncated mean is identified with its one-sided cutoff for thresholds
at least one. The annular estimate uses layer cake and a Potter bound with exponent `1/2`.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne

open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.OneLargeJump
open scoped BigOperators ENNReal

noncomputable section

private noncomputable def strictTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  ν.real {z : ℤ | x < (z : ℝ)}

private noncomputable def scaledStrictTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  x * strictTail ν x

private lemma strictTail_antitone (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Antitone (strictTail ν) := by
  intro x y hxy
  exact measureReal_mono (fun z hz => hxy.trans_lt hz) (measure_ne_top ν _)

private lemma strictTail_nonneg (ν : Measure ℤ) (x : ℝ) : 0 ≤ strictTail ν x :=
  measureReal_nonneg

private lemma scaledStrictTail_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {x : ℝ} (hx : 0 < x) : 0 < scaledStrictTail ν x :=
  mul_pos hx (hν.tail_pos x)

private lemma scaledStrictTail_measurable (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Measurable (scaledStrictTail ν) :=
  measurable_id.mul (strictTail_antitone ν).measurable

private lemma scaledStrictTail_mul_self_tendsto {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) :
    Tendsto (fun x : ℝ => x * scaledStrictTail ν x) atTop atTop := by
  have h := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_mul_tendsto_atTop
    (scaledStrictTail_measurable ν)
    (fun x hx => mul_nonneg hx.le (strictTail_nonneg ν x))
    hν.scaledTail_slowlyVarying one_pos
  simpa only [Real.rpow_one, scaledStrictTail, strictTail] using h

private lemma integrable_cutoff (ν : Measure ℤ)
    (hν : IsIndexOneStepLaw ν) (r : ℝ) :
    Integrable (fun z : ℤ => if |(z : ℝ)| ≤ r then (z : ℝ) else 0) ν := by
  apply hν.integrable.norm.mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with z
  split_ifs <;> simp

/-- For `r ≥ 1`, skip-freeness turns the two-sided truncated mean into a one-sided cutoff. -/
private lemma truncMean_eq_oneSided {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {r : ℝ} (hr : 1 ≤ r) :
    truncMean ν r = ∫ z, if (z : ℝ) ≤ r then (z : ℝ) else 0 ∂ν := by
  unfold truncMean
  apply integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree] with z hz
  have hz' : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
  by_cases hz0 : 0 ≤ z
  · rw [abs_of_nonneg (by exact_mod_cast hz0 : (0 : ℝ) ≤ z)]
  · have hzm1 : z = -1 := by omega
    subst z
    norm_num
    simp [show (-1 : ℝ) ≤ r by linarith]
    exact hr

private lemma truncMean_sub_eq_annular {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {a y : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) :
    truncMean ν y - truncMean ν a =
      ∫ z : ℤ, if a < (z : ℝ) ∧ (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν := by
  have hya : 1 ≤ y := ha.trans hay
  rw [truncMean_eq_oneSided hν hya, truncMean_eq_oneSided hν ha]
  have hi (r : ℝ) : Integrable (fun z : ℤ => if (z : ℝ) ≤ r then (z : ℝ) else 0) ν := by
    apply hν.integrable.norm.mono' Measurable.of_discrete.aestronglyMeasurable
    filter_upwards [] with z
    split_ifs <;> simp
  rw [← integral_sub (hi y) (hi a)]
  apply integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree] with z hz
  have hz' : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
  by_cases hza : (z : ℝ) ≤ a
  · have hzy : (z : ℝ) ≤ y := hza.trans hay
    simp [hza, hzy, not_lt.mpr hza]
  · push Not at hza
    by_cases hzy : (z : ℝ) ≤ y
    · simp [hza, hzy]
    · simp [hza, hzy]

private lemma unit_interval_integral {a y z : ℝ} (hay : a ≤ y) :
    (∫ u in a..y, if u < z then (1 : ℝ) else 0) =
      if z ≤ a then 0 else if z ≤ y then z - a else y - a := by
  have h : (fun u : ℝ => if u < z then (1 : ℝ) else 0) =
      (Set.Iio z).indicator (fun _ => (1 : ℝ)) := by
    funext u
    simp [Set.indicator_apply]
  rw [h, intervalIntegral.integral_of_le hay,
    setIntegral_indicator measurableSet_Iio]
  split_ifs with hza hzy
  · have hempty : Set.Ioc a y ∩ Set.Iio z = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hu huz
      exact (not_lt.mpr hza) (hu.1.trans huz)
    rw [hempty]
    simp
  · have hset : Set.Ioc a y ∩ Set.Iio z = Set.Ioo a z := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hau, huy⟩, huz⟩
        exact ⟨hau, huz⟩
      · rintro ⟨hau, huz⟩
        exact ⟨⟨hau, (huz.trans_le hzy).le⟩, huz⟩
    rw [hset, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    simp
  · have hset : Set.Ioc a y ∩ Set.Iio z = Set.Ioc a y := by
      apply Set.inter_eq_left.mpr
      intro u hu
      exact hu.2.trans_lt (lt_of_not_ge hzy)
    rw [hset, ← intervalIntegral.integral_of_le hay]
    simp

private lemma annular_mean_le_layerCake {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a y : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) :
    truncMean ν y - truncMean ν a ≤
      (∫ u in a..y, strictTail ν u) + scaledStrictTail ν a := by
  let f : ℝ → ℤ → ℝ := fun u z => if u < (z : ℝ) then 1 else 0
  let g : ℤ → ℝ := fun z => if a < (z : ℝ) ∧ (z : ℝ) ≤ y then (z : ℝ) else 0
  let A : Set ℤ := {z | a < (z : ℝ)}
  have hfmeas : Measurable (Function.uncurry f) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst (Measurable.of_discrete.comp measurable_snd)
    · exact measurable_const
    · exact measurable_const
  have hfint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc a y)).prod ν) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a y)) := by
      rw [Set.uIoc_of_le hay]
      infer_instance
    apply Integrable.of_bound hfmeas.aestronglyMeasurable 1
    filter_upwards [] with p
    dsimp [Function.uncurry, f]
    split_ifs <;> simp
  have hswap := intervalIntegral_integral_swap hfint
  have hL (u : ℝ) : ∫ z, f u z ∂ν = strictTail ν u := by
    have heq : (fun z : ℤ => f u z) =
        {z : ℤ | u < (z : ℝ)}.indicator (fun _ => (1 : ℝ)) := by
      funext z
      simp [f, Set.indicator_apply]
    rw [heq, integral_indicator_const _ MeasurableSet.of_discrete]
    simp [strictTail]
  have hlhs : (∫ u in a..y, strictTail ν u) = ∫ u in a..y, ∫ z, f u z ∂ν := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact (hL u).symm
  have hinner : Integrable (fun z : ℤ => ∫ u in a..y, f u z) ν := by
    simpa only [Function.uncurry, intervalIntegral.intervalIntegral_eq_integral_uIoc,
      hay, ↓reduceIte, one_smul] using hfint.integral_prod_right
  have hAint : Integrable (A.indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_const _).indicator MeasurableSet.of_discrete
  rw [truncMean_sub_eq_annular hν ha hay]
  change (∫ z, g z ∂ν) ≤ _
  calc
    (∫ z, g z ∂ν) ≤ ∫ z, ((∫ u in a..y, f u z) +
        a * A.indicator (fun _ => (1 : ℝ)) z) ∂ν := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with z
        dsimp [g]
        split_ifs with hz
        · exact (show (0 : ℝ) ≤ z by linarith [hz.1])
        · exact le_rfl
      · exact hinner.add (hAint.const_mul a)
      · filter_upwards [] with z
        rw [unit_interval_integral hay]
        by_cases hza : (z : ℝ) ≤ a
        · simp [g, A, hza, not_lt.mpr hza]
        · push Not at hza
          by_cases hzy : (z : ℝ) ≤ y
          · simp [g, A, hza, hzy, not_le.mpr hza]
          · push Not at hzy
            have ha0 : 0 ≤ a := by linarith
            simp [g, A, hza, not_le_of_gt hza, not_le_of_gt hzy]
            linarith
    _ = (∫ u in a..y, strictTail ν u) + scaledStrictTail ν a := by
      rw [integral_add hinner (hAint.const_mul a), integral_const_mul,
        integral_indicator_const _ MeasurableSet.of_discrete, hlhs, hswap]
      simp [scaledStrictTail, strictTail, A]

private lemma tail_le_potter {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {C R : ℝ}
    (hpot : ∀ x y : ℝ, R ≤ x → x ≤ y →
      C⁻¹ * (y / x) ^ (-(1 / 2 : ℝ)) ≤ scaledStrictTail ν y / scaledStrictTail ν x ∧
      scaledStrictTail ν y / scaledStrictTail ν x ≤ C * (y / x) ^ (1 / 2 : ℝ))
    {a u : ℝ} (ha : R ≤ a) (ha0 : 0 < a) (hau : a ≤ u) :
    strictTail ν u ≤
      C * scaledStrictTail ν a * a ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
  have hu0 : 0 < u := ha0.trans_le hau
  have hSa := scaledStrictTail_pos hν ha0
  have hmul : scaledStrictTail ν u ≤
      (C * (u / a) ^ (1 / 2 : ℝ)) * scaledStrictTail ν a :=
    (div_le_iff₀ hSa).mp (hpot a u ha hau).2
  have hdiv := div_le_div_of_nonneg_right hmul hu0.le
  calc
    strictTail ν u = scaledStrictTail ν u / u := by
      dsimp [scaledStrictTail]
      field_simp [hu0.ne']
    _ ≤ (C * (u / a) ^ (1 / 2 : ℝ)) * scaledStrictTail ν a / u := hdiv
    _ = C * scaledStrictTail ν a * a ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow hu0.le ha0.le]
      have ha_half : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha0 _
      have hu_half : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
      rw [show a ^ (-(1 / 2 : ℝ)) = (a ^ (1 / 2 : ℝ))⁻¹ by
        rw [Real.rpow_neg ha0.le]]
      rw [show u ^ (-(1 / 2 : ℝ)) = (u ^ (1 / 2 : ℝ))⁻¹ by
        rw [Real.rpow_neg hu0.le]]
      field_simp [ha_half.ne', hu_half.ne', hu0.ne']
      rw [← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu0.le]
      norm_num

/-- For `A ≤ a ≤ y`, the difference `truncMean ν y - truncMean ν a` is at most
`C * S a * √(y/a)`, where `S a = a * P(X > a)` is the scaled strict tail at the lower endpoint.
The factor `√(y/a)` is the Potter growth factor on the annulus `[a, y]`. The existential threshold
satisfies `1 ≤ A`, avoiding the junk conventions at `a ≤ 0`.
No local-mass or mean-sign hypothesis is used. -/
theorem IsIndexOneStepLaw.truncMean_sub_le_annular
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ a y : ℝ, A ≤ a → a ≤ y →
      truncMean ν y - truncMean ν a ≤
        C * (a * ν.real {z : ℤ | a < (z : ℝ)}) * Real.sqrt (y / a) := by
  obtain ⟨C, R, hC, hR, hpot⟩ := hν.scaledTail_potter_bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let A := max R 1
  refine ⟨2 * C + 1, A, by positivity, le_max_right _ _, ?_⟩
  intro a y ha hay
  have hRha : R ≤ a := (le_max_left R 1).trans ha
  have ha1 : 1 ≤ a := (le_max_right R 1).trans ha
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hy0 : 0 < y := ha0.trans_le hay
  have htail (u : ℝ) (hu : u ∈ Set.Icc a y) :
      strictTail ν u ≤
        C * scaledStrictTail ν a * a ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) :=
    tail_le_potter hν hpot hRha ha0 hu.1
  have hintT : IntervalIntegrable (strictTail ν) volume a y :=
    (strictTail_antitone ν).intervalIntegrable
  have hintP : IntervalIntegrable (fun u : ℝ =>
      C * scaledStrictTail ν a * a ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) volume a y := by
    apply IntervalIntegrable.const_mul
    exact intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hIntLe : (∫ u in a..y, strictTail ν u) ≤
      ∫ u in a..y, C * scaledStrictTail ν a * a ^ (-(1 / 2 : ℝ)) *
        u ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_mono_on hay hintT hintP htail
  have hpowInt : (∫ u in a..y, u ^ (-(1 / 2 : ℝ))) =
      2 * (y ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)) := by
    rw [integral_rpow]
    · ring_nf
    · exact Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hratio : a ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ) = Real.sqrt (y / a) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hy0.le ha0.le]
    rw [show a ^ (-(1 / 2 : ℝ)) = (a ^ (1 / 2 : ℝ))⁻¹ by
      rw [Real.rpow_neg ha0.le]]
    field_simp [Real.rpow_pos_of_pos ha0 (1 / 2 : ℝ)]
  have hIntEq : (∫ u in a..y, C * scaledStrictTail ν a * a ^ (-(1 / 2 : ℝ)) *
      u ^ (-(1 / 2 : ℝ))) =
      2 * C * scaledStrictTail ν a * (Real.sqrt (y / a) - 1) := by
    rw [intervalIntegral.integral_const_mul, hpowInt]
    have hone : a ^ (-(1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add ha0]
      norm_num
    calc
      C * scaledStrictTail ν a * a ^ (-(1 / 2 : ℝ)) *
          (2 * (y ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ))) =
        2 * C * scaledStrictTail ν a *
          (a ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ) -
            a ^ (-(1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * C * scaledStrictTail ν a * (Real.sqrt (y / a) - 1) := by
        rw [hratio, hone]
  rw [hIntEq] at hIntLe
  have hIntSimple : (∫ u in a..y, strictTail ν u) ≤
      2 * C * scaledStrictTail ν a * Real.sqrt (y / a) := by
    have hnonneg : 0 ≤ 2 * C * scaledStrictTail ν a := by
      exact mul_nonneg (by positivity) (scaledStrictTail_pos hν ha0).le
    nlinarith
  have hsq : 1 ≤ Real.sqrt (y / a) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt ((one_le_div₀ ha0).mpr hay)
  have hS0 : 0 ≤ scaledStrictTail ν a := (scaledStrictTail_pos hν ha0).le
  calc
    truncMean ν y - truncMean ν a ≤
        (∫ u in a..y, strictTail ν u) + scaledStrictTail ν a :=
      annular_mean_le_layerCake hν ha1 hay
    _ ≤ 2 * C * scaledStrictTail ν a * Real.sqrt (y / a) + scaledStrictTail ν a :=
      add_le_add hIntSimple le_rfl
    _ ≤ (2 * C + 1) * scaledStrictTail ν a * Real.sqrt (y / a) := by
      nlinarith [mul_nonneg hS0 (sub_nonneg.mpr hsq)]
    _ = (2 * C + 1) * (a * ν.real {z : ℤ | a < (z : ℝ)}) * Real.sqrt (y / a) := by
      rfl

private lemma shifted_truncSecondMoment_le {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {y : ℝ} (hy : 1 ≤ y) :
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
      2 * BGW.StableTrees.Attraction.truncSecondMoment ν y + 2 := by
  let K : ℤ → ℝ := fun z => if |(z : ℝ)| ≤ y then (z : ℝ) ^ 2 else 0
  have hKint : Integrable K ν := by
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (y ^ 2)
    filter_upwards [] with z
    dsimp [K]
    split_ifs with hz
    · rw [abs_of_nonneg (sq_nonneg _)]
      calc
        (z : ℝ) ^ 2 = |(z : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ y ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by linarith)).2 hz
    · simp only [abs_zero]
      positivity
  have hchange : BGW.StableTrees.Attraction.truncSecondMoment ν y = ∫ z, K z ∂ν := by
    unfold BGW.StableTrees.Attraction.truncSecondMoment
    rw [← integral_indicator MeasurableSet.of_discrete]
    rfl
  rw [hchange]
  calc
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
        ∫ z, (2 * K z + 2) ∂ν := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with z
        split_ifs <;> positivity
      · exact (hKint.const_mul 2).add (integrable_const 2)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree] with z hz
        have hz' : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
        by_cases hzy : (z : ℝ) ≤ y
        · have hzabs : |(z : ℝ)| ≤ y := by
            rw [abs_le]
            constructor <;> linarith [show (-1 : ℝ) ≤ z by exact_mod_cast hz']
          simp [K, hzy, hzabs]
          nlinarith [sq_nonneg ((z : ℝ) - 1)]
        · have hK0 : 0 ≤ K z := by dsimp [K]; split_ifs <;> positivity
          simp [hzy]
          positivity
    _ = 2 * (∫ z, K z ∂ν) + 2 := by
      rw [integral_add (hKint.const_mul 2) (integrable_const 2), integral_const_mul,
        integral_const]
      simp

/-- The shifted truncated second moment is bounded by `D₀ * y * S y`. Its right side has two
factors of `y`, one explicit and one inside `S y`. The cutoff is the non-strict `z ≤ y`, matching
`truncMean` for `y ≥ 1` once skip-free support is used.
The integrand `1_{z ≤ y} (z+1)²` is ν-a.e. bounded, because `skipFree` gives
`ν{z < -1} = 0`, so the Bochner integral is genuine and not the non-integrable junk value `0`.
This shifted one-sided integral is distinct from `Attraction.truncSecondMoment`. -/
theorem IsIndexOneStepLaw.truncSecondMoment_le
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) :
    ∃ D₀ A : ℝ, 0 < D₀ ∧ 1 ≤ A ∧ ∀ y : ℝ, A ≤ y →
      (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
        D₀ * y * (y * ν.real {z : ℤ | y < (z : ℝ)}) := by
  have hT : IsRegVaryAtTop (strictTail ν) (-1) := hν.tail
  have hkar := BGW.Analysis.RegularVariation.MonotoneDensity.karamata_antitone
    (strictTail_nonneg ν) (strictTail_antitone ν) zero_lt_one (by norm_num) hT
  have hev : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧
      (∫ u in (0 : ℝ)..y, u * strictTail ν u) / (y ^ 2 * strictTail ν y) < 2 ∧
      1 ≤ y * scaledStrictTail ν y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hkar.eventually (Iio_mem_nhds (show (1 / (2 - 1) : ℝ) < 2 by norm_num)),
      (scaledStrictTail_mul_self_tendsto hν).eventually_ge_atTop 1] with y hy hkr htop
    exact ⟨hy, by simpa using hkr, htop⟩
  obtain ⟨A, hA⟩ := eventually_atTop.1 hev
  refine ⟨12, A, by norm_num, (hA A le_rfl).1, ?_⟩
  intro y hy
  obtain ⟨hy1, hkr, htop⟩ := hA y hy
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hden : 0 < y ^ 2 * strictTail ν y :=
    mul_pos (sq_pos_of_pos hy0) (hν.tail_pos y)
  have hI : (∫ u in (0 : ℝ)..y, u * strictTail ν u) < 2 * (y ^ 2 * strictTail ν y) :=
    (div_lt_iff₀ hden).mp hkr
  have hlc := BGW.StableTrees.Attraction.MonotoneDensity.layer_cake_trunc ν hν.skipFree hy1
  have hmass : ν.real {(-1 : ℤ)} ≤ 1 := measureReal_le_one
  have htail : 0 ≤ y ^ 2 * strictTail ν y :=
    mul_nonneg (sq_nonneg y) (strictTail_nonneg ν y)
  have hK : BGW.StableTrees.Attraction.truncSecondMoment ν y ≤
      5 * (y * scaledStrictTail ν y) := by
    dsimp [strictTail] at hlc hI htail
    dsimp [scaledStrictTail, strictTail] at htop ⊢
    nlinarith
  calc
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
        2 * BGW.StableTrees.Attraction.truncSecondMoment ν y + 2 :=
      shifted_truncSecondMoment_le hν hy1
    _ ≤ 12 * (y * scaledStrictTail ν y) := by nlinarith
    _ = 12 * y * (y * ν.real {z : ℤ | y < (z : ℝ)}) := by
      simp only [scaledStrictTail, strictTail]
      ring

private lemma truncMean_abs_le_integral_abs {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {y : ℝ} (hy : 1 ≤ y) :
    |truncMean ν y| ≤ ∫ z, |(z : ℝ)| ∂ν := by
  rw [truncMean_eq_oneSided hν hy]
  let f : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then (z : ℝ) else 0
  have hfint : Integrable (fun z => ‖f z‖) ν := by
    apply hν.integrable.norm.mono' Measurable.of_discrete.aestronglyMeasurable
    filter_upwards [] with z
    dsimp [f]
    split_ifs <;> simp
  calc
    |∫ z, f z ∂ν| = ‖∫ z, f z ∂ν‖ := Real.norm_eq_abs _
    _ ≤ ∫ z, ‖f z‖ ∂ν := norm_integral_le_integral_norm f
    _ ≤ ∫ z, |(z : ℝ)| ∂ν := by
      apply integral_mono_ae hfint hν.integrable.norm
      filter_upwards [] with z
      dsimp [f]
      split_ifs <;> simp

private lemma centering_error_le {ν : Measure ℤ}
    {C A : ℝ} (hC : 0 < C)
    (hAnn : ∀ a y : ℝ, A ≤ a → a ≤ y →
      truncMean ν y - truncMean ν a ≤ C * scaledStrictTail ν a * Real.sqrt (y / a))
    (a : ℕ → ℝ) (n : ℕ) (z y : ℝ)
    (hKz : (1 + 16 * (2 * C) ^ 2) * a n ≤ z) (hay : a n ≤ y) (hyz : y ≤ z)
    (haA : A ≤ a n) (ha0 : 0 < a n)
    (hnS : (n : ℝ) * scaledStrictTail ν (a n) ≤ 2 * a n) :
    (n : ℝ) * (truncMean ν y - truncMean ν (a n)) ≤ z / 4 := by
  have hy0 : 0 < y := ha0.trans_le hay
  have hK : 0 < (1 + 16 * (2 * C) ^ 2 : ℝ) := by positivity
  have hz0 : 0 < z := (mul_pos hK ha0).trans_le hKz
  have hsquare : Real.sqrt (y / a n) ≤ Real.sqrt (z / a n) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hyz ha0.le)
  have hnDiffAux : (n : ℝ) * (truncMean ν y - truncMean ν (a n)) ≤
      (2 * a n) * (C * Real.sqrt (z / a n)) := by
    calc
      (n : ℝ) * (truncMean ν y - truncMean ν (a n)) ≤
          (n : ℝ) * (C * scaledStrictTail ν (a n) * Real.sqrt (y / a n)) :=
        mul_le_mul_of_nonneg_left (hAnn (a n) y haA hay) (Nat.cast_nonneg n)
      _ = ((n : ℝ) * scaledStrictTail ν (a n)) * (C * Real.sqrt (y / a n)) := by ring
      _ ≤ (2 * a n) * (C * Real.sqrt (y / a n)) := by
        exact mul_le_mul_of_nonneg_right hnS (by positivity)
      _ ≤ (2 * a n) * (C * Real.sqrt (z / a n)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsquare hC.le) (by positivity)
  have hKa : 64 * C ^ 2 * a n ≤ z := by
    have hK64 : 64 * C ^ 2 ≤ 1 + 16 * (2 * C) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hK64 ha0.le).trans hKz
  have hqrel : a n * Real.sqrt (z / a n) ^ 2 = z := by
    rw [Real.sq_sqrt (div_nonneg hz0.le ha0.le)]
    field_simp [ha0.ne']
  have hUsq : (2 * a n * C * Real.sqrt (z / a n)) ^ 2 ≤ (z / 4) ^ 2 := by
    calc
      (2 * a n * C * Real.sqrt (z / a n)) ^ 2 =
          4 * C ^ 2 * a n * (a n * Real.sqrt (z / a n) ^ 2) := by ring
      _ = 4 * C ^ 2 * a n * z := by rw [hqrel]
      _ ≤ z ^ 2 / 16 := by
        have hmul := mul_le_mul_of_nonneg_right hKa (show 0 ≤ z / 16 by positivity)
        nlinarith
      _ = (z / 4) ^ 2 := by ring
  have hU : 2 * a n * C * Real.sqrt (z / a n) ≤ z / 4 := by
    have hU0 : 0 ≤ 2 * a n * C * Real.sqrt (z / a n) := by positivity
    nlinarith
  have hEq : (2 * a n) * (C * Real.sqrt (z / a n)) =
      2 * a n * C * Real.sqrt (z / a n) := by ring
  rw [hEq] at hnDiffAux
  exact hnDiffAux.trans hU

private lemma trunc_envelope_le {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {D₀ A₂ M Cₚ Rₚ : ℝ}
    (hMoment : ∀ y : ℝ, A₂ ≤ y →
      (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
        D₀ * y * (y * ν.real {z : ℤ | y < (z : ℝ)}))
    (hCₚ : 0 < Cₚ)
    (hPot : ∀ x y : ℝ, Rₚ ≤ x → x ≤ y →
      Cₚ⁻¹ * (y / x) ^ (-(1 / 2 : ℝ)) ≤ scaledStrictTail ν y / scaledStrictTail ν x ∧
      scaledStrictTail ν y / scaledStrictTail ν x ≤ Cₚ * (y / x) ^ (1 / 2 : ℝ))
    {a y : ℝ} (hyA : A₂ ≤ y) (hRpa : Rₚ ≤ a) (ha0 : 0 < a) (ha1 : 1 ≤ a)
    (hMdef : M = ∫ z, |(z : ℝ)| ∂ν) (hay : a ≤ y)
    (hscaled : 2 * Cₚ ≤ a * scaledStrictTail ν a) :
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
      1 + (truncMean ν y + 1) ^ 2 ≤
        (D₀ + (1 + M) ^ 2 + 2) * y * scaledStrictTail ν y := by
  have hy1 : 1 ≤ y := ha1.trans hay
  have hy0 : 0 < y := ha0.trans_le hay
  have hSaa : 0 < scaledStrictTail ν a := scaledStrictTail_pos hν ha0
  have hβabs : |truncMean ν y| ≤ M := by
    rw [hMdef]
    exact truncMean_abs_le_integral_abs hν hy1
  have hβsq : (truncMean ν y + 1) ^ 2 ≤ (1 + M) ^ 2 := by
    have hβlow := neg_le_of_abs_le hβabs
    have hβhigh := le_of_abs_le hβabs
    nlinarith [sq_nonneg (truncMean ν y - M), sq_nonneg (M + 1)]
  have hm := hMoment y hyA
  have hqp : a / y ≤ (y / a) ^ (-(1 / 2 : ℝ)) := by
    have hbase : 1 ≤ y / a := (one_le_div₀ ha0).mpr hay
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase
      (show (-1 : ℝ) ≤ -(1 / 2 : ℝ) by norm_num)
    calc
      a / y = (y / a)⁻¹ := by field_simp [ha0.ne', hy0.ne']
      _ = (y / a) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ (y / a) ^ (-(1 / 2 : ℝ)) := hpow
  have hp := (hPot a y hRpa hay).1
  have hlow : Cₚ⁻¹ * (a / y) ≤ scaledStrictTail ν y / scaledStrictTail ν a :=
    (mul_le_mul_of_nonneg_left hqp (inv_nonneg.mpr hCₚ.le)).trans hp
  have hmul := mul_le_mul_of_nonneg_right hlow (mul_nonneg hy0.le hSaa.le)
  have hEqL : (Cₚ⁻¹ * (a / y)) * (y * scaledStrictTail ν a) =
      Cₚ⁻¹ * (a * scaledStrictTail ν a) := by field_simp [hy0.ne']
  have hEqR : (scaledStrictTail ν y / scaledStrictTail ν a) *
      (y * scaledStrictTail ν a) = y * scaledStrictTail ν y := by field_simp [hSaa.ne']
  rw [hEqL, hEqR] at hmul
  have htwo := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hCₚ.le)
  have htwo' : (2 : ℝ) ≤ Cₚ⁻¹ * (a * scaledStrictTail ν a) := by
    calc
      (2 : ℝ) = Cₚ⁻¹ * (2 * Cₚ) := by field_simp [hCₚ.ne']
      _ ≤ _ := htwo
  have htop : (1 : ℝ) ≤ y * scaledStrictTail ν y := by linarith
  have hq : (1 + M) ^ 2 ≤ (1 + M) ^ 2 * (y * scaledStrictTail ν y) := by
    simpa using mul_le_mul_of_nonneg_left htop (sq_nonneg (1 + M))
  have htwoQ : (1 : ℝ) ≤ 2 * (y * scaledStrictTail ν y) := by linarith
  have hm' : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
      D₀ * (y * scaledStrictTail ν y) := by
    calc
      (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
          D₀ * y * (y * ν.real {z : ℤ | y < (z : ℝ)}) := hm
      _ = D₀ * (y * scaledStrictTail ν y) := by
        dsimp [scaledStrictTail, strictTail]
        ring
  calc
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (truncMean ν y + 1) ^ 2 ≤
        D₀ * (y * scaledStrictTail ν y) + 1 + (1 + M) ^ 2 :=
      add_le_add (add_le_add hm' le_rfl) hβsq
    _ ≤ D₀ * (y * scaledStrictTail ν y) + 2 * (y * scaledStrictTail ν y) +
        (1 + M) ^ 2 * (y * scaledStrictTail ν y) := by linarith
    _ = (D₀ + (1 + M) ^ 2 + 2) * y * scaledStrictTail ν y := by ring

/-- Uniform cumulative-tail Fuk–Nagaev estimate.
The scale premise has the non-strict tail, whereas
the final denominator is `n * y * T y = n * y * P(X > y) = n * S y`. The proof chooses the
constants and threshold described in the module documentation; no subcriticality, local-mass, or
aperiodicity premise is added. `N` is chosen so that `a n > 0` for `n ≥ N`; no positivity of `a n`
is assumed for smaller `n`. -/
theorem IsIndexOneStepLaw.fukNagaev
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ j : ℕ, j ≤ n → ∀ z y : ℝ, K * a n ≤ z → a n ≤ y → y ≤ z →
        (Measure.pi fun _ : Fin j => ν).real
          {x | z ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * truncMean ν (a n) ∧
            ∀ i, (x i : ℝ) ≤ y} ≤
          Real.exp (z / y) *
            (1 + c * z / ((n : ℝ) * y * ν.real {z : ℤ | y < (z : ℝ)})) ^
              (-(z / (2 * y))) := by
  obtain ⟨C, A, hC, hA, hAnn⟩ := hν.truncMean_sub_le_annular
  obtain ⟨D₀, A₂, hD₀, hA₂, hMoment⟩ := hν.truncSecondMoment_le
  obtain ⟨Cₚ, Rₚ, hCₚ, hRₚ, hPot⟩ := hν.scaledTail_potter_bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let M : ℝ := ∫ z, |(z : ℝ)| ∂ν
  let D' : ℝ := D₀ + (1 + M) ^ 2
  let c : ℝ := 3 / (4 * (D' + 2))
  let K : ℝ := 1 + 16 * (2 * C) ^ 2
  have hM : 0 ≤ M := integral_nonneg fun z => abs_nonneg _
  have hD' : 0 < D' := by dsimp [D']; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hat : Tendsto a atTop atTop := hν.tendsto_scale_atTop ha
  have hstrict : Tendsto (fun n : ℕ => (n : ℝ) * strictTail ν (a n)) atTop (𝓝 1) := by
    simpa only [strictTail, div_one, one_mul] using hν.tendsto_rescaled_strictTail ha one_pos
  have htop := (scaledStrictTail_mul_self_tendsto hν).comp hat
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ max (max A A₂) 2 ≤ a n ∧
      (n : ℝ) * strictTail ν (a n) ≤ 2 ∧ Rₚ ≤ a n ∧
      2 * Cₚ ≤ a n * scaledStrictTail ν (a n) := by
    filter_upwards [eventually_ge_atTop 1, hat.eventually_ge_atTop (max (max A A₂) 2),
      hstrict.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      hat.eventually_ge_atTop Rₚ, htop.eventually_ge_atTop (2 * Cₚ)] with
      n hn hna htail hRp hscaled
    exact ⟨hn, hna, by simpa only [Function.comp_apply] using htail.le, hRp,
      by simpa only [Function.comp_apply] using hscaled⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨c, hc, K, hK, N, ?_⟩
  intro n hn j hjn z y hKz hay hyz
  obtain ⟨hn1, hna, htail, hRpa, hscaled⟩ := hN n hn
  have haA : A ≤ a n := (le_max_left A A₂).trans (le_max_left (max A A₂) 2) |>.trans hna
  have haA₂ : A₂ ≤ a n :=
    (le_max_right A A₂).trans (le_max_left (max A A₂) 2) |>.trans hna
  have ha2 : 2 ≤ a n := (le_max_right (max A A₂) 2).trans hna
  have ha0 : 0 < a n := by linarith
  have ha1 : 1 ≤ a n := by linarith
  have hy1 : 1 ≤ y := ha1.trans hay
  have hy0 : 0 < y := ha0.trans_le hay
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have hz0 : 0 < z := (mul_pos hK ha0).trans_le hKz
  have hSya : 0 < scaledStrictTail ν y := scaledStrictTail_pos hν hy0
  have hSaa : 0 < scaledStrictTail ν (a n) := scaledStrictTail_pos hν ha0
  have hdiff0 : 0 ≤ truncMean ν y - truncMean ν (a n) := by
    rw [truncMean_sub_eq_annular hν ha1 hay]
    apply integral_nonneg
    intro z'
    change 0 ≤ if a n < (z' : ℝ) ∧ (z' : ℝ) ≤ y then (z' : ℝ) else 0
    split_ifs with hz'
    · exact (show (0 : ℝ) ≤ z' by linarith [hz'.1, ha0])
    · exact le_rfl
  have hnS : (n : ℝ) * scaledStrictTail ν (a n) ≤ 2 * a n := by
    have hmul := mul_le_mul_of_nonneg_left htail ha0.le
    dsimp [scaledStrictTail]
    calc
      (n : ℝ) * (a n * strictTail ν (a n)) = a n * ((n : ℝ) * strictTail ν (a n)) := by ring
      _ ≤ a n * 2 := hmul
      _ = 2 * a n := by ring
  have hnDiff : (n : ℝ) * (truncMean ν y - truncMean ν (a n)) ≤ z / 4 := by
    apply centering_error_le hC hAnn a n z y (by simpa only [K] using hKz) hay hyz haA ha0 hnS
  let β : ℝ := truncMean ν y
  let s : ℝ := 3 * z / 4
  let B : ℝ := y + 1
  let V : ℝ := (D' + 2) * y * scaledStrictTail ν y
  let r : ℝ := c * z / ((n : ℝ) * y * strictTail ν y)
  let R : ℝ := s * B / ((n : ℝ) * V)
  have hβ : β = ∫ z', if (z' : ℝ) ≤ y then (z' : ℝ) else 0 ∂ν := by
    dsimp [β]
    exact truncMean_eq_oneSided hν hy1
  have hVenv : (∫ z', if (z' : ℝ) ≤ y then ((z' : ℝ) + 1) ^ 2 else 0 ∂ν) +
      1 + (β + 1) ^ 2 ≤ V := by
    dsimp [V, D', β, M]
    exact trunc_envelope_le hν hMoment hCₚ hPot (haA₂.trans hay) hRpa ha0 ha1 rfl hay hscaled
  have hs : 0 < s := by dsimp [s]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hcore := fukNagaev_truncated_le ν hν.skipFree y s V β n j hy1 hs hn1 hjn hV hβ hVenv
  have hjd : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
  have hsubset : {x : Fin j → ℤ |
      z ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * truncMean ν (a n) ∧
      ∀ i, (x i : ℝ) ≤ y} ⊆ {x : Fin j → ℤ |
      s ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * β ∧
      ∀ i, (x i : ℝ) ≤ y} := by
    intro x hx
    refine ⟨?_, hx.2⟩
    have hmul := mul_le_mul_of_nonneg_left hjd hdiff0
    dsimp [s, β]
    linarith [hx.1, hnDiff]
  have hr0 : 0 < r := by
    dsimp [r]
    exact div_pos (mul_pos hc hz0) (mul_pos (mul_pos hn0 hy0) (hν.tail_pos y))
  have hR0 : 0 < R := by dsimp [R, s, B, V]; positivity
  have hB : 0 < B := by dsimp [B]; linarith
  have hRfactor : R = r * (B / y) := by
    have hD2 : D' + 2 ≠ 0 := by positivity
    dsimp [R, r, c, s, V, B, scaledStrictTail, strictTail]
    field_simp [hn0.ne', hy0.ne', (hν.tail_pos y).ne', hD2]
  have hBy : 1 ≤ B / y := by
    dsimp [B]
    exact (one_le_div₀ hy0).mpr (by linarith)
  have hrR : r ≤ R := by
    calc
      r = r * 1 := (mul_one r).symm
      _ ≤ r * (B / y) := mul_le_mul_of_nonneg_left hBy hr0.le
      _ = R := hRfactor.symm
  have hsB_le : s / B ≤ z / y := by
    dsimp [s, B]
    apply (div_le_div_iff₀ (by positivity) hy0).mpr
    calc
      3 * z / 4 * y ≤ z * y :=
        mul_le_mul_of_nonneg_right (show 3 * z / 4 ≤ z by linarith) hy0.le
      _ ≤ z * (y + 1) := mul_le_mul_of_nonneg_left (show y ≤ y + 1 by linarith) hz0.le
  have hexp : Real.exp (s / B) ≤ Real.exp (z / y) := Real.exp_le_exp.mpr hsB_le
  have htwoB : 2 * B ≤ 3 * y := by dsimp [B]; linarith
  have hexponents : -(s / B) ≤ -(z / (2 * y)) := by
    have hlow : z / (2 * y) ≤ s / B := by
      apply (div_le_div_iff₀ (by positivity) hB).mpr
      dsimp [s]
      have hmul := mul_le_mul_of_nonneg_left htwoB hz0.le
      calc
        z * B = z * (2 * B) / 2 := by ring
        _ ≤ z * (3 * y) / 2 := div_le_div_of_nonneg_right hmul (by norm_num)
        _ = 3 * z / 4 * (2 * y) := by ring
    exact neg_le_neg hlow
  have hpow : (1 + R) ^ (-(s / B)) ≤ (1 + r) ^ (-(z / (2 * y))) := by
    calc
      (1 + R) ^ (-(s / B)) ≤ (1 + r) ^ (-(s / B)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right hrR 1)
          (neg_nonpos.mpr (div_nonneg hs.le hB.le))
      _ ≤ (1 + r) ^ (-(z / (2 * y))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexponents
  calc
    (Measure.pi fun _ : Fin j => ν).real
        {x | z ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * truncMean ν (a n) ∧
          ∀ i, (x i : ℝ) ≤ y} ≤
        (Measure.pi fun _ : Fin j => ν).real
          {x | s ≤ (∑ i, (x i : ℝ)) - (j : ℝ) * β ∧ ∀ i, (x i : ℝ) ≤ y} :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ Real.exp (s / (y + 1)) * (1 + s * (y + 1) / ((n : ℝ) * V)) ^ (-(s / (y + 1))) :=
      hcore
    _ = Real.exp (s / B) * (1 + R) ^ (-(s / B)) := by rfl
    _ ≤ Real.exp (z / y) * (1 + r) ^ (-(z / (2 * y))) := by
      exact mul_le_mul hexp hpow (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
    _ = Real.exp (z / y) *
        (1 + c * z / ((n : ℝ) * y * ν.real {z : ℤ | y < (z : ℝ)})) ^ (-(z / (2 * y))) := by
      rfl

end

end BGW.StableTrees.IndexOne
