/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Defs
public import BGW.Analysis.RegularVariation.MonotoneDensity
public import BGW.StableTrees.Attraction.Defs
public import Mathlib.MeasureTheory.Function.Egorov

/-!
# Monotone density theorem

If `f ≥ 0` is antitone on `(0, ∞)` and `U(x) = ∫₀ˣ f` is regularly varying at infinity of index
`ρ`, then `x f(x) / U(x) → ρ`.  (The index `ρ ∈ [0,1)` of the application is not needed.)
Adapted from `BGWLeaves/StableAnalysis/MonotoneDensity.lean` in the formalization
accompanying [Kortchemski2012] (arXiv:1110.2163v4).

The generic regular-variation and Karamata sections now live in
`BGW.Analysis.RegularVariation.MonotoneDensity`; only the layer-cake application remains here.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology ENNReal

namespace BGW.StableTrees.Attraction.MonotoneDensity

open BGW.Analysis.RegularVariation
open BGW.Analysis.RegularVariation.MonotoneDensity

section LayerCake

private theorem phi_integral {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    ∫ u in (0 : ℝ)..x, (if u < z then 2 * u else 0) =
      if z ≤ 0 then 0 else if z ≤ x then z ^ 2 else x ^ 2 := by
  have h : (fun u : ℝ => if u < z then 2 * u else 0) =
      (Iio z).indicator (fun u : ℝ => 2 * u) := by
    funext u; simp [Set.indicator_apply]
  rw [h, intervalIntegral.integral_of_le hx, setIntegral_indicator measurableSet_Iio]
  split_ifs with h1 h2
  · have : Ioc (0 : ℝ) x ∩ Iio z = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      intro hu _; linarith [hu.1]
    rw [this]; simp
  · have : Ioc (0 : ℝ) x ∩ Iio z = Ioo 0 z := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by linarith⟩, c⟩
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · have : Ioc (0 : ℝ) x ∩ Iio z = Ioc 0 x := by
      refine inter_eq_left.mpr (fun u hu => lt_of_le_of_lt hu.2 (by linarith))
    rw [this, ← intervalIntegral.integral_of_le hx]
    rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- Layer-cake identity for the truncated second moment of a law on `ℤ` with `ν {z < -1} = 0`:
`2 ∫₀ˣ u T(u) du = K(x) + x² T(x) - ν{-1}` for `x ≥ 1`. -/
theorem layer_cake_trunc (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hneg : ν {z : ℤ | z < -1} = 0) {x : ℝ} (hx : 1 ≤ x) :
    2 * ∫ u in (0 : ℝ)..x, u * ν.real {z : ℤ | u < (z : ℝ)} =
      truncSecondMoment ν x + x ^ 2 * ν.real {z : ℤ | x < (z : ℝ)} - ν.real {(-1 : ℤ)} := by
  have hx0 : 0 ≤ x := by linarith
  let f : ℝ → ℤ → ℝ := fun u z => if u < (z : ℝ) then 2 * u else 0
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := Measurable.of_discrete
  have hfmeas : Measurable (Function.uncurry f) := by
    have hset : MeasurableSet {p : ℝ × ℤ | p.1 < (p.2 : ℝ)} :=
      measurableSet_lt measurable_fst (hcast.comp measurable_snd)
    exact Measurable.ite hset (measurable_const.mul measurable_fst) measurable_const
  have hint : Integrable (Function.uncurry f) ((volume.restrict (uIoc (0 : ℝ) x)).prod ν) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) x)) := by
      rw [uIoc_of_le hx0]; infer_instance
    refine Integrable.of_bound hfmeas.aestronglyMeasurable (2 * x) ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hfmeas.norm measurable_const)]
    rw [uIoc_of_le hx0]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ (fun u hu => ae_of_all _ (fun z => ?_)))
    simp only [Function.uncurry, f]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    · simp; linarith
  have hswap := intervalIntegral_integral_swap (μ := ν) hint
  have hL : ∀ u : ℝ, ∫ z, f u z ∂ν = 2 * (u * ν.real {z : ℤ | u < (z : ℝ)}) := by
    intro u
    have : (fun z : ℤ => f u z) =
        ({z : ℤ | u < (z : ℝ)}).indicator (fun _ => 2 * u) := by
      funext z; simp [f, Set.indicator_apply]
    show ∫ z, (fun z : ℤ => f u z) z ∂ν = _
    rw [this, integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul]
    ring
  have hlhs : 2 * ∫ u in (0 : ℝ)..x, u * ν.real {z : ℤ | u < (z : ℝ)} =
      ∫ u in (0 : ℝ)..x, ∫ z, f u z ∂ν := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun u _ => (hL u).symm)
  rw [hlhs, hswap]
  have hnull : ∀ᵐ z ∂ν, ¬ z < -1 := by
    rw [ae_iff]; simpa using hneg
  -- identify the inner integral
  set a : ℤ → ℝ := ({z : ℤ | |(z : ℝ)| ≤ x}).indicator (fun z => (z : ℝ) ^ 2) with ha
  set b : ℤ → ℝ := ({z : ℤ | x < (z : ℝ)}).indicator (fun _ => x ^ 2) with hb
  set c : ℤ → ℝ := ({(-1 : ℤ)} : Set ℤ).indicator (fun _ => (1 : ℝ)) with hc
  have hpt : ∀ᵐ z ∂ν, ∫ u in (0 : ℝ)..x, f u z = a z + b z - c z := by
    filter_upwards [hnull] with z hz
    have hz' : (-1 : ℤ) ≤ z := not_lt.mp hz
    have hphi := phi_integral hx0 (z : ℝ)
    simp only [f]
    rw [hphi]
    obtain rfl | rfl | h1 : z = -1 ∨ z = 0 ∨ 1 ≤ z := by omega
    · simp [ha, hb, hc, Set.indicator_apply, hx]
      intro h; linarith
    · simp [ha, hb, hc, Set.indicator_apply]
      intro h; linarith
    · have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast h1
      have hne : ¬ (z = -1) := by omega
      have hza : |(z : ℝ)| = z := abs_of_nonneg (by linarith)
      have hc0 : ¬ ((z : ℝ) ≤ 0) := by linarith
      simp only [hc0, ↓reduceIte]
      by_cases hzx : (z : ℝ) ≤ x
      · simp only [hzx, ↓reduceIte]
        simp [ha, hb, hc, hza, hzx, not_lt.mpr hzx, hne]
      · simp only [hzx, ↓reduceIte]
        push Not at hzx
        simp [ha, hb, hc, hza, hzx, not_le.mpr hzx, hne]
  have hbd : ∀ z : ℤ, ‖a z‖ ≤ x ^ 2 := by
    intro z
    simp only [ha, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (z : ℝ), sq_abs (z : ℝ)]
    · simp; positivity
  have hia : Integrable a ν :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable (x ^ 2) (ae_of_all _ hbd)
  have hib : Integrable b ν := (integrable_const _).indicator MeasurableSet.of_discrete
  have hic : Integrable c ν := (integrable_const _).indicator MeasurableSet.of_discrete
  rw [integral_congr_ae hpt,
    integral_sub (f := fun z => a z + b z) (g := c) (hia.add hib) hic,
    integral_add hia hib]
  have e1 : ∫ z, a z ∂ν = truncSecondMoment ν x := by
    rw [ha, MeasureTheory.integral_indicator MeasurableSet.of_discrete]; rfl
  have e2 : ∫ z, b z ∂ν = x ^ 2 * ν.real {z : ℤ | x < (z : ℝ)} := by
    rw [hb, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
  have e3 : ∫ z, c z ∂ν = ν.real {(-1 : ℤ)} := by
    rw [hc, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
  rw [e1, e2, e3]

/-- **Truncated second moment under a regularly varying tail** (`1 < θ < 2`; in fact the proof
only uses `0 < θ < 2`).  If `ν` is a probability law on `ℤ` with `ν {z < -1} = 0` whose right tail
`T(x) = ν {z > x}` is regularly varying of index `-θ`, then `K(x) ~ θ x² T(x) / (2 - θ)`. -/
theorem truncSecondMoment_div_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hneg : ν {z : ℤ | z < -1} = 0) {θ : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) :
    Tendsto (fun x : ℝ => truncSecondMoment ν x / (x ^ 2 * ν.real {z : ℤ | x < (z : ℝ)}))
      atTop (𝓝 (θ / (2 - θ))) := by
  set T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)} with hTdef
  have hT0 : ∀ x, 0 ≤ T x := fun x => measureReal_nonneg
  have hanti : Antitone T := fun a b hab =>
    measureReal_mono (fun z hz => lt_of_le_of_lt hab hz)
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < T x := by
    have hne : ∀ᶠ x : ℝ in atTop, T x ≠ 0 := by
      have := (hT 1 one_pos).eventually
        (isOpen_ne.mem_nhds (show ((1 : ℝ) ^ (-θ)) ≠ 0 by simp))
      filter_upwards [this] with x hx h0
      apply hx
      simp [h0]
    filter_upwards [hne] with x hx
    exact lt_of_le_of_ne (hT0 x) hx.symm
  have hK := karamata_antitone hT0 hanti (by linarith) hθ2 hT
  have hdiv : Tendsto (fun x : ℝ => x ^ 2 * T x) atTop atTop := by
    have hTmeas : Measurable T := hanti.measurable
    have hL : SlowlyVarying (fun x : ℝ => x ^ θ * T x) := by
      intro a ha
      have h2 := (hT a ha).const_mul (a ^ θ)
      have e : a ^ θ * a ^ (-θ) = 1 := by rw [← Real.rpow_add ha]; simp
      rw [e] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with x hx hTx
      have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx θ
      have hTax : 0 < T (a * x) ∨ T (a * x) = 0 := (hT0 _).lt_or_eq.imp id Eq.symm
      show a ^ θ * (T (a * x) / T x) = ((a * x) ^ θ * T (a * x)) / (x ^ θ * T x)
      rw [Real.mul_rpow ha.le hx.le]
      field_simp
    have hmeas : Measurable (fun x : ℝ => x ^ θ * T x) :=
      (measurable_id.pow_const θ).mul hTmeas
    have h := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_mul_tendsto_atTop hmeas
      (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le θ) (hT0 x)) hL
        (show 0 < 2 - θ by linarith)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_two]
  have hc : Tendsto (fun x : ℝ => ν.real {(-1 : ℤ)} / (x ^ 2 * T x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdiv
  have hlim := (((hK.const_mul 2).sub_const 1).add hc)
  have hval : 2 * (1 / (2 - θ)) - 1 + 0 = θ / (2 - θ) := by
    have : (2 - θ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpos] with x hx hxpos
  have hx0 : 0 < x := by linarith
  have hlc := layer_cake_trunc ν hneg hx
  have hne : x ^ 2 * T x ≠ 0 := by positivity
  have hKx : truncSecondMoment ν x = 2 * (∫ u in (0 : ℝ)..x, u * T u) - x ^ 2 * T x
      + ν.real {(-1 : ℤ)} := by
    have : 2 * ∫ u in (0 : ℝ)..x, u * ν.real {z : ℤ | u < (z : ℝ)} =
      2 * ∫ u in (0 : ℝ)..x, u * T u := rfl
    linarith
  show 2 * ((∫ u in (0 : ℝ)..x, u * T u) / (x ^ 2 * T x))
    - 1 + ν.real {(-1 : ℤ)} / (x ^ 2 * T x) = truncSecondMoment ν x / (x ^ 2 * T x)
  rw [hKx]
  generalize (∫ u in (0 : ℝ)..x, u * T u) = I
  generalize ν.real {(-1 : ℤ)} = c0
  generalize T x = t at hne hxpos ⊢
  have ht : t ≠ 0 := hxpos.ne'
  field_simp

/-- Same statement in the form `K(x) ~ θ x² T(x) / (2 - θ)`. -/
theorem truncSecondMoment_isEquivalent (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hneg : ν {z : ℤ | z < -1} = 0) {θ : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) :
    Asymptotics.IsEquivalent atTop (truncSecondMoment ν)
      (fun x : ℝ => θ / (2 - θ) * (x ^ 2 * ν.real {z : ℤ | x < (z : ℝ)})) := by
  have h := (truncSecondMoment_div_tendsto ν hneg hθ1 hθ2 hT).div_const (θ / (2 - θ))
  have hc : θ / (2 - θ) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  rw [div_self hc] at h
  refine Asymptotics.isEquivalent_of_tendsto_one (h.congr (fun x => ?_))
  simp only [Pi.div_apply]
  rw [div_div, mul_comm]

end LayerCake

end BGW.StableTrees.Attraction.MonotoneDensity
