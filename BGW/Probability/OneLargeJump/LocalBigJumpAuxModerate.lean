/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Analysis.RegularVariation.MonotoneDensity
import BGW.Probability.OneLargeJump.FukNagaev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.Union

/-!
# Truncated moments for local large deviations

The positive-tail layer-cake argument gives the truncated variance at the scale of the right
tail when the index is strictly below two. The proof is adapted from the integer-walk
truncated-moment calculation in the stable-attraction development.
-/

namespace BGW.Probability.OneLargeJump

open Filter MeasureTheory Set intervalIntegral
open scoped Topology ENNReal
open BGW.Analysis.RegularVariation
open BGW.Analysis.RegularVariation.MonotoneDensity

noncomputable section

private def truncSecondMoment (ν : Measure ℤ) (x : ℝ) : ℝ :=
  ∫ z in {z : ℤ | |(z : ℝ)| ≤ x}, (z : ℝ) ^ 2 ∂ν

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
private theorem layer_cake_trunc (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hneg : ν {z : ℤ | z < -1} = 0) {x : ℝ} (hx : 1 ≤ x) :
    2 * ∫ u in (0 : ℝ)..x, u * ν.real {z : ℤ | u < (z : ℝ)} =
      truncSecondMoment ν x + x ^ 2 * ν.real {z : ℤ | x < (z : ℝ)} -
        ν.real {(-1 : ℤ)} := by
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

private theorem tail_eventually_pos {T : ℝ → ℝ} {θ : ℝ}
    (hT0 : ∀ x, 0 ≤ T x) (hT : IsRegVaryAtTop T (-θ)) :
    ∀ᶠ x : ℝ in atTop, 0 < T x := by
  have hne : ∀ᶠ x : ℝ in atTop, T x ≠ 0 := by
    have := (hT 1 one_pos).eventually
      (isOpen_ne.mem_nhds (show ((1 : ℝ) ^ (-θ)) ≠ 0 by simp))
    filter_upwards [this] with x hx h0
    apply hx
    simp [h0]
  filter_upwards [hne] with x hx
  exact lt_of_le_of_ne (hT0 x) hx.symm

private theorem tail_times_power_slow {T : ℝ → ℝ} {θ : ℝ}
    (hT0 : ∀ x, 0 ≤ T x) (hT : IsRegVaryAtTop T (-θ)) :
    SlowlyVarying (fun x : ℝ => x ^ θ * T x) := by
  have hpos := tail_eventually_pos hT0 hT
  intro a ha
  have h2 := (hT a ha).const_mul (a ^ θ)
  have e : a ^ θ * a ^ (-θ) = 1 := by rw [← Real.rpow_add ha]; simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with x hx hTx
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx θ
  show a ^ θ * (T (a * x) / T x) = ((a * x) ^ θ * T (a * x)) / (x ^ θ * T x)
  rw [Real.mul_rpow ha.le hx.le]
  field_simp

private theorem tail_square_tendsto_atTop {T : ℝ → ℝ} {θ : ℝ}
    (hT0 : ∀ x, 0 ≤ T x) (hanti : Antitone T) (hθ2 : θ < 2)
    (hT : IsRegVaryAtTop T (-θ)) :
    Tendsto (fun x : ℝ => x ^ 2 * T x) atTop atTop := by
  have hTmeas : Measurable T := hanti.measurable
  have hL := tail_times_power_slow hT0 hT
  have hmeas : Measurable (fun x : ℝ => x ^ θ * T x) :=
    (measurable_id.pow_const θ).mul hTmeas
  have h := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_mul_tendsto_atTop hmeas
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le θ) (hT0 x)) hL
      (show 0 < 2 - θ by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_two]

/-- For a downward-skip-free integer probability law with strict right tail `T` regularly
varying of index `-θ` and `1 < θ < 2`, the truncated second moment is asymptotic to
`θ * x² * T x / (2 - θ)`. -/
private theorem truncSecondMoment_div_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hneg : ν {z : ℤ | z < -1} = 0) {θ : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) :
    Tendsto (fun x : ℝ => truncSecondMoment ν x / (x ^ 2 * ν.real {z : ℤ | x < (z : ℝ)}))
      atTop (𝓝 (θ / (2 - θ))) := by
  set T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)} with hTdef
  have hT0 : ∀ x, 0 ≤ T x := fun x => measureReal_nonneg
  have hanti : Antitone T := fun a b hab =>
    measureReal_mono (fun z hz => lt_of_le_of_lt hab hz)
  have hpos := tail_eventually_pos hT0 hT
  have hK := karamata_antitone hT0 hanti (by linarith) hθ2 hT
  have hdiv := tail_square_tendsto_atTop hT0 hanti hθ2 hT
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

/-- The moment expression in the truncated Fuk–Nagaev bound is eventually at most
a constant times the square of the cutoff times the strict right-tail probability. -/
private theorem truncated_envelope_of_tail (ν : Measure ℤ) [IsProbabilityMeasure ν] {θ : ℝ}
    (hθ1 : 1 < θ) (hθ2 : θ < 2) (hskip : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hreg : IsRegVaryAtTop (fun y : ℝ => ν.real {z : ℤ | y < (z : ℝ)}) (-θ)) :
    ∃ C > 0, ∀ᶠ y : ℝ in atTop,
      let β := ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν
      1 ≤ y ∧ β ≤ (∫ z : ℤ, (z : ℝ) ∂ν) ∧
        (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) + 1 + (β + 1) ^ 2 ≤
          C * (y ^ 2 * ν.real {z : ℤ | y < (z : ℝ)}) := by
  let T : ℝ → ℝ := fun y => ν.real {z : ℤ | y < (z : ℝ)}
  let M : ℝ := θ / (2 - θ) + 1
  let D : ℝ := 3 + (|∫ z : ℤ, (z : ℝ) ∂ν| + 1) ^ 2
  have hθ0 : 0 < θ := by linarith
  have hgap : 0 < 2 - θ := sub_pos.mpr hθ2
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdiv : Tendsto (fun y : ℝ => y ^ 2 * T y) atTop atTop :=
    tail_square_tendsto_atTop (fun _ => measureReal_nonneg)
      (fun _ _ hab => measureReal_mono (fun _ hz => lt_of_le_of_lt hab hz)) hθ2 hreg
  have he := (truncSecondMoment_div_tendsto ν hskip hθ1 hθ2 hreg).eventually_le_const
    (show θ / (2 - θ) < M by dsimp [M]; linarith)
  refine ⟨2 * M + D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hdiv.eventually_ge_atTop 1, he] with y hy hT hM'
  intro β
  have hβint : Integrable (fun z : ℤ => if (z : ℝ) ≤ y then (z : ℝ) else 0) ν :=
    hint.mono (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun z => by
      split_ifs <;> simp)
  have hβlo : -1 ≤ β := by
    simpa [β] using integral_mono_ae (integrable_const (-1 : ℝ)) hβint (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
      have h : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
      split_ifs <;> linarith)
  have hβhi : β ≤ (∫ z : ℤ, (z : ℝ) ∂ν) :=
    integral_mono hβint hint (fun z => by split_ifs <;> linarith)
  refine ⟨hy, hβhi, ?_⟩
  have hβabs : β + 1 ≤ |∫ z : ℤ, (z : ℝ) ∂ν| + 1 :=
    add_le_add (hβhi.trans (le_abs_self _)) le_rfl
  have hβsq := pow_le_pow_left₀ (by linarith : 0 ≤ β + 1) hβabs 2
  let A : Set ℤ := {z : ℤ | |(z : ℝ)| ≤ y}
  let f := A.indicator (fun z : ℤ => (z : ℝ) ^ 2)
  have hf : Integrable f ν := by
    refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable (y ^ 2)
      (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ A
    · rw [show f z = (z : ℝ) ^ 2 from Set.indicator_of_mem hz _, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      change |(z : ℝ)| ≤ y at hz
      nlinarith [sq_abs (z : ℝ), abs_nonneg (z : ℝ)]
    · simpa [f, Set.indicator_of_notMem hz] using sq_nonneg y
  have hv : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
      2 * truncSecondMoment ν y + 2 := by
    have he' := integral_mono_of_nonneg (μ := ν) (f := fun z : ℤ =>
        if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0)
      (ae_of_all _ fun z => by
        change 0 ≤ (if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0)
        split_ifs <;> positivity)
      ((hf.const_mul 2).add (integrable_const (2 : ℝ))) (by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
        have hz' : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
        change (if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0) ≤ 2 * f z + 2
        split_ifs with hzy
        · have ha : z ∈ A := abs_le.mpr ⟨by linarith, hzy⟩
          rw [show f z = (z : ℝ) ^ 2 from Set.indicator_of_mem ha _]
          nlinarith [sq_nonneg ((z : ℝ) - 1)]
        · have hnn : 0 ≤ f z := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
          positivity)
    change _ ≤ ∫ z, 2 * f z + 2 ∂ν at he'
    rw [integral_add (hf.const_mul _) (integrable_const _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, probReal_univ, one_smul] at he'
    unfold f at he'
    rw [MeasureTheory.integral_indicator MeasurableSet.of_discrete] at he'
    exact he'
  have hMy : truncSecondMoment ν y ≤ M * (y ^ 2 * T y) :=
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hT)).mp hM'
  change _ ≤ (2 * M + D) * (y ^ 2 * T y)
  have hDy := mul_le_mul_of_nonneg_left hT hD
  dsimp [D] at hDy ⊢
  nlinarith

/-- At a fixed fraction of the endpoint, the truncated one-block deviation is bounded
by a fourth power of the expected number of steps above that endpoint. -/
private theorem truncated_block_le_tail_pow (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ γ : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2) (hskip : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : ∫ z, (z : ℝ) ∂ν = -γ)
    (hreg : IsRegVaryAtTop (fun y : ℝ => ν.real {z : ℤ | y < (z : ℝ)}) (-θ)) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ n j : ℕ, 1 ≤ n → j ≤ n →
      (Measure.pi fun _ : Fin j => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          {z | x / 2 ≤ (∑ i, z i) ∧ ∀ i, z i ≤ x / 16} ≤
        C * ((n : ℝ) * ν.real {z : ℤ | x < (z : ℝ)}) ^ (4 : ℕ) := by
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  have ht : ∀ x, 0 ≤ T x := fun _ => measureReal_nonneg
  have hanti : Antitone T := fun _ _ hab =>
    measureReal_mono (fun _ hz => lt_of_le_of_lt hab hz)
  obtain ⟨K, hK, henvelope⟩ := truncated_envelope_of_tail ν hθ1 hθ2 hskip hint hreg
  let D : ℝ := (1 / 16 : ℝ) ^ (-θ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hr := (hreg (1 / 16) (by norm_num)).eventually_le_const
    (show (1 / 16 : ℝ) ^ (-θ) < D by dsimp [D]; linarith)
  have hyTop : Tendsto (fun x : ℝ => x / 8 - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) (tendsto_id.atTop_div_const (by norm_num))
  refine ⟨Real.exp 4 * (K * D / 4) ^ (4 : ℕ), by positivity, ?_⟩
  filter_upwards [tail_eventually_pos ht hreg, hr, hyTop.eventually henvelope,
    eventually_ge_atTop (16 * (1 + |γ|))] with x hTx hratio henv hlarge
  intro n j hn hj
  let y := x / 8 - 1
  let β := ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν
  obtain ⟨hy, hβ, hV⟩ := henv
  rw [hmean] at hβ
  have hx : 0 < x := by linarith [abs_nonneg γ]
  have hy' : 0 ≤ y := by dsimp [y]; linarith
  have hyx : y ≤ x / 8 := by dsimp [y]; linarith
  have hTxy : T y ≤ D * T x := by
    refine (hanti (show 1 / 16 * x ≤ y by dsimp [y]; linarith [abs_nonneg γ])).trans ?_
    exact (div_le_iff₀ hTx).mp hratio
  let V := K * D * ((x / 8) ^ 2 * T x)
  have hVpos : 0 < V := by dsimp [V]; positivity
  have hVle : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
      1 + (β + 1) ^ 2 ≤ V := by
    refine hV.trans ?_
    dsimp [V]
    calc
      K * (y ^ 2 * T y) ≤ K * ((x / 8) ^ 2 * (D * T x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hy' hyx 2) hTxy (ht y) (sq_nonneg _)) hK.le
      _ = _ := by ring
  let f : ℤ → ℝ := fun z => (z : ℝ) + γ
  let F : (Fin j → ℤ) → (Fin j → ℝ) := fun z i => f (z i)
  let E : Set (Fin j → ℝ) := {z | x / 2 ≤ (∑ i, z i) ∧ ∀ i, z i ≤ x / 16}
  have hE : MeasurableSet E := (measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)).inter
    ((MeasurableSet.iInter fun i : Fin j =>
        measurableSet_le (measurable_pi_apply i) (measurable_const (a := x / 16))).congr
      (by ext z; simp only [Set.mem_iInter]; rfl))
  have hmap : (Measure.pi fun _ : Fin j => ν).map F =
      Measure.pi fun _ : Fin j => ν.map f :=
    Measure.pi_map_pi (fun _ => (measurable_of_countable f).aemeasurable)
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable f).comp (measurable_pi_apply i)
  change (Measure.pi fun _ : Fin j => ν.map f).real E ≤ _
  rw [← hmap, map_measureReal_apply hF hE]
  have hsub : F ⁻¹' E ⊆
      {z : Fin j → ℤ |
        x / 2 ≤ (∑ i, (z i : ℝ)) - (j : ℝ) * β ∧ ∀ i, (z i : ℝ) ≤ y} := by
    intro z hz
    change x / 2 ≤ (∑ i, ((z i : ℝ) + γ)) ∧ ∀ i, (z i : ℝ) + γ ≤ x / 16 at hz
    refine ⟨?_, fun i => ?_⟩
    · have hs := hz.1
      rw [Finset.sum_add_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith [mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg j)]
    · dsimp [y]
      linarith [hz.2 i, neg_abs_le γ]
  refine (measureReal_mono hsub).trans ((fukNagaev_truncated_le ν hskip
    y (x / 2) V β n j hy (by positivity) hn hj hVpos rfl hVle).trans ?_)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB : y + 1 = x / 8 := by dsimp [y]; ring
  have hsB : x / 2 / (y + 1) = 4 := by
    rw [hB]
    exact (div_eq_iff (by positivity : x / 8 ≠ 0)).mpr (by ring)
  have hbase : x / 2 * (y + 1) / ((n : ℝ) * V) = 4 / (K * D * (n * T x)) := by
    rw [hB]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    dsimp only [V]
    ring
  rw [hsB, hbase]
  have hbasepos : 0 < 4 / (K * D * ((n : ℝ) * T x)) := by positivity
  calc
    _ ≤ Real.exp 4 * (4 / (K * D * ((n : ℝ) * T x))) ^ (-(4 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hbasepos (by linarith) (by norm_num)) (Real.exp_nonneg _)
    _ = Real.exp 4 * (K * D / 4) ^ (4 : ℕ) * ((n : ℝ) * T x) ^ (4 : ℕ) := by
      have he : (4 / (K * D * ((n : ℝ) * T x))) ^ (4 : ℝ) =
          (4 / (K * D * ((n : ℝ) * T x))) ^ (4 : ℕ) := by
        simpa only [Nat.cast_ofNat] using
          Real.rpow_natCast (4 / (K * D * ((n : ℝ) * T x))) 4
      rw [Real.rpow_neg hbasepos.le, he, ← inv_pow, inv_div, mul_div_assoc,
        show K * D * ((n : ℝ) * T x / 4) = (K * D / 4) * ((n : ℝ) * T x) by ring,
        mul_pow, mul_assoc]

private theorem measurable_sum {k : ℕ} : Measurable (fun z : Fin k → ℝ => ∑ i, z i) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i

private theorem measurableSet_block_window {p q : ℕ} {U : Set (Fin p → ℝ)}
    (hU : MeasurableSet U) (x : ℝ) :
    MeasurableSet {w : (Fin p → ℝ) × (Fin q → ℝ) |
      w.1 ∈ U ∧ (∑ i, w.1 i) + ∑ i, w.2 i ∈ Set.Ioc x (x + 1)} :=
  (hU.preimage measurable_fst).inter
    (measurableSet_Ioc.preimage ((measurable_sum.comp measurable_fst).add
      (measurable_sum.comp measurable_snd)))

private theorem block_window_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {p q : ℕ}
    {U : Set (Fin p → ℝ)} (hU : MeasurableSet U) (x B : ℝ)
    (hconc : ∀ s : ℝ, (Measure.pi fun _ : Fin q => ρ).real
      {r | (∑ i, r i) ∈ Set.Ioc s (s + 1)} ≤ B) :
    ((Measure.pi fun _ : Fin p => ρ).prod (Measure.pi fun _ : Fin q => ρ)).real
        {w | w.1 ∈ U ∧ (∑ i, w.1 i) + ∑ i, w.2 i ∈ Set.Ioc x (x + 1)} ≤
      B * (Measure.pi fun _ : Fin p => ρ).real U := by
  let P := Measure.pi fun _ : Fin p => ρ
  let Q := Measure.pi fun _ : Fin q => ρ
  let E : Set ((Fin p → ℝ) × (Fin q → ℝ)) :=
    {w | w.1 ∈ U ∧ (∑ i, w.1 i) + ∑ i, w.2 i ∈ Set.Ioc x (x + 1)}
  have hE : MeasurableSet E := measurableSet_block_window hU x
  change (P.prod Q).real E ≤ B * P.real U
  rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
    (measurable_measure_prodMk_left (ν := Q) hE).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  rw [mul_comm B, ← smul_eq_mul, ← integral_indicator_const _ hU]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    ((integrable_const _).indicator hU)
  filter_upwards [] with r
  by_cases hr : r ∈ U
  · rw [Set.indicator_of_mem hr, show Prod.mk r ⁻¹' E =
      {z | (∑ i, z i) ∈ Set.Ioc (x - ∑ i, r i) (x - ∑ i, r i + 1)} by
        ext z
        simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hr, true_and, Set.mem_Ioc]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩]
    exact hconc _
  · have hempty : Prod.mk r ⁻¹' E = ∅ := by
      ext z
      simp [E, hr]
    rw [Set.indicator_of_notMem hr, hempty, measure_empty, ENNReal.toReal_zero]


private def blockEquiv (p q : ℕ) :
    ((Fin p → ℝ) × (Fin q → ℝ)) ≃ᵐ (Fin (p + q) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p + q) => ℝ) finSumFinEquiv)

private theorem measurePreserving_blockEquiv (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (p q : ℕ) :
    MeasurePreserving (blockEquiv p q)
      ((Measure.pi fun _ : Fin p => ρ).prod (Measure.pi fun _ : Fin q => ρ))
      (Measure.pi fun _ : Fin (p + q) => ρ) :=
  (measurePreserving_piCongrLeft (α := fun _ : Fin (p + q) => ℝ)
    (μ := fun _ : Fin (p + q) => ρ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin q => ρ))

private theorem blockEquiv_left {p q : ℕ} (w : (Fin p → ℝ) × (Fin q → ℝ)) (i : Fin p) :
    blockEquiv p q w (Fin.castAdd q i) = w.1 i := by
  rw [← finSumFinEquiv_apply_left]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (p + q) => ℝ) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℝ)).symm w) (Sum.inl i)

private theorem blockEquiv_right {p q : ℕ} (w : (Fin p → ℝ) × (Fin q → ℝ)) (i : Fin q) :
    blockEquiv p q w (Fin.natAdd p i) = w.2 i := by
  rw [← finSumFinEquiv_apply_right]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (p + q) => ℝ) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℝ)).symm w) (Sum.inr i)

private theorem sum_blockEquiv {p q : ℕ} (w : (Fin p → ℝ) × (Fin q → ℝ)) :
    (∑ i, blockEquiv p q w i) = (∑ i, w.1 i) + ∑ i, w.2 i := by
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => blockEquiv_left w i)
    (Finset.sum_congr rfl fun i _ => blockEquiv_right w i)

/-- Splitting the coordinates into two blocks contributes one window-concentration
factor to the truncated tail bound. -/
private theorem two_block_small_max (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {p q n : ℕ} (hpq : p + q = n) (x b B F : ℝ)
    (hconc : ∀ j, j = p ∨ j = q → ∀ s : ℝ, (Measure.pi fun _ : Fin j => ρ).real
      {r | (∑ i, r i) ∈ Set.Ioc s (s + 1)} ≤ B)
    (htail : ∀ j, j = p ∨ j = q → (Measure.pi fun _ : Fin j => ρ).real
      {r | x / 2 ≤ (∑ i, r i) ∧ ∀ i, r i ≤ b} ≤ F) :
    (Measure.pi fun _ : Fin n => ρ).real
      {r | (∑ i, r i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, r i ≤ b} ≤ 2 * B * F := by
  subst n
  let E := blockEquiv p q
  let P : Measure (Fin p → ℝ) := Measure.pi fun _ => ρ
  let Q : Measure (Fin q → ℝ) := Measure.pi fun _ => ρ
  let W : Set (Fin (p + q) → ℝ) := {r | (∑ i, r i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, r i ≤ b}
  have hAll (k : ℕ) : MeasurableSet {r : Fin k → ℝ | ∀ i, r i ≤ b} :=
    (MeasurableSet.iInter fun i : Fin k =>
        measurableSet_le (measurable_pi_apply i) (measurable_const (a := b))).congr
      (by ext r; simp only [Set.mem_iInter]; rfl)
  have hW : MeasurableSet W := (measurableSet_Ioc.preimage measurable_sum).inter (hAll _)
  have hpres : MeasurePreserving E (P.prod Q) (Measure.pi fun _ : Fin (p + q) => ρ) :=
    measurePreserving_blockEquiv ρ p q
  change (Measure.pi fun _ : Fin (p + q) => ρ).real W ≤ _
  rw [← hpres.map_eq, map_measureReal_apply E.measurable hW]
  let U (k : ℕ) : Set (Fin k → ℝ) := {r | x / 2 ≤ (∑ i, r i) ∧ ∀ i, r i ≤ b}
  have hU (k : ℕ) : MeasurableSet (U k) :=
    (measurableSet_le measurable_const measurable_sum).inter (hAll k)
  let L : Set ((Fin p → ℝ) × (Fin q → ℝ)) :=
    {w | w.1 ∈ U p ∧ (∑ i, w.1 i) + ∑ i, w.2 i ∈ Set.Ioc x (x + 1)}
  let R : Set ((Fin q → ℝ) × (Fin p → ℝ)) :=
    {w | w.1 ∈ U q ∧ (∑ i, w.1 i) + ∑ i, w.2 i ∈ Set.Ioc x (x + 1)}
  have hcover : E ⁻¹' W ⊆ L ∪ Prod.swap ⁻¹' R := by
    intro w hw
    change (∑ i, E w i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, E w i ≤ b at hw
    have hl (i : Fin p) : E w (Fin.castAdd q i) = w.1 i := blockEquiv_left w i
    have hr (i : Fin q) : E w (Fin.natAdd p i) = w.2 i := blockEquiv_right w i
    have hsum : (∑ i, E w i) = (∑ i, w.1 i) + ∑ i, w.2 i := sum_blockEquiv w
    have hs := hsum ▸ hw.1
    by_cases hb : x / 2 ≤ ∑ i, w.1 i
    · exact Or.inl ⟨⟨hb, fun i => hl i ▸ hw.2 (Fin.castAdd q i)⟩, hs⟩
    · have hb' : x / 2 ≤ ∑ i, w.2 i := by linarith [hs.1]
      apply Or.inr
      change w.2 ∈ U q ∧ (∑ i, w.2 i) + ∑ i, w.1 i ∈ Set.Ioc x (x + 1)
      exact ⟨⟨hb', fun i => hr i ▸ hw.2 (Fin.natAdd p i)⟩, by
        simpa only [add_comm (∑ i, w.1 i) (∑ i, w.2 i)] using hs⟩
  have hL : (P.prod Q).real L ≤ B * P.real (U p) := block_window_le ρ (hU p) x B
    (hconc q (Or.inr rfl))
  have hR : (Q.prod P).real R ≤ B * Q.real (U q) := block_window_le ρ (hU q) x B
    (hconc p (Or.inl rfl))
  have heq : (P.prod Q).real (Prod.swap ⁻¹' R) = (Q.prod P).real R := by
    have hRmeas : MeasurableSet R := measurableSet_block_window (hU q) x
    have h := map_measureReal_apply (μ := P.prod Q) measurable_swap hRmeas
    rw [Measure.prod_swap] at h
    exact h.symm
  have hB : 0 ≤ B := measureReal_nonneg.trans (hconc p (Or.inl rfl) 0)
  calc
    _ ≤ (P.prod Q).real (L ∪ Prod.swap ⁻¹' R) := measureReal_mono hcover
    _ ≤ (P.prod Q).real L + (Q.prod P).real R := by
      rw [← heq]
      exact measureReal_union_le _ _
    _ ≤ B * P.real (U p) + B * Q.real (U q) := add_le_add hL hR
    _ ≤ B * F + B * F :=
      add_le_add (mul_le_mul_of_nonneg_left (htail p (Or.inl rfl)) hB)
        (mul_le_mul_of_nonneg_left (htail q (Or.inr rfl)) hB)
    _ = _ := by ring

/-- For centered steps, the local probability with maximum at most one sixteenth of the
endpoint is bounded by the half-block concentration times a fourth power of the tail intensity.
The concentration bound here is put at the scale of the whole walk. -/
private theorem small_max_window_le_of_block_concentration
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {θ γ : ℝ} {a : ℕ → ℝ}
    (hθ1 : 1 < θ) (hθ2 : θ < 2) (hskip : ν {z : ℤ | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : ∫ z, (z : ℝ) ∂ν = -γ)
    (hreg : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ))
    (hconc : ∃ D > 0, ∀ᶠ n : ℕ in atTop, ∀ j, j = n / 2 ∨ j = n - n / 2 →
      ∀ x : ℝ, (Measure.pi fun _ : Fin j => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {r | (∑ i, r i) ∈ Set.Ioc x (x + 1)} ≤ D / a n) :
    ∃ C > 0, ∃ X : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ≥ X,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {r | (∑ i, r i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, r i ≤ x / 16} ≤
          C / a n * ((n : ℝ) * ν.real {z : ℤ | x < (z : ℝ)}) ^ (4 : ℕ) := by
  obtain ⟨K, hK, hcut⟩ := truncated_block_le_tail_pow ν hθ1 hθ2 hskip hint hmean hreg
  obtain ⟨X, hX⟩ := eventually_atTop.mp hcut
  obtain ⟨D, hD, hconc⟩ := hconc
  refine ⟨2 * D * K, by positivity, X, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hconc] with n hn hc x hx
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  let : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (ν.map (fun z : ℤ => (z : ℝ) + γ)))
  have hj (j : ℕ) (hj : j = n / 2 ∨ j = n - n / 2) : j ≤ n := by
    rcases hj with rfl | rfl
    · exact Nat.div_le_self _ _
    · exact Nat.sub_le _ _
  have hpq : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self _ _)
  refine (two_block_small_max ρ hpq x (x / 16) (D / a n)
    (K * ((n : ℝ) * ν.real {z : ℤ | x < (z : ℝ)}) ^ (4 : ℕ)) hc
    (fun j h => hX x hx n j hn (hj j h))).trans_eq ?_
  ring

private theorem one_above_cutoff (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {m : ℕ} (r t : ℝ) (he : (m : ℝ) * ρ.real (Set.Ioi r) ≤ 1 / 4)
    (ht : (Measure.pi fun _ : Fin m => ρ).real {z | t < |∑ i, z i|} ≤ 1 / 4) :
    (((m + 1 : ℕ) : ℝ) * ρ.real (Set.Ioi r)) / 2 ≤
      (Measure.pi fun _ : Fin (m + 1) => ρ).real {z | r - t < ∑ i, z i} := by
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => ρ
  let Q : Measure (Fin m → ℝ) := Measure.pi fun _ => ρ
  let G : Set (Fin m → ℝ) := {z | |∑ i, z i| ≤ t ∧ ∀ i, z i ≤ r}
  let w := ρ.real (Set.Ioi r)
  let A : Set (Fin m → ℝ) := {z | t < |∑ i, z i|}
  let U (i : Fin m) : Set (Fin m → ℝ) := (Function.eval i) ⁻¹' Set.Ioi r
  have hG : MeasurableSet G := by
    apply MeasurableSet.inter
    · exact measurableSet_le (by simpa only [Real.norm_eq_abs] using
        (measurable_sum (k := m)).norm) measurable_const
    · exact (MeasurableSet.iInter fun i : Fin m =>
        measurableSet_le (measurable_pi_apply i) (measurable_const (a := r))).congr
        (by ext z; simp only [Set.mem_iInter]; rfl)
  have hU (i : Fin m) : Q.real (U i) = w := congrArg ENNReal.toReal
    ((measurePreserving_eval (μ := fun _ : Fin m => ρ) i).measure_preimage
      measurableSet_Ioi.nullMeasurableSet)
  have hunion : Q.real (⋃ i, U i) ≤ (m : ℝ) * w := by
    refine (measureReal_iUnion_fintype_le _).trans_eq ?_
    simp [hU, nsmul_eq_mul]
  have hsub : Gᶜ ⊆ A ∪ ⋃ i, U i := by
    intro z hz
    by_cases hs : |∑ i, z i| ≤ t
    · apply Or.inr
      obtain ⟨i, hi⟩ : ∃ i, ¬ z i ≤ r := not_forall.mp (fun h => hz ⟨hs, h⟩)
      exact Set.mem_iUnion.mpr ⟨i, lt_of_not_ge hi⟩
    · exact Or.inl (lt_of_not_ge hs)
  have hgood : 1 / 2 ≤ Q.real G := by
    have hf := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add ht (hunion.trans he)))
    rw [measureReal_compl hG, probReal_univ] at hf
    linarith
  let e (i : Fin (m + 1)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  let B (i : Fin (m + 1)) := e i ⁻¹' (Set.Ioi r ×ˢ G)
  have hB (i : Fin (m + 1)) : MeasurableSet (B i) :=
    (measurableSet_Ioi.prod hG).preimage (e i).measurable
  have hmass (i : Fin (m + 1)) : P.real (B i) = w * Q.real G := by
    change (P (e i ⁻¹' (Set.Ioi r ×ˢ G))).toReal = _
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) i).measure_preimage
      (measurableSet_Ioi.prod hG).nullMeasurableSet, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [w, Q, measureReal_def]
  have hdisj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    change (z i, fun k => z (i.succAbove k)) ∈ Set.Ioi r ×ˢ G at hi
    change (z j, fun k => z (j.succAbove k)) ∈ Set.Ioi r ×ˢ G at hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    have hle : z (j.succAbove k) ≤ r := hj.2.2 k
    rw [hk] at hle
    exact (not_lt_of_ge hle) hi.1
  have hcover : (⋃ i, B i) ⊆ {z | r - t < ∑ i, z i} := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    change (z i, fun k => z (i.succAbove k)) ∈ Set.Ioi r ×ˢ G at hi
    rw [Set.mem_ofPred_eq, Fin.sum_univ_succAbove z i]
    have hsum := neg_abs_le (∑ k, z (i.succAbove k))
    have hi₁ : r < z i := hi.1
    have hi₂ : |∑ k, z (i.succAbove k)| ≤ t := hi.2.1
    linarith
  have hsum : P.real (⋃ i, B i) = ((m + 1 : ℕ) : ℝ) * (w * Q.real G) := by
    rw [measureReal_iUnion_fintype hdisj hB]
    simp [hmass, nsmul_eq_mul]
  have hn : 0 ≤ ((m + 1 : ℕ) : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  calc
    _ = (((m + 1 : ℕ) : ℝ) * w) * (1 / 2) := by ring
    _ ≤ (((m + 1 : ℕ) : ℝ) * w) * Q.real G := mul_le_mul_of_nonneg_left hgood hn
    _ = P.real (⋃ i, B i) := by rw [hsum]; ring
    _ ≤ _ := measureReal_mono hcover

/-- Tight iid sums bound the expected number of steps above a constant multiple of their
scale. A lower bound on the tail ratio upon doubling prevents a dyadic cutoff from
skipping over the range in which the one-large-coordinate lower bound applies. -/
private theorem tail_intensity_bounded_of_tight (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ρ).real {z | A * a n < |∑ i, z i|} ≤ τ)
    (hpred : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ρ).real {z | A * a n < |∑ i, z i|} ≤ τ)
    (hdouble : ∃ c > 0, ∀ᶠ r : ℝ in atTop,
      c * ρ.real (Set.Ioi r) ≤ ρ.real (Set.Ioi (2 * r)))
    (hvanish : Tendsto (fun r : ℝ => ρ.real (Set.Ioi r)) atTop (𝓝 0)) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ) * ρ.real (Set.Ioi (D * a n)) ≤ 1 / 4 := by
  obtain ⟨c, hc, hdr⟩ := hdouble
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hdr
  obtain ⟨A, hA⟩ := hpred (1 / 4) (by norm_num)
  obtain ⟨B, hB⟩ := htight (c / 16) (by positivity)
  let D := max 1 (A + B)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hDr : Tendsto (fun n => D * a n) atTop atTop := ha.const_mul_atTop hD
  refine ⟨D, hD, ?_⟩
  filter_upwards [hA, hB, hDr.eventually_ge_atTop r₀, ha.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n hnA hnB hn₀ hnpos hn
  by_contra! hlarge
  let R (j : ℕ) : ℝ := (2 : ℝ) ^ j * (D * a n)
  have hR : Tendsto R atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (mul_pos hD hnpos)
  have hsmall' := ((hvanish.comp hR).const_mul (n : ℝ)).eventually_le_const
    (show (n : ℝ) * 0 < 1 / 4 by norm_num)
  have hex : ∃ j, (n : ℝ) * ρ.real (Set.Ioi (R j)) ≤ 1 / 4 := hsmall'.exists
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro he
    change (n : ℝ) * ρ.real (Set.Ioi (R k)) ≤ 1 / 4 at hk
    rw [he] at hk
    exact (not_le_of_gt hlarge) (by simpa [R] using hk)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlt : j < k := by omega
  have hjlarge : 1 / 4 < (n : ℝ) * ρ.real (Set.Ioi (R j)) :=
    lt_of_not_ge (Nat.find_min hex hlt)
  have hr (i : ℕ) : D * a n ≤ R i :=
    le_mul_of_one_le_left (mul_pos hD hnpos).le (one_le_pow₀ (by norm_num))
  have hstep : R k = 2 * R j := by rw [hj]; dsimp [R]; rw [pow_succ]; ring
  have hfactor := mul_le_mul_of_nonneg_left (hr₀ (R j) (hn₀.trans (hr j))) (Nat.cast_nonneg n)
  rw [← hstep] at hfactor
  have hkbig : c / 4 < (n : ℝ) * ρ.real (Set.Ioi (R k)) := by
    have he := (mul_lt_mul_of_pos_left hjlarge hc).trans_le (by
      simpa only [mul_left_comm] using hfactor)
    simpa only [mul_one_div] using he
  have hcut : B * a n ≤ R k - A * a n := by
    have hh := mul_le_mul_of_nonneg_right (le_max_right 1 (A + B)) hnpos.le
    nlinarith only [hh, hr k]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hcsmall : (m : ℝ) * ρ.real (Set.Ioi (R k)) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m)
      measureReal_nonneg).trans hk
  have hupper : (Measure.pi fun _ : Fin (m + 1) => ρ).real
      {z | R k - A * a (m + 1) < ∑ i, z i} ≤ c / 16 :=
    (measureReal_mono fun z hz => lt_of_le_of_lt hcut
      (hz.trans_le (le_abs_self _))).trans hnB
  have hlower := one_above_cutoff ρ (R k) (A * a (m + 1)) hcsmall hnA
  linarith [hlower.trans hupper]

private theorem sum_abs_tail_two_blocks (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (p q : ℕ) (t u : ℝ) :
    (Measure.pi fun _ : Fin (p + q) => ρ).real {z | t + u < |∑ i, z i|} ≤
      (Measure.pi fun _ : Fin p => ρ).real {z | t < |∑ i, z i|} +
      (Measure.pi fun _ : Fin q => ρ).real {z | u < |∑ i, z i|} := by
  let E := blockEquiv p q
  let P : Measure (Fin p → ℝ) := Measure.pi fun _ => ρ
  let Q : Measure (Fin q → ℝ) := Measure.pi fun _ => ρ
  let W : Set (Fin (p + q) → ℝ) := {z | t + u < |∑ i, z i|}
  let U : Set (Fin p → ℝ) := {z | t < |∑ i, z i|}
  let V : Set (Fin q → ℝ) := {z | u < |∑ i, z i|}
  have hmeas (k : ℕ) (s : ℝ) : MeasurableSet {z : Fin k → ℝ | s < |∑ i, z i|} :=
    measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using
      (measurable_sum (k := k)).norm)
  have hpres : MeasurePreserving E (P.prod Q) (Measure.pi fun _ : Fin (p + q) => ρ) :=
    measurePreserving_blockEquiv ρ p q
  change (Measure.pi fun _ : Fin (p + q) => ρ).real W ≤ P.real U + Q.real V
  have hW : MeasurableSet W := hmeas _ _
  rw [← hpres.map_eq, map_measureReal_apply E.measurable hW]
  have hsub : E ⁻¹' W ⊆ U ×ˢ Set.univ ∪ Set.univ ×ˢ V := by
    intro w hw
    have hsum : (∑ i, E w i) = (∑ i, w.1 i) + ∑ i, w.2 i := sum_blockEquiv w
    change t + u < |∑ i, E w i| at hw
    rw [hsum] at hw
    by_cases ht : t < |∑ i, w.1 i|
    · exact Or.inl ⟨ht, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, by
        have hs := hw.trans_le (abs_add_le _ _)
        change u < |∑ i, w.2 i|
        linarith [le_of_not_gt ht]⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
  simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one, one_mul]

private theorem window_cover_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (n : ℕ)
    {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hc : ∀ x : ℝ, (Measure.pi fun _ : Fin n => ρ).real
      {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)} ≤ B) :
    (Measure.pi fun _ : Fin n => ρ).real {z | |∑ i, z i| ≤ t} ≤ (2 * t + 2) * B := by
  let N := ⌈2 * t + 1⌉₊
  let x (j : ℕ) : ℝ := -t - 1 + j
  let U (j : ℕ) : Set (Fin n → ℝ) := {z | (∑ i, z i) ∈ Set.Ioc (x j) (x (j + 1))}
  have hN : 2 * t + 1 ≤ (N : ℝ) := Nat.le_ceil _
  have hN' : (N : ℝ) ≤ 2 * t + 2 := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * t + 1)
    exact hh.le.trans_eq (by ring)
  have hsub : {z : Fin n → ℝ | |∑ i, z i| ≤ t} ⊆ ⋃ j ∈ Finset.range N, U j := by
    intro z hz
    change |∑ i, z i| ≤ t at hz
    have hz' := abs_le.mp hz
    have hx : (∑ i, z i) ∈ Set.Ioc (x 0) (x N) := by
      constructor <;> dsimp [x] <;> push_cast <;> linarith [hz'.1, hz'.2]
    have hcover := Ioc_subset_biUnion_Ioc N x hx
    simp only [Set.mem_iUnion] at hcover
    obtain ⟨j, hj, hw⟩ := hcover
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hw⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _j ∈ Finset.range N, B := by
      apply Finset.sum_le_sum
      intro j _
      have hx : x (j + 1) = x j + 1 := by simp [x, add_assoc]
      simpa [U, hx] using hc (x j)
    _ = (N : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN' hB

/-- Tightness at the two half-sample lengths and concentration at the full length
compare their scale parameters. One extra summand is controlled by its own tail. -/
private theorem block_concentration_from_tight (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ρ).real {z | A * a n < |∑ i, z i|} ≤ τ)
    (hpred : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ρ).real {z | A * a n < |∑ i, z i|} ≤ τ)
    (hstep : ∀ᶠ t : ℝ in atTop, ρ.real {z | t < |z|} ≤ 1 / 8)
    (hconc : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      (Measure.pi fun _ : Fin n => ρ).real {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)} ≤ C / a n) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop, ∀ j, j = n / 2 ∨ j = n - n / 2 →
      ∀ x : ℝ, (Measure.pi fun _ : Fin j => ρ).real
        {r | (∑ i, r i) ∈ Set.Ioc x (x + 1)} ≤ D / a n := by
  obtain ⟨A₀, hA⟩ := htight (1 / 8) (by norm_num)
  obtain ⟨A₁, hA'⟩ := hpred (1 / 8) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hconc
  let A := max 1 (max A₀ A₁)
  let C := max 1 C₀
  have hApos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hCpos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hA₀ : A₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA₁ : A₁ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hC : C₀ ≤ C := le_max_right _ _
  have hp : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (2 * N)] with n hn
    omega
  have hq : Tendsto (fun n : ℕ => n - n / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hp.eventually_ge_atTop N] with n hn
    omega
  have hp' := ha.comp hp
  have hq' := ha.comp hq
  have hps := (hp'.const_mul_atTop hApos).eventually hstep
  refine ⟨2 * (8 * A + 2) * C ^ 2, by positivity, ?_⟩
  filter_upwards [hp.eventually hA, hq.eventually hA, hq.eventually hA',
    hps, hp'.eventually_ge_atTop 1, hq'.eventually_ge_atTop 1, ha.eventually_gt_atTop 0,
    hC₀, hp.eventually hC₀, hq.eventually hC₀] with n ht₀ ht₁ htp hs hp1 hq1 hnpos
      hCn hCp hCq
  let p := n / 2
  let q := n - n / 2
  have hpq : p + q = n := Nat.add_sub_of_le (Nat.div_le_self _ _)
  have hp1 : 1 ≤ a p := hp1
  have hq1 : 1 ≤ a q := hq1
  have hbound (j : ℕ) (hj : j = p ∨ j = q) :
      (Measure.pi fun _ : Fin n => ρ).real {r | 4 * A * a j < |∑ i, r i|} ≤ 1 / 2 := by
    let Z (k : ℕ) (t : ℝ) := (Measure.pi fun _ : Fin k => ρ).real {r | t < |∑ i, r i|}
    have hmono (k : ℕ) {v w : ℝ} (hvw : v ≤ w) : Z k w ≤ Z k v :=
      measureReal_mono fun _ hz => lt_of_le_of_lt hvw hz
    have hpq' : q = p ∨ q = p + 1 := by dsimp [p, q]; omega
    have ht₀' : Z p (A * a p) ≤ 1 / 8 :=
      (hmono _ (mul_le_mul_of_nonneg_right hA₀ (by linarith))).trans ht₀
    have ht₁' : Z q (A * a q) ≤ 1 / 8 :=
      (hmono _ (mul_le_mul_of_nonneg_right hA₀ (by linarith))).trans ht₁
    have htp' : Z (q - 1) (A * a q) ≤ 1 / 8 :=
      (hmono _ (mul_le_mul_of_nonneg_right hA₁ (by linarith))).trans htp
    have hs' : Z 1 (A * a p) ≤ 1 / 8 := by
      have hmp := measurePreserving_eval (μ := fun _ : Fin 1 => ρ) 0
      have heq : {r : Fin 1 → ℝ | A * a p < |∑ i, r i|} =
          (Function.eval (0 : Fin 1)) ⁻¹' {r : ℝ | A * a p < |r|} := by
        ext r
        simp [Function.eval]
      change (Measure.pi fun _ : Fin 1 => ρ).real _ ≤ _
      rw [heq, measureReal_def, hmp.measure_preimage (measurableSet_lt measurable_const
        (by fun_prop : Measurable (fun r : ℝ => |r|))).nullMeasurableSet]
      exact hs
    have htailp : Z q (2 * A * a p) ≤ 1 / 4 := by
      rcases hpq' with he | he
      · rw [he]
        have ha₀ : A * a p ≤ 2 * A * a p := by
          linarith [mul_nonneg hApos.le (show 0 ≤ a p by linarith)]
        exact (hmono _ ha₀).trans (ht₀'.trans (by norm_num))
      · rw [he, show 2 * A * a p = A * a p + A * a p by ring]
        exact (sum_abs_tail_two_blocks ρ p 1 (A * a p) (A * a p)).trans
          ((add_le_add ht₀' hs').trans (by norm_num))
    have htailq : Z p (A * a q) ≤ 1 / 8 := by
      rcases hpq' with he | he
      · rwa [← he]
      · simpa [he, Nat.add_sub_cancel] using htp'
    change Z n (4 * A * a j) ≤ 1 / 2
    rcases hj with rfl | rfl
    · rw [← hpq, show 4 * A * a p = 2 * A * a p + 2 * A * a p by ring]
      have ha₀ : A * a p ≤ 2 * A * a p := by
        linarith [mul_nonneg hApos.le (show 0 ≤ a p by linarith)]
      have h := (hmono p ha₀).trans ht₀'
      exact (sum_abs_tail_two_blocks ρ p q _ _).trans ((add_le_add h htailp).trans (by norm_num))
    · rw [← hpq, show 4 * A * a q = A * a q + 3 * A * a q by ring]
      have ha₀ : A * a q ≤ 3 * A * a q := by
        linarith [mul_nonneg hApos.le (show 0 ≤ a q by linarith)]
      have h := (hmono q ha₀).trans ht₁'
      exact (sum_abs_tail_two_blocks ρ p q _ _).trans ((add_le_add htailq h).trans (by norm_num))
  intro j hj x
  have hj1 : 1 ≤ a j := by rcases hj with rfl | rfl <;> assumption
  have hjpos : 0 < a j := zero_lt_one.trans_le hj1
  have hw (k : ℕ) (hk : 0 < a k)
      (hh : ∀ x : ℝ, (Measure.pi fun _ : Fin k => ρ).real
        {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)} ≤ C₀ / a k) (x : ℝ) :
      (Measure.pi fun _ : Fin k => ρ).real {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)} ≤ C / a k :=
    (hh x).trans (div_le_div_of_nonneg_right hC hk.le)
  have hmass : 1 / 2 ≤
      (Measure.pi fun _ : Fin n => ρ).real {z | |∑ i, z i| ≤ 4 * A * a j} := by
    have h := hbound j hj
    have hm : MeasurableSet {z : Fin n → ℝ | |∑ i, z i| ≤ 4 * A * a j} :=
      measurableSet_le (by simpa only [Real.norm_eq_abs] using (measurable_sum (k := n)).norm)
        measurable_const
    rw [show {z : Fin n → ℝ | 4 * A * a j < |∑ i, z i|} =
      {z : Fin n → ℝ | |∑ i, z i| ≤ 4 * A * a j}ᶜ by ext z; simp,
      measureReal_compl hm, probReal_univ] at h
    linarith
  have hsize : a n ≤ 2 * (8 * A + 2) * C * a j := by
    have h := hmass.trans (window_cover_le ρ n (by positivity) (by positivity) (hw n hnpos hCn))
    have h' := (le_div_iff₀ hnpos).mp (by simpa only [← mul_div_assoc] using h)
    have hc := mul_le_mul_of_nonneg_right
      (show 2 * (4 * A * a j) + 2 ≤ (8 * A + 2) * a j by linarith) hCpos.le
    nlinarith only [h', hc]
  have hjconc : (Measure.pi fun _ : Fin j => ρ).real {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)} ≤
      C / a j := by
    rcases hj with rfl | rfl
    · exact hw p hjpos hCp x
    · exact hw q hjpos hCq x
  refine hjconc.trans ((div_le_div_iff₀ hjpos hnpos).mpr ?_)
  have h := mul_le_mul_of_nonneg_left hsize hCpos.le
  convert h using 1
  ring

end

end BGW.Probability.OneLargeJump
