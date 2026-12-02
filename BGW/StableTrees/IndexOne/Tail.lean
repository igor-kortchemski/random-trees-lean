/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Defs
public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.Attraction.MonotoneDensity
public import BGW.StableTrees.Attraction.QuantileInversion
public import BGW.StableTrees.Attraction.TailTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Index-one tail and scale interface

Adapts the tail and scaling arguments from the formalization of arXiv:2503.07530
(Kortchemski–Vetter), modules `SubcriticalCauchy/StableOneStepTail.lean` and
`SubcriticalCauchy/ScalingSublinear.lean`, with the real-base Potter argument of
`SubcriticalCauchy/PotterBounds.lean`. The offspring law on `ℕ` and its step `K - 1` are replaced
by an integer step law `ν`; non-strict and strict increment tails become `P(X ≥ x)`
and `P(X > x)`.
The source's local tail hypothesis is replaced by regular variation of the strict tail. The
non-strict/strict conversion is obtained directly from `T x ≤ U x ≤ T (x - 1)`, without atom
estimates. The inverse-square scale limit uses only the tail and scale relation, not the mean.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace BGW.StableTrees.IndexOne
open BGW.Analysis.AsymptoticInverse
open BGW.Analysis.RegularVariation

open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.Analysis.RegularVariation.SlowVariation
open BGW.StableTrees.Attraction.TailTransfer (slow_ratio_tendsto)
open BGW.StableTrees.Attraction.QuantileInversion

noncomputable section

private theorem strictTail_antitone (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Antitone (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) := by
  intro x y hxy
  refine measureReal_mono ?_ (measure_ne_top ν _)
  intro z hz
  change y < (z : ℝ) at hz
  change x < (z : ℝ)
  exact hxy.trans_lt hz

private theorem nonstrictTail_antitone (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Antitone (fun x : ℝ => ν.real {z : ℤ | x ≤ (z : ℝ)}) := by
  intro x y hxy
  refine measureReal_mono ?_ (measure_ne_top ν _)
  intro z hz
  change y ≤ (z : ℝ) at hz
  change x ≤ (z : ℝ)
  exact hxy.trans hz

private theorem strictTail_le_nonstrictTail (ν : Measure ℤ) [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real {z : ℤ | x < (z : ℝ)} ≤ ν.real {z : ℤ | x ≤ (z : ℝ)} := by
  refine measureReal_mono ?_ (measure_ne_top ν _)
  intro z hz
  change x < (z : ℝ) at hz
  change x ≤ (z : ℝ)
  exact hz.le

private theorem nonstrictTail_le_shifted_strictTail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (x : ℝ) : ν.real {z : ℤ | x ≤ (z : ℝ)} ≤ ν.real {z : ℤ | x - 1 < (z : ℝ)} := by
  refine measureReal_mono ?_ (measure_ne_top ν _)
  intro z hz
  change x ≤ (z : ℝ) at hz
  change x - 1 < (z : ℝ)
  linarith

/-- The strict tail of an index-one step law is positive at every real threshold. -/
theorem IsIndexOneStepLaw.tail_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (x : ℝ) : 0 < ν.real {z : ℤ | x < (z : ℝ)} := by
  let T : ℝ → ℝ := fun y => ν.real {z : ℤ | y < (z : ℝ)}
  have h1 : ∀ᶠ y : ℝ in atTop, T y ≠ 0 := by
    have h := (hν.tail 1 one_pos).eventually
      (isOpen_ne.mem_nhds (show ((1 : ℝ) ^ (-1 : ℝ)) ≠ 0 by simp))
    filter_upwards [h] with y hy h0
    apply hy
    simp [T, h0]
  obtain ⟨X, hX⟩ := eventually_atTop.1 h1
  have hX' : 0 < T (max x X) :=
    lt_of_le_of_ne measureReal_nonneg (hX _ (le_max_right _ _)).symm
  exact lt_of_lt_of_le hX' (strictTail_antitone ν (le_max_left _ _))

private theorem IsIndexOneStepLaw.nonstrict_tail_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (x : ℝ) : 0 < ν.real {z : ℤ | x ≤ (z : ℝ)} :=
  (hν.tail_pos x).trans_le (strictTail_le_nonstrictTail ν x)

/-- The slowly varying factor `x ↦ x P(X > x)` associated with an index-one strict tail. -/
private noncomputable def scaledTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  x * ν.real {z : ℤ | x < (z : ℝ)}

private theorem scaledTail_measurable (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Measurable (scaledTail ν) :=
  measurable_id.mul (strictTail_antitone ν).measurable

private theorem scaledTail_nonneg (ν : Measure ℤ) :
    ∀ x : ℝ, 0 < x → 0 ≤ scaledTail ν x := fun _ hx =>
  mul_nonneg hx.le measureReal_nonneg

private theorem scaledTail_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {x : ℝ} (hx : 0 < x) : 0 < scaledTail ν x :=
  mul_pos hx (hν.tail_pos x)

private theorem scaledTail_slowlyVarying {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) : SlowlyVarying (scaledTail ν) := by
  intro c hc
  have h := (hν.tail c hc).const_mul c
  have hlim : c * c ^ (-1 : ℝ) = 1 := by simp [Real.rpow_neg_one, hc.ne']
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [scaledTail]
  field_simp [(hν.tail_pos x).ne', hx.ne']

private theorem strictTail_shift_div_tendsto_one {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) :
    Tendsto (fun x : ℝ => ν.real {z : ℤ | x - 1 < (z : ℝ)} /
      ν.real {z : ℤ | x < (z : ℝ)}) atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hr : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hL := slow_ratio_tendsto (scaledTail_measurable ν) (scaledTail_nonneg ν)
    (scaledTail_slowlyVarying hν) one_pos tendsto_id hr
  have hratio := hL.div hr one_ne_zero
  apply (by simpa only [Pi.div_def, id_eq, one_div, inv_one] using hratio : Tendsto (fun x : ℝ =>
    (scaledTail ν ((1 - 1 / x) * x) / scaledTail ν x) / (1 - 1 / x)) atTop (𝓝 1)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hr0 : 0 < 1 - 1 / x := by
    rw [sub_pos, div_lt_one hx0]
    exact hx
  have hrx : (1 - 1 / x) * x = x - 1 := by field_simp
  rw [hrx]
  dsimp [scaledTail]
  field_simp [(hν.tail_pos x).ne', (hν.tail_pos (x - 1)).ne', hx0.ne', hr0.ne']

/-- The non-strict and strict right tails of an index-one step law are asymptotically equivalent. -/
theorem IsIndexOneStepLaw.nonstrict_div_strict_tendsto_one {ν : Measure ℤ}
    [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) :
    Tendsto (fun x : ℝ => ν.real {z : ℤ | x ≤ (z : ℝ)} /
      ν.real {z : ℤ | x < (z : ℝ)}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (strictTail_shift_div_tendsto_one hν) ?_ ?_
  · exact Eventually.of_forall fun x => (le_div_iff₀ (hν.tail_pos x)).2 (by
      simpa using strictTail_le_nonstrictTail ν x)
  · exact Eventually.of_forall fun x => (div_le_iff₀ (hν.tail_pos x)).2 (by
      have h := nonstrictTail_le_shifted_strictTail ν x
      simpa [(hν.tail_pos x).ne'] using h)

private theorem IsIndexOneStepLaw.strict_div_nonstrict_tendsto_one {ν : Measure ℤ}
    [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) :
    Tendsto (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)} /
      ν.real {z : ℤ | x ≤ (z : ℝ)}) atTop (𝓝 1) := by
  simpa only [one_div, inv_div, inv_one] using
    hν.nonstrict_div_strict_tendsto_one.inv₀ one_ne_zero

private theorem IsIndexOneStepLaw.nonstrictTail_regVary {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) : IsRegVaryAtTop
      (fun x : ℝ => ν.real {z : ℤ | x ≤ (z : ℝ)}) (-1) := by
  intro c hc
  have hcTop : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hUc := hν.nonstrict_div_strict_tendsto_one.comp hcTop
  have hprod := hUc.mul ((hν.tail c hc).mul hν.strict_div_nonstrict_tendsto_one)
  have hlim : (1 : ℝ) * (c ^ (-1 : ℝ) * 1) = c ^ (-1 : ℝ) := by ring
  rw [hlim] at hprod
  apply hprod.congr'
  filter_upwards [] with x
  dsimp only [Function.comp_apply]
  field_simp [(hν.nonstrict_tail_pos (c * x)).ne', (hν.nonstrict_tail_pos x).ne',
    (hν.tail_pos (c * x)).ne', (hν.tail_pos x).ne']

/-- The slowly varying factor associated with the non-strict tail. -/
private noncomputable def scaledNonstrictTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  x * ν.real {z : ℤ | x ≤ (z : ℝ)}

private theorem scaledNonstrictTail_measurable (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Measurable (scaledNonstrictTail ν) :=
  measurable_id.mul (nonstrictTail_antitone ν).measurable

private theorem scaledNonstrictTail_nonneg (ν : Measure ℤ) :
    ∀ x : ℝ, 0 < x → 0 ≤ scaledNonstrictTail ν x := fun _ hx =>
  mul_nonneg hx.le measureReal_nonneg

private theorem scaledNonstrictTail_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {x : ℝ} (hx : 0 < x) : 0 < scaledNonstrictTail ν x :=
  mul_pos hx (hν.nonstrict_tail_pos x)

private theorem scaledNonstrictTail_slowlyVarying {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) : SlowlyVarying (scaledNonstrictTail ν) := by
  intro c hc
  have h := (hν.nonstrictTail_regVary c hc).const_mul c
  have hlim : c * c ^ (-1 : ℝ) = 1 := by simp [Real.rpow_neg_one, hc.ne']
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [scaledNonstrictTail]
  field_simp [(hν.nonstrict_tail_pos x).ne', hx.ne']

/-- A scaling sequence defined by the non-strict tail relation tends to infinity. -/
theorem IsIndexOneStepLaw.tendsto_scale_atTop {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    Tendsto a atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hpos : 0 < ν.real {z : ℤ | B ≤ (z : ℝ)} := hν.nonstrict_tail_pos B
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | B ≤ (z : ℝ)}) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hpos
  filter_upwards [hg.eventually_gt_atTop 2,
    ha.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with n hn hupper
  by_contra hnot
  have hmono : ν.real {z : ℤ | B ≤ (z : ℝ)} ≤ ν.real {z : ℤ | a n ≤ (z : ℝ)} :=
    nonstrictTail_antitone ν (le_of_not_ge hnot)
  have := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

/-- Rescaling the threshold by `u` divides the limiting normalized non-strict tail by `u`. -/
theorem IsIndexOneStepLaw.tendsto_rescaled_tail {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | u * a n ≤ (z : ℝ)}) atTop (𝓝 (1 / u)) := by
  have hat := hν.tendsto_scale_atTop ha
  have hratio := (hν.nonstrictTail_regVary u hu).comp hat
  have hprod := ha.mul hratio
  have hlim : (1 : ℝ) * u ^ (-1 : ℝ) = 1 / u := by simp [Real.rpow_neg_one]
  rw [hlim] at hprod
  apply hprod.congr'
  filter_upwards [] with n
  dsimp only [Function.comp_apply]
  field_simp [(hν.nonstrict_tail_pos (a n)).ne']

/-- The strict tail has the same normalized scaling limit as the non-strict tail. -/
theorem IsIndexOneStepLaw.tendsto_rescaled_strictTail {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | u * a n < (z : ℝ)}) atTop (𝓝 (1 / u)) := by
  have hat := hν.tendsto_scale_atTop ha
  have hnon := hν.tendsto_rescaled_tail ha hu
  have hratio := hν.strict_div_nonstrict_tendsto_one.comp (hat.const_mul_atTop hu)
  have hprod := hnon.mul hratio
  simp only [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [] with n
  dsimp only [Function.comp_apply]
  field_simp [(hν.nonstrict_tail_pos (u * a n)).ne']

/-- A norming with `n P(X ≥ a_n) → 1` grows faster than `√n`: `n / a_n² → 0`. -/
theorem IsIndexOneStepLaw.tendsto_nat_div_scale_sq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) / (a n) ^ 2) atTop (𝓝 0) := by
  have hat := hν.tendsto_scale_atTop ha
  have htop := (slow_rpow_mul_tendsto_atTop (scaledTail_measurable ν) (scaledTail_nonneg ν)
    (scaledTail_slowlyVarying hν) one_pos).comp hat
  simp only [Real.rpow_one] at htop
  have haStrict : Tendsto (fun n : ℕ =>
      (n : ℝ) * ν.real {z : ℤ | a n < (z : ℝ)}) atTop (𝓝 1) := by
    simpa using hν.tendsto_rescaled_strictTail ha one_pos
  have hzero := haStrict.div_atTop htop
  apply (by simpa using hzero : Tendsto (fun n : ℕ =>
    ((n : ℝ) * ν.real {z : ℤ | a n < (z : ℝ)}) / (a n * scaledTail ν (a n)))
      atTop (𝓝 0)).congr'
  filter_upwards [hat.eventually_gt_atTop 0] with n han
  dsimp [scaledTail]
  field_simp [han.ne', (hν.tail_pos (a n)).ne']

/-- The strict-tail quantile also satisfies the non-strict normalized tail relation. -/
theorem tendsto_mul_tail_tailQuantile (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | tailQuantile ν n ≤ (z : ℝ)}) atTop (𝓝 1) := by
  have hq : Tendsto (fun n : ℕ => tailQuantile ν n) atTop atTop :=
    tailQuantile_tendsto_atTop one_pos hν.tail
  have hstrict : Tendsto (fun n : ℕ =>
      (n : ℝ) * ν.real {z : ℤ | tailQuantile ν n < (z : ℝ)}) atTop (𝓝 1) :=
    tailQuantile_mul_tail one_pos hν.tail
  have hratio := hν.nonstrict_div_strict_tendsto_one.comp hq
  have hprod := hstrict.mul hratio
  simp only [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [] with n
  dsimp only [Function.comp_apply]
  field_simp [(hν.tail_pos (tailQuantile ν n)).ne']


private theorem slow_potter_real {L : ℝ → ℝ} (hmeas : Measurable L)
    (hnn : ∀ x, 0 < x → 0 ≤ L x) (hL : SlowlyVarying L) {ε : ℝ} (hε : 0 < ε) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x y : ℝ, R ≤ x → x ≤ y →
      C⁻¹ * (y / x) ^ (-ε) ≤ L y / L x ∧ L y / L x ≤ C * (y / x) ^ ε := by
  obtain ⟨T, _, hp, hT⟩ := slow_log_potter hmeas hnn hL hε
  refine ⟨Real.exp ε, Real.exp T, Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro x y hx hxy
  have hx0 : 0 < x := (Real.exp_pos T).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hyx0 : 0 < y / x := div_pos hy0 hx0
  have ht : T ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hr : 0 ≤ Real.log (y / x) := Real.log_nonneg ((one_le_div₀ hx0).2 hxy)
  have hlogx : Real.exp (Real.log x) = x := Real.exp_log hx0
  have hexpy : Real.exp (Real.log x + Real.log (y / x)) = y := by
    rw [Real.exp_add, hlogx, Real.exp_log hyx0, mul_div_cancel₀ _ hx0.ne']
  have hLx : 0 < L x := by simpa only [hlogx] using hp (Real.log x) ht
  have hLy : 0 < L y := by
    rw [← hexpy]
    exact hp _ (by linarith)
  have heq : L y / L x = Real.exp (Real.log (L y) - Real.log (L x)) := by
    rw [Real.exp_sub, Real.exp_log hLy, Real.exp_log hLx]
  have hh := abs_le.1 (hT (Real.log x) ht (Real.log (y / x)) hr)
  simp only [hexpy, hlogx] at hh
  rw [heq]
  constructor
  · have hlow := Real.exp_le_exp.2 hh.1
    convert hlow using 1
    rw [Real.rpow_def_of_pos hyx0, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  · calc
      Real.exp (Real.log (L y) - Real.log (L x)) ≤
          Real.exp (ε * (Real.log (y / x) + 1)) := Real.exp_le_exp.2 hh.2
      _ = Real.exp ε * (y / x) ^ ε := by
        rw [Real.rpow_def_of_pos hyx0, ← Real.exp_add]
        congr 1
        ring

/-- The scaled strict tail `S x = x P(X > x)` is slowly varying (as `x → ∞`).
The conclusion uses the explicit function rather than exposing the private definition
`scaledTail`. -/
theorem IsIndexOneStepLaw.scaledTail_slowlyVarying
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) :
    SlowlyVarying (fun x : ℝ => x * ν.real {z : ℤ | x < (z : ℝ)}) := by
  exact BGW.StableTrees.IndexOne.scaledTail_slowlyVarying hν

/-- Real-base two-sided Potter bounds for the scaled strict tail. Both ratios and both occurrences
of the slowly varying factor use the strict tail `P(X > x)`. In particular `x * T x ≠ 0` for
`x ≥ R` (the left inequality fails at `0/0 = 0`); this follows from regular variation of `T`. -/
theorem IsIndexOneStepLaw.scaledTail_potter_bound
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x y : ℝ, R ≤ x → x ≤ y →
      C⁻¹ * (y / x) ^ (-ε) ≤
        (y * ν.real {z : ℤ | y < (z : ℝ)}) /
          (x * ν.real {z : ℤ | x < (z : ℝ)}) ∧
      (y * ν.real {z : ℤ | y < (z : ℝ)}) /
          (x * ν.real {z : ℤ | x < (z : ℝ)}) ≤
        C * (y / x) ^ ε := by
  exact slow_potter_real (scaledTail_measurable ν)
    (scaledTail_nonneg ν) (BGW.StableTrees.IndexOne.scaledTail_slowlyVarying hν) hε

/-- A real-base Potter bound for the shrinking normalized non-strict tail. -/
theorem IsIndexOneStepLaw.rescaled_tail_potter_bound {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      0 < u → u ≤ 1 → R ≤ u * a n →
      (n : ℝ) * ν.real {z : ℤ | u * a n ≤ (z : ℝ)} ≤ C * u ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, R, hC, hR, hpot⟩ := slow_potter_real (scaledNonstrictTail_measurable ν)
    (scaledNonstrictTail_nonneg ν) (scaledNonstrictTail_slowlyVarying hν)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let D := max R 1
  have hD : 0 < D := lt_max_of_lt_right zero_lt_one
  refine ⟨2 * C, D, by positivity, hD, ?_⟩
  have hat := hν.tendsto_scale_atTop ha
  filter_upwards [ha.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hat.eventually_ge_atTop D] with n han haD
  intro u hu hu1 huaD
  have ha1 : 1 ≤ a n := (le_max_right R 1).trans haD
  have ha0 : 0 < a n := zero_lt_one.trans_le ha1
  have hua0 : 0 < u * a n := mul_pos hu ha0
  have hau : u * a n ≤ a n := by nlinarith
  have hL := (hpot (u * a n) (a n) ((le_max_left R 1).trans huaD) hau).1
  have hfactor : a n / (u * a n) = 1 / u := by field_simp [ha0.ne', hu.ne']
  rw [hfactor] at hL
  have hLup : scaledNonstrictTail ν (u * a n) / scaledNonstrictTail ν (a n) ≤
      C * u ^ (-(1 / 2 : ℝ)) := by
    have hq : 0 < (1 / u) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have huq : 0 < C⁻¹ * (1 / u) ^ (-(1 / 2 : ℝ)) := mul_pos (inv_pos.mpr hC) hq
    have hLya : scaledNonstrictTail ν (u * a n) ≠ 0 :=
      (scaledNonstrictTail_pos hν hua0).ne'
    have hLa : scaledNonstrictTail ν (a n) ≠ 0 := (scaledNonstrictTail_pos hν ha0).ne'
    have hLdiv : 0 < scaledNonstrictTail ν (a n) / scaledNonstrictTail ν (u * a n) :=
      div_pos (scaledNonstrictTail_pos hν ha0) (scaledNonstrictTail_pos hν hua0)
    have hh' := (inv_le_inv₀ hLdiv huq).mpr hL
    have hinv : scaledNonstrictTail ν (u * a n) / scaledNonstrictTail ν (a n) =
        (scaledNonstrictTail ν (a n) / scaledNonstrictTail ν (u * a n))⁻¹ := by
      field_simp [hLya, hLa]
    have hpow : ((1 / u) ^ (-(1 / 2 : ℝ)))⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
      simp [Real.rpow_neg_eq_inv_rpow, inv_inv, one_div]
      rw [Real.inv_rpow hu.le]
    rw [hinv]
    calc
      (scaledNonstrictTail ν (a n) / scaledNonstrictTail ν (u * a n))⁻¹ ≤
          (C⁻¹ * (1 / u) ^ (-(1 / 2 : ℝ)))⁻¹ := hh'
      _ = C * u ^ (-(1 / 2 : ℝ)) := by rw [mul_inv, inv_inv, hpow]
  have heq : (n : ℝ) * ν.real {z : ℤ | u * a n ≤ (z : ℝ)} =
      ((n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) *
        (scaledNonstrictTail ν (u * a n) / scaledNonstrictTail ν (a n)) * (1 / u) := by
    have hfactor' : scaledNonstrictTail ν (u * a n) / scaledNonstrictTail ν (a n) *
        (a n / (u * a n)) = ν.real {z : ℤ | u * a n ≤ (z : ℝ)} /
          ν.real {z : ℤ | a n ≤ (z : ℝ)} := by
      simp only [scaledNonstrictTail]
      field_simp [(hν.nonstrict_tail_pos (a n)).ne',
        (hν.nonstrict_tail_pos (u * a n)).ne']
    calc
      (n : ℝ) * ν.real {z : ℤ | u * a n ≤ (z : ℝ)} =
          ((n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) *
            (ν.real {z : ℤ | u * a n ≤ (z : ℝ)} /
              ν.real {z : ℤ | a n ≤ (z : ℝ)}) := by
        field_simp [(hν.nonstrict_tail_pos (a n)).ne']
      _ = ((n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) *
          (scaledNonstrictTail ν (u * a n) / scaledNonstrictTail ν (a n)) * (1 / u) := by
        rw [← hfactor, ← hfactor']
        ring
  rw [heq]
  have hnorm : 0 ≤ (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)} :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hratio : 0 ≤ scaledNonstrictTail ν (u * a n) / scaledNonstrictTail ν (a n) :=
    div_nonneg (scaledNonstrictTail_nonneg ν _ hua0) (scaledNonstrictTail_pos hν ha0).le
  calc
    ((n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) *
        (scaledNonstrictTail ν (u * a n) / scaledNonstrictTail ν (a n)) * (1 / u) ≤
        2 * (C * u ^ (-(1 / 2 : ℝ))) * (1 / u) := by gcongr
    _ = (2 * C) * u ^ (-(3 / 2 : ℝ)) := by
      rw [show (1 : ℝ) / u = u ^ (-1 : ℝ) by simp [Real.rpow_neg_one]]
      rw [show (-(3 / 2 : ℝ)) = (-(1 / 2 : ℝ)) + (-1 : ℝ) by ring, Real.rpow_add hu]
      ring

end
end BGW.StableTrees.IndexOne
