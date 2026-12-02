/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The killed interval operator of a symmetric Laplace walk

Implementation helpers for the critical deterministic d-ary progeny estimates. For a tilt
`0 < ρ < 1/2` and the complementary rate `a = 1 - ρ`, the step of the tilted spine walk of the
critical shared-shift model is the symmetric Laplace law with rate `a`. This module computes its
interval operator on `[0, L]`: the affine upper-exit profile, the weighted lower-exit profile and
a comparison function for the occupation near the upper barrier ([AidekonHuZindy2013],
Proposition 3 and Lemmas 13--14, as used by [Kortchemski2013], §4).

The arguments are copied from the private binary helpers of `CriticalProgenyMomentsAuxLaplace`,
`CriticalProgenyMomentsAuxLower` and `CriticalProgenyMomentsAuxPotential`, with the binary tilt
`√2 - 1` and rate `2 - √2` replaced by the parameters `(ρ, a)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Interval Topology

namespace BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-! ## Parameters and the Laplace law -/

/-- Critical parameters: a tilt `0 < ρ < 1/2` and the complementary decay rate `a = 1 - ρ`. -/
structure TiltParams (ρ a : ℝ) : Prop where
  /-- The tilt is positive. -/
  rho_pos : 0 < ρ
  /-- The tilt is smaller than one half. -/
  rho_lt_half : ρ < 1 / 2
  /-- The decay rate is complementary to the tilt. -/
  a_eq : a = 1 - ρ

namespace TiltParams

variable {ρ a : ℝ}

/-- The decay rate is positive. -/
theorem a_pos (h : TiltParams ρ a) : 0 < a := by
  rw [h.a_eq]
  linarith [h.rho_lt_half]

/-- The tilt is smaller than the decay rate. -/
theorem rho_lt_a (h : TiltParams ρ a) : ρ < a := by
  rw [h.a_eq]
  linarith [h.rho_lt_half]

/-- The tilt is at most one. -/
theorem rho_le_one (h : TiltParams ρ a) : ρ ≤ 1 := by linarith [h.rho_lt_half]

end TiltParams

/-- The symmetric Laplace law with rate `a`: volume density `a / 2 * exp (-a |u|)`.
The intended probabilistic domain is `0 < a`; at `a = 0` the density and hence the measure
are zero. -/
def laplaceLaw (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)))

/-- The average of `f` over `[0, L]` against the Laplace kernel of rate `a` centred at `x`. -/
def laplaceAvg (a L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ z in 0..L, (a / 2 * Real.exp (-a * |z - x|)) * f z

/-- The Laplace average of `f - f'' / a²` reduces to boundary terms (copied from the binary
`avg_sub_deriv`). -/
theorem laplaceAvg_sub_deriv
    {a L x : ℝ} (ha : a ≠ 0) (hx : 0 ≤ x) (hxL : x ≤ L)
    {f g h : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (g z) z)
    (hg : ∀ z, HasDerivAt g (h z) z) (hh : Continuous h) :
    laplaceAvg a L x (fun z => f z - h z / a ^ 2) =
      f x - Real.exp (-a * x) * (f 0 - g 0 / a) / 2 -
        Real.exp (-a * (L - x)) * (f L + g L / a) / 2 := by
  have hf' : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hleft : ∀ z, HasDerivAt
      (fun z => Real.exp (a * (z - x)) * (f z - g z / a) / 2)
      (a / 2 * Real.exp (a * (z - x)) * (f z - h z / a ^ 2)) z := by
    intro z
    have he := (((hasDerivAt_id z).sub_const x).const_mul a).exp
    convert (he.mul ((hf z).sub ((hg z).div_const a))).div_const 2 using 1
    · rfl
    · simp only [id_eq, Pi.sub_apply]
      field_simp [ha]
      ring
  have hright : ∀ z, HasDerivAt
      (fun z => -Real.exp (-a * (z - x)) * (f z + g z / a) / 2)
      (a / 2 * Real.exp (-a * (z - x)) * (f z - h z / a ^ 2)) z := by
    intro z
    have he := (((hasDerivAt_id z).sub_const x).const_mul (-a)).exp.neg
    convert (he.mul ((hf z).add ((hg z).div_const a))).div_const 2 using 1
    · rfl
    · simp only [id_eq, Pi.add_apply, Pi.neg_apply]
      field_simp [ha]
      ring
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun z _ => hleft z) (by apply Continuous.intervalIntegrable; fun_prop)
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := L)
    (fun z _ => hright z) (by apply Continuous.intervalIntegrable; fun_prop)
  unfold laplaceAvg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := x) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_congr (g := fun z =>
    a / 2 * Real.exp (a * (z - x)) * (f z - h z / a ^ 2)) (fun z hz => by
      rw [Set.uIcc_of_le hx] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), neg_mul, mul_neg, neg_neg])]
  rw [intervalIntegral.integral_congr (a := x) (b := L) (g := fun z =>
    a / 2 * Real.exp (-a * (z - x)) * (f z - h z / a ^ 2)) (fun z hz => by
      rw [Set.uIcc_of_le hxL] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)])]
  rw [hl, hr]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, neg_mul, zero_sub, mul_neg]
  ring

/-- Integrating a nonnegative continuous profile on the box against the Laplace step gives the
Laplace average (copied from the binary `lintegral_box_Q`). -/
theorem lintegral_box_laplace {a L x : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ z ∈ Icc 0 L, 0 ≤ f z) :
    (∫⁻ u, (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u) ∂laplaceLaw a) =
      ENNReal.ofReal (laplaceAvg a L x f) := by
  have hm : Measurable (fun u : ℝ =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u)) :=
    (hf.measurable.ennreal_ofReal.indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  rw [laplaceLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  have he : (fun u : ℝ => x + u ∈ Icc 0 L) = fun u => u ∈ Icc (-x) (L - x) := by
    funext u
    simp only [mem_Icc]
    exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hfun : (fun u : ℝ =>
      ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
        (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u)) =
      (Icc (-x) (L - x)).indicator
        (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|) * f (x + u))) := by
    funext u
    have hiff : x + u ∈ Icc 0 L ↔ u ∈ Icc (-x) (L - x) := Iff.of_eq (congrFun he u)
    by_cases hu : x + u ∈ Icc 0 L
    · rw [indicator_of_mem hu, indicator_of_mem (hiff.mp hu)]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ a / 2 * Real.exp (-a * |u|))]
    · rw [indicator_of_notMem hu, indicator_of_notMem (mt hiff.mpr hu), mul_zero]
  simp only [Pi.mul_apply]
  rw [hfun, lintegral_indicator measurableSet_Icc]
  have hle : -x ≤ L - x := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hshift := intervalIntegral.integral_comp_add_right
      (a := -x) (b := L - x) (fun z => a / 2 * Real.exp (-a * |z - x|) * f z) x
    simpa [laplaceAvg, add_comm x, sub_add_cancel] using hshift
  · exact (by fun_prop : Continuous (fun u : ℝ =>
      a / 2 * Real.exp (-a * |u|) * f (x + u))).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hfu : 0 ≤ f (x + u) := hf0 _ (by simpa only [congrFun he u] using hu)
    exact mul_nonneg (by positivity) hfu

/-- The Laplace upper tail beyond a nonnegative level (copied from the binary `Q_Ioi`). -/
theorem laplaceLaw_Ioi {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    laplaceLaw a (Ioi u) = ENNReal.ofReal (Real.exp (-a * u) / 2) := by
  rw [laplaceLaw, withDensity_apply _ measurableSet_Ioi]
  have he : (fun z : ℝ => ENNReal.ofReal (a / 2 * Real.exp (-a * |z|))) =ᵐ[
      volume.restrict (Ioi u)] fun z => ENNReal.ofReal (a / 2 * Real.exp (-a * z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [abs_of_nonneg (hu.trans hz.le)]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  · congr 1
    field_simp [ha.ne']
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) u).const_mul _
  · exact ae_of_all _ fun _ => by positivity

/-! ## The upper-exit profile -/

/-- Affine upper-exit probability inside the interval. The defining division is totalized:
it returns zero when `2 + a * L = 0`. -/
def upperProfile (a L x : ℝ) : ℝ := (1 + a * x) / (2 + a * L)

/-- The upper-exit probability including starts outside the interval. -/
def upperBoundary (a L x : ℝ) : ℝ≥0∞ :=
  if x ∈ Icc 0 L then ENNReal.ofReal (upperProfile a L x) else if L < x then 1 else 0

/-- The upper boundary function is measurable. -/
theorem measurable_upperBoundary (a L : ℝ) : Measurable (upperBoundary a L) := by
  unfold upperBoundary upperProfile
  exact Measurable.ite measurableSet_Icc (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

/-- The affine profile is harmonic for the killed Laplace walk (copied from the binary
`lintegral_upperBoundary`). -/
theorem lintegral_upperBoundary {a L x : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 L) :
    (∫⁻ u, upperBoundary a L (x + u) ∂laplaceLaw a) =
      ENNReal.ofReal (upperProfile a L x) := by
  have hL := hx.1.trans hx.2
  have he : (fun u : ℝ => upperBoundary a L (x + u)) = fun u =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (upperProfile a L z)) (x + u) +
        (Ioi (L - x)).indicator 1 u := by
    funext u
    by_cases hx' : x + u ∈ Icc 0 L
    · have hn : ¬ L - x < u := by linarith [hx'.2]
      have hn' : u ∉ Ioi (L - x) := hn
      simp [upperBoundary, hx', hn']
    · have hiff : L - x < u ↔ L < x + u := by constructor <;> intro h <;> linarith
      simp [upperBoundary, hx', indicator_apply, hiff]
  have hm : Measurable (fun u : ℝ =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (upperProfile a L z)) (x + u)) :=
    ((by unfold upperProfile; fun_prop : Measurable (fun z => ENNReal.ofReal
      (upperProfile a L z))).indicator measurableSet_Icc).comp
        (measurable_const.add measurable_id)
  rw [he, lintegral_add_left hm,
    lintegral_indicator_one measurableSet_Ioi, laplaceLaw_Ioi ha (sub_nonneg.mpr hx.2),
    lintegral_box_laplace ha hL (by unfold upperProfile; fun_prop)
      (fun z hz => by unfold upperProfile; have := hz.1; positivity)]
  have hnonneg : 0 ≤ laplaceAvg a L x (upperProfile a L) := by
    apply intervalIntegral.integral_nonneg hL
    intro z hz
    have := hz.1
    unfold upperProfile
    positivity
  rw [← ENNReal.ofReal_add hnonneg (by positivity)]
  congr 1
  have ha' := ha.ne'
  have hd : 2 + a * L ≠ 0 := by positivity
  have h₁ (z : ℝ) : HasDerivAt (upperProfile a L) (a / (2 + a * L)) z := by
    unfold upperProfile
    convert ((hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul a)).div_const
      (2 + a * L) using 1
    · rfl
    · ring
  have h₂ (z : ℝ) : HasDerivAt (fun _ => a / (2 + a * L)) 0 z := hasDerivAt_const _ _
  have h := laplaceAvg_sub_deriv ha' hx.1 hx.2 h₁ h₂ continuous_const
  simp only [zero_div, sub_zero] at h
  rw [h]
  have hratio (r d : ℝ) (hr : r ≠ 0) : r / d / r = 1 / d := by
    rw [div_right_comm, div_self hr]
  have hl : upperProfile a L 0 - (a / (2 + a * L)) / a = 0 := by
    rw [hratio a _ ha']
    simp [upperProfile]
  have hr : upperProfile a L L + (a / (2 + a * L)) / a = 1 := by
    rw [hratio a _ ha', upperProfile, ← add_div]
    convert div_self hd using 1
    ring
  rw [hl, hr]
  ring

/-! ## The weighted lower-exit profile -/

/-- The expected exponential weight of the tilted walk's lower overshoot. The defining
division returns zero when `a - ρ = 0`. -/
def overshootFactor (ρ a : ℝ) : ℝ := a / (a - ρ)

/-- The overshoot factor is positive. -/
theorem overshootFactor_pos {ρ a : ℝ} (h : TiltParams ρ a) : 0 < overshootFactor ρ a :=
  div_pos h.a_pos (sub_pos.mpr h.rho_lt_a)

/-- The overshoot factor is at least one. -/
theorem one_le_overshootFactor {ρ a : ℝ} (h : TiltParams ρ a) : 1 ≤ overshootFactor ρ a := by
  unfold overshootFactor
  apply (le_div_iff₀ (sub_pos.mpr h.rho_lt_a)).2
  linarith [h.rho_pos]

/-- The weighted lower-exit probability inside the interval. This totalized profile is zero
when either denominator of `overshootFactor` or `upperProfile` vanishes. -/
def lowerProfile (ρ a L z : ℝ) : ℝ := overshootFactor ρ a * upperProfile a L (L - z)

/-- The exponentially weighted lower tail of the Laplace step (copied from the binary
`lintegral_Q_lower_tail`). -/
theorem lintegral_laplace_lower_tail {ρ a x : ℝ} (h : TiltParams ρ a) (hx : 0 ≤ x) :
    (∫⁻ u in Iio (-x), ENNReal.ofReal (Real.exp (-ρ * (x + u))) ∂laplaceLaw a) =
      ENNReal.ofReal (overshootFactor ρ a * Real.exp (-a * x) / 2) := by
  have ha := h.a_pos
  have hd := sub_pos.mpr h.rho_lt_a
  rw [laplaceLaw, restrict_withDensity measurableSet_Iio,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hfun : (fun u : ℝ => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
      ENNReal.ofReal (Real.exp (-ρ * (x + u)))) =ᵐ[volume.restrict (Iio (-x))] fun u =>
        ENNReal.ofReal ((a / 2 * Real.exp (-ρ * x)) * Real.exp ((a - ρ) * u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
    change u < -x at hu
    rw [abs_of_nonpos (by linarith : u ≤ 0),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ a / 2 * Real.exp (-a * -u))]
    congr 1
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply]
  have hint : IntegrableOn (fun u : ℝ => Real.exp ((a - ρ) * u)) (Iio (-x)) :=
    (integrableOn_exp_mul_Iic hd (-x)).mono_set Iio_subset_Iic_self
  rw [lintegral_congr_ae hfun, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hd]
  · congr 1
    rw [mul_div_assoc, ← mul_div_assoc, mul_assoc, ← Real.exp_add]
    have he : -ρ * x + (a - ρ) * -x = -a * x := by ring
    rw [he, overshootFactor]
    ring
  · exact hint.const_mul _
  · exact ae_of_all _ fun _ => by positivity

/-- The tilted lower-exit weight including starts outside the interval. -/
def lowerBoundary (ρ a L z : ℝ) : ℝ≥0∞ :=
  if z ∈ Icc 0 L then ENNReal.ofReal (lowerProfile ρ a L z)
  else if z < 0 then ENNReal.ofReal (Real.exp (-ρ * z)) else 0

/-- The lower boundary function is measurable. -/
theorem measurable_lowerBoundary (ρ a L : ℝ) : Measurable (lowerBoundary ρ a L) := by
  unfold lowerBoundary lowerProfile upperProfile
  exact Measurable.ite measurableSet_Icc (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) measurable_const)

/-- The weighted lower-exit profile is harmonic for the killed Laplace walk (copied from the
binary `lintegral_lowerBoundary`). -/
theorem lintegral_lowerBoundary {ρ a L x : ℝ} (hp : TiltParams ρ a) (hx : x ∈ Icc 0 L) :
    (∫⁻ u, lowerBoundary ρ a L (x + u) ∂laplaceLaw a) =
      ENNReal.ofReal (lowerProfile ρ a L x) := by
  have hL := hx.1.trans hx.2
  have ha := hp.a_pos
  have hc := overshootFactor_pos hp
  have hd : 0 < 2 + a * L := by positivity
  have hcont : Continuous (lowerProfile ρ a L) := by
    unfold lowerProfile upperProfile
    fun_prop
  have hnonneg (z : ℝ) (hz : z ∈ Icc 0 L) : 0 ≤ lowerProfile ρ a L z := by
    have := sub_nonneg.mpr hz.2
    unfold lowerProfile upperProfile
    positivity
  have he : (fun u : ℝ => lowerBoundary ρ a L (x + u)) = fun u =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (lowerProfile ρ a L z)) (x + u) +
        (Iio (-x)).indicator (fun u => ENNReal.ofReal (Real.exp (-ρ * (x + u)))) u := by
    funext u
    by_cases hx' : x + u ∈ Icc 0 L
    · have hn : u ∉ Iio (-x) := by
        change ¬u < -x
        linarith [hx'.1]
      simp [lowerBoundary, hx', hn]
    · have hiff : u < -x ↔ x + u < 0 := by constructor <;> intro h <;> linarith
      simp [lowerBoundary, hx', indicator_apply, hiff]
  have hm : Measurable (fun u : ℝ =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (lowerProfile ρ a L z)) (x + u)) :=
    (hcont.measurable.ennreal_ofReal.indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  rw [he, lintegral_add_left hm, lintegral_indicator measurableSet_Iio,
    lintegral_laplace_lower_tail hp hx.1, lintegral_box_laplace ha hL hcont hnonneg]
  have hAvg : 0 ≤ laplaceAvg a L x (lowerProfile ρ a L) := by
    apply intervalIntegral.integral_nonneg hL
    intro z hz
    exact mul_nonneg (by positivity) (hnonneg z hz)
  rw [← ENNReal.ofReal_add hAvg (by positivity)]
  congr 1
  let d := -overshootFactor ρ a * a / (2 + a * L)
  have h₁ (z : ℝ) : HasDerivAt (lowerProfile ρ a L) d z := by
    unfold lowerProfile upperProfile d
    have h := (hasDerivAt_const z L).sub (hasDerivAt_id z)
    convert (((hasDerivAt_const z (1 : ℝ)).add (h.const_mul a)).div_const
      (2 + a * L)).const_mul (overshootFactor ρ a) using 1
    · rfl
    · simp
      ring
  have h₂ (z : ℝ) : HasDerivAt (fun _ => d) 0 z := hasDerivAt_const _ _
  have h := laplaceAvg_sub_deriv ha.ne' hx.1 hx.2 h₁ h₂ continuous_const
  simp only [zero_div, sub_zero] at h
  rw [h]
  have hdiv : d / a = -overshootFactor ρ a / (2 + a * L) := by
    unfold d
    rw [div_right_comm, mul_div_cancel_right₀ _ ha.ne']
  have hleft : lowerProfile ρ a L 0 - d / a = overshootFactor ρ a := by
    rw [hdiv, lowerProfile, upperProfile, sub_zero, ← mul_div_assoc, ← sub_div]
    rw [show overshootFactor ρ a * (1 + a * L) - -overshootFactor ρ a =
      overshootFactor ρ a * (2 + a * L) by ring, mul_div_cancel_right₀ _ hd.ne']
  have hright : lowerProfile ρ a L L + d / a = 0 := by
    rw [hdiv, lowerProfile, upperProfile, sub_self, mul_zero, add_zero, mul_one_div,
      neg_div, add_neg_cancel]
  rw [hleft, hright]
  ring

/-! ## A comparison function for the occupation near the upper barrier -/

/-- The exponential weight towards the top of the box. -/
def reward (ρ L x : ℝ) : ℝ := Real.exp (-(ρ / 4) * (L - x))

/-- An exponential weight towards the top is dominated by the upper-exit profile (copied from
the binary `exp_reward_le_upper`). -/
theorem exp_reward_le_upper {a L x b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc 0 L) :
    Real.exp (-b * (L - x)) ≤ (2 + 2 * a / b) * upperProfile a L x := by
  have hL := hx.1.trans hx.2
  have hC : (2 : ℝ) ≤ 2 + 2 * a / b := by linarith [show 0 ≤ 2 * a / b by positivity]
  have hD : 0 < 2 + a * L := by positivity
  unfold upperProfile
  rw [← mul_div_assoc, le_div_iff₀ hD]
  by_cases h : L / 2 ≤ x
  · calc
      _ ≤ 1 * (2 + a * L) := by
        gcongr
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (sub_nonneg.mpr hx.2))
      _ ≤ 2 * (1 + a * x) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by have := hx.1; positivity)
  · have hE : Real.exp (-b * (L - x)) ≤ (1 + b * (L / 2))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      apply inv_anti₀ (by positivity)
      linarith [Real.add_one_le_exp (b * (L - x)),
        mul_le_mul_of_nonneg_left (show L / 2 ≤ L - x by linarith) hb.le]
    calc
      _ ≤ (1 + b * (L / 2))⁻¹ * (2 + a * L) :=
        mul_le_mul_of_nonneg_right hE hD.le
      _ ≤ 2 + 2 * a / b := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
        have he : (2 + 2 * a / b) * (1 + b * (L / 2)) =
            (2 + a * L) + (2 * a / b + b * L) := by field_simp; ring
        rw [he]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by
        have := mul_nonneg ha.le hx.1
        nlinarith [mul_nonneg (show 0 ≤ 2 + 2 * a / b by positivity) this]

/-- The Robin condition at the lower end (copied from the binary `robin_left`). -/
theorem robin_left (a b L K A e : ℝ) (ha : a ≠ 0) (hd : 2 + a * L ≠ 0) :
    let B := K * (1 - b / a) * e
    (A + B * (1 + a * L)) / (2 + a * L) - K * e -
      ((A - B) * a / (2 + a * L) - K * b * e) / a = 0 := by
  dsimp only
  field_simp [ha, hd]
  ring

/-- The Robin condition at the upper end (copied from the binary `robin_right`). -/
theorem robin_right (a b L K B D : ℝ) (ha : a ≠ 0) (hd : 2 + a * L ≠ 0) :
    let A := K * (1 + b / a + D)
    (A - B) * a / (2 + a * L) * L + (A + B * (1 + a * L)) / (2 + a * L) - K +
      ((A - B) * a / (2 + a * L) - K * b) / a = K * D := by
  dsimp only
  field_simp [ha, hd]
  ring

/-- A supersolution for the occupation weighted by `reward`, bounded by a multiple of the
upper-exit profile, uniformly in the barrier (copied from the binary
`exists_occupation_bound`). -/
theorem exists_occupation_bound {ρ a : ℝ} (hp : TiltParams ρ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ L ≥ 0, ∃ F : ℝ → ℝ≥0∞, Measurable F ∧
      (∀ x ∉ Icc 0 L, F x = 0) ∧ ∀ x ∈ Icc 0 L,
        ENNReal.ofReal (reward ρ L x) + (∫⁻ u, F (x + u) ∂laplaceLaw a) ≤ F x ∧
          F x ≤ ENNReal.ofReal (C * upperProfile a L x) := by
  let b := ρ / 4
  have hb : 0 < b := by dsimp [b]; linarith [hp.rho_pos]
  have ha := hp.a_pos
  have hba : b ≤ a := by rw [hp.a_eq]; dsimp [b]; linarith [hp.rho_lt_half]
  have hd : 0 ≤ 1 - b / a := by rw [sub_nonneg, div_le_iff₀ ha, one_mul]; exact hba
  let K := (a / b) ^ 2
  let D := 2 + 2 * a / b
  let A := K * (1 + b / a + D)
  have hK : 0 ≤ K := sq_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A, K]; positivity
  refine ⟨A + K * (1 - b / a) * D + D, by positivity, fun L hL => ?_⟩
  let E (z : ℝ) := Real.exp (-b * (L - z))
  let B := K * (1 - b / a) * E 0
  let denom := 2 + a * L
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let m := (A - B) * a / denom
  let k := (A + B * (1 + a * L)) / denom
  let q (z : ℝ) := m * z + k - K * E z
  let dq (z : ℝ) := m - K * b * E z
  let ddq (z : ℝ) := -a ^ 2 * E z
  have hB : 0 ≤ B := by dsimp [B, E]; positivity
  have hq (z : ℝ) : q z =
      A * upperProfile a L z + B * upperProfile a L (L - z) - K * E z := by
    unfold q m k upperProfile denom
    ring
  have hq0 (z : ℝ) (hz : z ∈ Icc 0 L) : 0 ≤ q z := by
    have hu : 0 ≤ upperProfile a L z := by unfold upperProfile; have := hz.1; positivity
    have hv : 0 ≤ upperProfile a L (L - z) := by
      unfold upperProfile
      have := sub_nonneg.mpr hz.2
      positivity
    have hw := mul_le_mul_of_nonneg_left (exp_reward_le_upper ha hb hz) hK
    change K * E z ≤ K * (D * upperProfile a L z) at hw
    rw [hq]
    have he : K * D ≤ A := by
      dsimp [A]
      apply mul_le_mul_of_nonneg_left _ hK
      linarith [div_nonneg hb.le ha.le]
    nlinarith [mul_le_mul_of_nonneg_right he hu, mul_nonneg hB hv]
  have hcont : Continuous (fun z => q z + E z) := by unfold q E; fun_prop
  let F := (Icc 0 L).indicator (fun z => ENNReal.ofReal (q z + E z))
  refine ⟨F, hcont.measurable.ennreal_ofReal.indicator measurableSet_Icc,
    fun z hz => indicator_of_notMem hz _, fun x hx => ⟨?_, ?_⟩⟩
  · have he (z : ℝ) : HasDerivAt E (b * E z) z := by
      unfold E
      convert ((((hasDerivAt_const z L).sub (hasDerivAt_id z)).const_mul (-b)).exp) using 1
      · rfl
      · simp only [zero_sub, neg_mul, mul_neg, mul_one, neg_neg, Pi.sub_apply, id_eq]
        exact mul_comm _ _
    have hq' (z : ℝ) : HasDerivAt q (dq z) z := by
      unfold q dq
      convert (((hasDerivAt_id z).const_mul m).add_const k).sub ((he z).const_mul K) using 1
      · rfl
      · ring
    have hdq' (z : ℝ) : HasDerivAt dq (ddq z) z := by
      unfold dq ddq
      convert (hasDerivAt_const z m).sub ((he z).const_mul (K * b)) using 1
      dsimp [K]
      field_simp [hb.ne']
      ring
    have hddq (z : ℝ) : q z - ddq z / a ^ 2 = q z + E z := by
      have hh (v y f : ℝ) (hv : v ≠ 0) : f - (-v ^ 2 * y) / v ^ 2 = f + y := by
        field_simp [hv]
        ring
      exact hh a (E z) (q z) ha.ne'
    have hRobin₀ : q 0 - dq 0 / a = 0 := by
      simpa only [q, dq, m, k, denom, B, mul_zero, zero_add] using
        robin_left a b L K A (E 0) ha.ne' hdenom.ne'
    have hRobinL : 0 ≤ q L + dq L / a := by
      have heq : q L + dq L / a = K * D := by
        simpa only [q, dq, m, k, denom, A, E, sub_self, mul_zero, Real.exp_zero, mul_one] using
          robin_right a b L K B D ha.ne' hdenom.ne'
      rw [heq]
      positivity
    have heq := laplaceAvg_sub_deriv ha.ne' hx.1 hx.2 hq' hdq' (by unfold ddq E; fun_prop)
    simp_rw [hddq] at heq
    have hle : laplaceAvg a L x (fun z => q z + E z) ≤ q x := by
      rw [heq, hRobin₀]
      nlinarith [mul_nonneg (Real.exp_nonneg (-a * (L - x))) hRobinL]
    change ENNReal.ofReal (E x) + (∫⁻ u, F (x + u) ∂laplaceLaw a) ≤ F x
    rw [lintegral_box_laplace ha hL hcont
      (fun z hz => add_nonneg (hq0 z hz) (Real.exp_nonneg _))]
    refine add_le_add_right (ENNReal.ofReal_le_ofReal hle) _ |>.trans ?_
    simp only [F, indicator_of_mem hx]
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (hq0 x hx), add_comm]
  · have hu := exp_reward_le_upper ha hb hx
    change E x ≤ D * upperProfile a L x at hu
    have hv : upperProfile a L (L - x) ≤ 1 := by
      unfold upperProfile
      rw [div_le_iff₀ hdenom, one_mul]
      nlinarith [mul_nonneg ha.le hx.1]
    have hE : E 0 ≤ E x := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hb.le hx.1])
    simp only [F, indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    rw [hq]
    have h₁ := mul_le_mul_of_nonneg_left hv hB
    have h₂ := mul_le_mul_of_nonneg_left (hE.trans hu)
      (mul_nonneg hK hd)
    change B ≤ K * (1 - b / a) * _ at h₂
    nlinarith [mul_nonneg hK (Real.exp_nonneg (-b * (L - x)))]

end BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
