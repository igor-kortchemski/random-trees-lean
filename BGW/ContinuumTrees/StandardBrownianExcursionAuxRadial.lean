/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianBridge

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Radial transitions of the three-dimensional Gaussian chain

The radius of a three-dimensional Gaussian random walk started at a point of radius `x` moves in
one step of variance `h` to radius `y > 0` with density `(y / x) (p_h(y - x) - p_h(y + x))`,
and with density `2 y² p_h(y) / h` from the origin. The one-step formula is proved on the first
axis by splitting `ℝ³` as a line times a plane, integrating the plane in polar coordinates and
substituting the radius; a Householder reflection moves an arbitrary starting point to the axis.

Iterating backwards in time, integrals of functions of the radii of the whole Gaussian chain are
the corresponding integrals against the product of radial kernels (`lump`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace BGW.ContinuumTrees.StandardBrownianExcursion.Radial

/-- Splitting `Fin 3 → ℝ` as a line times a plane. -/
private theorem lintegral_fin_three (F : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    ∫⁻ y : Fin 3 → ℝ, F (y 0) (y 1) (y 2) = ∫⁻ z, ∫⁻ ab : ℝ × ℝ, F z ab.1 ab.2 := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  rw [volume_pi, ← h1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hm : Measurable (fun p : ℝ × (Fin 2 → ℝ) => F p.1 (p.2 0) (p.2 1)) := by
    have h : Measurable (fun p : ℝ × (Fin 2 → ℝ) => ((p.1, p.2 0, p.2 1) : ℝ × ℝ × ℝ)) := by
      fun_prop
    exact hF.comp h
  have hfun : (fun p : ℝ × (Fin 2 → ℝ) =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p 0)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p 1)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p 2)) =
      fun p => F p.1 (p.2 0) (p.2 1) := by
    funext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    rfl
  rw [hfun, lintegral_prod _ hm.aemeasurable]
  congr 1
  funext z
  have h2' := h2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun w : Fin 2 → ℝ => F z (w 0) (w 1))
  rw [← volume_pi, ← h2']
  rfl

/-- Integrating a radial function on the plane. -/
private theorem lintegral_radial_plane (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ab : ℝ × ℝ, G (ab.1 ^ 2 + ab.2 ^ 2) =
      ∫⁻ ρ in Ioi 0, ENNReal.ofReal (2 * π * ρ) * G (ρ ^ 2) := by
  rw [← lintegral_comp_polarCoord_symm]
  have hpol (p : ℝ × ℝ) : G ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      G (p.1 ^ 2) := by
    congr 1
    simp only [polarCoord_symm_apply]
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  simp_rw [hpol]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 • G (p.1 ^ 2) = _
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • G (p.1 ^ 2)) := by fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  simp only [smul_eq_mul, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo]
  rw [mul_comm (ENNReal.ofReal ρ * G (ρ ^ 2)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
  congr 2
  ring

/-- The substitution `y = √(z² + ρ²)` on the half-line. -/
private theorem lintegral_Ioi_sqrt (z : ℝ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * G (√(z ^ 2 + ρ ^ 2)) =
      ∫⁻ y in Ioi |z|, ENNReal.ofReal y * G y := by
  set f : ℝ → ℝ := fun ρ => √(z ^ 2 + ρ ^ 2)
  have hpos (ρ : ℝ) (hρ : 0 < ρ) : 0 < z ^ 2 + ρ ^ 2 := by positivity
  have himage : f '' Ioi 0 = Ioi |z| := by
    ext y
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      rw [mem_Ioi, Real.lt_sqrt (abs_nonneg z), sq_abs]
      have : 0 < ρ ^ 2 := by have : (0 : ℝ) < ρ := hρ; positivity
      linarith
    · intro hy
      rw [mem_Ioi] at hy
      have hz : z ^ 2 < y ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hy (abs_nonneg z) two_ne_zero
      refine ⟨√(y ^ 2 - z ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
      simp only [f]
      rw [Real.sq_sqrt (by linarith), show z ^ 2 + (y ^ 2 - z ^ 2) = y ^ 2 by ring,
        Real.sqrt_sq ((abs_nonneg z).trans hy.le)]
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt f (ρ / f ρ) (Ioi 0) ρ := by
    intro ρ hρ
    have h := ((hasDerivAt_pow 2 ρ).const_add (z ^ 2)).sqrt (hpos ρ hρ).ne'
    refine h.hasDerivWithinAt.congr_deriv ?_
    have hf : f ρ ≠ 0 := (Real.sqrt_pos.mpr (hpos ρ hρ)).ne'
    simp only [f] at hf ⊢
    field_simp
    ring
  have hinj : InjOn f (Ioi 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    have := congrArg (· ^ 2) hab
    simp only [f, Real.sq_sqrt (hpos a ha').le, Real.sq_sqrt (hpos b hb').le] at this
    nlinarith
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ' : (0 : ℝ) < ρ := hρ
  have hf : 0 < f ρ := Real.sqrt_pos.mpr (hpos ρ hρ')
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (div_pos hρ' hf),
    div_mul_cancel₀ _ hf.ne']

/-- Exchanging the order of integration over `{(z, y) | |z| < y}`. -/
private theorem lintegral_swap_abs (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    ∫⁻ z, ∫⁻ y in Ioi |z|, H z y = ∫⁻ y in Ioi 0, ∫⁻ z in Ioo (-y) y, H z y := by
  have key (z y : ℝ) : (Ioi |z|).indicator (H z) y =
      (Ioo (-y) y).indicator (fun z => H z y) z := by
    simp only [indicator, mem_Ioi, mem_Ioo, ← abs_lt]
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} :=
    measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd
  have hfun : Function.uncurry (fun z y => (Ioi |z|).indicator (H z) y) =
      {p : ℝ × ℝ | |p.1| < p.2}.indicator (Function.uncurry H) := by
    funext p
    simp only [Function.uncurry, indicator, mem_Ioi, mem_ofPred_eq]
  calc ∫⁻ z, ∫⁻ y in Ioi |z|, H z y
      = ∫⁻ z, ∫⁻ y, (Ioi |z|).indicator (H z) y := by
        congr 1; funext z; rw [lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ y, ∫⁻ z, (Ioi |z|).indicator (H z) y := by
        apply lintegral_lintegral_swap
        rw [hfun]
        exact (hH.indicator hS).aemeasurable
    _ = ∫⁻ y, ∫⁻ z in Ioo (-y) y, H z y := by
        congr 1; funext y
        simp_rw [key]
        rw [lintegral_indicator measurableSet_Ioo]
    _ = ∫⁻ y in Ioi 0, ∫⁻ z in Ioo (-y) y, H z y := by
        rw [← lintegral_indicator measurableSet_Ioi]
        congr 1; funext y
        by_cases hy : 0 < y
        · simp [indicator, hy]
        · simp [indicator, hy]

/-- The exponential integral over a symmetric interval. -/
private theorem lintegral_Ioo_exp (a y : ℝ) (hy : 0 < y) :
    ∫⁻ z in Ioo (-y) y, ENNReal.ofReal (exp (a * z)) =
      ENNReal.ofReal (if a = 0 then 2 * y else (exp (a * y) - exp (-(a * y))) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
    (ae_of_all _ fun z => (exp_pos _).le)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with ha
  · simp [ha]
    ring
  · rw [intervalIntegral.integral_comp_mul_left (fun z => exp z) ha, integral_exp,
      smul_eq_mul, mul_neg]
    field_simp

/-- The centered Gaussian density of variance `h`, meaningful for `0 < h` (`pdf_eq`). At a
nonpositive time `h` the variance `h.toNNReal` is zero and Mathlib's formula gives the zero
function, which is not a density. -/
noncomputable def pdf (h a : ℝ) : ℝ := gaussianPDFReal 0 h.toNNReal a

theorem pdf_eq {h : ℝ} (hh : 0 < h) (a : ℝ) :
    pdf h a = (√(2 * π * h))⁻¹ * exp (-a ^ 2 / (2 * h)) := by
  simp [pdf, gaussianPDFReal, Real.coe_toNNReal _ hh.le, mul_assoc]

theorem measurable_pdf (h : ℝ) : Measurable (pdf h) := measurable_gaussianPDFReal 0 _

/-- The transition density of the radius of a three-dimensional Brownian motion, from radius
`x ≥ 0` to radius `y`, over time `h > 0`; the first branch is the formula from the origin.
It is a density with respect to Lebesgue measure restricted to positive target radii `y > 0`
(`lump` integrates against it over `Ioi 0`); its values at `y ≤ 0` carry no meaning. At a
nonpositive time `h` it is the zero formula inherited from `pdf`. -/
noncomputable def radialKernel (h x y : ℝ) : ℝ :=
  if x = 0 then 2 * y ^ 2 * pdf h y / h else y / x * (pdf h (y - x) - pdf h (y + x))

/-- One step of the radial chain, started on the first axis. -/
private theorem axis_step (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x) (Φ : ℝ → ℝ≥0∞)
    (hΦ : Measurable Φ) :
    ∫⁻ y : Fin 3 → ℝ, ENNReal.ofReal (pdf h (y 0 - x) * pdf h (y 1) * pdf h (y 2)) *
        Φ (√(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (radialKernel h x r) * Φ r := by
  set s := √(2 * π * h) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * π * h := Real.sq_sqrt (by positivity)
  set A : ℝ → ℝ := fun y => 2 * π * s⁻¹ ^ 3 * y * exp (-(y ^ 2 + x ^ 2) / (2 * h)) with hA
  have hm3 : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal
      (pdf h (p.1 - x) * pdf h p.2.1 * pdf h p.2.2) *
        Φ (√(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) := by
    have := measurable_pdf h
    fun_prop
  rw [lintegral_fin_three (fun z a b => ENNReal.ofReal (pdf h (z - x) * pdf h a * pdf h b) *
    Φ (√(z ^ 2 + a ^ 2 + b ^ 2))) hm3]
  have hinner (z : ℝ) :
      ∫⁻ ab : ℝ × ℝ, ENNReal.ofReal (pdf h (z - x) * pdf h ab.1 * pdf h ab.2) *
        Φ (√(z ^ 2 + ab.1 ^ 2 + ab.2 ^ 2)) =
      ∫⁻ y in Ioi |z|, ENNReal.ofReal (A y) * Φ y * ENNReal.ofReal (exp (x / h * z)) := by
    set G : ℝ → ℝ≥0∞ := fun u =>
      ENNReal.ofReal (pdf h (z - x) * s⁻¹ ^ 2 * exp (-u / (2 * h))) * Φ (√(z ^ 2 + u))
    have hG : Measurable G := by
      have := measurable_pdf h
      fun_prop
    have e1 : (fun ab : ℝ × ℝ => ENNReal.ofReal (pdf h (z - x) * pdf h ab.1 * pdf h ab.2) *
        Φ (√(z ^ 2 + ab.1 ^ 2 + ab.2 ^ 2))) = fun ab => G (ab.1 ^ 2 + ab.2 ^ 2) := by
      funext ab
      simp only [G]
      rw [pdf_eq hh ab.1, pdf_eq hh ab.2, show z ^ 2 + ab.1 ^ 2 + ab.2 ^ 2 =
        z ^ 2 + (ab.1 ^ 2 + ab.2 ^ 2) by ring]
      congr 2
      rw [show pdf h (z - x) * ((√(2 * π * h))⁻¹ * exp (-ab.1 ^ 2 / (2 * h))) *
          ((√(2 * π * h))⁻¹ * exp (-ab.2 ^ 2 / (2 * h))) =
          pdf h (z - x) * s⁻¹ ^ 2 * (exp (-ab.1 ^ 2 / (2 * h)) * exp (-ab.2 ^ 2 / (2 * h))) by
        rw [← hs]; ring, ← exp_add]
      congr 2
      ring
    rw [e1, lintegral_radial_plane G hG]
    set K : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal
      (2 * π * (pdf h (z - x) * s⁻¹ ^ 2 * exp (-(y ^ 2 - z ^ 2) / (2 * h)))) * Φ y
    have e2 : ∫⁻ ρ in Ioi 0, ENNReal.ofReal (2 * π * ρ) * G (ρ ^ 2) =
        ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * K (√(z ^ 2 + ρ ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      have hρ' : (0 : ℝ) < ρ := hρ
      simp only [G, K]
      rw [Real.sq_sqrt (by positivity), show z ^ 2 + ρ ^ 2 - z ^ 2 = ρ ^ 2 by ring,
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hρ'.le]
      congr 2
      ring
    rw [e2, lintegral_Ioi_sqrt z K]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy' : |z| < y := hy
    have hy0 : 0 ≤ y := (abs_nonneg z).trans hy'.le
    simp only [K, A]
    have hreal : y * (2 * π * (pdf h (z - x) * s⁻¹ ^ 2 * exp (-(y ^ 2 - z ^ 2) / (2 * h)))) =
        2 * π * s⁻¹ ^ 3 * y * exp (-(y ^ 2 + x ^ 2) / (2 * h)) * exp (x / h * z) := by
      rw [pdf_eq hh, ← hs, mul_assoc (2 * π * s⁻¹ ^ 3 * y), ← exp_add]
      have : -(z - x) ^ 2 / (2 * h) + -(y ^ 2 - z ^ 2) / (2 * h) =
          -(y ^ 2 + x ^ 2) / (2 * h) + x / h * z := by
        field_simp
        ring
      calc y * (2 * π * (s⁻¹ * exp (-(z - x) ^ 2 / (2 * h)) * s⁻¹ ^ 2 *
            exp (-(y ^ 2 - z ^ 2) / (2 * h))))
          = 2 * π * s⁻¹ ^ 3 * y * (exp (-(z - x) ^ 2 / (2 * h)) *
            exp (-(y ^ 2 - z ^ 2) / (2 * h))) := by ring
        _ = _ := by rw [← exp_add, this]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hy0, hreal, ENNReal.ofReal_mul (by positivity),
      mul_right_comm]
  simp_rw [hinner]
  have hH : Measurable (Function.uncurry fun z y =>
      ENNReal.ofReal (A y) * Φ y * ENNReal.ofReal (exp (x / h * z))) := by
    simp only [A]
    fun_prop
  rw [lintegral_swap_abs _ hH]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_exp _ y hy', mul_right_comm,
    ← ENNReal.ofReal_mul (by simp only [A]; positivity)]
  congr 2
  simp only [A, radialKernel]
  by_cases hx0 : x = 0
  · simp only [hx0, zero_div, ↓reduceIte, pdf_eq hh, ← hs]
    field_simp
    rw [hs2]
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hxh : x / h ≠ 0 := div_ne_zero hx0 hh.ne'
    simp only [hx0, hxh, ↓reduceIte, pdf_eq hh, ← hs]
    have e3 : exp (-(y ^ 2 + x ^ 2) / (2 * h)) * exp (x / h * y) =
        exp (-(y - x) ^ 2 / (2 * h)) := by
      rw [← exp_add]; congr 1; field_simp; ring
    have e4 : exp (-(y ^ 2 + x ^ 2) / (2 * h)) * exp (-(x / h * y)) =
        exp (-(y + x) ^ 2 / (2 * h)) := by
      rw [← exp_add]; congr 1; field_simp; ring
    rw [← e3, ← e4]
    field_simp
    rw [hs2]

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def nsq (y : Fin 3 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

/-- Euclidean inner product on `Fin 3 → ℝ`. -/
private def dot3 (u y : Fin 3 → ℝ) : ℝ := u 0 * y 0 + u 1 * y 1 + u 2 * y 2

theorem nsq_nonneg (y : Fin 3 → ℝ) : 0 ≤ nsq y := by unfold nsq; positivity

private theorem nsq_pos_of_ne {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < nsq v := by
  unfold nsq
  by_contra hle
  apply hv
  funext c
  fin_cases c <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The Householder reflection across the hyperplane orthogonal to `v`. -/
private noncomputable def householder (v : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun y := y - (2 * dot3 v y / nsq v) • v
  map_add' y z := by
    funext c
    simp only [dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' a y := by
    funext c
    simp only [dot3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem householder_apply (v y : Fin 3 → ℝ) (c : Fin 3) :
    householder v y c = y c - 2 * dot3 v y / nsq v * v c := rfl

private theorem householder_involutive {v : Fin 3 → ℝ} (hv : v ≠ 0) (y : Fin 3 → ℝ) :
    householder v (householder v y) = y := by
  have hn := (nsq_pos_of_ne hv).ne'
  funext c
  simp only [householder_apply, dot3]
  unfold nsq at hn ⊢
  field_simp
  ring

private theorem nsq_householder {v : Fin 3 → ℝ} (hv : v ≠ 0) (y : Fin 3 → ℝ) :
    nsq (householder v y) = nsq y := by
  have hn := (nsq_pos_of_ne hv).ne'
  simp only [nsq, householder_apply, dot3]
  unfold nsq at hn
  field_simp
  ring

private theorem measurePreserving_householder {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    MeasurePreserving (householder v) := by
  set d := LinearMap.det (householder v)
  have hcomp : (householder v).comp (householder v) = LinearMap.id :=
    LinearMap.ext fun y => householder_involutive hv y
  have hd : d * d = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |d| = 1 := by
    have h1 : |d| * |d| = 1 := by rw [← abs_mul, hd, abs_one]
    nlinarith [abs_nonneg d]
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd
  refine ⟨(householder v).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hd0, abs_inv, habs, inv_one,
    ENNReal.ofReal_one, one_smul]

theorem prod_pdf_three {h : ℝ} (hh : 0 < h) (y : Fin 3 → ℝ) :
    pdf h (y 0) * pdf h (y 1) * pdf h (y 2) =
      (√(2 * π * h))⁻¹ ^ 3 * exp (-nsq y / (2 * h)) := by
  rw [pdf_eq hh, pdf_eq hh, pdf_eq hh,
    show (√(2 * π * h))⁻¹ * exp (-y 0 ^ 2 / (2 * h)) * ((√(2 * π * h))⁻¹ *
      exp (-y 1 ^ 2 / (2 * h))) * ((√(2 * π * h))⁻¹ * exp (-y 2 ^ 2 / (2 * h))) =
      (√(2 * π * h))⁻¹ ^ 3 * (exp (-y 0 ^ 2 / (2 * h)) * exp (-y 1 ^ 2 / (2 * h)) *
        exp (-y 2 ^ 2 / (2 * h))) by ring, ← exp_add, ← exp_add]
  congr 2
  unfold nsq
  ring

/-- One step of the radial chain from an arbitrary point of `ℝ³`. -/
private theorem radial_step (h : ℝ) (hh : 0 < h) (Y0 : Fin 3 → ℝ) (Φ : ℝ → ℝ≥0∞)
    (hΦ : Measurable Φ) :
    ∫⁻ y : Fin 3 → ℝ, ENNReal.ofReal
        (pdf h (y 0 - Y0 0) * pdf h (y 1 - Y0 1) * pdf h (y 2 - Y0 2)) * Φ (√(nsq y)) =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (radialKernel h (√(nsq Y0)) r) * Φ r := by
  set x := √(nsq Y0)
  set e : Fin 3 → ℝ := fun c => if c = 0 then x else 0
  have he : nsq e = x ^ 2 := by simp [nsq, e]
  have hx2 : x ^ 2 = nsq Y0 := Real.sq_sqrt (nsq_nonneg Y0)
  set F : (Fin 3 → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal
    ((√(2 * π * h))⁻¹ ^ 3 * exp (-nsq (y - Y0) / (2 * h))) * Φ (√(nsq y))
  have hF : Measurable F := by
    simp only [F, nsq]
    fun_prop
  have hLHS : (fun y : Fin 3 → ℝ => ENNReal.ofReal
      (pdf h (y 0 - Y0 0) * pdf h (y 1 - Y0 1) * pdf h (y 2 - Y0 2)) * Φ (√(nsq y))) = F := by
    funext y
    simp only [F]
    rw [← prod_pdf_three hh (y - Y0)]
    rfl
  set G : (Fin 3 → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal
    ((√(2 * π * h))⁻¹ ^ 3 * exp (-nsq (w - e) / (2 * h))) * Φ (√(nsq w))
  have haxis : ∫⁻ w, G w = ∫⁻ r in Ioi 0, ENNReal.ofReal (radialKernel h x r) * Φ r := by
    rw [← axis_step h x hh (Real.sqrt_nonneg _) Φ hΦ]
    congr 1
    funext w
    simp only [G]
    rw [← prod_pdf_three hh (w - e)]
    simp [e, nsq]
  rw [hLHS, ← haxis]
  by_cases hv : e - Y0 = 0
  · have hY : Y0 = e := (sub_eq_zero.mp hv).symm
    simp only [F, G, hY]
  · set v := e - Y0
    have hee : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = Y0 0 ^ 2 + Y0 1 ^ 2 + Y0 2 ^ 2 := by
      have := he.trans hx2
      simpa only [nsq] using this
    have hcoef : 2 * dot3 v e = nsq v := by
      simp only [dot3, nsq, v, Pi.sub_apply]
      linear_combination hee
    have hHe : householder v e = Y0 := by
      have hn := (nsq_pos_of_ne hv).ne'
      funext c
      rw [householder_apply, hcoef, div_self hn, one_mul]
      simp [v]
    rw [← (measurePreserving_householder hv).lintegral_comp hF]
    congr 1
    funext w
    simp only [F, G]
    have hsub : householder v w - Y0 = householder v (w - e) := by
      rw [map_sub, hHe]
    rw [hsub, nsq_householder hv, nsq_householder hv]

/-- The isotropic Gaussian density on `ℝ³` with variance `h` in each coordinate, meaningful for
`0 < h` (`prod_pdf_three`); at a nonpositive time `h` it is the zero formula inherited from
`pdf`. -/
noncomputable def P3 (h : ℝ) (w : Fin 3 → ℝ) : ℝ := pdf h (w 0) * pdf h (w 1) * pdf h (w 2)

private theorem measurable_radialKernel (h : ℝ) :
    Measurable (fun p : ℝ × ℝ => radialKernel h p.1 p.2) := by
  have := measurable_pdf h
  unfold radialKernel
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_ <;>
    fun_prop

private theorem measurable_cons_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (i : Fin (m + 1)) :
    Measurable (fun p : X × (Fin m → X) => (Fin.cons p.1 p.2 : Fin (m + 1) → X) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- Weight of a spatial chain started at `Y0`. -/
noncomputable def spatialW (h : ℕ → ℝ) (Y0 : Fin 3 → ℝ) {m : ℕ} (Y : Fin m → Fin 3 → ℝ) :
    ℝ≥0∞ :=
  ∏ k : Fin m, ENNReal.ofReal (P3 (h k) (Y k - (Fin.cons Y0 Y : Fin (m + 1) → Fin 3 → ℝ)
    k.castSucc))

/-- Weight of a radial chain started at `x`. -/
noncomputable def radialW (h : ℕ → ℝ) (x : ℝ) {m : ℕ} (r : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ k : Fin m, ENNReal.ofReal (radialKernel (h k) ((Fin.cons x r : Fin (m + 1) → ℝ)
    k.castSucc) (r k))

private theorem spatialW_cons (h : ℕ → ℝ) (Y0 y1 : Fin 3 → ℝ) {m : ℕ}
    (Y : Fin m → Fin 3 → ℝ) :
    spatialW h Y0 (Fin.cons y1 Y : Fin (m + 1) → Fin 3 → ℝ) =
      ENNReal.ofReal (P3 (h 0) (y1 - Y0)) * spatialW (fun k => h (k + 1)) y1 Y := by
  simp only [spatialW, Fin.prod_univ_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, ← Fin.succ_castSucc]

private theorem radialW_cons (h : ℕ → ℝ) (x ρ : ℝ) {m : ℕ} (r : Fin m → ℝ) :
    radialW h x (Fin.cons ρ r : Fin (m + 1) → ℝ) =
      ENNReal.ofReal (radialKernel (h 0) x ρ) * radialW (fun k => h (k + 1)) ρ r := by
  simp only [radialW, Fin.prod_univ_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, ← Fin.succ_castSucc]

private theorem measurable_P3 (h : ℝ) : Measurable (P3 h) := by
  have := measurable_pdf h
  unfold P3
  fun_prop

private theorem measurable_rad : Measurable (fun y : Fin 3 → ℝ => √(nsq y)) := by
  unfold nsq
  fun_prop

private theorem measurable_spatialW (h : ℕ → ℝ) (m : ℕ) :
    Measurable (fun p : (Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ) => spatialW h p.1 p.2) := by
  refine Finset.measurable_prod _ fun k _ => ?_
  have hd : Measurable (fun p : (Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ) =>
      p.2 k - (Fin.cons p.1 p.2 : Fin (m + 1) → Fin 3 → ℝ) k.castSucc) :=
    ((measurable_pi_apply k).comp measurable_snd).sub (measurable_cons_apply k.castSucc)
  exact ENNReal.measurable_ofReal.comp ((measurable_P3 _).comp hd)

private theorem measurable_radialW (h : ℕ → ℝ) (m : ℕ) :
    Measurable (fun p : ℝ × (Fin m → ℝ) => radialW h p.1 p.2) := by
  refine Finset.measurable_prod _ fun k _ => ?_
  exact ENNReal.measurable_ofReal.comp ((measurable_radialKernel (h k)).comp
    ((measurable_cons_apply k.castSucc).prodMk ((measurable_pi_apply k).comp measurable_snd)))

/-- Lumping: functions of the radii of the spatial Gaussian chain integrate against the radial
transition kernels. -/
theorem lump (m : ℕ) : ∀ (h : ℕ → ℝ), (∀ k, 0 < h k) → ∀ (Y0 : Fin 3 → ℝ)
    (G : (Fin m → ℝ) → ℝ≥0∞), Measurable G →
    ∫⁻ Y : Fin m → Fin 3 → ℝ, spatialW h Y0 Y * G (fun k => √(nsq (Y k))) =
      ∫⁻ r, radialW h (√(nsq Y0)) r * G r
        ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ).restrict (Ioi 0)) := by
  induction m with
  | zero =>
    intro h _ Y0 G hG
    rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty, lintegral_dirac, lintegral_dirac]
    simp only [spatialW, radialW, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1
    funext k
    exact k.elim0
  | succ m ih =>
    intro h hh Y0 G hG
    set h' : ℕ → ℝ := fun k => h (k + 1)
    have hh' : ∀ k, 0 < h' k := fun k => hh (k + 1)
    set x := √(nsq Y0)
    set ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
    have hcons : Measurable
        (fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)) :=
      Measurable.of_eval fun i => measurable_cons_apply i
    set Φ : ℝ → ℝ≥0∞ := fun ρ => ∫⁻ r', radialW h' ρ r' * G (Fin.cons ρ r')
      ∂(Measure.pi fun _ : Fin m => ν)
    have hΦint : Measurable (fun q : ℝ × (Fin m → ℝ) =>
        radialW h' q.1 q.2 * G (Fin.cons q.1 q.2)) :=
      (measurable_radialW h' m).mul (hG.comp hcons)
    have hΦ : Measurable Φ := hΦint.lintegral_prod_right'
    have hsymm {X : Type} [MeasurableSpace X] (p : X × (Fin m → X)) :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0).symm p =
          Fin.cons p.1 p.2 := by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hGarg (y1 : Fin 3 → ℝ) (Yr : Fin m → Fin 3 → ℝ) :
        (fun k => √(nsq ((Fin.cons y1 Yr : Fin (m + 1) → Fin 3 → ℝ) k))) =
          (Fin.cons (√(nsq y1)) (fun j => √(nsq (Yr j))) : Fin (m + 1) → ℝ) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp
    have hsplit := ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => (volume : Measure (Fin 3 → ℝ))) 0).symm).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)
        (fun Y : Fin (m + 1) → Fin 3 → ℝ => spatialW h Y0 Y * G (fun k => √(nsq (Y k))))
    have hsplitR := ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => ν) 0).symm).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)
        (fun r : Fin (m + 1) → ℝ => radialW h x r * G r)
    have hnorms : Measurable (fun Yr : Fin m → Fin 3 → ℝ => fun j => √(nsq (Yr j))) :=
      Measurable.of_eval fun j => measurable_rad.comp (measurable_pi_apply j)
    have hmeas1 : Measurable (fun p : (Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ) =>
        ENNReal.ofReal (P3 (h 0) (p.1 - Y0)) * (spatialW h' p.1 p.2 *
          G (Fin.cons (√(nsq p.1)) (fun j => √(nsq (p.2 j)))))) := by
      refine (ENNReal.measurable_ofReal.comp ((measurable_P3 _).comp
        (measurable_fst.sub measurable_const))).mul ((measurable_spatialW h' m).mul
          (hG.comp (hcons.comp ((measurable_rad.comp measurable_fst).prodMk
            (hnorms.comp measurable_snd)))))
    have hmeas3 : Measurable (fun q : ℝ × (Fin m → ℝ) =>
        ENNReal.ofReal (radialKernel (h 0) x q.1) * (radialW h' q.1 q.2 *
          G (Fin.cons q.1 q.2))) :=
      (ENNReal.measurable_ofReal.comp ((measurable_radialKernel (h 0)).comp
        (measurable_const.prodMk measurable_fst))).mul hΦint
    calc ∫⁻ Y : Fin (m + 1) → Fin 3 → ℝ, spatialW h Y0 Y * G (fun k => √(nsq (Y k)))
        = ∫⁻ p : (Fin 3 → ℝ) × (Fin m → Fin 3 → ℝ), ENNReal.ofReal (P3 (h 0) (p.1 - Y0)) *
            (spatialW h' p.1 p.2 * G (Fin.cons (√(nsq p.1)) (fun j => √(nsq (p.2 j)))))
            ∂((volume : Measure (Fin 3 → ℝ)).prod
              (Measure.pi fun _ : Fin m => (volume : Measure (Fin 3 → ℝ)))) := by
          rw [volume_pi, ← hsplit]
          congr 1
          funext p
          simp only [hsymm]
          rw [spatialW_cons, hGarg, mul_assoc]
      _ = ∫⁻ y1, ENNReal.ofReal (P3 (h 0) (y1 - Y0)) * Φ (√(nsq y1)) := by
          rw [lintegral_prod _ hmeas1.aemeasurable]
          congr 1
          funext y1
          dsimp only
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← volume_pi,
            ih h' hh' y1 (fun r' => G (Fin.cons (√(nsq y1)) r'))
              (hG.comp (hcons.comp (measurable_const.prodMk measurable_id)))]
      _ = ∫⁻ ρ in Ioi 0, ENNReal.ofReal (radialKernel (h 0) x ρ) * Φ ρ :=
          radial_step (h 0) (hh 0) Y0 Φ hΦ
      _ = ∫⁻ q : ℝ × (Fin m → ℝ), ENNReal.ofReal (radialKernel (h 0) x q.1) *
            (radialW h' q.1 q.2 * G (Fin.cons q.1 q.2))
            ∂(ν.prod (Measure.pi fun _ : Fin m => ν)) := by
          rw [lintegral_prod _ hmeas3.aemeasurable]
          congr 1
          funext ρ
          dsimp only
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ r, radialW h x r * G r ∂(Measure.pi fun _ : Fin (m + 1) => ν) := by
          rw [← hsplitR]
          congr 1
          funext q
          simp only [hsymm]
          rw [radialW_cons, mul_assoc]

/-- Lebesgue integral of a coordinatewise product over a finite power. -/
private theorem lintegral_pi_prod_gen {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {k : ℕ} (f : Fin k → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin k → X, ∏ i, f i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ y, f i y ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ)
      0).symm).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin k → X => ∏ i : Fin k, f i.succ (y i))
      (hf 0).aemeasurable (Finset.measurable_prod Finset.univ fun (i : Fin k) _ =>
        (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
      ih (fun i => f i.succ) fun i => hf i.succ]

/-- A finite power of a measure with density has the product density. -/
theorem pi_withDensity_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (ρ : X → ℝ≥0∞) (hρ : Measurable ρ) [SigmaFinite (μ.withDensity ρ)] (k : ℕ) :
    Measure.pi (fun _ : Fin k => μ.withDensity ρ) =
      (Measure.pi fun _ => μ).withDensity (fun x => ∏ i, ρ (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : Fin k → X => ∏ i, ρ (x i)) =
      fun x => ∏ i, (s i).indicator ρ (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, lintegral_pi_prod_gen μ _ fun i => hρ.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

/-- Transposition of a real matrix preserves Lebesgue measure. -/
theorem measurePreserving_transpose (a b : ℕ) :
    MeasurePreserving (fun y : Fin a → Fin b → ℝ => fun k c => y c k)
      (Measure.pi fun _ : Fin a => (volume : Measure (Fin b → ℝ)))
      (Measure.pi fun _ : Fin b => (volume : Measure (Fin a → ℝ))) := by
  have hT : Measurable (fun y : Fin a → Fin b → ℝ => fun k c => y c k) :=
    Measurable.of_eval fun k => Measurable.of_eval fun c =>
      (measurable_pi_apply k).comp (measurable_pi_apply c)
  refine ⟨hT, ?_⟩
  simp only [volume_pi]
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi univ '' Set.pi univ fun _ : Fin a => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ =>
      (volume : Measure ℝ).toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hts using hs
  obtain rfl : s = fun k => Set.pi univ (t k) := funext fun k => (hts k).symm
  have hmeas : MeasurableSet (Set.pi univ fun k => Set.pi univ (t k)) :=
    MeasurableSet.univ_pi fun k => MeasurableSet.univ_pi fun c => ht k c (mem_univ c)
  rw [Measure.map_apply hT hmeas]
  have hpre : (fun y : Fin a → Fin b → ℝ => fun k c => y c k) ⁻¹'
      (Set.pi univ fun k => Set.pi univ (t k)) =
        Set.pi univ fun c => Set.pi univ fun k => t k c := by
    ext y
    simp only [mem_preimage, mem_pi, mem_univ, true_implies]
    exact forall_comm
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact Finset.prod_comm

theorem P3_nonneg (h : ℝ) (w : Fin 3 → ℝ) : 0 ≤ P3 h w :=
  mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    (gaussianPDFReal_nonneg _ _ _)

theorem radialKernel_nonneg {h x y : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ radialKernel h x y := by
  unfold radialKernel
  split_ifs with hx0
  · have := (gaussianPDFReal_nonneg 0 h.toNNReal y)
    unfold pdf
    positivity
  · refine mul_nonneg (div_nonneg hy hx) (sub_nonneg.mpr ?_)
    rw [pdf_eq hh, pdf_eq hh]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Telescoping a product of successive ratios. -/
theorem prod_succ_div_castSucc : ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), (∀ i, r i ≠ 0) →
    ∏ i : Fin n, r i.succ / r i.castSucc = r (Fin.last n) / r 0
  | 0, r, hr => by simp [div_self (hr 0)]
  | n + 1, r, hr => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [prod_succ_div_castSucc n (fun i => r i.castSucc) (fun i => hr _)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    field_simp [hr (Fin.castSucc (Fin.last n)), hr 0]

end BGW.ContinuumTrees.StandardBrownianExcursion.Radial
