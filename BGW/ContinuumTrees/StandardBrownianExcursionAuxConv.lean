/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.StandardBrownianExcursionAuxRadial

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# First-passage densities and killed Gaussian factors

The first-passage density `f_h(x) = x p_h(x) / h` satisfies the convolution identity
`∫₀ʰ f_v(x) f_{h-v}(y) dv = f_h(x + y)`, proved by the substitution `v = h w² / (1 + w²)`, the
involution `w ↦ x / (y w)` and the Gaussian substitution `r = y w - x / w`.

The killed factor `q_h(a + z, a + z')` has derivative `2 f_h(2a + z + z')` in the shift `a`, and
tends to `p_h(z' - z)` as `a → ∞`. Integrating the derivative of a product of such factors
gives the limit minus the value at the lower end.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace BGW.ContinuumTrees.StandardBrownianExcursion.Radial

/-- The first-passage density of level `x > 0` at time `h > 0`, as a function of `h`. At a
nonpositive time `h` it is the zero formula inherited from `pdf`; at a nonpositive level it is
not a density. -/
noncomputable def fp (h x : ℝ) : ℝ := x * pdf h x / h

/-- The Gaussian weight in the variable `w`. -/
private noncomputable def gw (x y h w : ℝ) : ℝ := exp (-(y * w - x / w) ^ 2 / (2 * h))

private theorem subst_Ioi {f f' : ℝ → ℝ} {S : Set ℝ} (hS : f '' Ioi 0 = S)
    (hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' w) (Ioi 0) w) (hinj : InjOn f (Ioi 0))
    (G : ℝ → ℝ≥0∞) :
    ∫⁻ v in S, G v = ∫⁻ w in Ioi 0, ENNReal.ofReal |f' w| * G (f w) := by
  rw [← hS]
  exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj G

/-- The substitution `r = y w - x / w` turns the weight into a full Gaussian integral. -/
private theorem lintegral_gauss_shift {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    ∫⁻ w in Ioi 0, ENNReal.ofReal (y + x / w ^ 2) * ENNReal.ofReal (gw x y h w) =
      ENNReal.ofReal (√(2 * π * h)) := by
  set f : ℝ → ℝ := fun w => y * w - x / w
  have himage : f '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun r => ?_
    set s := √(r ^ 2 + 4 * x * y)
    have hs2 : s ^ 2 = r ^ 2 + 4 * x * y := Real.sq_sqrt (by positivity)
    have hsr : |r| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith [mul_pos hx hy])
    have hw : 0 < (r + s) / (2 * y) := div_pos (by linarith [neg_abs_le r]) (by positivity)
    refine ⟨(r + s) / (2 * y), hw, ?_⟩
    set w := (r + s) / (2 * y) with hwdef
    have hw0 := hw.ne'
    have key : y * w ^ 2 - r * w - x = (s ^ 2 - (r ^ 2 + 4 * x * y)) / (4 * y) := by
      simp only [hwdef]
      field_simp
      ring
    rw [hs2, sub_self, zero_div] at key
    simp only [f]
    rw [show y * w - x / w = (y * w ^ 2 - x) / w by field_simp, div_eq_iff hw0]
    linarith [key]
  have hd : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt f (y + x / w ^ 2) (Ioi 0) w := by
    intro w hw
    have hw0 : w ≠ 0 := (show (0 : ℝ) < w from hw).ne'
    have h1 := ((hasDerivAt_id w).const_mul y).sub
      ((hasDerivAt_const w x).div (hasDerivAt_id w) hw0)
    exact h1.hasDerivWithinAt.congr_deriv (by simp only [id]; field_simp; ring)
  have hinj : InjOn f (Ioi 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    simp only [f] at hab
    field_simp at hab
    have hprod : (a - b) * (y * a * b + x) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · nlinarith [mul_pos (mul_pos hy ha') hb']
  rw [show ENNReal.ofReal (√(2 * π * h)) =
      ∫⁻ r in univ, ENNReal.ofReal (exp (-r ^ 2 / (2 * h))) from ?_,
    subst_Ioi himage hd hinj]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw' : (0 : ℝ) < w := hw
    rw [abs_of_pos (by positivity)]
    rfl
  · rw [Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      have := integral_gaussian (1 / (2 * h))
      simp only [neg_div] at this ⊢
      rw [show (fun r : ℝ => exp (-(r ^ 2 / (2 * h)))) = fun r => exp (-(1 / (2 * h)) * r ^ 2)
        by funext r; ring_nf, this]
      congr 1
      field_simp
    · have := integrable_exp_neg_mul_sq (b := 1 / (2 * h)) (by positivity)
      refine this.congr (ae_of_all _ fun r => ?_)
      simp only
      ring_nf
    · exact ae_of_all _ fun r => (exp_pos _).le

/-- The involution `w ↦ x / (y w)`. -/
private theorem lintegral_gw_involution {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫⁻ w in Ioi 0, ENNReal.ofReal (x / w ^ 2) * ENNReal.ofReal (gw x y h w) =
      ∫⁻ w in Ioi 0, ENNReal.ofReal y * ENNReal.ofReal (gw x y h w) := by
  set f : ℝ → ℝ := fun u => x / (y * u)
  have himage : f '' Ioi 0 = Ioi 0 := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : (0 : ℝ) < u := hu
      exact div_pos hx (mul_pos hy hu')
    · intro hw
      have hw' : (0 : ℝ) < w := hw
      refine ⟨x / (y * w), div_pos hx (mul_pos hy hw'), ?_⟩
      simp only [f]
      field_simp
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-(x / (y * u ^ 2))) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := (show (0 : ℝ) < u from hu).ne'
    have h1 := (hasDerivAt_const u x).div ((hasDerivAt_id u).const_mul y)
      (by simp [hy.ne', hu0])
    exact h1.hasDerivWithinAt.congr_deriv (by simp only [id]; field_simp; ring)
  have hinj : InjOn f (Ioi 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    simp only [f] at hab
    field_simp at hab
    nlinarith [mul_pos hx hy]
  rw [subst_Ioi himage hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  have hgw : gw x y h (f u) = gw x y h u := by
    simp only [gw, f]
    congr 2
    field_simp
    ring
  rw [hgw, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_neg,
    abs_of_pos (by positivity)]
  congr 2
  simp only [f]
  field_simp

private theorem measurable_gw (x y h : ℝ) : Measurable (gw x y h) := by
  unfold gw
  fun_prop

/-- The total mass of the weight. -/
private theorem lintegral_gw {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    ∫⁻ w in Ioi 0, ENNReal.ofReal (gw x y h w) = ENNReal.ofReal (√(2 * π * h) / (2 * y)) := by
  have hg := (measurable_gw x y h).ennreal_ofReal
  have hm : Measurable (fun w => ENNReal.ofReal y * ENNReal.ofReal (gw x y h w)) :=
    measurable_const.mul hg
  have h1 := lintegral_gauss_shift (h := h) hx hy hh
  have hsplit : ∫⁻ w in Ioi 0, ENNReal.ofReal (y + x / w ^ 2) * ENNReal.ofReal (gw x y h w) =
      (∫⁻ w in Ioi 0, ENNReal.ofReal y * ENNReal.ofReal (gw x y h w)) +
        ∫⁻ w in Ioi 0, ENNReal.ofReal (x / w ^ 2) * ENNReal.ofReal (gw x y h w) := by
    rw [← lintegral_add_left hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [ENNReal.ofReal_add hy.le (by positivity), add_mul]
  have hJ : ∫⁻ w in Ioi 0, ENNReal.ofReal y * ENNReal.ofReal (gw x y h w) =
      ENNReal.ofReal y * ∫⁻ w in Ioi 0, ENNReal.ofReal (gw x y h w) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hsplit, lintegral_gw_involution hx hy, hJ, ← two_mul, ← mul_assoc] at h1
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal y = ENNReal.ofReal (2 * y) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2] at h1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.eq_div_iff
    (by simp [hy]) ENNReal.ofReal_ne_top, h1]

/-- The first-passage convolution identity. -/
theorem lintegral_fp_conv {h x y : ℝ} (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) :
    ∫⁻ v in Ioo 0 h, ENNReal.ofReal (fp v x * fp (h - v) y) =
      ENNReal.ofReal (fp h (x + y)) := by
  set φ : ℝ → ℝ := fun w => h * w ^ 2 / (1 + w ^ 2)
  have himage : φ '' Ioi 0 = Ioo 0 h := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : (0 : ℝ) < w := hw
      refine ⟨by positivity, ?_⟩
      simp only [φ]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · rintro ⟨hv0, hvh⟩
      refine ⟨√(v / (h - v)), Real.sqrt_pos.mpr (div_pos hv0 (by linarith)), ?_⟩
      simp only [φ]
      rw [Real.sq_sqrt (div_nonneg hv0.le (by linarith))]
      field_simp
      ring
  have hd : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (2 * h * w / (1 + w ^ 2) ^ 2) (Ioi 0) w := by
    intro w _
    have hq : (1 + w ^ 2) ≠ 0 := by positivity
    have h1 := ((hasDerivAt_pow 2 w).const_mul h).div ((hasDerivAt_pow 2 w).const_add 1) hq
    exact h1.hasDerivWithinAt.congr_deriv (by field_simp; ring)
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    simp only [φ] at hab
    field_simp at hab
    have : a ^ 2 = b ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  set E0 := exp (-(x + y) ^ 2 / (2 * h))
  set C := x * y * E0 / (π * h ^ 2)
  rw [subst_Ioi himage hd hinj]
  have hpt : ∀ w ∈ Ioi (0 : ℝ), ENNReal.ofReal |2 * h * w / (1 + w ^ 2) ^ 2| *
      ENNReal.ofReal (fp (φ w) x * fp (h - φ w) y) =
      ENNReal.ofReal (C / x) * ((ENNReal.ofReal x + ENNReal.ofReal (x / w ^ 2)) *
        ENNReal.ofReal (gw x y h w)) := by
    intro w hw
    have hw' : (0 : ℝ) < w := hw
    have hq : 0 < 1 + w ^ 2 := by positivity
    have hv : 0 < φ w := by simp only [φ]; positivity
    have hhv : h - φ w = h / (1 + w ^ 2) := by simp only [φ]; field_simp; ring
    have hhv0 : 0 < h - φ w := by rw [hhv]; positivity
    have hsq : √(2 * π * φ w) * √(2 * π * (h - φ w)) = 2 * π * h * w / (1 + w ^ 2) := by
      rw [← Real.sqrt_mul (by positivity), hhv,
        show 2 * π * φ w * (2 * π * (h / (1 + w ^ 2))) = (2 * π * h * w / (1 + w ^ 2)) ^ 2 by
          simp only [φ]; field_simp,
        Real.sqrt_sq (by positivity)]
    have hexp : exp (-x ^ 2 / (2 * φ w)) * exp (-y ^ 2 / (2 * (h - φ w))) =
        E0 * gw x y h w := by
      rw [← exp_add, gw, ← exp_add, hhv]
      congr 1
      simp only [φ]
      field_simp
      ring
    have hreal : |2 * h * w / (1 + w ^ 2) ^ 2| * (fp (φ w) x * fp (h - φ w) y) =
        C / x * ((x + x / w ^ 2) * gw x y h w) := by
      rw [abs_of_pos (by positivity)]
      simp only [fp, pdf_eq hv, pdf_eq hhv0]
      have hsq' : (√(2 * π * φ w))⁻¹ * (√(2 * π * (h - φ w)))⁻¹ =
          (1 + w ^ 2) / (2 * π * h * w) := by
        rw [← mul_inv, hsq, inv_div]
      calc 2 * h * w / (1 + w ^ 2) ^ 2 *
            (x * ((√(2 * π * φ w))⁻¹ * exp (-x ^ 2 / (2 * φ w))) / φ w *
              (y * ((√(2 * π * (h - φ w)))⁻¹ * exp (-y ^ 2 / (2 * (h - φ w)))) / (h - φ w)))
          = 2 * h * w / (1 + w ^ 2) ^ 2 * x * y / (φ w * (h - φ w)) *
            ((√(2 * π * φ w))⁻¹ * (√(2 * π * (h - φ w)))⁻¹) *
            (exp (-x ^ 2 / (2 * φ w)) * exp (-y ^ 2 / (2 * (h - φ w)))) := by
            field_simp
        _ = _ := by
            rw [hsq', hexp, hhv]
            simp only [φ, C]
            field_simp
            ring
    have hC : 0 ≤ C / x := by simp only [C, E0]; positivity
    have hgw : 0 ≤ gw x y h w := (exp_pos _).le
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hreal, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hx.le (by positivity)]
  have hC : 0 ≤ C / x := by simp only [C, E0]; positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hg := (measurable_gw x y h).ennreal_ofReal
  have hm2 : Measurable (fun w => ENNReal.ofReal x * ENNReal.ofReal (gw x y h w)) :=
    measurable_const.mul hg
  simp_rw [add_mul]
  rw [lintegral_add_left hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gw_involution hx hy, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gw hx hy hh, ← add_mul, ← ENNReal.ofReal_add hx.le hy.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
  congr 1
  simp only [fp, pdf_eq hh, C, E0]
  set S := √(2 * π * h) with hS
  have hs : S ^ 2 = 2 * π * h := Real.sq_sqrt (by positivity)
  have hs0 : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hR : (x + y) * (S⁻¹ * exp (-(x + y) ^ 2 / (2 * h))) / h =
      (x + y) * exp (-(x + y) ^ 2 / (2 * h)) * S / (S ^ 2 * h) := by
    field_simp
  rw [hR, hs]
  field_simp

/-! ### The derivative in the shift and the improper integral -/

/-- The killed factor `q_h(a + z, a + z')` in the shift `a`, with `d = z' - z`, `c = z + z'`. -/
noncomputable def qa (h d c a : ℝ) : ℝ := pdf h d - pdf h (2 * a + c)

/-- The killed Gaussian factor is nonnegative at nonnegative radii. -/
theorem pdf_sub_pdf_nonneg {h X Y : ℝ} (hh : 0 < h) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ pdf h (Y - X) - pdf h (Y + X) := by
  refine sub_nonneg.mpr ?_
  rw [pdf_eq hh, pdf_eq hh]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

private theorem hasDerivAt_qa {h : ℝ} (hh : 0 < h) (d c a : ℝ) :
    HasDerivAt (qa h d c) (2 * fp h (2 * a + c)) a := by
  have e := (((((hasDerivAt_id a).const_mul 2).add_const c).pow 2).neg.div_const
    (2 * h)).exp.const_mul (√(2 * π * h))⁻¹
  have hfun : qa h d c = fun a => pdf h d -
      (√(2 * π * h))⁻¹ * exp (-(2 * id a + c) ^ 2 / (2 * h)) := by
    funext a
    simp only [qa, pdf_eq hh, id]
  rw [hfun]
  refine (e.const_sub (pdf h d)).congr_deriv ?_
  simp only [fp, pdf_eq hh, id, Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

private theorem tendsto_qa {h : ℝ} (hh : 0 < h) (d c : ℝ) :
    Filter.Tendsto (qa h d c) Filter.atTop (nhds (pdf h d)) := by
  have hlin : Filter.Tendsto (fun a : ℝ => 2 * a + c) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ c (Filter.Tendsto.const_mul_atTop two_pos
      Filter.tendsto_id)
  have hsq : Filter.Tendsto (fun a : ℝ => (2 * a + c) ^ 2 / (2 * h)) Filter.atTop
      Filter.atTop :=
    ((Filter.tendsto_pow_atTop two_ne_zero).comp hlin).atTop_div_const (by positivity)
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
  have hpdf : Filter.Tendsto (fun a : ℝ => pdf h (2 * a + c)) Filter.atTop (nhds 0) := by
    have := hexp.const_mul (√(2 * π * h))⁻¹
    rw [mul_zero] at this
    refine this.congr fun a => ?_
    simp only [Function.comp, pdf_eq hh, neg_div]
  have := (tendsto_const_nhds (x := pdf h d)).sub hpdf
  rw [sub_zero] at this
  exact this

/-- The improper integral of the shift derivative of a product of killed factors. -/
theorem lintegral_Ioi_deriv_prod_qa {k : ℕ} (h d c : Fin k → ℝ) (hh : ∀ i, 0 < h i)
    (a0 : ℝ) (hq : ∀ a, a0 ≤ a → ∀ i, 0 ≤ qa (h i) (d i) (c i) a)
    (hc : ∀ a, a0 ≤ a → ∀ i, 0 ≤ 2 * a + c i) :
    ∫⁻ a in Ioi a0, ENNReal.ofReal (∑ j, (∏ i ∈ Finset.univ.erase j,
        qa (h i) (d i) (c i) a) * (2 * fp (h j) (2 * a + c j))) =
      ENNReal.ofReal (∏ i, pdf (h i) (d i) - ∏ i, qa (h i) (d i) (c i) a0) := by
  set g : ℝ → ℝ := fun a => ∏ i, qa (h i) (d i) (c i) a
  set g' : ℝ → ℝ := fun a => ∑ j, (∏ i ∈ Finset.univ.erase j, qa (h i) (d i) (c i) a) *
    (2 * fp (h j) (2 * a + c j))
  have hderiv : ∀ a ∈ Ici a0, HasDerivAt g (g' a) a := by
    intro a _
    have := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => hasDerivAt_qa (hh i) (d i) (c i) (a := a))
    simpa only [g, g', smul_eq_mul] using this
  have hpos : ∀ a ∈ Ioi a0, 0 ≤ g' a := by
    intro a ha
    have ha' : a0 ≤ a := (mem_Ioi.mp ha).le
    refine Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => hq a ha' i) ?_
    have hu := hc a ha' j
    have := gaussianPDFReal_nonneg 0 (h j).toNNReal (2 * a + c j)
    simp only [fp, pdf]
    have := hh j
    positivity
  have hlim : Filter.Tendsto g Filter.atTop (nhds (∏ i, pdf (h i) (d i))) :=
    tendsto_finsetProd _ fun i _ => tendsto_qa (hh i) (d i) (c i)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpos)),
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]

end BGW.ContinuumTrees.StandardBrownianExcursion.Radial
