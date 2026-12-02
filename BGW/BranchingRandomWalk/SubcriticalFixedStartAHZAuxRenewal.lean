/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxRenewal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Implicit renewal for the two-sided exponential kernel

Implementation helpers for the Liu tail of the subcritical deterministic d-ary shared-shift
branching random walk ([JelenkovicOlvera2012], Theorem 4.2, the implicit renewal theorem in the
form invoked by [AidekonHuZindy2013], (8.18)).

For `0 < a < b`, the two-sided exponential law `p = twoSidedExpDensity a b` has positive mean
`μ = 1/a - 1/b`, and its renewal measure `δ₀ + Σ_{n ≥ 1} p^{*n}` has the explicit density
`k(x) = μ⁻¹ exp ((b - a) min x 0)` (`twoSidedRenewalDensity`), which satisfies `p * k = k - p`.
For a nonnegative measurable `f` with an exponential bound `f t ≤ K exp (h t)`,
`0 < h < b - a`, whose renewal defect `g = f - f * p` is integrable, the identity
`f * p = g * k` follows from Tonelli. Since `k(x) = μ⁻¹` for `x ≥ 0`, dominated convergence gives
`f * p → μ⁻¹ ∫ g`; exponential smoothing removes the integrable defect, and the monotonicity of
`exp (-β t) f t` removes the smoothing. This replaces the key renewal theorem, whose positive
concentration premise fails for the two-sided kernel.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open SubcriticalProgenyEstimatesAux

/-- The density `μ⁻¹ exp ((b - a) min x 0)`, with `μ = 1/a - 1/b`, of the positive-order part
`Σ_{n ≥ 1} p^{*n}` of the renewal measure of the two-sided exponential law
`p = twoSidedExpDensity a b`, for `0 < a < b`. Off that domain it is only a total expression. -/
private def twoSidedRenewalDensity (a b x : ℝ) : ℝ :=
  (1 / a - 1 / b)⁻¹ * Real.exp ((b - a) * min x 0)

/-! ## Piecewise exponential profiles -/

private def twoExp (cA A cB B w : ℝ) : ℝ :=
  if 0 ≤ w then cA * Real.exp (-(A * w)) else cB * Real.exp (B * w)

private theorem twoExp_of_nonneg (cA A cB B : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    twoExp cA A cB B w = cA * Real.exp (-(A * w)) := ite_eq_left hw

private theorem twoExp_of_neg (cA A cB B : ℝ) {w : ℝ} (hw : w < 0) :
    twoExp cA A cB B w = cB * Real.exp (B * w) := ite_eq_right (not_le.mpr hw)

private theorem integrableOn_Ici_twoExp (cA : ℝ) {A : ℝ} (hA : 0 < A) (cB B : ℝ) :
    IntegrableOn (twoExp cA A cB B) (Ici 0) := by
  have h0 : IntegrableOn (fun w => Real.exp (-A * w)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (by linarith : -A < 0) 0)
  have h : IntegrableOn (fun w => cA * Real.exp (-(A * w))) (Ici 0) := by
    simp_rw [← neg_mul]
    exact h0.const_mul cA
  exact h.congr_fun (fun w hw => (twoExp_of_nonneg _ _ _ _ hw).symm) measurableSet_Ici

private theorem integrableOn_Iio_twoExp (cA A : ℝ) {cB B : ℝ} (hB : 0 < B) :
    IntegrableOn (twoExp cA A cB B) (Iio 0) := by
  have h : IntegrableOn (fun w => cB * Real.exp (B * w)) (Iio 0) :=
    ((integrableOn_exp_mul_Iic hB 0).mono_set Iio_subset_Iic_self).const_mul cB
  exact h.congr_fun (fun w hw => (twoExp_of_neg _ _ _ _ hw).symm) measurableSet_Iio

private theorem integrable_twoExp {cA A cB B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Integrable (twoExp cA A cB B) := by
  have h := (integrableOn_Iio_twoExp cA A (cB := cB) hB).union
    (integrableOn_Ici_twoExp cA hA cB B)
  rwa [Iio_union_Ici, integrableOn_univ] at h

private theorem integral_twoExp {cA A cB B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ w, twoExp cA A cB B w = cA / A + cB / B := by
  rw [← integral_add_compl measurableSet_Ici (integrable_twoExp hA hB), compl_Ici]
  have h1 : ∫ w in Ici 0, twoExp cA A cB B w = cA / A := by
    rw [setIntegral_congr_fun measurableSet_Ici
      (fun w hw => twoExp_of_nonneg cA A cB B hw), integral_Ici_eq_integral_Ioi,
      integral_const_mul]
    simp_rw [← neg_mul]
    rw [integral_exp_mul_Ioi (by linarith : -A < 0) 0, mul_zero, Real.exp_zero,
      neg_div_neg_eq, mul_one_div]
  have h2 : ∫ w in Iio 0, twoExp cA A cB B w = cB / B := by
    rw [setIntegral_congr_fun measurableSet_Iio
      (fun w hw => twoExp_of_neg cA A cB B hw), ← integral_Iic_eq_integral_Iio,
      integral_const_mul, integral_exp_mul_Iic hB 0, mul_zero, Real.exp_zero, mul_one_div]
  rw [h1, h2]

/-! ## The two-sided exponential law -/

private theorem p_of_nonneg (a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    twoSidedExpDensity a b u = a * b / (a + b) * Real.exp (-(a * u)) := by
  simp [twoSidedExpDensity, hu]

private theorem p_of_neg (a b : ℝ) {u : ℝ} (hu : u < 0) :
    twoSidedExpDensity a b u = a * b / (a + b) * Real.exp (b * u) := by
  simp [twoSidedExpDensity, not_le.mpr hu]

private theorem p_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    0 ≤ twoSidedExpDensity a b u := by
  unfold twoSidedExpDensity
  split_ifs <;> positivity

private theorem measurable_p (a b : ℝ) : Measurable (twoSidedExpDensity a b) := by
  unfold twoSidedExpDensity
  exact measurable_const.mul (Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop))

private theorem exp_mul_p_eq (a b θ u : ℝ) :
    Real.exp (-(θ * u)) * twoSidedExpDensity a b u =
      twoExp (a * b / (a + b)) (a + θ) (a * b / (a + b)) (b - θ) u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [p_of_nonneg a b hu, twoExp_of_nonneg _ _ _ _ hu, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  · rw [p_of_neg a b hu, twoExp_of_neg _ _ _ _ hu, mul_left_comm, ← Real.exp_add]
    congr 2
    ring

private theorem integrable_exp_mul_p {a b θ : ℝ} (h1 : 0 < a + θ) (h2 : 0 < b - θ) :
    Integrable (fun u => Real.exp (-(θ * u)) * twoSidedExpDensity a b u) := by
  simp_rw [exp_mul_p_eq]
  exact integrable_twoExp h1 h2

private theorem integral_exp_mul_p {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 0 < a + θ)
    (h2 : 0 < b - θ) :
    ∫ u, Real.exp (-(θ * u)) * twoSidedExpDensity a b u = a * b / ((a + θ) * (b - θ)) := by
  simp_rw [exp_mul_p_eq]
  rw [integral_twoExp h1 h2]
  have hab : 0 < a + b := by linarith
  field_simp [h1.ne', h2.ne', hab.ne']
  ring

private theorem integrable_p {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (twoSidedExpDensity a b) := by
  have h := integrable_exp_mul_p (a := a) (b := b) (θ := 0) (by linarith) (by linarith)
  simpa using h

private theorem integral_p {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u, twoSidedExpDensity a b u = 1 := by
  have h := integral_exp_mul_p (a := a) (b := b) (θ := 0) ha hb (by linarith) (by linarith)
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero, sub_zero] at h
  rw [h, div_self (by positivity)]

/-! ## The renewal density -/

private theorem k_of_nonneg (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    twoSidedRenewalDensity a b x = (1 / a - 1 / b)⁻¹ := by
  simp [twoSidedRenewalDensity, min_eq_right hx]

private theorem k_of_neg (a b : ℝ) {x : ℝ} (hx : x < 0) :
    twoSidedRenewalDensity a b x = (1 / a - 1 / b)⁻¹ * Real.exp ((b - a) * x) := by
  simp [twoSidedRenewalDensity, min_eq_left hx.le]

private theorem mu_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < 1 / a - 1 / b :=
  sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)

private theorem k_nonneg {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    0 ≤ twoSidedRenewalDensity a b x := by
  unfold twoSidedRenewalDensity
  exact mul_nonneg (inv_nonneg.mpr (mu_pos ha hab).le) (Real.exp_pos _).le

private theorem k_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    twoSidedRenewalDensity a b x ≤ (1 / a - 1 / b)⁻¹ := by
  unfold twoSidedRenewalDensity
  have hμ := inv_pos.mpr (mu_pos ha hab)
  have he : Real.exp ((b - a) * min x 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (min_le_right _ _))
  calc (1 / a - 1 / b)⁻¹ * Real.exp ((b - a) * min x 0) ≤ (1 / a - 1 / b)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left he hμ.le
    _ = _ := mul_one _

private theorem measurable_k (a b : ℝ) : Measurable (twoSidedRenewalDensity a b) := by
  unfold twoSidedRenewalDensity
  exact measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (measurable_id.min measurable_const)))

private theorem exp_mul_k_eq (a b h x : ℝ) :
    Real.exp (-(h * x)) * twoSidedRenewalDensity a b x =
      twoExp (1 / a - 1 / b)⁻¹ h (1 / a - 1 / b)⁻¹ (b - a - h) x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [k_of_nonneg a b hx, twoExp_of_nonneg _ _ _ _ hx, mul_comm (Real.exp (-(h * x)))]
  · rw [k_of_neg a b hx, twoExp_of_neg _ _ _ _ hx, mul_left_comm, ← Real.exp_add]
    congr 2
    ring

private theorem integrable_exp_mul_k {a b h : ℝ} (hh : 0 < h) (hhb : h < b - a) :
    Integrable (fun x => Real.exp (-(h * x)) * twoSidedRenewalDensity a b x) := by
  simp_rw [exp_mul_k_eq]
  exact integrable_twoExp hh (by linarith)

/-! ## The convolution identity `p * k = k - p` -/

private theorem setIntegral_Ioi_exp_neg {A : ℝ} (hA : 0 < A) (C z : ℝ) :
    ∫ y in Ioi z, C * Real.exp (-(A * y)) = C * Real.exp (-(A * z)) / A := by
  simp_rw [← neg_mul]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -A < 0) z, neg_div_neg_eq,
    mul_div_assoc]

private theorem setIntegral_Iic_exp {B : ℝ} (hB : 0 < B) (C z : ℝ) :
    ∫ y in Iic z, C * Real.exp (B * y) = C * (Real.exp (B * z) / B) := by
  rw [integral_const_mul, integral_exp_mul_Iic hB z]

private theorem integrable_p_mul_k {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : ℝ) :
    Integrable (fun y => twoSidedExpDensity a b y * twoSidedRenewalDensity a b (z - y)) := by
  have hb : 0 < b := ha.trans hab
  refine Integrable.mono' ((integrable_p ha hb).const_mul (1 / a - 1 / b)⁻¹)
    ((measurable_p a b).mul ((measurable_k a b).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (p_nonneg ha hb y) (k_nonneg ha hab _)),
    mul_comm (1 / a - 1 / b)⁻¹]
  exact mul_le_mul_of_nonneg_left (k_le ha hab _) (p_nonneg ha hb y)

private theorem integral_p_mul_k {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : ℝ) :
    ∫ y, twoSidedExpDensity a b y * twoSidedRenewalDensity a b (z - y) =
      twoSidedRenewalDensity a b z - twoSidedExpDensity a b z := by
  have hb : 0 < b := ha.trans hab
  have hμ := mu_pos ha hab
  have hMμ : (1 / a - 1 / b)⁻¹ * (1 / a - 1 / b) = 1 := inv_mul_cancel₀ hμ.ne'
  have hpe : Integrable (fun y => Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y) :=
    integrable_exp_mul_p (by linarith) (by linarith)
  have hpe1 : ∫ y, Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y = 1 := by
    rw [integral_exp_mul_p ha hb (by linarith) (by linarith)]
    rw [show a + (b - a) = b by ring, show b - (b - a) = a by ring, mul_comm b a,
      div_self (by positivity)]
  rw [← integral_add_compl (measurableSet_Iic (a := z)) (integrable_p_mul_k ha hab z),
    compl_Iic]
  have hL : ∫ y in Iic z, twoSidedExpDensity a b y * twoSidedRenewalDensity a b (z - y) =
      (1 / a - 1 / b)⁻¹ * ∫ y in Iic z, twoSidedExpDensity a b y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic (fun y hy => ?_)
    rw [k_of_nonneg a b (sub_nonneg.mpr hy), mul_comm (twoSidedExpDensity a b y)]
  have hR : ∫ y in Ioi z, twoSidedExpDensity a b y * twoSidedRenewalDensity a b (z - y) =
      (1 / a - 1 / b)⁻¹ * Real.exp ((b - a) * z) *
        ∫ y in Ioi z, Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [k_of_neg a b (sub_neg.mpr hy),
      show (b - a) * (z - y) = (b - a) * z + -((b - a) * y) by ring, Real.exp_add]
    ring
  rw [hL, hR]
  rcases le_or_gt 0 z with hz | hz
  · have hPc : ∫ y in Ioi z, twoSidedExpDensity a b y =
        a * b / (a + b) * Real.exp (-(a * z)) / a := by
      rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun y => a * b / (a + b) * Real.exp (-(a * y)))
        (fun y hy => p_of_nonneg a b (hz.trans (le_of_lt hy))), setIntegral_Ioi_exp_neg ha]
    have hP : ∫ y in Iic z, twoSidedExpDensity a b y =
        1 - a * b / (a + b) * Real.exp (-(a * z)) / a := by
      have h := integral_add_compl (measurableSet_Iic (a := z)) (integrable_p ha hb)
      rw [compl_Iic, hPc, integral_p ha hb] at h
      linarith
    have hQ : ∫ y in Ioi z, Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y =
        a * b / (a + b) * Real.exp (-(b * z)) / b := by
      rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun y => a * b / (a + b) * Real.exp (-(b * y))) (fun y hy => ?_),
        setIntegral_Ioi_exp_neg hb]
      show Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y =
        a * b / (a + b) * Real.exp (-(b * y))
      rw [p_of_nonneg a b (hz.trans (le_of_lt hy)), mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hP, hQ, k_of_nonneg a b hz, p_of_nonneg a b hz]
    have he : Real.exp ((b - a) * z) * Real.exp (-(b * z)) = Real.exp (-(a * z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination ((1 / a - 1 / b)⁻¹ * (a * b / (a + b)) / b) * he +
      (-(a * b / (a + b) * Real.exp (-(a * z)))) * hMμ
  · have hP : ∫ y in Iic z, twoSidedExpDensity a b y =
        a * b / (a + b) * (Real.exp (b * z) / b) := by
      rw [setIntegral_congr_fun measurableSet_Iic
        (g := fun y => a * b / (a + b) * Real.exp (b * y))
        (fun y hy => p_of_neg a b (lt_of_le_of_lt hy hz)), setIntegral_Iic_exp hb]
    have hQc : ∫ y in Iic z, Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y =
        a * b / (a + b) * (Real.exp (a * z) / a) := by
      rw [setIntegral_congr_fun measurableSet_Iic
        (g := fun y => a * b / (a + b) * Real.exp (a * y)) (fun y hy => ?_),
        setIntegral_Iic_exp ha]
      show Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y =
        a * b / (a + b) * Real.exp (a * y)
      rw [p_of_neg a b (lt_of_le_of_lt hy hz), mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have hQ : ∫ y in Ioi z, Real.exp (-((b - a) * y)) * twoSidedExpDensity a b y =
        1 - a * b / (a + b) * (Real.exp (a * z) / a) := by
      have h := integral_add_compl (measurableSet_Iic (a := z)) hpe
      rw [compl_Iic, hQc, hpe1] at h
      linarith
    rw [hP, hQ, k_of_neg a b hz, p_of_neg a b hz]
    have he : Real.exp ((b - a) * z) * Real.exp (a * z) = Real.exp (b * z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination (-((1 / a - 1 / b)⁻¹ * (a * b / (a + b)) / a)) * he +
      (-(a * b / (a + b) * Real.exp (b * z))) * hMμ

/-! ## Convolutions of exponentially bounded functions -/

private theorem integrable_shift_mul {f g : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    {h K : ℝ} (hK : ∀ t, f t ≤ K * Real.exp (h * t)) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable (fun x => Real.exp (-(h * x)) * g x)) (t : ℝ) :
    Integrable (fun x => f (t - x) * g x) := by
  refine Integrable.mono' (hgi.const_mul (K * Real.exp (h * t)))
    ((hf.comp (measurable_const.sub measurable_id)).mul hg).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 _) (hg0 x))]
  calc f (t - x) * g x ≤ K * Real.exp (h * (t - x)) * g x :=
        mul_le_mul_of_nonneg_right (hK _) (hg0 x)
    _ = K * Real.exp (h * t) * (Real.exp (-(h * x)) * g x) := by
        rw [show h * (t - x) = h * t + -(h * x) by ring, Real.exp_add]
        ring

private theorem integral_shift_mul_le {f g : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    {h K : ℝ} (hK : ∀ t, f t ≤ K * Real.exp (h * t)) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable (fun x => Real.exp (-(h * x)) * g x)) (t : ℝ) :
    ∫ x, f (t - x) * g x ≤ K * Real.exp (h * t) * ∫ x, Real.exp (-(h * x)) * g x := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_shift_mul hf hf0 hK hg hg0 hgi t)
    (hgi.const_mul _) (fun x => ?_)
  calc f (t - x) * g x ≤ K * Real.exp (h * (t - x)) * g x :=
        mul_le_mul_of_nonneg_right (hK _) (hg0 x)
    _ = K * Real.exp (h * t) * (Real.exp (-(h * x)) * g x) := by
        rw [show h * (t - x) = h * t + -(h * x) by ring, Real.exp_add]
        ring

private theorem measurable_conv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun t => ∫ x, f (t - x) * g x) := by
  have hs : StronglyMeasurable (fun q : ℝ × ℝ => f (q.1 - q.2) * g q.2) :=
    ((hf.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).stronglyMeasurable
  exact hs.integral_prod_right'.measurable

/-- Tonelli form of associativity: `(f * p) * k = f * (p * k) = f * k - f * p`. -/
private theorem conv_p_conv_k {a b : ℝ} (ha : 0 < a) (hab : a < b) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t) {h K : ℝ} (hh : 0 < h) (hhb : h < b - a)
    (hK : ∀ t, f t ≤ K * Real.exp (h * t)) (t : ℝ) :
    ∫ x, (∫ y, f (t - x - y) * twoSidedExpDensity a b y) * twoSidedRenewalDensity a b x =
      (∫ x, f (t - x) * twoSidedRenewalDensity a b x) -
        ∫ x, f (t - x) * twoSidedExpDensity a b x := by
  have hb : 0 < b := ha.trans hab
  have hpi : Integrable (fun y => Real.exp (-(h * y)) * twoSidedExpDensity a b y) :=
    integrable_exp_mul_p (by linarith) (by linarith)
  have hki : Integrable (fun y => Real.exp (-(h * y)) * twoSidedRenewalDensity a b y) :=
    integrable_exp_mul_k hh hhb
  have hfp (s : ℝ) := integrable_shift_mul hf hf0 hK (measurable_p a b) (p_nonneg ha hb) hpi s
  have hfk (s : ℝ) := integrable_shift_mul hf hf0 hK (measurable_k a b) (k_nonneg ha hab) hki s
  have hconv_nn (s : ℝ) : 0 ≤ ∫ y, f (s - y) * twoSidedExpDensity a b y :=
    integral_nonneg fun y => mul_nonneg (hf0 _) (p_nonneg ha hb y)
  have hθ : 0 ≤ ∫ y, Real.exp (-(h * y)) * twoSidedExpDensity a b y :=
    integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (p_nonneg ha hb y)
  have hconv_le (s : ℝ) : ∫ y, f (s - y) * twoSidedExpDensity a b y ≤
      (K * ∫ y, Real.exp (-(h * y)) * twoSidedExpDensity a b y) * Real.exp (h * s) := by
    have := integral_shift_mul_le hf hf0 hK (measurable_p a b) (p_nonneg ha hb) hpi s
    linarith [show K * Real.exp (h * s) * (∫ y, Real.exp (-(h * y)) * twoSidedExpDensity a b y)
      = (K * ∫ y, Real.exp (-(h * y)) * twoSidedExpDensity a b y) * Real.exp (h * s) by ring]
  have hconv_m := measurable_conv hf (measurable_p a b)
  have hLint : Integrable (fun x =>
      (∫ y, f (t - x - y) * twoSidedExpDensity a b y) * twoSidedRenewalDensity a b x) :=
    integrable_shift_mul hconv_m hconv_nn hconv_le (measurable_k a b) (k_nonneg ha hab) hki t
  -- the measurable integrand on the product
  have hF : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (f (t - q.1 - q.2)) *
      ENNReal.ofReal (twoSidedExpDensity a b q.2) *
        ENNReal.ofReal (twoSidedRenewalDensity a b q.1)) :=
    ((hf.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).ennreal_ofReal.mul
      ((measurable_p a b).comp measurable_snd).ennreal_ofReal).mul
      ((measurable_k a b).comp measurable_fst).ennreal_ofReal
  have hF' : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (f (t - q.1)) *
      ENNReal.ofReal (twoSidedExpDensity a b q.2) *
        ENNReal.ofReal (twoSidedRenewalDensity a b (q.1 - q.2))) :=
    ((hf.comp (measurable_const.sub measurable_fst)).ennreal_ofReal.mul
      ((measurable_p a b).comp measurable_snd).ennreal_ofReal).mul
      ((measurable_k a b).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hdiff_nn (z : ℝ) : 0 ≤ twoSidedRenewalDensity a b z - twoSidedExpDensity a b z := by
    rw [← integral_p_mul_k ha hab z]
    exact integral_nonneg fun y => mul_nonneg (p_nonneg ha hb y) (k_nonneg ha hab _)
  have hRint : Integrable (fun z =>
      f (t - z) * (twoSidedRenewalDensity a b z - twoSidedExpDensity a b z)) := by
    simp_rw [mul_sub]
    exact (hfk t).sub (hfp t)
  have hkey : ENNReal.ofReal (∫ x,
      (∫ y, f (t - x - y) * twoSidedExpDensity a b y) * twoSidedRenewalDensity a b x) =
      ENNReal.ofReal (∫ z, f (t - z) *
        (twoSidedRenewalDensity a b z - twoSidedExpDensity a b z)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hLint
      (ae_of_all _ fun x => mul_nonneg (hconv_nn _) (k_nonneg ha hab x)),
      ofReal_integral_eq_lintegral_ofReal hRint
      (ae_of_all _ fun z => mul_nonneg (hf0 _) (hdiff_nn z))]
    calc (∫⁻ x, ENNReal.ofReal ((∫ y, f (t - x - y) * twoSidedExpDensity a b y) *
          twoSidedRenewalDensity a b x)) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (t - x - y)) *
          ENNReal.ofReal (twoSidedExpDensity a b y) *
            ENNReal.ofReal (twoSidedRenewalDensity a b x) := by
          refine lintegral_congr fun x => ?_
          have hmy : Measurable fun y =>
              ENNReal.ofReal (f (t - x - y) * twoSidedExpDensity a b y) :=
            ((hf.comp (measurable_const.sub measurable_id)).mul (measurable_p a b)).ennreal_ofReal
          rw [ENNReal.ofReal_mul (hconv_nn _), ofReal_integral_eq_lintegral_ofReal (hfp (t - x))
            (ae_of_all _ fun y => mul_nonneg (hf0 _) (p_nonneg ha hb y)),
            ← lintegral_mul_const _ hmy]
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_mul (hf0 _)]
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f (t - x - y)) *
          ENNReal.ofReal (twoSidedExpDensity a b y) *
            ENNReal.ofReal (twoSidedRenewalDensity a b x) :=
          lintegral_lintegral_swap hF.aemeasurable
      _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (f (t - z)) *
          ENNReal.ofReal (twoSidedExpDensity a b y) *
            ENNReal.ofReal (twoSidedRenewalDensity a b (z - y)) := by
          refine lintegral_congr fun y => ?_
          refine (lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (f (t - x - y)) *
            ENNReal.ofReal (twoSidedExpDensity a b y) *
              ENNReal.ofReal (twoSidedRenewalDensity a b x)) y).symm.trans ?_
          refine lintegral_congr fun z => ?_
          simp only [show t - (z - y) - y = t - z by ring]
      _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (f (t - z)) *
          ENNReal.ofReal (twoSidedExpDensity a b y) *
            ENNReal.ofReal (twoSidedRenewalDensity a b (z - y)) := by
          have := lintegral_lintegral_swap (μ := volume) (ν := volume)
            (f := fun z y => ENNReal.ofReal (f (t - z)) *
              ENNReal.ofReal (twoSidedExpDensity a b y) *
                ENNReal.ofReal (twoSidedRenewalDensity a b (z - y))) hF'.aemeasurable
          exact this.symm
      _ = ∫⁻ z, ENNReal.ofReal (f (t - z) *
          (twoSidedRenewalDensity a b z - twoSidedExpDensity a b z)) := by
          refine lintegral_congr fun z => ?_
          have hpk := integrable_p_mul_k ha hab z
          have hmy : Measurable fun y => ENNReal.ofReal (twoSidedExpDensity a b y) *
              ENNReal.ofReal (twoSidedRenewalDensity a b (z - y)) :=
            ((measurable_p a b).ennreal_ofReal).mul
              ((measurable_k a b).comp (measurable_const.sub measurable_id)).ennreal_ofReal
          simp_rw [mul_assoc]
          rw [lintegral_const_mul _ hmy, ENNReal.ofReal_mul (hf0 _)]
          congr 1
          rw [← integral_p_mul_k ha hab z, ofReal_integral_eq_lintegral_ofReal hpk
            (ae_of_all _ fun y => mul_nonneg (p_nonneg ha hb y) (k_nonneg ha hab _))]
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_mul (p_nonneg ha hb y)]
  have hLnn : 0 ≤ ∫ x,
      (∫ y, f (t - x - y) * twoSidedExpDensity a b y) * twoSidedRenewalDensity a b x :=
    integral_nonneg fun x => mul_nonneg (hconv_nn _) (k_nonneg ha hab x)
  have hRnn : 0 ≤ ∫ z, f (t - z) *
      (twoSidedRenewalDensity a b z - twoSidedExpDensity a b z) :=
    integral_nonneg fun z => mul_nonneg (hf0 _) (hdiff_nn z)
  rw [(ENNReal.ofReal_eq_ofReal_iff hLnn hRnn).mp hkey]
  simp_rw [mul_sub]
  exact integral_sub (hfk t) (hfp t)

/-! ## Smoothing -/

/-- Exponential smoothing kills an integrable function at `+∞`. -/
private theorem tendsto_smooth_zero {G : ℝ → ℝ} (hGm : Measurable G) (hG : Integrable G) :
    Tendsto (fun t => ∫ x in Ioi 0, Real.exp (-x) * G (t - x)) atTop (𝓝 0) := by
  have hE : Measurable ((Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x))) :=
    (Real.measurable_exp.comp measurable_neg).indicator measurableSet_Ioi
  have heq (t : ℝ) : ∫ x in Ioi 0, Real.exp (-x) * G (t - x) =
      ∫ y, (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (t - y) * G y := by
    rw [← integral_indicator measurableSet_Ioi]
    refine (integral_sub_left_eq_self _ volume t).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : t - y ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hy, sub_sub_cancel]
    · simp only [indicator_of_notMem hy, zero_mul]
  have hind_le (t y : ℝ) : |(Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (t - y)| ≤ 1 := by
    by_cases hy : t - y ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hy]
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by simpa using le_of_lt hy)
    · simp only [indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have hbound : ∀ᶠ t in atTop, ∀ᵐ y ∂volume,
      ‖(Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (t - y) * G y‖ ≤ |G y| :=
    Eventually.of_forall fun t => ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |(Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (t - y)| * |G y| ≤ 1 * |G y| :=
            mul_le_mul_of_nonneg_right (hind_le t y) (abs_nonneg _)
        _ = |G y| := one_mul _
  have hlim : ∀ᵐ y ∂volume, Tendsto
      (fun t => (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (t - y) * G y) atTop
      (𝓝 (0 * G y)) := ae_of_all _ fun y => by
    have hl : Tendsto (fun t => Real.exp (-(t - y))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t - y) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-y) tendsto_id
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have hev : (fun t => Real.exp (-(t - y))) =ᶠ[atTop]
        fun t => (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) (t - y) := by
      filter_upwards [eventually_gt_atTop y] with t ht
      rw [indicator_of_mem (show t - y ∈ Ioi (0 : ℝ) from sub_pos.mpr ht)]
    exact (hl.congr' hev).mul_const (G y)
  have h := tendsto_integral_filter_of_dominated_convergence (fun y => |G y|)
    (Eventually.of_forall fun t =>
      ((hE.comp (measurable_const.sub measurable_id)).mul hGm).aestronglyMeasurable)
    hbound hG.abs hlim
  rw [show (∫ y, (0 : ℝ) * G y) = 0 by simp] at h
  exact h.congr fun t => (heq t).symm

/-- Exponential smoothing preserves a limit at `+∞` of a bounded measurable function. -/
private theorem tendsto_smooth_of_tendsto {φ : ℝ → ℝ} (hφm : Measurable φ) {B L : ℝ}
    (hB : ∀ s, |φ s| ≤ B) (hφ : Tendsto φ atTop (𝓝 L)) :
    Tendsto (fun t => ∫ x in Ioi 0, Real.exp (-x) * φ (t - x)) atTop (𝓝 L) := by
  have hL : ∫ x in Ioi 0, Real.exp (-x) * L = L := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun t x => Real.exp (-x) * φ (t - x)) (f := fun x => Real.exp (-x) * L)
    (fun x => Real.exp (-x) * B)
    (Eventually.of_forall fun t => ((Real.measurable_exp.comp measurable_neg).mul
      (hφm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le)
    ((integrableOn_exp_neg_Ioi 0).mul_const B)
    (ae_of_all _ fun x => by
      have h1 : Tendsto (fun t : ℝ => t - x) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-x) tendsto_id
      exact (hφ.comp h1).const_mul (Real.exp (-x)))
  rwa [hL] at h

/-- Splitting the smoothing integral at `δ`. -/
private theorem smooth_split {φ : ℝ → ℝ} {t δ : ℝ} (hδ : 0 ≤ δ)
    (hint : IntegrableOn (fun x => Real.exp (-x) * φ (t - x)) (Ioi 0)) :
    ∫ x in Ioi 0, Real.exp (-x) * φ (t - x) =
      (∫ x in Ioc 0 δ, Real.exp (-x) * φ (t - x)) +
        Real.exp (-δ) * ∫ x in Ioi 0, Real.exp (-x) * φ (t - δ - x) := by
  conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hδ]
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hδ))]
  congr 1
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  refine (integral_add_right_eq_self (μ := volume) _ δ).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : 0 < x
  · have h1 : x + δ ∈ Ioi δ := by
      simp only [mem_Ioi]
      linarith
    have h2 : x ∈ Ioi (0 : ℝ) := hx
    simp only [indicator_of_mem h1, indicator_of_mem h2]
    rw [show -(x + δ) = -δ + -x by ring, Real.exp_add, show t - (x + δ) = t - δ - x by ring]
    ring
  · have h1 : x + δ ∉ Ioi δ := by
      simp only [mem_Ioi]
      linarith
    have h2 : x ∉ Ioi (0 : ℝ) := hx
    simp only [indicator_of_notMem h1, indicator_of_notMem h2]

/-- Removing the smoothing under the monotonicity of `exp (-β t) f t`. -/
private theorem tendsto_of_tendsto_smooth {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t) {β : ℝ}
    (hβ : 0 ≤ β) (hanti : Antitone fun t => Real.exp (-(β * t)) * f t)
    (hint : ∀ t, IntegrableOn (fun x => Real.exp (-x) * f (t - x)) (Ioi 0)) {L : ℝ}
    (hS : Tendsto (fun t => ∫ x in Ioi 0, Real.exp (-x) * f (t - x)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  set S : ℝ → ℝ := fun t => ∫ x in Ioi 0, Real.exp (-x) * f (t - x) with hSdef
  have hone : IntegrableOn (fun x : ℝ => Real.exp (-x) * (fun _ : ℝ => (1 : ℝ)) (0 - x))
      (Ioi 0) := by
    simpa using integrableOn_exp_neg_Ioi 0
  -- the mass of the window
  have hE (δ : ℝ) (hδ : 0 ≤ δ) : ∫ x in Ioc 0 δ, Real.exp (-x) = 1 - Real.exp (-δ) := by
    have h := smooth_split (φ := fun _ => (1 : ℝ)) (t := 0) hδ hone
    simp only [mul_one, integral_exp_neg_Ioi_zero] at h
    linarith
  have hEint (δ : ℝ) : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioc 0 δ) :=
    (integrableOn_exp_neg_Ioi 0).mono_set Ioc_subset_Ioi_self
  -- pointwise comparisons from monotonicity
  have hup (t δ x : ℝ) (hx : x ∈ Ioc 0 δ) : Real.exp (-(β * δ)) * f t ≤ f (t - x) := by
    have h := hanti (show t - x ≤ t by linarith [hx.1])
    simp only at h
    have h1 : Real.exp (-(β * x)) * f t ≤ f (t - x) := by
      have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (β * (t - x))).le
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show β * (t - x) + -(β * t) = -(β * x) by ring,
        show β * (t - x) + -(β * (t - x)) = 0 by ring, Real.exp_zero, one_mul] at h2
      exact h2
    have h3 : Real.exp (-(β * δ)) ≤ Real.exp (-(β * x)) := by
      have := mul_le_mul_of_nonneg_left hx.2 hβ
      exact Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right h3 (hf0 t)).trans h1
  have hlow (t δ x : ℝ) (hx : x ∈ Ioc 0 δ) : f (t + δ - x) ≤ Real.exp (β * δ) * f t := by
    have h := hanti (show t ≤ t + δ - x by linarith [hx.2])
    simp only at h
    have h1 : f (t + δ - x) ≤ Real.exp (β * (δ - x)) * f t := by
      have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (β * (t + δ - x))).le
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show β * (t + δ - x) + -(β * (t + δ - x)) = 0 by ring, Real.exp_zero, one_mul,
        show β * (t + δ - x) + -(β * t) = β * (δ - x) by ring] at h2
      exact h2
    have h3 : Real.exp (β * (δ - x)) ≤ Real.exp (β * δ) := by
      have := mul_nonneg hβ hx.1.le
      exact Real.exp_le_exp.mpr (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (hf0 t))
  -- the two-sided window bounds
  have hupper (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
      f t * (Real.exp (-(β * δ)) * (1 - Real.exp (-δ))) ≤ S t - Real.exp (-δ) * S (t - δ) := by
    have hsplit := smooth_split hδ.le (hint t)
    have hmono : ∫ x in Ioc 0 δ, Real.exp (-x) * (Real.exp (-(β * δ)) * f t) ≤
        ∫ x in Ioc 0 δ, Real.exp (-x) * f (t - x) :=
      setIntegral_mono_on ((hEint δ).mul_const _) ((hint t).mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun x hx =>
          mul_le_mul_of_nonneg_left (hup t δ x hx) (Real.exp_pos _).le
    rw [integral_mul_const, hE δ hδ.le] at hmono
    simp only [hSdef]
    rw [show f t * (Real.exp (-(β * δ)) * (1 - Real.exp (-δ))) =
      (1 - Real.exp (-δ)) * (Real.exp (-(β * δ)) * f t) by ring]
    linarith
  have hlower (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
      S (t + δ) - Real.exp (-δ) * S t ≤ f t * (Real.exp (β * δ) * (1 - Real.exp (-δ))) := by
    have hsplit := smooth_split (t := t + δ) hδ.le (hint (t + δ))
    rw [show t + δ - δ = t by ring] at hsplit
    have hmono : ∫ x in Ioc 0 δ, Real.exp (-x) * f (t + δ - x) ≤
        ∫ x in Ioc 0 δ, Real.exp (-x) * (Real.exp (β * δ) * f t) :=
      setIntegral_mono_on ((hint (t + δ)).mono_set Ioc_subset_Ioi_self)
        ((hEint δ).mul_const _) measurableSet_Ioc fun x hx =>
          mul_le_mul_of_nonneg_left (hlow t δ x hx) (Real.exp_pos _).le
    rw [integral_mul_const, hE δ hδ.le] at hmono
    simp only [hSdef]
    rw [show f t * (Real.exp (β * δ) * (1 - Real.exp (-δ))) =
      (1 - Real.exp (-δ)) * (Real.exp (β * δ) * f t) by ring]
    linarith
  have hshift (c : ℝ) : Tendsto (fun t => S (t + c)) atTop (𝓝 L) :=
    hS.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  rw [tendsto_order]
  constructor
  · intro l hl
    -- choose δ with exp (-(β δ)) L > l
    have hc : Tendsto (fun δ : ℝ => Real.exp (-(β * δ)) * L) (𝓝[>] 0) (𝓝 L) := by
      have : Tendsto (fun δ : ℝ => Real.exp (-(β * δ)) * L) (𝓝 0) (𝓝 L) := by
        have hcont : Continuous (fun δ : ℝ => Real.exp (-(β * δ)) * L) := by fun_prop
        simpa using hcont.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδl, hδ⟩ := ((hc.eventually (lt_mem_nhds hl)).and self_mem_nhdsWithin).exists
    have hδ' : (0 : ℝ) < δ := hδ
    have hpos : 0 < Real.exp (β * δ) * (1 - Real.exp (-δ)) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hlim : Tendsto (fun t => (S (t + δ) - Real.exp (-δ) * S t) /
        (Real.exp (β * δ) * (1 - Real.exp (-δ)))) atTop
        (𝓝 ((L - Real.exp (-δ) * L) / (Real.exp (β * δ) * (1 - Real.exp (-δ))))) :=
      ((hshift δ).sub (hS.const_mul _)).div_const _
    have hval : (L - Real.exp (-δ) * L) / (Real.exp (β * δ) * (1 - Real.exp (-δ))) =
        Real.exp (-(β * δ)) * L := by
      have h1 : (1 - Real.exp (-δ)) ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
      rw [Real.exp_neg (β * δ)]
      field_simp
    rw [hval] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hδl)] with t ht
    rw [lt_div_iff₀ hpos] at ht
    exact lt_of_mul_lt_mul_right (ht.trans_le (hlower δ hδ' t)) hpos.le
  · intro u hu
    have hc : Tendsto (fun δ : ℝ => Real.exp (β * δ) * L) (𝓝[>] 0) (𝓝 L) := by
      have : Tendsto (fun δ : ℝ => Real.exp (β * δ) * L) (𝓝 0) (𝓝 L) := by
        have hcont : Continuous (fun δ : ℝ => Real.exp (β * δ) * L) := by fun_prop
        simpa using hcont.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδu, hδ⟩ := ((hc.eventually (gt_mem_nhds hu)).and self_mem_nhdsWithin).exists
    have hδ' : (0 : ℝ) < δ := hδ
    have hpos : 0 < Real.exp (-(β * δ)) * (1 - Real.exp (-δ)) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hlim : Tendsto (fun t => (S t - Real.exp (-δ) * S (t - δ)) /
        (Real.exp (-(β * δ)) * (1 - Real.exp (-δ)))) atTop
        (𝓝 ((L - Real.exp (-δ) * L) / (Real.exp (-(β * δ)) * (1 - Real.exp (-δ))))) := by
      have h2 : Tendsto (fun t => S (t - δ)) atTop (𝓝 L) := by
        simpa [sub_eq_add_neg] using hshift (-δ)
      exact (hS.sub (h2.const_mul _)).div_const _
    have hval : (L - Real.exp (-δ) * L) / (Real.exp (-(β * δ)) * (1 - Real.exp (-δ))) =
        Real.exp (β * δ) * L := by
      have h1 : (1 - Real.exp (-δ)) ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
      rw [Real.exp_neg (β * δ)]
      field_simp
    rw [hval] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hδu)] with t ht
    rw [div_lt_iff₀ hpos] at ht
    exact lt_of_mul_lt_mul_right ((hupper δ hδ' t).trans_lt ht) hpos.le

/-! ## The implicit renewal theorem -/

/-- Implicit renewal theorem for the two-sided exponential kernel `p = twoSidedExpDensity a b`,
`0 < a < b`: if `f ≥ 0` is measurable, `f t ≤ K exp (h t)` with `0 < h < b - a`,
`t ↦ exp (-β t) f t` is antitone for some `β ≥ 0`, and the renewal defect
`g = f - f * p` is integrable, then `f t → μ⁻¹ ∫ g` with `μ = 1/a - 1/b` the mean of `p`.
This is the analytic core of [JelenkovicOlvera2012], Theorem 4.2, with the explicit renewal
density `twoSidedRenewalDensity a b` in place of the key renewal theorem. -/
theorem tendsto_of_twoSided_renewal {a b : ℝ} (ha : 0 < a) (hab : a < b) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t) {h K : ℝ} (hh : 0 < h) (hhb : h < b - a)
    (hK : ∀ t, f t ≤ K * Real.exp (h * t)) {β : ℝ} (hβ : 0 ≤ β)
    (hanti : Antitone fun t => Real.exp (-(β * t)) * f t)
    (hG : Integrable fun t => f t - ∫ x, f (t - x) * twoSidedExpDensity a b x) :
    Tendsto f atTop (𝓝 ((1 / a - 1 / b)⁻¹ *
      ∫ t, (f t - ∫ x, f (t - x) * twoSidedExpDensity a b x))) := by
  have hb : 0 < b := ha.trans hab
  have hK0 : 0 ≤ K := by
    have := (hf0 0).trans (hK 0)
    simpa using this
  set M := (1 / a - 1 / b)⁻¹ with hM
  have hMpos : 0 < M := inv_pos.mpr (mu_pos ha hab)
  set fp : ℝ → ℝ := fun s => ∫ x, f (s - x) * twoSidedExpDensity a b x with hfp
  set G : ℝ → ℝ := fun t => f t - fp t with hGdef
  have hfpm : Measurable fp := measurable_conv hf (measurable_p a b)
  have hGm : Measurable G := hf.sub hfpm
  have hki : Integrable (fun y => Real.exp (-(h * y)) * twoSidedRenewalDensity a b y) :=
    integrable_exp_mul_k hh hhb
  have hfk (s : ℝ) := integrable_shift_mul hf hf0 hK (measurable_k a b) (k_nonneg ha hab) hki s
  have hpi : Integrable (fun y => Real.exp (-(h * y)) * twoSidedExpDensity a b y) :=
    integrable_exp_mul_p (by linarith) (by linarith)
  have hfp_nn (s : ℝ) : 0 ≤ fp s :=
    integral_nonneg fun y => mul_nonneg (hf0 _) (p_nonneg ha hb y)
  have hfp_le (s : ℝ) : fp s ≤
      (K * ∫ y, Real.exp (-(h * y)) * twoSidedExpDensity a b y) * Real.exp (h * s) := by
    have := integral_shift_mul_le hf hf0 hK (measurable_p a b) (p_nonneg ha hb) hpi s
    linarith [show K * Real.exp (h * s) * (∫ y, Real.exp (-(h * y)) * twoSidedExpDensity a b y)
      = (K * ∫ y, Real.exp (-(h * y)) * twoSidedExpDensity a b y) * Real.exp (h * s) by ring]
  have hfpk (s : ℝ) := integrable_shift_mul hfpm hfp_nn hfp_le (measurable_k a b)
    (k_nonneg ha hab) hki s
  -- the renewal identity `f * p = g * k`
  have hren (t : ℝ) : fp t = ∫ x, G (t - x) * twoSidedRenewalDensity a b x := by
    have h1 := conv_p_conv_k ha hab hf hf0 hh hhb hK t
    have h2 : ∫ x, G (t - x) * twoSidedRenewalDensity a b x =
        (∫ x, f (t - x) * twoSidedRenewalDensity a b x) -
          ∫ x, fp (t - x) * twoSidedRenewalDensity a b x := by
      simp_rw [hGdef, sub_mul]
      exact integral_sub (hfk t) (hfpk t)
    rw [h2]
    simp only [hfp]
    rw [h1]
    ring
  -- `f * p` converges to `μ⁻¹ ∫ g`
  have hfp_lim : Tendsto fp atTop (𝓝 (M * ∫ t, G t)) := by
    have heq (s : ℝ) : fp s = ∫ y, G y * twoSidedRenewalDensity a b (s - y) := by
      rw [hren s]
      refine (integral_sub_left_eq_self _ volume s).symm.trans ?_
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [sub_sub_cancel]
    have hbound : ∀ᶠ s in atTop, ∀ᵐ y ∂volume,
        ‖G y * twoSidedRenewalDensity a b (s - y)‖ ≤ M * |G y| :=
      Eventually.of_forall fun s => ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (k_nonneg ha hab _),
          mul_comm M]
        exact mul_le_mul_of_nonneg_left (k_le ha hab _) (abs_nonneg _)
    have hlim : ∀ᵐ y ∂volume, Tendsto (fun s => G y * twoSidedRenewalDensity a b (s - y))
        atTop (𝓝 (G y * M)) := ae_of_all _ fun y => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop y] with s hs
      rw [k_of_nonneg a b (sub_nonneg.mpr hs)]
    have h := tendsto_integral_filter_of_dominated_convergence (fun y => M * |G y|)
      (Eventually.of_forall fun s => (hGm.mul ((measurable_k a b).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable) hbound
      (hG.abs.const_mul M) hlim
    rw [integral_mul_const, mul_comm (∫ y, G y) M] at h
    exact h.congr fun s => (heq s).symm
  -- `f * p` is bounded
  have hfp_bdd (s : ℝ) : |fp s| ≤ M * ∫ t, |G t| := by
    rw [hren s]
    calc |∫ x, G (s - x) * twoSidedRenewalDensity a b x| ≤
          ∫ x, |G (s - x) * twoSidedRenewalDensity a b x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * |G (s - x)| := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
            ((hG.abs.comp_sub_left s).const_mul M) (ae_of_all _ fun x => ?_)
          show |G (s - x) * twoSidedRenewalDensity a b x| ≤ M * |G (s - x)|
          rw [abs_mul, abs_of_nonneg (k_nonneg ha hab _), mul_comm M]
          exact mul_le_mul_of_nonneg_left (k_le ha hab _) (abs_nonneg _)
      _ = M * ∫ t, |G t| := by
          rw [integral_const_mul]
          congr 1
          exact integral_sub_left_eq_self (fun t => |G t|) volume s
  -- smoothing
  have hfint (t : ℝ) : IntegrableOn (fun x => Real.exp (-x) * f (t - x)) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).mul_const (K * Real.exp (h * t)))
      ((Real.measurable_exp.comp measurable_neg).mul
        (hf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf0 _))]
    refine mul_le_mul_of_nonneg_left ((hK _).trans ?_) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx])) hK0
  have hfpint (t : ℝ) : IntegrableOn (fun x => Real.exp (-x) * fp (t - x)) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).mul_const (M * ∫ t, |G t|))
      ((Real.measurable_exp.comp measurable_neg).mul
        (hfpm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hfp_bdd _) (Real.exp_pos _).le
  have hGint (t : ℝ) : IntegrableOn (fun x => Real.exp (-x) * G (t - x)) (Ioi 0) :=
    ((hfint t).sub (hfpint t)).congr_fun (fun x _ => by simp only [hGdef, Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hsplitS (t : ℝ) : ∫ x in Ioi 0, Real.exp (-x) * f (t - x) =
      (∫ x in Ioi 0, Real.exp (-x) * G (t - x)) +
        ∫ x in Ioi 0, Real.exp (-x) * fp (t - x) := by
    rw [← integral_add (hGint t) (hfpint t)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hGdef]
    ring
  have hS : Tendsto (fun t => ∫ x in Ioi 0, Real.exp (-x) * f (t - x)) atTop
      (𝓝 (M * ∫ t, G t)) := by
    have h := (tendsto_smooth_zero hGm hG).add (tendsto_smooth_of_tendsto hfpm hfp_bdd hfp_lim)
    rw [zero_add] at h
    exact h.congr fun t => (hsplitS t).symm
  exact tendsto_of_tendsto_smooth hf0 hβ hanti hfint hS

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
