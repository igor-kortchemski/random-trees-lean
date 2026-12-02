/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxGamma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Private Gamma helpers for chase--escape

A two-variable change of variables gives the Gamma/exponential convolution and hence the law of
ancestral sums of independent unit exponential clocks.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeAuxGamma

open MeasureTheory ProbabilityTheory Set Function Filter
open BGW.LocallyFinite
open scoped ENNReal BigOperators Topology

private theorem lintegral_gamma_pos (a r : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂gammaMeasure a r) =
      ∫⁻ x in Ioi 0, gammaPDF a r x * f x := by
  have hd : Measurable (gammaPDF a r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hf]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
  have hz : (∫⁻ x in Iic 0, gammaPDF a r x * f x) = 0 := by
    rw [← Iio_union_Icc_eq_Iic (le_refl (0 : ℝ)), lintegral_union measurableSet_Icc]
    · simp only [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
        lintegral_zero_measure, add_zero]
      rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iio]
      · exact lintegral_zero
      · intro x hx
        dsimp only
        rw [gammaPDF_of_neg hx, zero_mul]
    · exact disjoint_left.mpr fun x hx hy => (not_le_of_gt hx) hy.1
  simp only [Pi.mul_apply, hz, add_zero]

private theorem gammaPDF_nat {x : ℝ} (hx : 0 < x) (m : ℕ) :
    gammaPDF ((m : ℝ) + 1) 1 x = ENNReal.ofReal (x ^ m / m.factorial * Real.exp (-x)) := by
  rw [gammaPDF_of_nonneg hx.le, Real.Gamma_nat_eq_factorial, Real.one_rpow,
    add_sub_cancel_right, Real.rpow_natCast, one_mul, div_mul_eq_mul_div, one_mul]

private theorem image_exp_neg_mul (lam v : ℝ) (hlam : 0 < lam) (hv : 0 < v) :
    (fun w : ℝ => v * Real.exp (-(lam * w))) '' Ioi 0 = Ioo 0 v := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨mul_pos hv (Real.exp_pos _),
      mul_lt_of_lt_one_right hv (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hlam hw)))⟩
  · intro hx
    have hpos : 0 < x / v := div_pos hx.1 hv
    have hlt : x / v < 1 := (div_lt_one hv).mpr hx.2
    refine ⟨-Real.log (x / v) / lam, div_pos (neg_pos.mpr (Real.log_neg hpos hlt)) hlam, ?_⟩
    dsimp only
    rw [show -(lam * (-Real.log (x / v) / lam)) = Real.log (x / v) by
      field_simp [hlam.ne'], Real.exp_log hpos]
    field_simp

private theorem lintegral_exp_split (lam v : ℝ) (hlam : 0 < lam) (hv : 0 < v)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo 0 v, f x) =
      ∫⁻ w in Ioi 0, ENNReal.ofReal (lam * (v * Real.exp (-(lam * w)))) *
        f (v * Real.exp (-(lam * w))) := by
  rw [← image_exp_neg_mul lam v hlam hv]
  have hd (w : ℝ) :
      HasDerivAt (fun w : ℝ => v * Real.exp (-(lam * w)))
        (-(lam * (v * Real.exp (-(lam * w))))) w := by
    convert (((hasDerivAt_id w).const_mul lam).neg.exp.const_mul v) using 1 <;>
      simp only [Pi.neg_apply, id_eq, mul_one]
    ring
  have hi : Injective (fun w : ℝ => v * Real.exp (-(lam * w))) := by
    intro a b hab
    have he := Real.exp_injective (mul_left_cancel₀ hv.ne' hab)
    exact mul_left_cancel₀ hlam.ne' (neg_injective he)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun w _ => (hd w).hasDerivWithinAt) hi.injOn]
  simp_rw [abs_neg, abs_of_pos (mul_pos hlam (mul_pos hv (Real.exp_pos _)))]

private theorem lintegral_triangle (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, f x y) =
      ∫⁻ v in Ioi 0, ∫⁻ x in Ioo 0 v, f x (v - x) := by
  have hshift (x : ℝ) :
      (∫⁻ y in Ioi 0, f x y) = ∫⁻ v in Ioi x, f x (v - x) := by
    have himg : (fun y : ℝ => y + x) '' Ioi 0 = Ioi x := by
      ext v
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact lt_add_of_pos_left _ hy
      · intro hv
        exact ⟨v - x, sub_pos.mpr hv, sub_add_cancel _ _⟩
    have hd (y : ℝ) : HasDerivAt (fun y => y + x) 1 y :=
      (hasDerivAt_id y).add_const x
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun y _ => (hd y).hasDerivWithinAt) (add_left_injective x).injOn]
    simp
  let A : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2}
  let F : ℝ × ℝ → ℝ≥0∞ := A.indicator fun z => f z.1 (z.2 - z.1)
  have hA₁ : MeasurableSet {z : ℝ × ℝ | 0 < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hA₂ : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hF : Measurable F :=
    (hf.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).indicator
      (hA₁.inter hA₂)
  calc
    _ = ∫⁻ x, ∫⁻ v, F (x, v) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), hshift,
          ← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr
        intro v
        by_cases hv : x < v <;> simp [F, A, hx, hv]
      · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
        simp [F, A, hx]
    _ = ∫⁻ v, ∫⁻ x, F (x, v) := by
      rw [← lintegral_prod _ hF.aemeasurable, lintegral_prod_symm' _ hF]
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro v
      by_cases hv : 0 < v
      · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv),
          ← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro x
        simp [F, A, Set.indicator, Set.mem_Ioo]
      · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv)]
        have h x : ¬(0 < x ∧ x < v) := fun h => hv (h.1.trans h.2)
        simp [F, A, h]

private theorem gamma_exp_map (lam : ℝ) (hlam : 0 < lam) (m : ℕ) :
    ((gammaMeasure ((m : ℝ) + 1) 1).prod (expMeasure 1)).map
        (fun z => (Real.log ((z.1 + z.2) / z.1) / lam, z.1 + z.2)) =
      (expMeasure (lam * ((m : ℝ) + 1))).prod (gammaMeasure ((m : ℝ) + 2) 1) := by
  apply Measure.ext
  intro s hs
  let f : ℝ × ℝ → ℝ≥0∞ := s.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hs
  have hF : Measurable (fun z : ℝ × ℝ =>
      (Real.log ((z.1 + z.2) / z.1) / lam, z.1 + z.2)) := by fun_prop
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ z, f z ∂Measure.map _ _) = ∫⁻ z, f z ∂_
  rw [lintegral_map hf hF]
  let _ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let _ := isProbabilityMeasure_expMeasure (mul_pos hlam (show 0 < (m : ℝ) + 1 by positivity))
  let _ := isProbabilityMeasure_gammaMeasure (show 0 < (m : ℝ) + 1 by positivity) one_pos
  let _ := isProbabilityMeasure_gammaMeasure (show 0 < (m : ℝ) + 2 by positivity) one_pos
  let g (x y : ℝ) := f (Real.log ((x + y) / x) / lam, x + y)
  have hg : Measurable (Function.uncurry g) := hf.comp hF
  change (∫⁻ z, uncurry g z ∂(gammaMeasure _ 1).prod (expMeasure 1)) = _
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod_symm' _ hf]
  simp only [uncurry_apply_pair]
  have hleft (x : ℝ) : Measurable fun y => g x y :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hright (v : ℝ) : Measurable fun w => f (w, v) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hG (a r : ℝ) : Measurable (gammaPDF a r) :=
    (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [lintegral_gamma_pos _ _ _ hg.lintegral_prod_right,
    lintegral_gamma_pos _ _ _ hf.lintegral_prod_left']
  have hl (x : ℝ) :
      (∫⁻ y, g x y ∂expMeasure 1) =
        ∫⁻ y in Ioi 0, gammaPDF 1 1 y * g x y := lintegral_gamma_pos _ _ _ (hleft x)
  have hr (v : ℝ) :
      (∫⁻ w, f (w, v) ∂expMeasure (lam * ((m : ℝ) + 1))) =
        ∫⁻ w in Ioi 0, gammaPDF 1 (lam * ((m : ℝ) + 1)) w * f (w, v) :=
    lintegral_gamma_pos _ _ _ (hright v)
  simp_rw [hl, hr]
  let G (x y : ℝ) := gammaPDF ((m : ℝ) + 1) 1 x * (gammaPDF 1 1 y * g x y)
  have hG' : Measurable (uncurry G) :=
    ((hG _ _).comp measurable_fst).mul (((hG _ _).comp measurable_snd).mul hg)
  let H (v w : ℝ) := gammaPDF ((m : ℝ) + 2) 1 v *
    (gammaPDF 1 (lam * ((m : ℝ) + 1)) w * f (w, v))
  trans (∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, G x y)
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro x _
    exact (lintegral_const_mul _ ((hG _ _).mul (hleft x))).symm
  trans (∫⁻ v in Ioi 0, ∫⁻ w in Ioi 0, H v w)
  swap
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro v _
    exact lintegral_const_mul _ ((hG _ _).mul (hright v))
  rw [lintegral_triangle G hG']
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro v hv
  change 0 < v at hv
  dsimp only
  rw [lintegral_exp_split lam v hlam hv]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro w hw
  dsimp only
  let x := v * Real.exp (-(lam * w))
  have hx : 0 < x := mul_pos hv (Real.exp_pos _)
  have hxy : 0 < v - x := sub_pos.mpr
    (mul_lt_of_lt_one_right hv (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hlam hw))))
  have hlog : Real.log ((x + (v - x)) / x) / lam = w := by
    rw [show x + (v - x) = v by ring, show v / x = Real.exp (lam * w) by
      dsimp [x]
      rw [Real.exp_neg, div_mul_eq_div_div, div_self (ne_of_gt hv), div_inv_eq_mul, one_mul],
      Real.log_exp, mul_div_cancel_left₀ _ hlam.ne']
  change ENNReal.ofReal (lam * x) *
      (gammaPDF ((m : ℝ) + 1) 1 x * (gammaPDF 1 1 (v - x) * g x (v - x))) =
    gammaPDF ((m : ℝ) + 2) 1 v * (gammaPDF 1 (lam * ((m : ℝ) + 1)) w * f (w, v))
  rw [show g x (v - x) = f (w, v) by
    dsimp [g]; rw [hlog, show x + (v - x) = v by ring]]
  simp only [← mul_assoc]
  congr 1
  change _ * _ * exponentialPDF 1 (v - x) =
    _ * exponentialPDF (lam * ((m : ℝ) + 1)) w
  rw [gammaPDF_nat hx, show (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    gammaPDF_nat hv,
    exponentialPDF_of_nonneg hxy.le, exponentialPDF_of_nonneg (le_of_lt hw), one_mul, one_mul]
  have h₁ : 0 ≤ lam * x := by positivity
  have h₂ : 0 ≤ lam * x * (x ^ m / m.factorial * Real.exp (-x)) := by positivity
  have h₃ : 0 ≤ v ^ (m + 1) / (m + 1).factorial * Real.exp (-v) := by positivity
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_mul h₃]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have he : Real.exp (-x) * Real.exp (-(v - x)) = Real.exp (-v) := by
    rw [← Real.exp_add, show -x + -(v - x) = -v by ring]
  have hpow : x ^ (m + 1) = v ^ (m + 1) * Real.exp (-(lam * ((m : ℝ) + 1) * w)) := by
    dsimp [x]
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_succ]
    congr 2
    ring
  calc
    _ = lam * x ^ (m + 1) / m.factorial * (Real.exp (-x) * Real.exp (-(v - x))) := by
      rw [pow_succ]
      ring
    _ = _ := by
      rw [he, hpow]
      field_simp


private theorem gamma_add_exp (n : ℕ) :
    ((gammaMeasure ((n : ℝ) + 1) 1).prod (expMeasure 1)).map (fun z => z.1 + z.2) =
      gammaMeasure ((n : ℝ) + 2) 1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (1 * ((n : ℝ) + 1))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure (gammaMeasure ((n : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ : IsProbabilityMeasure (gammaMeasure ((n : ℝ) + 2) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have h := congrArg (Measure.map Prod.snd) (gamma_exp_map 1 one_pos n)
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod,
    measure_univ, one_smul] at h
  exact h

private theorem pi_sum_exp_gamma (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => expMeasure (1 : ℝ)).map (fun x => ∑ i, x i) =
      gammaMeasure ((n : ℝ) + 1) 1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  induction n with
  | zero =>
      have he : (fun x : Fin 1 → ℝ => ∑ i, x i) = fun x => x 0 := by
        funext x
        simp
      rw [he, Measure.pi_map_eval]
      simp [expMeasure]
  | succ n ih =>
      let P := expMeasure (1 : ℝ)
      let _ : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure zero_lt_one
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
        ← gamma_add_exp n, ← ih]
      have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => P) 0
      have hW : (Measure.pi fun _ : Fin (n + 2) => P) =
          (P.prod (Measure.pi fun _ : Fin (n + 1) => P)).map
            (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm := by
        rw [← hpres.symm.map_eq]
      have hprod : ((Measure.pi fun _ : Fin (n + 1) => P).map (fun x => ∑ i, x i)).prod P =
          ((Measure.pi fun _ : Fin (n + 1) => P).prod P).map
            (Prod.map (fun x => ∑ i, x i) id) := by
        rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
      rw [hW, Measure.map_map (by fun_prop) (by fun_prop), hprod,
        Measure.map_map (by fun_prop) (by fun_prop), ← Measure.prod_swap,
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Prod.map,
        id]
      rw [Fin.sum_univ_succAbove _ 0]
      simp [Fin.insertNthEquiv, add_comm]


private theorem pi_sum_exp_gamma_of_pos (m : ℕ) (hm : 0 < m) :
    (Measure.pi fun _ : Fin m => expMeasure (1 : ℝ)).map (fun x => ∑ i, x i) =
      gammaMeasure (m : ℝ) 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa using pi_sum_exp_gamma n

private theorem infinitePi_take_sum_gamma (u : Address) (hu : 0 < u.length) :
    (Measure.infinitePi fun _ : Address => expMeasure (1 : ℝ)).map
        (fun c => ∑ k : Fin u.length, c (u.take k.val)) =
      gammaMeasure (u.length : ℝ) 1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let f : Fin u.length → Address := fun k => u.take k.val
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have h := congrArg List.length hij
    simpa [f, List.length_take, Nat.min_eq_left i.isLt.le,
      Nat.min_eq_left j.isLt.le] using h
  let r : (Address → ℝ) → (Fin u.length → ℝ) := fun c k => c (f k)
  have hr : Measurable r := Measurable.of_eval fun k => measurable_pi_apply (f k)
  have hrestrict : (Measure.infinitePi fun _ : Address => expMeasure (1 : ℝ)).map r =
      Measure.pi (fun _ : Fin u.length => expMeasure (1 : ℝ)) := by
    dsimp [r]
    rw [Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi]
  change (Measure.infinitePi fun _ : Address => expMeasure (1 : ℝ)).map
    ((fun x : Fin u.length → ℝ => ∑ k, x k) ∘ r) = _
  rw [← Measure.map_map (by fun_prop) hr, hrestrict]
  exact pi_sum_exp_gamma_of_pos u.length hu

private theorem ae_nonneg_gamma (a : ℝ) : ∀ᵐ R ∂gammaMeasure a 1, 0 ≤ R := by
  rw [ae_iff]
  simp only [not_le]
  rw [show {R : ℝ | R < 0} = Set.Iio 0 from rfl, gammaMeasure,
    withDensity_apply _ measurableSet_Iio,
    setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iio]
  · exact lintegral_zero
  · intro R hR
    simp [gammaPDF_of_neg hR]

private theorem integrable_of_positive_integral {f : ℝ → ℝ} {V : ℝ}
    (μ : Measure ℝ) (hf : 0 ≤ᵐ[μ] f) (hfm : AEStronglyMeasurable f μ)
    (hV : 0 < V) (hint : ∫ x, f x ∂μ = V) : Integrable f μ := by
  rw [← lintegral_ofReal_ne_top_iff_integrable hfm hf]
  intro htop
  have heq := integral_eq_lintegral_of_nonneg_ae hf hfm
  rw [htop, ENNReal.toReal_top, hint] at heq
  linarith

private theorem integrable_gamma_first_exp_moment (n : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    Integrable (fun R => if 0 ≤ R then R * Real.exp (ρ * R) else 0)
      (gammaMeasure ((n : ℝ) + 1) 1) := by
  apply integrable_of_positive_integral
    (V := ((n : ℝ) + 1) / (1 - ρ) ^ (n + 2)) _
    (by
      apply ae_of_all
      intro R
      change 0 ≤ (if 0 ≤ R then R * Real.exp (ρ * R) else 0)
      split_ifs <;> positivity)
    (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).aestronglyMeasurable
    (by positivity)
  exact RandomStartProgenyTail.integral_gamma_first_exp_moment n hρ

private theorem integrable_gamma_exp (n : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    Integrable (fun R => if 0 ≤ R then Real.exp (ρ * R) else 0)
      (gammaMeasure ((n : ℝ) + 1) 1) := by
  have hb : 0 < 1 - ρ := by linarith
  change Integrable (fun R => if 0 ≤ R then Real.exp (ρ * R) else 0)
    (volume.withDensity (gammaPDF ((n : ℝ) + 1) 1))
  refine (integrable_withDensity_iff_integrable_smul'
    (measurable_gammaPDFReal ((n : ℝ) + 1) 1).ennreal_ofReal (by simp)).2 ?_
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ))
    (p := (1 : ℝ)) (b := 1 - ρ)
    (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) one_pos hb
  have hbase' := hbase.const_mul (1 / (Nat.factorial n : ℝ))
  have hIoi : IntegrableOn (fun R => (gammaPDF ((n : ℝ) + 1) 1 R).toReal •
      (if 0 ≤ R then Real.exp (ρ * R) else 0)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun hbase' (fun R hR => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hR
    have hnonneg : 0 ≤ 1 ^ ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1) *
        R ^ ((n : ℝ) + 1 - 1) * Real.exp (-(1 * R)) := by
      simpa only [gammaPDFReal, hR.le, ite_true, Nat.cast_add, Nat.cast_one] using
        (gammaPDFReal_nonneg (a := (n : ℝ) + 1) (r := 1) (x := R)
          (by positivity) zero_lt_one)
    rw [gammaPDF_of_nonneg hR.le, ENNReal.toReal_ofReal hnonneg,
      Real.Gamma_nat_eq_factorial]
    simp only [smul_eq_mul, hR.le, ite_true, Real.one_rpow, Real.rpow_one,
      show (n : ℝ) + 1 - 1 = n by ring, Real.rpow_natCast]
    rw [show -(1 - ρ) * R = -(1 * R) + ρ * R by ring, Real.exp_add]
    ring

  have hIci : IntegrableOn (fun R => (gammaPDF ((n : ℝ) + 1) 1 R).toReal •
      (if 0 ≤ R then Real.exp (ρ * R) else 0)) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  apply hIci.integrable_of_forall_notMem_eq_zero
  intro R hR
  have hneg : R < 0 := by simpa using hR
  rw [gammaPDF_of_neg hneg]
  simp

private theorem integrable_gamma_add_one_exp (n : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    Integrable (fun R => (R + 1) * Real.exp (ρ * R))
      (gammaMeasure ((n : ℝ) + 1) 1) := by
  have hnonneg := ChaseEscapeAuxGamma.ae_nonneg_gamma ((n : ℝ) + 1)
  have hfirst := integrable_gamma_first_exp_moment n hρ
  have hexp := integrable_gamma_exp n hρ
  apply (hfirst.add hexp).congr
  filter_upwards [hnonneg] with R hR
  simp [hR, add_mul]

end BGW.BranchingRandomWalk.ChaseEscapeAuxGamma
