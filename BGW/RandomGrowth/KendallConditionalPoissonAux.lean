/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.YuleTerminal
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Exponential spacings for Kendall's representation

The two-variable change of variables separates a logarithmic holding time from
the sum of a Gamma variable and an independent exponential variable.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open BGW.Probability
open scoped ENNReal Topology

noncomputable section

namespace BGW.RandomGrowth.KendallConditionalPoisson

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

private noncomputable def iidExp : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

local instance : IsProbabilityMeasure iidExp :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => expMeasure 1))

private theorem iidExp_map_eval (i : ℕ) :
    iidExp.map (fun z => z i) = expMeasure 1 :=
  Measure.infinitePi_map_eval _ i

private theorem iidExp_indep :
    iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) iidExp :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (by fun_prop)

private theorem iidExp_ae_pos : ∀ᵐ z ∂iidExp, ∀ i, 0 < z i :=
  ae_forall_pos_of_exponential iidExp (fun i z => z i) (fun _ => 1)
    measurable_pi_apply iidExp_map_eval

private theorem measurable_prefix (m : ℕ) : Measurable (RealWalk.prefixVec m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem prefix_indep_shift (m : ℕ) :
    IndepFun (RealWalk.prefixVec m) (RealWalk.shift m) iidExp := by
  have hdisj : Disjoint (Iio m) (Ici m) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge (mem_Ici.mp h₂)) (mem_Iio.mp h₁)
  have h := iidExp_indep.indepFun_set _ _ hdisj measurable_pi_apply
  exact h.comp
    (Measurable.of_eval fun i : Fin m => measurable_pi_apply ⟨i, i.isLt⟩)
    (Measurable.of_eval fun i : ℕ => measurable_pi_apply ⟨m + i, Nat.le_add_right m i⟩)

private theorem prefix_indep_eval (m : ℕ) :
    IndepFun (RealWalk.prefixVec m) (fun z => z m) iidExp := by
  simpa [RealWalk.shift, Function.comp_def] using
    (prefix_indep_shift m).comp measurable_id (measurable_pi_apply 0)

private noncomputable def logGap (lam : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.log (RealWalk.partialSum z (i + 2) / RealWalk.partialSum z (i + 1)) / lam

private theorem measurable_logGap (lam : ℝ) : Measurable (logGap lam) :=
  Measurable.of_eval fun i =>
    ((RealWalk.measurable_partialSum (i + 2)).div
      (RealWalk.measurable_partialSum (i + 1))).log.div_const lam

private theorem logGap_invariant {m : ℕ} (lam : ℝ) {z w : ℕ → ℝ}
    (h : RealWalk.prefixVec (m + 1) z = RealWalk.prefixVec (m + 1) w) :
    (RealWalk.prefixVec m (logGap lam z), RealWalk.partialSum z (m + 1)) =
      (RealWalk.prefixVec m (logGap lam w), RealWalk.partialSum w (m + 1)) := by
  have hsum (j : ℕ) (hj : j ≤ m + 1) :
      RealWalk.partialSum z j = RealWalk.partialSum w j := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrFun h ⟨i, (Finset.mem_range.mp hi).trans_le hj⟩
  congr 1
  · funext i
    simp only [RealWalk.prefixVec, logGap]
    rw [hsum _ (by omega), hsum _ (by omega)]
  · exact hsum _ le_rfl

private def pad {m : ℕ} (p : Fin m → ℝ) (i : ℕ) : ℝ :=
  if hi : i < m then p ⟨i, hi⟩ else 0

private theorem measurable_pad (m : ℕ) : Measurable (pad (m := m)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < m
  · simpa only [pad, dite_eq_left hi] using measurable_pi_apply (⟨i, hi⟩ : Fin m)
  · simp only [pad, dite_eq_right hi]
    exact measurable_const

private theorem measurable_snoc (m : ℕ) :
    Measurable (fun z : (Fin m → ℝ) × ℝ => (Fin.snoc z.1 z.2 : Fin (m + 1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using measurable_snd
  | cast j => simpa only [Fin.snoc_castSucc, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst

private theorem map_snoc_pi {m : ℕ} (μ : Fin (m + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi (fun i : Fin m => μ i.castSucc)).prod (μ (Fin.last m))).map
      (fun z => (Fin.snoc z.1 z.2 : Fin (m + 1) → ℝ)) = Measure.pi μ := by
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply (measurable_snoc m) (MeasurableSet.univ_pi hA)]
  have hpre : (fun z => (Fin.snoc z.1 z.2 : Fin (m + 1) → ℝ)) ⁻¹' univ.pi A =
      (univ.pi (fun i : Fin m => A i.castSucc)) ×ˢ A (Fin.last m) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last m)⟩
    · rintro ⟨hl, hr⟩ i
      induction i using Fin.lastCases with
      | last => simpa using hr
      | cast j => simpa using hl j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

private theorem logGap_prefix_total (lam : ℝ) (hlam : 0 < lam) (m : ℕ) :
    iidExp.map (fun z => (RealWalk.prefixVec m (logGap lam z),
        RealWalk.partialSum z (m + 1))) =
      (Measure.pi fun i : Fin m => expMeasure (lam * ((i : ℝ) + 1))).prod
        (gammaMeasure ((m : ℝ) + 1) 1) := by
  let _ : ∀ (n : ℕ) (i : Fin n), IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) :=
    fun _ _ => isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  induction m with
  | zero =>
      let _ := isProbabilityMeasure_gammaMeasure (show (0 : ℝ) < 1 from one_pos) one_pos
      let p : Fin 0 → ℝ := default
      have hp : (fun z => (RealWalk.prefixVec 0 (logGap lam z),
          RealWalk.partialSum z (0 + 1))) = Prod.mk p ∘ fun z => z 0 := by
        funext z
        exact Prod.ext (Subsingleton.elim _ _) (by simp [RealWalk.partialSum])
      have hm : Measurable (Prod.mk p : ℝ → (Fin 0 → ℝ) × ℝ) := by fun_prop
      rw [hp, ← Measure.map_map hm (measurable_pi_apply 0),
        iidExp_map_eval]
      simp only [Nat.cast_zero, zero_add]
      rw [Measure.pi_of_empty (fun i : Fin 0 => expMeasure (lam * ((i : ℝ) + 1))) p,
        Measure.dirac_prod]
      rfl
  | succ m ih =>
      let P := Measure.pi fun i : Fin m => expMeasure (lam * ((i : ℝ) + 1))
      let Γ := gammaMeasure ((m : ℝ) + 1) 1
      let X (z : ℕ → ℝ) := (RealWalk.prefixVec m (logGap lam z),
        RealWalk.partialSum z (m + 1))
      let _ : IsProbabilityMeasure Γ :=
        isProbabilityMeasure_gammaMeasure (by positivity) one_pos
      have hX : Measurable X := ((measurable_prefix _).comp (measurable_logGap _)).prodMk
        (RealWalk.measurable_partialSum _)
      have heq (z : ℕ → ℝ) : X (pad (RealWalk.prefixVec (m + 1) z)) = X z :=
        logGap_invariant lam (funext fun i => by simp [RealWalk.prefixVec, pad, i.isLt])
      have h := (prefix_indep_eval (m + 1)).comp (hX.comp (measurable_pad _)) measurable_id
      have hind : IndepFun X (fun z => z (m + 1)) iidExp := by
        simpa only [Function.comp_def, id_eq, heq] using h
      have hpair :
          iidExp.map (fun z => (X z, z (m + 1))) = (P.prod Γ).prod (expMeasure 1) := by
        rw [hind.map_prod_eq_prod_map_map hX.aemeasurable (measurable_pi_apply _).aemeasurable,
          iidExp_map_eval]
        exact congrArg (fun μ : Measure ((Fin m → ℝ) × ℝ) => μ.prod (expMeasure 1)) ih
      let F (z : ℝ × ℝ) := (Real.log ((z.1 + z.2) / z.1) / lam, z.1 + z.2)
      have hF : Measurable F := by fun_prop
      let G (z : (Fin m → ℝ) × ℝ × ℝ) :=
        ((Fin.snoc z.1 z.2.1 : Fin (m + 1) → ℝ), z.2.2)
      have hG : Measurable G := ((measurable_snoc m).comp
        (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
      have hsplit (z : ℕ → ℝ) : RealWalk.partialSum z (m + 1 + 1) =
          RealWalk.partialSum z (m + 1) + z (m + 1) := by
        exact Finset.sum_range_succ _ _
      calc
        _ = (((iidExp.map (fun z => (X z, z (m + 1)))).map
            MeasurableEquiv.prodAssoc).map (Prod.map id F)).map G := by
          rw [Measure.map_map hG (measurable_id.prodMap hF),
            Measure.map_map (hG.comp (measurable_id.prodMap hF))
              MeasurableEquiv.prodAssoc.measurable,
            Measure.map_map ((hG.comp (measurable_id.prodMap hF)).comp
              MeasurableEquiv.prodAssoc.measurable) (hX.prodMk (measurable_pi_apply _))]
          congr 1
          funext z
          refine Prod.ext ?_ (hsplit z)
          change RealWalk.prefixVec (m + 1) (logGap lam z) =
            (Fin.snoc (X z).1 (F ((X z).2, z (m + 1))).1 : Fin (m + 1) → ℝ)
          funext i
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            simp only [RealWalk.prefixVec, Fin.val_last, logGap, F, X]
            rw [hsplit]
          | cast j =>
            rw [Fin.snoc_castSucc]
            rfl
        _ = _ := by
          rw [hpair, Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hF,
            Measure.map_id, gamma_exp_map lam hlam m]
          have hGG : G = (Prod.map
              (fun z => (Fin.snoc z.1 z.2 : Fin (m + 1) → ℝ)) id) ∘
                MeasurableEquiv.prodAssoc.symm := rfl
          have hΓ : IsProbabilityMeasure (gammaMeasure ((m : ℝ) + 2) 1) :=
            isProbabilityMeasure_gammaMeasure (by positivity) one_pos
          have hr : IsProbabilityMeasure (expMeasure (lam * ((m : ℝ) + 1))) :=
            isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
          rw [hGG, ← Measure.map_map ((measurable_snoc _).prodMap measurable_id)
            MeasurableEquiv.prodAssoc.symm.measurable,
            (measurePreserving_prodAssoc P (expMeasure (lam * ((m : ℝ) + 1)))
              (gammaMeasure ((m : ℝ) + 2) 1)).symm.map_eq,
            ← Measure.map_prod_map _ _ (measurable_snoc _) measurable_id, Measure.map_id]
          have hsnoc := map_snoc_pi (fun i : Fin (m + 1) =>
            expMeasure (lam * ((i : ℝ) + 1)))
          change (Measure.map _ (P.prod _) : Measure (Fin (m + 1) → ℝ)).prod _ = _
          rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
          simpa only [P, Fin.val_castSucc, Fin.val_last, Nat.cast_succ] using
            congrArg (fun μ : Measure (Fin (m + 1) → ℝ) =>
              μ.prod (gammaMeasure ((m : ℝ) + 2) 1)) hsnoc

private theorem logGap_map_prefix (lam : ℝ) (hlam : 0 < lam) (m : ℕ) :
    iidExp.map (fun z => RealWalk.prefixVec m (logGap lam z)) =
      Measure.pi (fun i : Fin m => expMeasure (lam * ((i : ℝ) + 1))) := by
  let _ : IsProbabilityMeasure (gammaMeasure ((m : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hm : Measurable (fun z => (RealWalk.prefixVec m (logGap lam z),
      RealWalk.partialSum z (m + 1))) :=
    ((measurable_prefix m).comp (measurable_logGap lam)).prodMk
      (RealWalk.measurable_partialSum (m + 1))
  have h := congrArg (Measure.map Prod.fst) (logGap_prefix_total lam hlam m)
  rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

private theorem logGap_map (lam : ℝ) (hlam : 0 < lam) :
    iidExp.map (logGap lam) = yuleHoldingLaw lam := by
  let _ : ∀ i : ℕ, IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) :=
    fun _ => isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  change _ = Measure.infinitePi _
  apply Measure.eq_infinitePi
  intro s A hA
  classical
  let m := s.sup id + 1
  let D : Set (Fin m → ℝ) := univ.pi (fun i => if (i : ℕ) ∈ s then A i else univ)
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun i => by
    by_cases hi : (i : ℕ) ∈ s <;> simp [hi, hA]
  have hbox : Set.pi (s : Set ℕ) A = RealWalk.prefixVec m ⁻¹' D := by
    ext z
    simp only [Set.mem_pi, mem_preimage, RealWalk.prefixVec, D]
    constructor
    · intro hz i _
      by_cases hi : (i : ℕ) ∈ s <;> simp [hi, hz]
    · intro hz i hi
      have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have h := hz ⟨i, him⟩ (mem_univ _)
      change z i ∈ (if i ∈ s then A i else univ) at h
      have hi' : i ∈ s := hi
      rwa [ite_eq_left hi'] at h
  rw [hbox, ← Measure.map_apply (measurable_prefix _) hD,
    Measure.map_map (measurable_prefix _) (measurable_logGap _)]
  change iidExp.map (fun z => RealWalk.prefixVec m (logGap lam z)) D = _
  rw [logGap_map_prefix lam hlam, ← yuleHoldingLaw_map_prefix lam hlam,
    Measure.map_apply (measurable_prefix _) hD, ← hbox]
  exact Measure.infinitePi_pi _ fun i _ => hA i

private theorem iidExp_shift_map (m : ℕ) :
    iidExp.map (RealWalk.shift m) = iidExp :=
  Measure.map_infinitePi_infinitePi_of_inj (f := (m + ·)) (add_right_injective m)

private theorem iidExp_head_tail :
    iidExp.map (fun z => (z 0, RealWalk.shift 1 z)) = (expMeasure 1).prod iidExp := by
  have h : IndepFun (fun z => z 0) (RealWalk.shift 1) iidExp :=
    (prefix_indep_shift 1).comp (measurable_pi_apply (0 : Fin 1)) measurable_id
  have hs : Measurable (RealWalk.shift 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  rw [h.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable hs.aemeasurable,
    iidExp_map_eval, iidExp_shift_map]

private theorem integrable_exp_id : Integrable (fun x : ℝ => x) (expMeasure 1) := by
  simpa using integrable_pow_of_integrable_exp_mul (X := id) (t := 1 / 2)
    (by norm_num)
    (by simpa using (integral_exp_mul_expMeasure one_pos (by norm_num : 1 / 2 < (1 : ℝ))).1)
    (by simpa using (integral_exp_mul_expMeasure one_pos (by norm_num : -(1 / 2) < (1 : ℝ))).1) 1

private theorem iidExp_mean :
    (∫ x, x ∂expMeasure 1) = 1 := by
  have hL : (∫⁻ x, ENNReal.ofReal x ∂expMeasure 1) = 1 := by
    change (∫⁻ x, ENNReal.ofReal x ∂gammaMeasure 1 1) = _
    rw [lintegral_gamma_pos 1 1 (fun x => ENNReal.ofReal x)
      (by fun_prop)]
    have hTwo : (2 : ℝ) = (↑(1 : ℕ) : ℝ) + 1 := by norm_num
    calc
      _ = ∫⁻ x in Ioi 0, gammaPDF 2 1 x * (1 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change 0 < x at hx
        dsimp only
        rw [mul_one, hTwo, gammaPDF_nat hx]
        change exponentialPDF 1 x * ENNReal.ofReal x = _
        rw [exponentialPDF_of_nonneg hx.le, one_mul, one_mul,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        norm_num
        ring
      _ = ∫⁻ x, (1 : ℝ≥0∞) ∂gammaMeasure 2 1 :=
        (lintegral_gamma_pos _ _ _ measurable_const).symm
      _ = 1 := by
        let _ := isProbabilityMeasure_gammaMeasure (show 0 < (2 : ℝ) by norm_num) one_pos
        simp
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_exp_id
    (expMeasure_ae_nonneg one_pos)] at hL
  have hnn := integral_nonneg_of_ae (expMeasure_ae_nonneg one_pos)
  simpa only [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] using congrArg ENNReal.toReal hL

private theorem iidExp_lln :
    ∀ᵐ z ∂iidExp, Tendsto (fun m : ℕ => RealWalk.partialSum z m / m) atTop (𝓝 1) := by
  have hf (i : ℕ) : Measurable (fun z : ℕ → ℝ => z i) := measurable_pi_apply _
  have hI : Integrable (fun z : ℕ → ℝ => z 0) iidExp := by
    have h := integrable_exp_id
    rw [← iidExp_map_eval 0] at h
    exact h.comp_aemeasurable (hf 0).aemeasurable
  have hmean : ∫ z, z 0 ∂iidExp = 1 := by
    calc
      _ = ∫ x, id x ∂iidExp.map (fun z => z 0) :=
        (integral_map (hf 0).aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
      _ = 1 := by rw [iidExp_map_eval]; exact iidExp_mean
  have hident (i : ℕ) : IdentDistrib (fun z : ℕ → ℝ => z i) (fun z => z 0) iidExp iidExp :=
    ⟨(hf i).aemeasurable, (hf 0).aemeasurable,
      (iidExp_map_eval i).trans (iidExp_map_eval 0).symm⟩
  rw [← hmean]
  exact strong_law_ae_real (fun (i : ℕ) (z : ℕ → ℝ) => z i) hI
    (fun _ _ hij => iidExp_indep.indepFun hij) hident

private theorem partialSum_pos {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) (m : ℕ) :
    0 < RealWalk.partialSum z (m + 1) := by
  induction m with
  | zero => simpa [RealWalk.partialSum] using hz 0
  | succ m ih =>
      rw [RealWalk.partialSum, Finset.sum_range_succ]
      exact add_pos ih (hz _)

private theorem exp_logGap_sum (lam : ℝ) (hlam : 0 < lam) {z : ℕ → ℝ} (hz : ∀ i, 0 < z i)
    (m : ℕ) :
    Real.exp (lam * RealWalk.partialSum (logGap lam z) m) =
      RealWalk.partialSum z (m + 1) / z 0 := by
  induction m with
  | zero => simp [RealWalk.partialSum, (hz 0).ne']
  | succ m ih =>
      rw [show RealWalk.partialSum (logGap lam z) (m + 1) =
        RealWalk.partialSum (logGap lam z) m + logGap lam z m from Finset.sum_range_succ _ _,
        mul_add, Real.exp_add, ih, logGap, mul_div_cancel₀ _ hlam.ne',
        Real.exp_log (div_pos (partialSum_pos hz (m + 1)) (partialSum_pos hz m))]
      field_simp [(hz 0).ne', (partialSum_pos hz m).ne']

private theorem iidExp_terminal (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ z ∂iidExp, yuleTerminalValue lam (logGap lam z) = z 0 := by
  filter_upwards [iidExp_ae_pos, iidExp_lln] with z hz hlln
  have hratio : Tendsto (fun m : ℕ => RealWalk.partialSum z (m + 1) / (m + 1 : ℝ))
      atTop (𝓝 1) := by
    simpa only [Nat.cast_succ, Function.comp_def] using
      hlln.comp (tendsto_add_atTop_nat 1)
  unfold yuleTerminalValue
  apply Tendsto.limUnder_eq
  have hlim := tendsto_const_nhds.div hratio one_ne_zero
      (a := z 0)
  simp only [div_one] at hlim
  convert hlim using 1
  funext m
  rw [Real.exp_neg, exp_logGap_sum lam hlam hz]
  simp only [Pi.div_apply]
  field_simp [(hz 0).ne', (partialSum_pos hz m).ne',
    show (m : ℝ) + 1 ≠ 0 by positivity]

private noncomputable def transformedBirth (lam : ℝ) (ω : ℕ → ℝ) (m : ℕ) : ℝ :=
  yuleTerminalValue lam ω * (Real.exp (lam * RealWalk.partialSum ω m) - 1)

private theorem measurable_transformedBirth (lam : ℝ) : Measurable (transformedBirth lam) :=
  Measurable.of_eval fun m =>
    (measurable_yuleTerminalValue lam).mul
      (((RealWalk.measurable_partialSum m).const_mul lam).exp.sub_const 1)

private theorem transformedBirth_on_logGap (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ z ∂iidExp,
      transformedBirth lam (logGap lam z) = RealWalk.partialSum (RealWalk.shift 1 z) := by
  filter_upwards [iidExp_terminal lam hlam, iidExp_ae_pos] with z hE hz
  funext m
  unfold transformedBirth
  rw [hE, exp_logGap_sum lam hlam hz, show m + 1 = 1 + m by omega,
    RealWalk.partialSum_add, RealWalk.blockSum_eq_partialSum_shift,
    show RealWalk.partialSum z 1 = z 0 by simp [RealWalk.partialSum]]
  field_simp [(hz 0).ne']
  ring

private theorem terminal_birth_map (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam).map (fun ω => (yuleTerminalValue lam ω, transformedBirth lam ω)) =
      (expMeasure 1).prod (iidExp.map fun z => RealWalk.partialSum z) := by
  have hsum : Measurable (fun z : ℕ → ℝ => RealWalk.partialSum z) :=
    Measurable.of_eval RealWalk.measurable_partialSum
  rw [← logGap_map lam hlam, Measure.map_map
    ((measurable_yuleTerminalValue lam).prodMk (measurable_transformedBirth lam))
    (measurable_logGap lam)]
  calc
    _ = iidExp.map (fun z => (z 0, RealWalk.partialSum (RealWalk.shift 1 z))) := by
      apply Measure.map_congr
      filter_upwards [iidExp_terminal lam hlam, transformedBirth_on_logGap lam hlam]
        with z hE hJ
      exact Prod.ext hE hJ
    _ = ((expMeasure 1).prod iidExp).map (Prod.map id RealWalk.partialSum) := by
      rw [← iidExp_head_tail]
      have hp : Measurable (fun z => (z 0, RealWalk.shift 1 z)) :=
        (measurable_pi_apply 0).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i))
      rw [Measure.map_map (measurable_id.prodMap hsum) hp]
      rfl
    _ = _ := by rw [← Measure.map_prod_map _ _ measurable_id hsum, Measure.map_id]

private theorem partialSum_map (q : ℕ) :
    iidExp.map (fun z => RealWalk.partialSum z (q + 1)) =
      gammaMeasure ((q : ℝ) + 1) 1 := by
  let _ : IsProbabilityMeasure (gammaMeasure ((q : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ : ∀ i : Fin q, IsProbabilityMeasure (expMeasure (1 * ((i : ℝ) + 1))) :=
    fun _ => isProbabilityMeasure_expMeasure (by positivity)
  have h := logGap_prefix_total 1 one_pos q
  have hm : Measurable (fun z => (RealWalk.prefixVec q (logGap 1 z),
      RealWalk.partialSum z (q + 1))) :=
    ((measurable_prefix q).comp (measurable_logGap 1)).prodMk
      (RealWalk.measurable_partialSum (q + 1))
  have hmap := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map measurable_snd hm] at hmap
  change iidExp.map (fun z => RealWalk.partialSum z (q + 1)) = _ at hmap
  rw [Measure.map_snd_prod, measure_univ, one_smul] at hmap
  exact hmap

private theorem first_count_mass (q : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x in Iic a, ENNReal.ofReal (Real.exp (-(a - x)))
      ∂iidExp.map (fun z => RealWalk.partialSum z q)) = poissonMeasure a.toNNReal {q} := by
  rw [poissonMeasure_singleton, Real.coe_toNNReal _ ha]
  cases q with
  | zero =>
      simp [RealWalk.partialSum, Measure.map_const]
      rw [← lintegral_indicator measurableSet_Iic, lintegral_dirac,
        indicator_of_mem (show (0 : ℝ) ∈ Iic a from ha), zero_sub]
  | succ q =>
      rw [partialSum_map]
      let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(a - x)))
      change (∫⁻ x in Iic a, f x ∂gammaMeasure ((q : ℝ) + 1) 1) = _
      rw [← lintegral_indicator measurableSet_Iic,
        lintegral_gamma_pos _ _ _ ((by fun_prop : Measurable f).indicator measurableSet_Iic)]
      have hrestrict :
          (∫⁻ x in Ioi 0, gammaPDF ((q : ℝ) + 1) 1 x * (Iic a).indicator f x) =
            ∫⁻ x in Ioc 0 a, gammaPDF ((q : ℝ) + 1) 1 x * f x := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr
        intro x
        by_cases hx : 0 < x <;> by_cases hxa : x ≤ a <;>
          simp [Set.indicator, Set.mem_Ioc, hx, hxa]
      rw [hrestrict]
      have hpow :
          (∫⁻ x in Ioc (0 : ℝ) a, ENNReal.ofReal (x ^ q)) =
            ENNReal.ofReal (a ^ (q + 1) / ((q : ℝ) + 1)) := by
        have hI : IntegrableOn (fun x : ℝ => x ^ q) (Ioc 0 a) :=
          (continuous_pow q).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hI]
        · rw [← intervalIntegral.integral_of_le ha, integral_pow, zero_pow (by omega), sub_zero]
        · change ∀ᵐ x ∂volume.restrict (Ioc 0 a), 0 ≤ x ^ q
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ae_of_all _ fun x hx => pow_nonneg (le_of_lt hx.1) q
      calc
        _ = ∫⁻ x in Ioc 0 a, ENNReal.ofReal (Real.exp (-a) / q.factorial) *
            ENNReal.ofReal (x ^ q) := by
          apply setLIntegral_congr_fun measurableSet_Ioc
          intro x hx
          have hx₀ : 0 < x := hx.1
          dsimp only
          rw [gammaPDF_nat hx₀]
          unfold f
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have he : Real.exp (-x) * Real.exp (-(a - x)) = Real.exp (-a) := by
            rw [← Real.exp_add, show -x + -(a - x) = -a by ring]
          linear_combination (x ^ q / q.factorial) * he
        _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), hpow, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          field_simp

private theorem iidExp_split (q : ℕ) :
    iidExp.map (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) =
      (iidExp.map (fun z => RealWalk.partialSum z q)).prod iidExp := by
  let S (p : Fin q → ℝ) := ∑ i, p i
  have hS : Measurable S := by fun_prop
  have hEq (z : ℕ → ℝ) : (S ∘ RealWalk.prefixVec q) z = RealWalk.partialSum z q :=
    Fin.sum_univ_eq_sum_range (fun i => z i) q
  have h := (prefix_indep_shift q).comp hS measurable_id
  have hind : IndepFun (fun z => RealWalk.partialSum z q) (RealWalk.shift q) iidExp := by
    rw [← funext hEq]
    exact h
  have hs : Measurable (RealWalk.shift q) :=
    Measurable.of_eval fun i => measurable_pi_apply (q + i)
  rw [hind.map_prod_eq_prod_map_map (RealWalk.measurable_partialSum _).aemeasurable
    hs.aemeasurable, iidExp_shift_map]

private def prepend (y : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  Nat.casesOn i y z

private theorem measurable_prepend :
    Measurable (fun z : ℝ × (ℕ → ℝ) => prepend z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

private def restart (q : ℕ) (a : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  prepend (RealWalk.partialSum z (q + 1) - a) (RealWalk.shift (q + 1) z)

private theorem measurable_restart (q : ℕ) (a : ℝ) : Measurable (restart q a) :=
  measurable_prepend.comp (((RealWalk.measurable_partialSum _).sub_const a).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply (q + 1 + i)))

private theorem prepend_map :
    ((expMeasure 1).prod iidExp).map (fun z => prepend z.1 z.2) = iidExp := by
  rw [← iidExp_head_tail, Measure.map_map measurable_prepend
    ((measurable_pi_apply 0).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i)))]
  have h : (fun z : ℕ → ℝ => prepend (z 0) (RealWalk.shift 1 z)) = id := by
    funext z i
    cases i with
    | zero => rfl
    | succ i => simp [prepend, RealWalk.shift, Nat.add_comm]
  change iidExp.map (fun z => prepend (z 0) (RealWalk.shift 1 z)) = iidExp
  rw [h, Measure.map_id]

private theorem residual_event {d : ℝ} (hd : 0 ≤ d) (A : Set (ℕ → ℝ))
    (hA : MeasurableSet A) :
    iidExp {z | d < z 0 ∧ prepend (z 0 - d) (RealWalk.shift 1 z) ∈ A} =
      ENNReal.ofReal (Real.exp (-d)) * iidExp A := by
  let F (z : ℝ × (ℕ → ℝ)) := (z.1 - d, z.2)
  have hF : Measurable F := (measurable_fst.sub_const d).prodMk measurable_snd
  have hp : Measurable (fun z : ℕ → ℝ => (z 0, RealWalk.shift 1 z)) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i))
  let D := (fun z : ℝ × (ℕ → ℝ) => prepend z.1 z.2) ⁻¹' A
  have hD : MeasurableSet D := measurable_prepend hA
  have htail : MeasurableSet (Ioi d ×ˢ (univ : Set (ℕ → ℝ))) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hpre : {z | d < z 0 ∧ prepend (z 0 - d) (RealWalk.shift 1 z) ∈ A} =
      (fun z => (z 0, RealWalk.shift 1 z)) ⁻¹' (F ⁻¹' D ∩ (Ioi d ×ˢ univ)) := by
    ext z
    simp [F, D, and_comm]
  rw [hpre, ← Measure.map_apply hp ((hF hD).inter htail), iidExp_head_tail,
    ← Measure.restrict_apply (hF hD), ← Measure.map_apply hF hD,
    ← Measure.prod_restrict, Measure.restrict_univ]
  have hmap : F = Prod.map (fun y : ℝ => y - d) id := rfl
  have hres := Measure.map_prod_map ((expMeasure 1).restrict (Ioi d)) iidExp
    (measurable_sub_const d) measurable_id
  rw [Measure.map_id, exponential_residual_law one_pos hd, one_mul,
    Measure.prod_smul_left] at hres
  rw [hmap, ← hres, Measure.smul_apply]
  rw [← Measure.map_apply measurable_prepend hA, prepend_map, smul_eq_mul]

private theorem restart_event (q : ℕ) {a : ℝ} (ha : 0 ≤ a) (A : Set (ℕ → ℝ))
    (hA : MeasurableSet A) :
    iidExp {z | RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
      restart q a z ∈ A} = poissonMeasure a.toNNReal {q} * iidExp A := by
  let D : Set (ℝ × (ℕ → ℝ)) := {p | p.1 ≤ a ∧
    a - p.1 < p.2 0 ∧ prepend (p.2 0 - (a - p.1)) (RealWalk.shift 1 p.2) ∈ A}
  have hshift : Measurable (RealWalk.shift 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  have hm : Measurable (fun z : ℝ × (ℕ → ℝ) => prepend (z.2 0 - (a - z.1))
      (RealWalk.shift 1 z.2)) :=
    measurable_prepend.comp ((((measurable_pi_apply 0).comp measurable_snd).sub
      (measurable_const.sub measurable_fst)).prodMk
      (hshift.comp measurable_snd))
  have h₁ : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.1 ≤ a} :=
    measurableSet_le measurable_fst measurable_const
  have h₂ : MeasurableSet {p : ℝ × (ℕ → ℝ) | a - p.1 < p.2 0} :=
    measurableSet_lt (measurable_const.sub measurable_fst)
      ((measurable_pi_apply 0).comp measurable_snd)
  have hD : MeasurableSet D := h₁.inter (h₂.inter (hm hA))
  have hpre : {z | RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
      restart q a z ∈ A} = (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) ⁻¹' D := by
    ext z
    change (RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
        prepend (RealWalk.partialSum z (q + 1) - a) (RealWalk.shift (q + 1) z) ∈ A) ↔
      (RealWalk.partialSum z q ≤ a ∧ a - RealWalk.partialSum z q < z q ∧
        prepend (z q - (a - RealWalk.partialSum z q)) (RealWalk.shift 1 (RealWalk.shift q z)) ∈ A)
    have ht : a < RealWalk.partialSum z q + z q ↔ a - RealWalk.partialSum z q < z q := by
      constructor <;> intro h <;> linarith
    have hshift' : RealWalk.shift (q + 1) z = RealWalk.shift 1 (RealWalk.shift q z) := by
      funext i
      simp [RealWalk.shift, Nat.add_assoc]
    rw [show RealWalk.partialSum z (q + 1) = RealWalk.partialSum z q + z q from
      Finset.sum_range_succ _ _, ht, hshift',
      show RealWalk.partialSum z q + z q - a = z q - (a - RealWalk.partialSum z q) by ring]
  have hPair : Measurable (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) :=
    (RealWalk.measurable_partialSum _).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (q + i))
  rw [hpre, ← Measure.map_apply hPair hD, iidExp_split, Measure.prod_apply hD]
  let μ := iidExp.map fun z => RealWalk.partialSum z q
  calc
    _ = ∫⁻ x in Iic a, ENNReal.ofReal (Real.exp (-(a - x))) * iidExp A ∂μ := by
      rw [← lintegral_indicator measurableSet_Iic]
      apply lintegral_congr
      intro x
      by_cases hx : x ≤ a
      · rw [indicator_of_mem (show x ∈ Iic a from hx)]
        change iidExp {z | x ≤ a ∧ a - x < z 0 ∧
          prepend (z 0 - (a - x)) (RealWalk.shift 1 z) ∈ A} = _
        simp only [hx, true_and]
        exact residual_event (sub_nonneg.mpr hx) A hA
      · rw [indicator_of_notMem (show x ∉ Iic a from hx)]
        simp [D, hx]
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop), first_count_mass q ha]

private theorem restart_partialSum (q : ℕ) (a : ℝ) (z : ℕ → ℝ) (m : ℕ) :
    RealWalk.partialSum (restart q a z) (m + 1) = RealWalk.partialSum z (q + (m + 1)) - a := by
  induction m with
  | zero => simp [RealWalk.partialSum, restart, prepend]
  | succ m ih =>
      rw [show RealWalk.partialSum (restart q a z) (m + 1 + 1) =
        RealWalk.partialSum (restart q a z) (m + 1) + restart q a z (m + 1) from
        Finset.sum_range_succ _ _, ih,
        show q + (m + 1 + 1) = q + (m + 1) + 1 by omega,
        show RealWalk.partialSum z (q + (m + 1) + 1) =
          RealWalk.partialSum z (q + (m + 1)) + z (q + (m + 1)) from
          Finset.sum_range_succ _ _]
      simp only [restart, prepend, RealWalk.shift, Nat.add_assoc, Nat.add_comm 1 m]
      ring

private def arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ) : Set (ℕ → ℝ) :=
  {j | ∀ i, j (q i) ≤ t i ∧ t i < j (q i + 1)}

private theorem measurableSet_arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ) :
    MeasurableSet (arrivalCylinder t q) := by
  have h : arrivalCylinder t q = ⋂ i, {j | j (q i) ≤ t i ∧ t i < j (q i + 1)} := by
    ext j
    simp [arrivalCylinder]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le (measurable_pi_apply (q i)) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply (q i + 1)))

private theorem arrivalCylinder_succ {k : ℕ} (t : Fin (k + 1) → ℝ) (q : Fin (k + 1) → ℕ)
    (ht : StrictMono t) (hq : Monotone q) (z : ℕ → ℝ)
    (hl : RealWalk.partialSum z (q 0) ≤ t 0) :
    (∀ i : Fin k, RealWalk.partialSum z (q i.succ) ≤ t i.succ ∧
      t i.succ < RealWalk.partialSum z (q i.succ + 1)) ↔
      RealWalk.partialSum (restart (q 0) (t 0) z) ∈
        arrivalCylinder (fun i => t i.succ - t 0) (fun i => q i.succ - q 0) := by
  apply forall_congr'
  intro i
  have ht' : t 0 < t i.succ := ht (Fin.succ_pos i)
  have hq' : q 0 ≤ q i.succ := hq (Fin.zero_le _)
  change (_ ∧ _) ↔
    (RealWalk.partialSum (restart (q 0) (t 0) z) (q i.succ - q 0) ≤ t i.succ - t 0 ∧
      t i.succ - t 0 < RealWalk.partialSum (restart (q 0) (t 0) z) (q i.succ - q 0 + 1))
  have hr := restart_partialSum (q 0) (t 0) z (q i.succ - q 0)
  rw [show q 0 + (q i.succ - q 0 + 1) = q i.succ + 1 by omega] at hr
  rw [hr, sub_lt_sub_iff_right]
  apply and_congr_left'
  cases he : q i.succ - q 0 with
  | zero =>
      rw [show q i.succ = q 0 by omega]
      have hzero : RealWalk.partialSum (restart (q 0) (t 0) z) 0 = 0 := by
        simp [RealWalk.partialSum]
      rw [hzero]
      exact iff_of_true (hl.trans ht'.le) (sub_nonneg.mpr ht'.le)
  | succ j =>
      rw [restart_partialSum, show q 0 + (j + 1) = q i.succ by omega, sub_le_sub_iff_right]

private theorem exp_arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ)
    (htpos : ∀ i, 0 < t i) (ht : StrictMono t) (hq : Monotone q) :
    iidExp ((fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t q) =
      ∏ i : Fin k,
        poissonMeasure (t i - (if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩)).toNNReal
          {q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)} := by
  induction k with
  | zero =>
      simp [arrivalCylinder]
  | succ k ih =>
      let t' (i : Fin k) := t i.succ - t 0
      let q' (i : Fin k) := q i.succ - q 0
      let A := (fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t' q'
      have hA : MeasurableSet A :=
        (Measurable.of_eval RealWalk.measurable_partialSum) (measurableSet_arrivalCylinder _ _)
      have hset : (fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t q =
          {z | RealWalk.partialSum z (q 0) ≤ t 0 ∧ t 0 < RealWalk.partialSum z (q 0 + 1) ∧
            restart (q 0) (t 0) z ∈ A} := by
        ext z
        simp only [mem_preimage, arrivalCylinder, mem_ofPred_eq, Fin.forall_fin_succ]
        constructor
        · rintro ⟨⟨hl, hu⟩, h⟩
          exact ⟨hl, hu, (arrivalCylinder_succ t q ht hq z hl).mp h⟩
        · rintro ⟨hl, hu, h⟩
          exact ⟨⟨hl, hu⟩, (arrivalCylinder_succ t q ht hq z hl).mpr h⟩
      rw [hset, restart_event (q 0) (htpos 0).le A hA]
      have ht' : StrictMono t' := fun _ _ hij =>
        sub_lt_sub_right (ht (Fin.succ_lt_succ_iff.mpr hij)) _
      have hq' : Monotone q' := fun _ _ hij =>
        Nat.sub_le_sub_right (hq (Fin.succ_le_succ_iff.mpr hij)) _
      have htp' (i : Fin k) : 0 < t' i := sub_pos.mpr (ht (Fin.succ_pos i))
      change poissonMeasure (t 0).toNNReal {q 0} *
        iidExp ((fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t' q') = _
      rw [ih t' q' htp' ht' hq', Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, Nat.succ_sub_one,
        ↓reduceDIte, sub_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i.val = 0
      · simp only [dite_eq_left hi, sub_zero, t', q']
        rw [show (⟨i.val, by omega⟩ : Fin (k + 1)) = 0 from Fin.ext hi, Nat.sub_zero]
      · simp only [dite_eq_right hi, t', q']
        have hidx : (⟨i.val - 1, by omega⟩ : Fin k).succ =
            (⟨i.val, by omega⟩ : Fin (k + 1)) := Fin.ext (by simp; omega)
        rw [hidx, sub_sub_sub_cancel_right]
        congr 2
        have hp : q 0 ≤ q (⟨i.val, by omega⟩ : Fin (k + 1)) := hq (Fin.zero_le _)
        have hs : q 0 ≤ q i.succ := hq (Fin.zero_le _)
        omega

/-- The transformed birth times have exponential arrival cylinders independently of the
terminal value. -/
private theorem terminal_transformedBirth_cylinder {k : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (t : Fin k → ℝ) (q : Fin k → ℕ) (htpos : ∀ i, 0 < t i) (ht : StrictMono t)
    (hq : Monotone q) (B : Set ℝ) (hB : MeasurableSet B) :
    yuleHoldingLaw lam {ω | yuleTerminalValue lam ω ∈ B ∧ ∀ i,
      yuleTerminalValue lam ω * (Real.exp (lam * RealWalk.partialSum ω (q i)) - 1) ≤ t i ∧
      t i < yuleTerminalValue lam ω *
        (Real.exp (lam * RealWalk.partialSum ω (q i + 1)) - 1)} =
      expMeasure 1 B * ∏ i : Fin k,
        poissonMeasure (t i - (if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩)).toNNReal
          {q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)} := by
  have hA := measurableSet_arrivalCylinder t q
  have hS : Measurable (fun z : ℕ → ℝ => RealWalk.partialSum z) :=
    Measurable.of_eval RealWalk.measurable_partialSum
  have h : (yuleHoldingLaw lam).map
      (fun ω => (yuleTerminalValue lam ω, transformedBirth lam ω)) (B ×ˢ arrivalCylinder t q) =
        expMeasure 1 B * iidExp ((fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t q) := by
    rw [terminal_birth_map lam hlam, Measure.prod_prod, Measure.map_apply hS hA]
  rw [Measure.map_apply
    ((measurable_yuleTerminalValue lam).prodMk (measurable_transformedBirth lam)) (hB.prod hA),
    exp_arrivalCylinder t q htpos ht hq] at h
  exact h

end BGW.RandomGrowth.KendallConditionalPoisson
