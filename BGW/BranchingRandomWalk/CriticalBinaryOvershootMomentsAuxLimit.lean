/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A Laplace lower-envelope bound

The elementary slope functions `t⁻¹ * (1 - exp (-t * m))` recover a nonnegative moment by
Fatou's lemma.  The declarations are private to this module.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

private theorem binaryLaplace_exp_integrable {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] (m : α → ℝ) (hm : AEMeasurable m P)
    (hm0 : ∀ a, 0 ≤ m a) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun a => Real.exp (-t * m a)) P := by
  apply Integrable.of_bound ((Real.measurable_exp.comp_aemeasurable
    (AEMeasurable.mul aemeasurable_const hm)).aestronglyMeasurable) 1
  filter_upwards with a
  change ‖Real.exp (-t * m a)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hm0 a)

private theorem binaryLaplace_moment_slope_tendsto (m : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (1 - Real.exp (-m / ((n : ℝ) + 1)))) atTop (𝓝 m) := by
  have ht : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]
      positivity⟩
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    change Tendsto ((fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => (n : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp hn
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * m)) (-m) 0 := by
    convert (Real.hasDerivAt_exp (-(0 : ℝ) * m)).comp 0
      ((hasDerivAt_id (0 : ℝ)).neg.mul_const m) using 1 <;>
      simp [Function.comp_def, neg_mul]
  have hs := hd.tendsto_slope_zero.comp ht
  have hs' := hs.neg
  convert hs' using 1
  · ext n
    dsimp [Function.comp_def]
    rw [zero_add]
    field_simp
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  · simp

private theorem binaryNonneg_lintegral_ofReal_le_of_laplace_bound
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {m : α → ℝ} (hm : AEMeasurable m P) (hm0 : ∀ a, 0 ≤ m a) {D : ℝ}
    (hbound : ∀ t : ℝ, 0 < t →
      1 - (∫ a, Real.exp (-t * m a) ∂P) ≤ t * D) :
    (∫⁻ a, ENNReal.ofReal (m a) ∂P) ≤ ENNReal.ofReal D := by
  let g : ℕ → α → ℝ := fun n a => ((n : ℝ) + 1) *
    (1 - Real.exp (-m a / ((n : ℝ) + 1)))
  have hgm (n : ℕ) : AEMeasurable (g n) P := by
    apply AEMeasurable.const_mul
    apply AEMeasurable.sub aemeasurable_const
    exact Real.measurable_exp.comp_aemeasurable ((hm.neg).div_const _)
  have hgint (n : ℕ) : Integrable (g n) P := by
    apply Integrable.const_mul
    apply Integrable.sub (integrable_const 1)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      binaryLaplace_exp_integrable m hm hm0 (t := ((n : ℝ) + 1)⁻¹) (by positivity)
  have hg0 (n : ℕ) (a : α) : 0 ≤ g n a := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hm0 a)) (by positivity)
  have hg_le (n : ℕ) : (∫ a, g n a ∂P) ≤ D := by
    have h := hbound (((n : ℝ) + 1)⁻¹) (by positivity)
    have hint : (∫ a, 1 - Real.exp (-m a / ((n : ℝ) + 1)) ∂P) =
        1 - ∫ a, Real.exp (-((n : ℝ) + 1)⁻¹ * m a) ∂P := by
      have hi : Integrable (fun a => Real.exp (-m a / ((n : ℝ) + 1))) P := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
          binaryLaplace_exp_integrable m hm hm0 (t := ((n : ℝ) + 1)⁻¹) (by positivity)
      have hInt1 : (∫ _a : α, (1 : ℝ) ∂P) = 1 := by simp
      rw [integral_sub (integrable_const 1) hi, hInt1]
      congr 1
      apply integral_congr_ae
      filter_upwards with a
      congr 2
      field_simp
    have heq : (∫ a, g n a ∂P) = ((n : ℝ) + 1) *
        (1 - ∫ a, Real.exp (-((n : ℝ) + 1)⁻¹ * m a) ∂P) := by
      dsimp only [g]
      rw [integral_const_mul, hint]
    rw [heq]
    have hn : 0 < (n : ℝ) + 1 := by positivity
    calc
      ((n : ℝ) + 1) * (1 - ∫ a, Real.exp (-((n : ℝ) + 1)⁻¹ * m a) ∂P) ≤
          ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * D) :=
        mul_le_mul_of_nonneg_left h hn.le
      _ = D := by field_simp
  calc
    (∫⁻ a, ENNReal.ofReal (m a) ∂P) =
        ∫⁻ a, liminf (fun n => ENNReal.ofReal (g n a)) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards with a
      rw [(ENNReal.tendsto_ofReal (binaryLaplace_moment_slope_tendsto (m a))).liminf_eq]
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (g n a) ∂P) atTop :=
      lintegral_liminf_le' fun n => (hgm n).ennreal_ofReal
    _ ≤ ENNReal.ofReal D := by
      apply liminf_le_of_frequently_le'
      exact Frequently.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hgint n)
          (Eventually.of_forall (hg0 n))]
        exact ENNReal.ofReal_le_ofReal (hg_le n)

private theorem binaryConditional_one_sub_ratio_le_of_pointwise
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    (H : Set α) {v : α → ℝ} (hv : Measurable v) (hv0 : ∀ a, 0 ≤ v a)
    (hv1 : ∀ a, v a ≤ 1) {w : α → ℝ≥0∞} {t : ℝ} (ht : 0 < t)
    (hH0 : P H ≠ 0) {C : ℝ≥0∞} (hC : C < ⊤)
    (hmoment : (∫⁻ a in H, w a ∂P) / P H ≤ C)
    (hvw : ∀ a, ENNReal.ofReal (1 - v a) ≤ ENNReal.ofReal t * w a) :
    1 - (∫⁻ a in H, ENNReal.ofReal (v a) ∂P).toReal / (P H).toReal ≤
      t * C.toReal := by
  let μ := P.restrict H
  let N := ∫⁻ a, ENNReal.ofReal (v a) ∂μ
  let W := ∫⁻ a, w a ∂μ
  let D := ∫⁻ a, ENNReal.ofReal (1 - v a) ∂μ
  have hH : μ Set.univ = P H := by simp [μ]
  have hNle : N ≤ P H := by
    calc
      N ≤ ∫⁻ _a, (1 : ℝ≥0∞) ∂μ :=
        lintegral_mono fun a => by simp [ENNReal.ofReal_le_one, hv1 a]
      _ = P H := by simp [hH]
  have hNfin : N ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top P H) hNle
  have hWle : W / P H ≤ C := hmoment
  have hWfin : W ≠ ⊤ := by
    have hW : W ≤ C * P H := calc
      W = W / P H * P H := (ENNReal.div_mul_cancel hH0 (measure_ne_top P H)).symm
      _ ≤ C * P H := mul_le_mul_of_nonneg_right hWle (by positivity)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC.ne (measure_ne_top P H)) hW
  have hDle : D ≤ ENNReal.ofReal t * W := by
    calc
      D ≤ ∫⁻ a, ENNReal.ofReal t * w a ∂μ := lintegral_mono fun a => hvw a
      _ = ENNReal.ofReal t * W := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hDfin : D ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin) hDle
  have hdiff : D = P H - N := by
    calc
      D = ∫⁻ a, (1 - ENNReal.ofReal (v a)) ∂μ := by
        apply lintegral_congr
        intro a
        rw [ENNReal.ofReal_sub 1 (hv0 a), ENNReal.ofReal_one]
      _ = μ Set.univ - N := by
        rw [lintegral_sub (f := fun _a => (1 : ℝ≥0∞))
          (g := fun a => ENNReal.ofReal (v a))
          (ENNReal.measurable_ofReal.comp hv) hNfin]
        · simp
          rfl
        · exact Eventually.of_forall fun a => by
            simpa [ENNReal.ofReal_le_one] using hv1 a
      _ = P H - N := by rw [hH]
  have hHreal : 0 < (P H).toReal :=
    ENNReal.toReal_pos hH0 (measure_ne_top P H)
  have hid : 1 - N.toReal / (P H).toReal = D.toReal / (P H).toReal := by
    rw [hdiff, ENNReal.toReal_sub_of_le hNle (measure_ne_top P H)]
    field_simp
  change 1 - N.toReal / (P H).toReal ≤ t * C.toReal
  rw [hid]
  have hDreal : D.toReal ≤ t * W.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin) hDle
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] using h
  have hCreal : W.toReal / (P H).toReal ≤ C.toReal := by
    have h := ENNReal.toReal_mono hC.ne hWle
    simpa [ENNReal.toReal_div] using h
  calc
    D.toReal / (P H).toReal ≤ (t * W.toReal) / (P H).toReal :=
      div_le_div_of_nonneg_right hDreal hHreal.le
    _ = t * (W.toReal / (P H).toReal) := by ring
    _ ≤ t * C.toReal := mul_le_mul_of_nonneg_left hCreal ht.le

private theorem binaryKernel_aemeasurable_compact_integral
    {α : Type*} [MeasurableSpace α] {P : Measure α} {ν : α → Measure ℝ}
    (hν : Measurable ν) {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ y, 0 ≤ f y)
    (hlf : ∀ᵐ a ∂P, IsLocallyFiniteMeasure (ν a)) :
    AEMeasurable (fun a => ∫ y, f y ∂ν a) P := by
  let F : α → ℝ≥0∞ := fun a => ∫⁻ y, ENNReal.ofReal (f y) ∂ν a
  have hF : Measurable fun a => (F a).toReal :=
    ((Measure.measurable_lintegral
      (ENNReal.measurable_ofReal.comp hf.measurable)).comp hν).ennreal_toReal
  apply hF.aemeasurable.congr
  filter_upwards [hlf] with a ha
  let _ : IsLocallyFiniteMeasure (ν a) := ha
  have hi := hf.integrable_of_hasCompactSupport (μ := ν a) hfc
  dsimp [F]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0)]
  exact ENNReal.toReal_ofReal (integral_nonneg hf0)

private def binaryUnitRampCutoff (n : ℕ) (z : ℝ) : ℝ :=
  max 0 (min (z + 1) (min 1 ((n : ℝ) + 1 - z)))

private theorem binaryUnitRampCutoff_nonneg (n : ℕ) (z : ℝ) : 0 ≤ binaryUnitRampCutoff n z :=
  le_max_left _ _

private theorem binaryUnitRampCutoff_le_one (n : ℕ) (z : ℝ) : binaryUnitRampCutoff n z ≤ 1 := by
  apply max_le zero_le_one
  exact (min_le_right _ _).trans (min_le_left _ _)

private theorem binaryUnitRampCutoff_continuous (n : ℕ) : Continuous (binaryUnitRampCutoff n) := by
  unfold binaryUnitRampCutoff
  fun_prop

private theorem binaryUnitRampCutoff_compactSupport (n : ℕ) : HasCompactSupport (binaryUnitRampCutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := (n : ℝ) + 1))
  intro z hz
  have hzpos : 0 < binaryUnitRampCutoff n z :=
    lt_of_le_of_ne (binaryUnitRampCutoff_nonneg n z) (Ne.symm hz)
  have hp : 0 < min (z + 1) (min 1 ((n : ℝ) + 1 - z)) := by
    by_contra! hn
    have heq : binaryUnitRampCutoff n z = 0 := max_eq_left hn
    rw [heq] at hzpos
    exact (lt_irrefl 0 hzpos)
  constructor
  · have h := lt_of_lt_of_le hp (min_le_left _ _)
    linarith
  · have h := (lt_of_lt_of_le hp (min_le_right _ _)).trans_le (min_le_right _ _)
    linarith

private theorem binaryUnitRampCutoff_mono {n m : ℕ} (hnm : n ≤ m) (z : ℝ) :
    binaryUnitRampCutoff n z ≤ binaryUnitRampCutoff m z := by
  unfold binaryUnitRampCutoff
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  gcongr

private def binaryUnitRampExponentialCutoff (a : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  binaryUnitRampCutoff n z * Real.exp (a * z)

private theorem binaryUnitRampExponentialCutoff_nonneg (a : ℝ) (n : ℕ) (z : ℝ) :
    0 ≤ binaryUnitRampExponentialCutoff a n z :=
  mul_nonneg (binaryUnitRampCutoff_nonneg n z) (Real.exp_nonneg _)

private theorem binaryUnitRampExponentialCutoff_continuous (a : ℝ) (n : ℕ) :
    Continuous (binaryUnitRampExponentialCutoff a n) := by
  exact (binaryUnitRampCutoff_continuous n).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem binaryUnitRampExponentialCutoff_compactSupport (a : ℝ) (n : ℕ) :
    HasCompactSupport (binaryUnitRampExponentialCutoff a n) :=
by
  unfold binaryUnitRampExponentialCutoff
  exact (binaryUnitRampCutoff_compactSupport n).mul_right

private theorem binaryUnitRampExponentialCutoff_mono {a : ℝ} {n m : ℕ}
    (hnm : n ≤ m) (z : ℝ) :
    binaryUnitRampExponentialCutoff a n z ≤ binaryUnitRampExponentialCutoff a m z :=
  mul_le_mul_of_nonneg_right (binaryUnitRampCutoff_mono hnm z) (Real.exp_nonneg _)

private theorem binaryUnitRampExponentialCutoff_le_exp {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (n : ℕ) (z : ℝ) :
    binaryUnitRampExponentialCutoff a n z ≤
      Real.exp (|a| + b) * Real.exp (b * z) := by
  have hb : 0 ≤ b := ha.trans hab
  by_cases hz : 0 ≤ z
  · calc
      binaryUnitRampExponentialCutoff a n z ≤ Real.exp (a * z) :=
        (mul_le_mul_of_nonneg_right (binaryUnitRampCutoff_le_one n z)
          (Real.exp_nonneg _)).trans_eq (one_mul _)
      _ ≤ Real.exp (b * z) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hz)
      _ ≤ Real.exp (|a| + b) * Real.exp (b * z) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp (add_nonneg (abs_nonneg a) hb))
  · by_cases hz' : z < -1
    · have hmin : min (z + 1) (min 1 ((n : ℝ) + 1 - z)) ≤ 0 :=
        (min_le_left _ _).trans (by linarith)
      have hc : binaryUnitRampCutoff n z = 0 := max_eq_left hmin
      rw [binaryUnitRampExponentialCutoff, hc, zero_mul]
      positivity
    · have hz1 : -1 ≤ z := le_of_not_gt hz'
      have hexp : a * z ≤ |a| + b * (1 + z) := by
        have habs : a * z ≤ |a| :=
          (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hz)).trans (abs_nonneg a)
        nlinarith [abs_nonneg a]
      calc
        binaryUnitRampExponentialCutoff a n z ≤ Real.exp (a * z) :=
          (mul_le_mul_of_nonneg_right (binaryUnitRampCutoff_le_one n z)
            (Real.exp_nonneg _)).trans_eq (one_mul _)
        _ ≤ Real.exp (|a| + b) * Real.exp (b * z) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          convert hexp using 1
          ring

private theorem binaryUnitRampExponentialCutoff_tendsto {a : ℝ} (z : ℝ) (hz : 0 < z) :
    ∀ᶠ m : ℕ in atTop, binaryUnitRampExponentialCutoff a m z = Real.exp (a * z) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil z)] with m hm
  have hmz : z ≤ (m : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hm)
  have hpos : 1 ≤ (m : ℝ) + 1 - z := by linarith
  have hleft : 1 ≤ z + 1 := by linarith
  unfold binaryUnitRampExponentialCutoff binaryUnitRampCutoff
  rw [min_eq_left hpos, min_eq_right hleft, max_eq_right zero_le_one, one_mul]

end BGW.BranchingRandomWalk
