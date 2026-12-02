/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.Probability.ExponentialSums
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Spine-independent Biggins--Kyprianou calculations

Normalized positions, finite exponential moments and the transport of the stopped renewal
function for the critical binary derivative martingale. All declarations are private to this
proof layer.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- BK's normalized generation sum after the displacement normalization `S = -ρ V`. -/
private def criticalBinaryDerivativeNormalizedSum (ρ : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ :=
  ∑ u ∈ generation (tree ω) n,
    (-ρ * position 0 ω u) * Real.exp (-(-ρ * position 0 ω u))

/-- BK's normalized derivative sum is `ρ` times the derivative sum in the original positions. -/
private theorem criticalBinaryDerivativeNormalizedSum_eq (ρ : ℝ) (n : ℕ) (ω : ReproductionField) :
    criticalBinaryDerivativeNormalizedSum ρ n ω =
      ρ * (-(∑ u ∈ generation (tree ω) n,
        position 0 ω u * Real.exp (ρ * position 0 ω u))) := by
  unfold criticalBinaryDerivativeNormalizedSum
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [neg_mul, neg_neg]
  ring

/-- The first BK litter variable: the positive normalized displacement times its weight. -/
private def criticalBinaryDerivativeX1 (ρ : ℝ) (r : Reproduction) : ℝ :=
  ∑ i : Fin r.1,
    if 0 < -ρ * r.2 i then (-ρ * r.2 i) * Real.exp (ρ * r.2 i) else 0

/-- The second BK litter variable: the total normalized offspring weight. -/
private def criticalBinaryDerivativeX2 (ρ : ℝ) (r : Reproduction) : ℝ :=
  ∑ i : Fin r.1, Real.exp (ρ * r.2 i)

/-- A finite extension of BK's slowly varying function `log log log`. -/
private def criticalBinaryDerivativePhi (x : ℝ) : ℝ :=
  if Real.exp (Real.exp 1) ≤ x then Real.log (Real.log (Real.log x)) else 0

/-- The weight `L₁` in Theorem 5.2, with the same bounded-range extension as `criticalBinaryDerivativePhi`. -/
private def criticalBinaryDerivativeL1 (x : ℝ) : ℝ := Real.log x * criticalBinaryDerivativePhi x

/-- The weight `L₂` in Theorem 5.2, with the same bounded-range extension as `criticalBinaryDerivativePhi`. -/
private def criticalBinaryDerivativeL2 (x : ℝ) : ℝ := Real.log x ^ 2 * criticalBinaryDerivativePhi x

private theorem criticalBinaryDerivative_measurable_activeSum {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun r : Reproduction => ∑ i : Fin r.1, g (r.2 i)) := by
  have hd (i : ℕ) : Measurable (fun r : Reproduction => r.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hA (i : ℕ) : MeasurableSet {r : Reproduction | i < r.1} :=
    (MeasurableSet.of_discrete (s := {k : ℕ | i < k})).preimage measurable_fst
  have hm : Measurable (fun r : Reproduction => ∑' i : ℕ,
      {r : Reproduction | i < r.1}.indicator (fun r => g (r.2 i)) r) :=
    Measurable.tsum fun i => ((hg.comp (hd i)).indicator (hA i))
  have heq : (fun r : Reproduction => ∑ i : Fin r.1, g (r.2 i)) = fun r => ∑' i : ℕ,
      {r : Reproduction | i < r.1}.indicator (fun r => g (r.2 i)) r := by
    funext r
    rw [tsum_eq_sum (s := Finset.range r.1)]
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator, i.isLt]
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      simp [Set.indicator, Nat.not_lt.mpr hb]
  rw [heq]
  exact hm

private theorem criticalBinaryDerivative_measurable_X1 (ρ : ℝ) :
    Measurable (criticalBinaryDerivativeX1 ρ) := by
  exact criticalBinaryDerivative_measurable_activeSum (Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
    ((measurable_const.mul measurable_id).mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id))) measurable_const)

private theorem criticalBinaryDerivative_measurable_X2 (ρ : ℝ) :
    Measurable (criticalBinaryDerivativeX2 ρ) := by
  exact criticalBinaryDerivative_measurable_activeSum (Real.measurable_exp.comp
    (measurable_const.mul measurable_id))

private theorem criticalBinaryDerivative_measurable_L2 : Measurable criticalBinaryDerivativeL2 := by
  exact (Real.measurable_log.pow_const 2).mul
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const)

private theorem criticalBinaryDerivative_term_nonneg (ρ x : ℝ) :
    0 ≤ (if 0 < -ρ * x then (-ρ * x) * Real.exp (ρ * x) else 0) := by
  split_ifs with hx
  · exact mul_nonneg hx.le (Real.exp_nonneg _)
  · exact le_rfl

private theorem criticalBinaryDerivative_term_le_one {ρ x : ℝ} :
    (if 0 < -ρ * x then (-ρ * x) * Real.exp (ρ * x) else 0) ≤ 1 := by
  split_ifs with hx
  · rw [show ρ * x = -(-ρ * x) by ring]
    have hx' : -ρ * x ≤ Real.exp (-ρ * x) := by
      linarith [Real.add_one_le_exp (-ρ * x)]
    calc
      -ρ * x * Real.exp (-(-ρ * x)) ≤
          Real.exp (-ρ * x) * Real.exp (-(-ρ * x)) :=
        mul_le_mul_of_nonneg_right hx' (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  · exact zero_le_one

private theorem criticalBinaryDerivativeX1_bounds {ρ : ℝ} (r : Reproduction)
    (hr : r.1 = 2) : 0 ≤ criticalBinaryDerivativeX1 ρ r ∧ criticalBinaryDerivativeX1 ρ r ≤ 2 := by
  rw [criticalBinaryDerivativeX1, hr, Fin.sum_univ_two]
  exact ⟨add_nonneg (criticalBinaryDerivative_term_nonneg _ _) (criticalBinaryDerivative_term_nonneg _ _),
    (add_le_add (criticalBinaryDerivative_term_le_one (ρ := ρ) (x := r.2 0))
      (criticalBinaryDerivative_term_le_one (ρ := ρ) (x := r.2 1))).trans_eq (by norm_num)⟩

private theorem criticalBinaryDerivative_cutoff_gt_two : 2 < Real.exp (Real.exp 1) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : 1 + Real.exp 1 ≤ Real.exp (Real.exp 1) := by
    linarith [Real.add_one_le_exp (Real.exp 1)]
  linarith

private theorem criticalBinaryDerivativeX1_weighted_eq_zero {ρ : ℝ}
    (r : Reproduction) (hr : r.1 = 2) :
    criticalBinaryDerivativeX1 ρ r * criticalBinaryDerivativeL1 (criticalBinaryDerivativeX1 ρ r) = 0 := by
  have h := criticalBinaryDerivativeX1_bounds (ρ := ρ) r hr
  have hcut : ¬Real.exp (Real.exp 1) ≤ criticalBinaryDerivativeX1 ρ r :=
    not_le.mpr (h.2.trans_lt criticalBinaryDerivative_cutoff_gt_two)
  simp [criticalBinaryDerivativeL1, criticalBinaryDerivativePhi, hcut]

private theorem criticalBinaryDerivativeX2_nonneg (ρ : ℝ) (r : Reproduction) :
    0 ≤ criticalBinaryDerivativeX2 ρ r := by
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private theorem criticalBinaryDerivative_log_lower {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    Real.exp 1 ≤ Real.log x := by
  have hx0 : 0 < x := by
    have := Real.exp_pos (Real.exp 1)
    linarith
  exact (Real.le_log_iff_exp_le hx0).2 hx

private theorem criticalBinaryDerivativePhi_nonneg {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    0 ≤ criticalBinaryDerivativePhi x := by
  simp only [criticalBinaryDerivativePhi, hx, ↓reduceIte]
  have hxe := criticalBinaryDerivative_log_lower hx
  have he : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  apply Real.log_nonneg
  exact (Real.le_log_iff_exp_le (by linarith : 0 < Real.log x)).2 hxe

private theorem criticalBinaryDerivativePhi_le_log {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    criticalBinaryDerivativePhi x ≤ Real.log x := by
  simp only [criticalBinaryDerivativePhi, hx, ↓reduceIte]
  have hxe := criticalBinaryDerivative_log_lower hx
  have he : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hloglog : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  calc
    Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) - 1 :=
      Real.log_le_sub_one_of_pos hloglog
    _ ≤ Real.log (Real.log x) := by linarith
    _ ≤ Real.log x - 1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)
    _ ≤ Real.log x := by linarith

private theorem criticalBinaryDerivative_log_cube_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ^ 3 ≤ 27 * x := by
  by_cases hx1 : 1 ≤ x
  · have hlog := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 3)
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hcube := pow_le_pow_left₀ hlog0 hlog 3
    have hrpow : (x ^ (1 / 3 : ℝ) / (1 / 3 : ℝ)) ^ 3 = 27 * x := by
      rw [div_pow]
      have hpow : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      rw [hpow]
      norm_num [div_eq_mul_inv]
      ring
    rwa [hrpow] at hcube
  · by_cases hx0 : x = 0
    · simp [hx0]
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hlog : Real.log x < 0 := Real.log_neg hxpos (by linarith)
      have := mul_nonneg hx (by norm_num : (0 : ℝ) ≤ 27)
      nlinarith [sq_nonneg (Real.log x)]

private theorem criticalBinaryDerivative_weighted_X2_le (ρ : ℝ) (r : Reproduction) :
    criticalBinaryDerivativeX2 ρ r * criticalBinaryDerivativeL2 (criticalBinaryDerivativeX2 ρ r) ≤
      27 * (criticalBinaryDerivativeX2 ρ r) ^ 2 := by
  by_cases hx : Real.exp (Real.exp 1) ≤ criticalBinaryDerivativeX2 ρ r
  · have hlog : 0 ≤ Real.log (criticalBinaryDerivativeX2 ρ r) := by
      apply Real.log_nonneg
      have hc := criticalBinaryDerivative_cutoff_gt_two
      linarith
    have hphi := criticalBinaryDerivativePhi_le_log hx
    have hphi0 := criticalBinaryDerivativePhi_nonneg hx
    rw [criticalBinaryDerivativeL2]
    calc
      criticalBinaryDerivativeX2 ρ r * (Real.log (criticalBinaryDerivativeX2 ρ r) ^ 2 *
          criticalBinaryDerivativePhi (criticalBinaryDerivativeX2 ρ r)) ≤
          criticalBinaryDerivativeX2 ρ r * (Real.log (criticalBinaryDerivativeX2 ρ r) ^ 2 *
            Real.log (criticalBinaryDerivativeX2 ρ r)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hphi (sq_nonneg _)) (criticalBinaryDerivativeX2_nonneg ρ r)
      _ = criticalBinaryDerivativeX2 ρ r * Real.log (criticalBinaryDerivativeX2 ρ r) ^ 3 := by ring
      _ ≤ criticalBinaryDerivativeX2 ρ r * (27 * criticalBinaryDerivativeX2 ρ r) :=
        mul_le_mul_of_nonneg_left
          (criticalBinaryDerivative_log_cube_le (criticalBinaryDerivativeX2_nonneg ρ r)) (criticalBinaryDerivativeX2_nonneg ρ r)
      _ = 27 * (criticalBinaryDerivativeX2 ρ r) ^ 2 := by ring
  · simp [criticalBinaryDerivativeL2, criticalBinaryDerivativePhi, hx, sq_nonneg]

private theorem criticalBinaryDerivative_weighted_X2_nonneg (ρ : ℝ) (r : Reproduction) :
    0 ≤ criticalBinaryDerivativeX2 ρ r * criticalBinaryDerivativeL2 (criticalBinaryDerivativeX2 ρ r) := by
  by_cases hx : Real.exp (Real.exp 1) ≤ criticalBinaryDerivativeX2 ρ r
  · exact mul_nonneg (criticalBinaryDerivativeX2_nonneg ρ r)
      (mul_nonneg (sq_nonneg _) (criticalBinaryDerivativePhi_nonneg hx))
  · simp [criticalBinaryDerivativeL2, criticalBinaryDerivativePhi, hx]

private theorem criticalBinaryDerivative_integrable_doubleExp (c a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|))) := by
  have hGamma : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity) using 1
    ext x
    simp [Real.rpow_natCast]
  have hGamma0 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi (a * 0)) := by
    simpa using hGamma
  have hScaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x ^ n) 0 ha).mpr hGamma0
  have hIoi : IntegrableOn (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|)))
      (Set.Ioi 0) := by
    have hconst : IntegrableOn (fun x : ℝ => (c / a ^ n) *
        (Real.exp (-(a * x)) * (a * x) ^ n)) (Set.Ioi 0) :=
      hScaled.const_mul (c / a ^ n)
    refine hconst.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
    field_simp [ha.ne', pow_ne_zero n ha.ne']
    ring
  have hIic : IntegrableOn (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|)))
      (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    have hneg : IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ n *
        (x ^ n * (c * Real.exp (-a * |x|)))) (Set.Ici 0) :=
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi).const_mul ((-1 : ℝ) ^ n)
    refine hneg.congr_fun (fun x _ => ?_) measurableSet_Ici
    rw [neg_pow]
    ring
  rw [← Measure.restrict_univ (μ := volume), ← Set.Iic_union_Ioi]
  exact integrableOn_union.mpr ⟨hIic, hIoi⟩

private theorem criticalBinaryDerivative_doubleExp_memLp (c a : ℝ) (hc : 0 ≤ c) (ha : 0 < a) :
    MemLp id 2 (volume.withDensity
      fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le), id_eq, smul_eq_mul]
  convert criticalBinaryDerivative_integrable_doubleExp c a ha 2 using 1
  ext x
  ring

private theorem criticalBinaryDerivative_squareMoment_lt_top (L : Measure Reproduction)
    [IsProbabilityMeasure L] (ρ : ℝ) (hint : exponentialIntensity L ρ = 1)
    (hmem : MemLp id 2 (tiltedStepLaw L ρ)) :
    (∫⁻ r, ∑ i : Fin r.1, ENNReal.ofReal
      ((ρ * r.2 i) ^ 2 * Real.exp (ρ * r.2 i)) ∂L) < ⊤ := by
  let _ : IsProbabilityMeasure (tiltedStepLaw L ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one L hint
  have hfinite : (∫⁻ y, ENNReal.ofReal (id y ^ 2) ∂tiltedStepLaw L ρ) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun y => sq_nonneg y)).2 hmem.integrable_sq
  have htrans := lintegral_tiltedStepLaw L ρ
    (g := fun y => ENNReal.ofReal (y ^ 2)) (by fun_prop)
  rw [hint, inv_one, one_mul] at htrans
  have hterm (y : ℝ) : ENNReal.ofReal ((ρ * y) ^ 2 * Real.exp (ρ * y)) =
      ENNReal.ofReal (ρ ^ 2) *
        (ENNReal.ofReal (Real.exp (ρ * y)) * ENNReal.ofReal (y ^ 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg ρ)]
    congr 1
    ring
  have heq : (∫⁻ r, ∑ i : Fin r.1, ENNReal.ofReal
      ((ρ * r.2 i) ^ 2 * Real.exp (ρ * r.2 i)) ∂L) =
      ENNReal.ofReal (ρ ^ 2) * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂tiltedStepLaw L ρ := by
    calc
      _ = ∫⁻ r, ENNReal.ofReal (ρ ^ 2) * ∑ i : Fin r.1,
          (ENNReal.ofReal (Real.exp (ρ * r.2 i)) * ENNReal.ofReal (r.2 i ^ 2)) ∂L := by
        apply lintegral_congr
        intro r
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact hterm (r.2 i)
      _ = ENNReal.ofReal (ρ ^ 2) * ∫⁻ r, ∑ i : Fin r.1,
          (ENNReal.ofReal (Real.exp (ρ * r.2 i)) * ENNReal.ofReal (r.2 i ^ 2)) ∂L := by
        exact lintegral_const_mul _ (measurable_activeSum
          (g := fun y => ENNReal.ofReal (Real.exp (ρ * y)) * ENNReal.ofReal (y ^ 2))
          (by fun_prop))
      _ = _ := by rw [← htrans]
  rw [heq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr hfinite)

private theorem criticalBinaryDerivative_integrable_X2_sq (L : Measure Reproduction)
    [IsProbabilityMeasure L] (ρ : ℝ) (hbinary : ∀ᵐ r ∂L, r.1 = 2)
    (hint : exponentialIntensity L (2 * ρ) ≠ ⊤) :
    Integrable (fun r => (criticalBinaryDerivativeX2 ρ r) ^ 2) L := by
  have hsquare (r : Reproduction) (hr : r.1 = 2) : (criticalBinaryDerivativeX2 ρ r) ^ 2 ≤
      2 * ∑ i : Fin r.1, Real.exp ((2 * ρ) * r.2 i) := by
    calc
      (criticalBinaryDerivativeX2 ρ r) ^ 2 ≤ (r.1 : ℝ) * ∑ i : Fin r.1, Real.exp (ρ * r.2 i) ^ 2 := by
        unfold criticalBinaryDerivativeX2
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun i : Fin r.1 => Real.exp (ρ * r.2 i)))
      _ = 2 * ∑ i : Fin r.1, Real.exp (ρ * r.2 i) ^ 2 := by
        rw [hr]
        norm_num
      _ = _ := by
        apply congrArg (2 * ·)
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Real.exp_nsmul]
        congr 1
        ring
  have hsum : Integrable (fun r : Reproduction =>
      ∑ i : Fin r.1, Real.exp ((2 * ρ) * r.2 i)) L := by
    have hm : Measurable (fun r : Reproduction =>
        ∑ i : Fin r.1, Real.exp ((2 * ρ) * r.2 i)) :=
      criticalBinaryDerivative_measurable_activeSum (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun r => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)).mp
    have heq : (∫⁻ r, ENNReal.ofReal (∑ i : Fin r.1,
        Real.exp ((2 * ρ) * r.2 i)) ∂L) = exponentialIntensity L (2 * ρ) := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le]
      rw [← lintegral_intensity L
        (g := fun y => ENNReal.ofReal (Real.exp ((2 * ρ) * y))) (by fun_prop)]
      rfl
    rwa [heq]
  refine (hsum.const_mul 2).mono'
    ((criticalBinaryDerivative_measurable_X2 ρ).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hbinary] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hsquare r hr

private theorem criticalBinaryDerivative_integrable_X1_weighted (L : Measure Reproduction)
    (ρ : ℝ) (hbinary : ∀ᵐ r ∂L, r.1 = 2) :
    Integrable (fun r => criticalBinaryDerivativeX1 ρ r * criticalBinaryDerivativeL1 (criticalBinaryDerivativeX1 ρ r)) L := by
  apply (integrable_zero Reproduction ℝ L).congr
  filter_upwards [hbinary] with r hr
  exact (criticalBinaryDerivativeX1_weighted_eq_zero r hr).symm

private theorem criticalBinaryDerivative_integrable_X2_weighted (L : Measure Reproduction)
    [IsProbabilityMeasure L] (ρ : ℝ) (hbinary : ∀ᵐ r ∂L, r.1 = 2)
    (hint : exponentialIntensity L (2 * ρ) ≠ ⊤) :
    Integrable (fun r => criticalBinaryDerivativeX2 ρ r * criticalBinaryDerivativeL2 (criticalBinaryDerivativeX2 ρ r)) L := by
  have hs := criticalBinaryDerivative_integrable_X2_sq L ρ hbinary hint
  have hm : AEStronglyMeasurable
      (fun r => criticalBinaryDerivativeX2 ρ r * criticalBinaryDerivativeL2 (criticalBinaryDerivativeX2 ρ r)) L :=
    ((criticalBinaryDerivative_measurable_X2 ρ).mul
      (criticalBinaryDerivative_measurable_L2.comp (criticalBinaryDerivative_measurable_X2 ρ))).aestronglyMeasurable
  refine (hs.const_mul 27).mono' hm ?_
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (criticalBinaryDerivative_weighted_X2_nonneg ρ r)]
  exact criticalBinaryDerivative_weighted_X2_le ρ r

private def criticalBinaryDerivativeRecordEvent (j : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  {ξ | -x ≤ walkPositions 0 ξ j ∧
    ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i}

private theorem criticalBinaryDerivative_measurableSet_recordEvent (j : ℕ) (x : ℝ) :
    MeasurableSet (criticalBinaryDerivativeRecordEvent j x) := by
  have hm : MeasurableSet (⋂ (i : ℕ), ⋂ (_ : i < j),
      {ξ : ℕ → ℝ | walkPositions 0 ξ j < walkPositions 0 ξ i}) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_walkPositions 0 j) (measurable_walkPositions 0 i)
  refine MeasurableSet.inter
    (measurableSet_le measurable_const (measurable_walkPositions 0 j)) ?_
  have heq : {ξ : ℕ → ℝ | ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} =
      ⋂ (i : ℕ), ⋂ (_ : i < j),
        {ξ : ℕ → ℝ | walkPositions 0 ξ j < walkPositions 0 ξ i} := by
    ext ξ
    simp
  change MeasurableSet ({ξ : ℕ → ℝ |
    ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} : Set (ℕ → ℝ))
  rw [heq]
  exact hm

private theorem criticalBinaryDerivative_walkPositions_mul (c : ℝ) (ξ : ℕ → ℝ) (j : ℕ) :
    walkPositions 0 (fun n => c * ξ n) j = c * walkPositions 0 ξ j := by
  simp [walkPositions, BGW.Probability.RealWalk.partialSum, Finset.mul_sum]

private theorem criticalBinaryDerivative_stoppedRenewal_map_mul (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) (x : ℝ) :
    stoppedRenewal (ν.map fun y => c * y) (c * x) = stoppedRenewal ν x := by
  let _ : IsProbabilityMeasure (ν.map fun y => c * y) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [stoppedRenewal_eq_tsum_descendingRecord, stoppedRenewal_eq_tsum_descendingRecord]
  congr 1
  funext j
  let T : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => c * ξ n
  have hT : Measurable T := Measurable.of_eval fun n => measurable_const.mul (measurable_pi_apply n)
  have hlaw : (Measure.infinitePi fun _ : ℕ => ν).map T =
      Measure.infinitePi fun _ : ℕ => ν.map (fun y => c * y) := by
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν)
      (f := fun _ (y : ℝ) => c * y) fun _ => measurable_const.mul measurable_id
  change (Measure.infinitePi fun _ : ℕ => ν.map (fun y => c * y))
    (criticalBinaryDerivativeRecordEvent j (c * x)) =
    (Measure.infinitePi fun _ : ℕ => ν) (criticalBinaryDerivativeRecordEvent j x)
  have hset : T ⁻¹' criticalBinaryDerivativeRecordEvent j (c * x) = criticalBinaryDerivativeRecordEvent j x := by
    ext ξ
    simp only [criticalBinaryDerivativeRecordEvent, Set.mem_preimage, Set.mem_ofPred_eq]
    simp_rw [show ∀ i, walkPositions 0 (T ξ) i = c * walkPositions 0 ξ i from
      fun i => criticalBinaryDerivative_walkPositions_mul c ξ i]
    have hcx : -(c * x) = c * (-x) := by ring
    rw [hcx, mul_le_mul_iff_of_pos_left hc]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun i hij => (mul_lt_mul_iff_of_pos_left hc).mp (h i hij)⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun i hij => (mul_lt_mul_iff_of_pos_left hc).mpr (h i hij)⟩
  rw [← hlaw, Measure.map_apply hT (criticalBinaryDerivative_measurableSet_recordEvent j (c * x)), hset]

private theorem criticalBinaryDerivative_lintegral_neg (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (-x) ∂volume) = ∫⁻ x, F x ∂volume := by
  nth_rewrite 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [lintegral_map hF measurable_neg]

private theorem criticalBinaryDerivative_doubleExp_map_neg (c a : ℝ) :
    (volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))).map Neg.neg =
      volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  calc
    (∫⁻ x, g x ∂(volume.withDensity
        fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))).map Neg.neg) =
        ∫⁻ x, g (-x) ∂volume.withDensity
          fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)) := by
      rw [lintegral_map hg measurable_neg]
    _ = ∫⁻ x, ENNReal.ofReal (c * Real.exp (-a * |x|)) * g x ∂volume := by
      rw [lintegral_withDensity_eq_lintegral_mul volume (by fun_prop)
        (show Measurable (fun x => g (-x)) from by fun_prop)]
      have h := criticalBinaryDerivative_lintegral_neg
        (fun x => ENNReal.ofReal (c * Real.exp (-a * |-x|)) * g x) (by fun_prop)
      simpa only [Function.comp_def, Pi.mul_apply, abs_neg, neg_neg] using h
    _ = ∫⁻ x, g x ∂volume.withDensity
        fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)) := by
      rw [lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) hg]
      rfl

private theorem criticalBinaryDerivative_stoppedRenewal_map_neg_mul (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν.map Neg.neg = ν) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    stoppedRenewal (ν.map fun y => -ρ * y) x = stoppedRenewal ν (x / ρ) := by
  have hmap : ν.map (fun y => -ρ * y) = ν.map (fun y => ρ * y) := by
    calc
      ν.map (fun y => -ρ * y) = (ν.map Neg.neg).map (fun y => ρ * y) := by
        rw [Measure.map_map (by fun_prop) measurable_neg]
        congr 1
        funext y
        simp only [Function.comp_apply]
        ring
      _ = _ := by rw [hν]
  have hscale := criticalBinaryDerivative_stoppedRenewal_map_mul ν hρ (x / ρ)
  have hx : ρ * (x / ρ) = x := by field_simp
  rw [hx] at hscale
  simpa only [hmap] using hscale

/-! ## Boundary normalization in BK coordinates -/

private theorem criticalBinaryDerivative_offspringMean :
    offspringMean (Measure.dirac (2 : ℕ)) = 2 := by
  simp [offspringMean]

private theorem criticalBinaryDerivative_offspringMean_gt :
    1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
  rw [criticalBinaryDerivative_offspringMean]
  norm_num

private theorem criticalBinaryDerivative_tiltIntensity :
    exponentialIntensity sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) = 1 := by
  simpa only [sharedShiftCriticalBinaryLaw, criticalBinaryDerivative_offspringMean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac (2 : ℕ))
      criticalBinaryDerivative_offspringMean_gt

private theorem criticalBinaryDerivative_stepDensity :
    let lam := sharedShiftCriticalRate 2
    tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) =
      volume.withDensity (fun y : ℝ => ENNReal.ofReal
        ((lam * 2 / (1 + lam)) * Real.exp (-((1 + lam) / 2) * |y|))) := by
  let lam := sharedShiftCriticalRate 2
  have h : tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) =
      volume.withDensity (fun y : ℝ => ENNReal.ofReal
        ((lam * 2 / (1 + lam)) * Real.exp (-(1 + lam) * |y| / 2))) := by
    simpa only [sharedShiftCriticalBinaryLaw, criticalBinaryDerivative_offspringMean,
      ENNReal.toReal_ofNat, lam] using
      tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ))
        criticalBinaryDerivative_offspringMean_gt
  dsimp only
  rw [h]
  congr 1
  funext y
  congr 2
  apply congrArg Real.exp
  change -(1 + lam) * |y| / 2 = -((1 + lam) / 2) * |y|
  ring

/-- The critical binary transform for the displacements `-V` has unit value and zero
derivative at the critical tilt, before rescaling the displacements to tilt one. -/
private theorem criticalBinaryDerivative_boundaryTransform :
    let ρ := sharedShiftCriticalTilt 2
    let m := fun t => (exponentialIntensity sharedShiftCriticalBinaryLaw t).toReal
    m ρ = 1 ∧ HasDerivAt m 0 ρ := by
  let ρ := sharedShiftCriticalTilt 2
  let lam := sharedShiftCriticalRate 2
  have hb : 1 < (2 : ℝ≥0∞).toReal := by norm_num
  have hlam : 0 < lam := sharedShiftCriticalRate_pos hb
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hleft : -lam < ρ := neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt hb
  have hright : ρ < 1 := sharedShiftCriticalTilt_lt_one hb
  have hbal : 1 - ρ = lam + ρ := by
    dsimp [ρ, lam]
    rw [sharedShiftCriticalTilt_eq]
    ring
  have hden : HasDerivAt (fun t => (1 - t) * (lam + t)) 0 ρ := by
    have hd := ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).mul
      ((hasDerivAt_const ρ lam).add (hasDerivAt_id ρ))
    simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_sub, zero_add, mul_one,
      neg_mul, one_mul, hbal, neg_add_cancel] at hd
    convert hd using 1
    funext t
    rfl
  constructor
  · simp [criticalBinaryDerivative_tiltIntensity]
  · have hpos : 0 < (1 - ρ) * (lam + ρ) := mul_pos (by linarith) (by linarith)
    have hd := (hasDerivAt_const ρ (2 * lam)).div hden hpos.ne'
    simp only [zero_mul, mul_zero, sub_self, zero_div] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hleft hright] with t ht
    have hqt : 0 ≤ lam / ((1 - t) * (lam + t)) :=
      (div_pos hlam (mul_pos (by linarith [ht.2]) (by linarith [ht.1]))).le
    have h := exponentialIntensity_sharedShiftLaw_exp (Measure.dirac (2 : ℕ))
      hlam ⟨ht.1, ht.2⟩
    rw [criticalBinaryDerivative_offspringMean] at h
    change exponentialIntensity sharedShiftCriticalBinaryLaw t = _ at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hqt]
    norm_num [mul_div_assoc]

/-- Tilting the normalized intensity by `exp (-z)` gives the image of the original tilted
walk's step law. The intensity map acts on displacements, preserving the original litter law. -/
private theorem criticalBinaryDerivative_normalizedIntensity_tilt (L : Measure Reproduction)
    [IsProbabilityMeasure L] {ρ : ℝ} (hmass : exponentialIntensity L ρ = 1) :
    ((intensity L).map fun y => -ρ * y).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-z))) =
      (tiltedStepLaw L ρ).map fun y => -ρ * y := by
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one L hmass, weightedIntensity]
  apply Measure.ext_of_lintegral
  intro g hg
  have hρ : Measurable (fun y : ℝ => -ρ * y) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    lintegral_map ((by fun_prop : Measurable fun z : ℝ =>
      ENNReal.ofReal (Real.exp (-z))).mul hg) hρ,
    lintegral_map hg hρ,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun y => g (-ρ * y)) from hg.comp hρ)]
  simp [Pi.mul_apply]

/-- Both identities of BK (5.1) follow from unit exponential intensity and the symmetry of
the tilted increment law. The centered integrand is integrable against the normalized tilt. -/
private theorem criticalBinaryDerivative_normalizedIntensity_boundary (L : Measure Reproduction)
    [IsProbabilityMeasure L] {ρ : ℝ} (hmass : exponentialIntensity L ρ = 1)
    (hsymm : (tiltedStepLaw L ρ).map Neg.neg = tiltedStepLaw L ρ)
    (hint : Integrable id (tiltedStepLaw L ρ)) :
    let μ := ((intensity L).map fun y => -ρ * y).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-z)))
    IsProbabilityMeasure μ ∧ Integrable id μ ∧ (∫ z, z ∂μ) = 0 := by
  let ν := tiltedStepLaw L ρ
  let T : ℝ → ℝ := fun y => -ρ * y
  have hT : Measurable T := by dsimp [T]; fun_prop
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one L hmass
  dsimp only
  rw [criticalBinaryDerivative_normalizedIntensity_tilt L hmass]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance, ?_, ?_⟩
  · exact (integrable_map_measure (by fun_prop) hT.aemeasurable).2 (hint.const_mul (-ρ))
  · change (∫ z, z ∂ν.map T) = 0
    have hneg : (∫ y, y ∂ν) = ∫ y, -y ∂ν := by
      calc
        (∫ y, y ∂ν) = ∫ y, y ∂ν.map Neg.neg :=
          congrArg (fun η : Measure ℝ => ∫ y, y ∂η) hsymm.symm
        _ = _ := integral_map measurable_neg.aemeasurable (by fun_prop)
    have hzero : (∫ y, y ∂ν) = 0 := by rw [integral_neg] at hneg; linarith
    rw [integral_map hT.aemeasurable (by fun_prop)]
    change (∫ y, -ρ * y ∂ν) = 0
    rw [integral_const_mul, hzero, mul_zero]

/-- The square moment from Theorem 5.2 expressed against the normalized intensity. -/
private theorem criticalBinaryDerivative_normalizedIntensity_squareMoment (L : Measure Reproduction)
    [IsProbabilityMeasure L] {ρ : ℝ} (hmass : exponentialIntensity L ρ = 1)
    (hmem : MemLp id 2 (tiltedStepLaw L ρ)) :
    (∫⁻ z, ENNReal.ofReal (z ^ 2 * Real.exp (-z))
      ∂(intensity L).map (fun y => -ρ * y)) < ⊤ := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [neg_mul, neg_neg, neg_sq]
  rw [lintegral_intensity L (by fun_prop)]
  exact criticalBinaryDerivative_squareMoment_lt_top L ρ hmass hmem

/-- The two boundary identities and the full square moment for the critical binary
intensity in BK coordinates. -/
private theorem criticalBinaryDerivative_normalizedIntensity_moments :
    let ρ := sharedShiftCriticalTilt 2
    let μ := (intensity sharedShiftCriticalBinaryLaw).map (fun y => -ρ * y)
    let μt := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-z)))
    IsProbabilityMeasure μt ∧ Integrable id μt ∧ (∫ z, z ∂μt) = 0 ∧
      (∫⁻ z, ENNReal.ofReal (z ^ 2 * Real.exp (-z)) ∂μ) < ⊤ := by
  let ρ := sharedShiftCriticalTilt 2
  let lam := sharedShiftCriticalRate 2
  let ν := tiltedStepLaw sharedShiftCriticalBinaryLaw ρ
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _ criticalBinaryDerivative_tiltIntensity
  have hsymm : ν.map Neg.neg = ν := by
    dsimp only [ν]
    rw [criticalBinaryDerivative_stepDensity]
    exact criticalBinaryDerivative_doubleExp_map_neg _ _
  have hmem : MemLp id 2 ν := by
    change MemLp id 2 (tiltedStepLaw sharedShiftCriticalBinaryLaw ρ)
    rw [criticalBinaryDerivative_stepDensity]
    exact criticalBinaryDerivative_doubleExp_memLp (lam * 2 / (1 + lam)) ((1 + lam) / 2)
      (by positivity) (by positivity)
  obtain ⟨hprob, hint, hcenter⟩ :=
    criticalBinaryDerivative_normalizedIntensity_boundary sharedShiftCriticalBinaryLaw
      criticalBinaryDerivative_tiltIntensity hsymm (hmem.integrable (by norm_num))
  exact ⟨hprob, hint, hcenter, criticalBinaryDerivative_normalizedIntensity_squareMoment
    sharedShiftCriticalBinaryLaw criticalBinaryDerivative_tiltIntensity hmem⟩

/-! ## Strict endpoints in BK's occupation count -/

private theorem criticalBinaryDerivative_walkPositions_succ_ne_ae (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (n : ℕ) (z : ℝ) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν), walkPositions 0 ξ (n + 1) ≠ z := by
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let S := fun ξ => walkPositions 0 ξ n
  let X := fun (ξ : ℕ → ℝ) => ξ n
  let P := (BGW.Probability.RealWalk.iidLaw νp : Measure (ℕ → ℝ))
  have hS : Measurable S := measurable_walkPositions 0 n
  have hX : Measurable X := measurable_pi_apply n
  have hsum : S = ∑ j ∈ Finset.range n, fun ξ : ℕ → ℝ => ξ j := by
    ext ξ
    simp [S, walkPositions_eq, BGW.Probability.RealWalk.partialSum, Finset.sum_apply]
  have hind : IndepFun S X P := by
    rw [hsum]
    exact (BGW.Probability.RealWalk.iIndepFun_coord νp).indepFun_finsetSum_of_notMem
      measurable_pi_apply Finset.notMem_range_self
  have hlaw : P.map (fun ξ => (S ξ, X ξ)) = (P.map S).prod ν := by
    rw [hind.map_prod_eq_prod_map_map hS.aemeasurable hX.aemeasurable,
      BGW.Probability.RealWalk.map_coord νp n]
    rfl
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≠ z} :=
    (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl
  have hprod : ∀ᵐ p ∂(P.map S).prod ν, p.1 + p.2 ≠ z := by
    apply (Measure.ae_prod_iff_ae_ae hA).2
    refine ae_of_all _ fun a => ?_
    have hne : ∀ᵐ b ∂ν, b ≠ z - a := by simp [ae_iff]
    filter_upwards [hne] with b hb hab
    exact hb (by linarith)
  rw [← hlaw, ae_map_iff (hS.prodMk hX).aemeasurable hA] at hprod
  change ∀ᵐ ξ ∂P, walkPositions 0 ξ (n + 1) ≠ z
  simpa only [S, X, walkPositions_succ] using hprod

/-- For a positive barrier, BK counts visits to `(-x, 0]` before the first positive
position. The separate definition at `x = 0` includes the initial visit. -/
private def criticalBinaryDerivativeRenewal (ν : Measure ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact if x = 0 then 1 else
    ∫⁻ ξ, ∑' j : ℕ, if (∀ k, 1 ≤ k → k ≤ j → walkPositions 0 ξ k ≤ 0) ∧
      -x < walkPositions 0 ξ j then (1 : ℝ≥0∞) else 0
    ∂Measure.infinitePi (fun _ : ℕ => ν)

private theorem criticalBinaryDerivative_renewal_eq_stoppedRenewal (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {x : ℝ} (hx : 0 ≤ x) :
    criticalBinaryDerivativeRenewal ν x = stoppedRenewal ν x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [criticalBinaryDerivativeRenewal, stoppedRenewal_zero]
  have hae (z : ℝ) : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν),
      ∀ n : ℕ, walkPositions 0 ξ (n + 1) ≠ z :=
    ae_all_iff.mpr fun n => criticalBinaryDerivative_walkPositions_succ_ne_ae ν n z
  rw [criticalBinaryDerivativeRenewal, ite_eq_right (fun h => (hx.ne' h).elim), stoppedRenewal]
  apply lintegral_congr_ae
  filter_upwards [hae 0, hae (-x)] with ξ hzero hbar
  congr 1
  funext j
  have hstop : (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) ↔
      ∀ k, 1 ≤ k → k ≤ j → walkPositions 0 ξ k ≤ 0 := by
    rw [lt_firstNonnegative_iff]
    constructor
    · intro h k hk hkj
      exact (h k hk hkj).le
    · intro h k hk hkj
      cases k with
      | zero => omega
      | succ k => exact lt_of_le_of_ne (h _ hk hkj) (hzero k)
  have hend : -x ≤ walkPositions 0 ξ j ↔ -x < walkPositions 0 ξ j := by
    cases j with
    | zero =>
        rw [walkPositions_zero]
        exact ⟨fun _ => neg_lt_zero.mpr hx, fun h => h.le⟩
    | succ j => exact ⟨fun h => lt_of_le_of_ne h (hbar j).symm, le_of_lt⟩
  by_cases hp : ∀ k, 1 ≤ k → k ≤ j → walkPositions 0 ξ k ≤ 0
  · simp only [ite_eq_left (hstop.mpr hp), Set.indicator, Set.mem_Ici, hend]
    by_cases hj : -x < walkPositions 0 ξ j
    · rw [ite_eq_left ⟨hp, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj]
  · simp [hp, mt hstop.mp hp]

/-- The BK renewal function of the reflected and scaled double-exponential walk. -/
private theorem criticalBinaryDerivative_renewal_map_neg_mul (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {c a ρ x : ℝ} (hρ : 0 < ρ)
    (hν : ν = volume.withDensity fun y : ℝ => ENNReal.ofReal (c * Real.exp (-a * |y|)))
    (hx : 0 ≤ x) :
    criticalBinaryDerivativeRenewal (ν.map fun y => -ρ * y) x = stoppedRenewal ν (x / ρ) := by
  have hT : Measurable (fun y : ℝ => -ρ * y) := by fun_prop
  let _ : IsProbabilityMeasure (ν.map fun y => -ρ * y) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hνna : NullSingletonClass ν := by rw [hν]; infer_instance
  let _ : NullSingletonClass (ν.map fun y => -ρ * y) :=
    ⟨fun z => by
      rw [Measure.map_apply hT (measurableSet_singleton z)]
      have heq : (fun y : ℝ => -ρ * y) ⁻¹' {z} = {z / (-ρ)} := by
        ext y
        simp [eq_div_iff (neg_ne_zero.mpr hρ.ne'), mul_comm]
      rw [heq]
      exact @measure_singleton _ _ ν hνna _⟩
  have hsymm : ν.map Neg.neg = ν := by
    rw [hν]
    exact criticalBinaryDerivative_doubleExp_map_neg c a
  rw [criticalBinaryDerivative_renewal_eq_stoppedRenewal _ hx,
    criticalBinaryDerivative_stoppedRenewal_map_neg_mul ν hsymm hρ x]

/-- The affine renewal function used by the binary model in BK coordinates. -/
private theorem criticalBinaryDerivative_normalizedRenewal {x : ℝ} (hx : 0 ≤ x) :
    let ρ := sharedShiftCriticalTilt 2
    let ν := tiltedStepLaw sharedShiftCriticalBinaryLaw ρ
    criticalBinaryDerivativeRenewal (ν.map fun y => -ρ * y) x =
      ENNReal.ofReal (1 + (1 + sharedShiftCriticalRate 2) * (x / ρ) / 2) := by
  let ρ := sharedShiftCriticalTilt 2
  have hρ : 0 < ρ := sharedShiftCriticalTilt_pos (by norm_num)
  let ν := tiltedStepLaw sharedShiftCriticalBinaryLaw ρ
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _ criticalBinaryDerivative_tiltIntensity
  dsimp only
  rw [criticalBinaryDerivative_renewal_map_neg_mul ν hρ criticalBinaryDerivative_stepDensity hx]
  have h := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac (2 : ℕ))
    criticalBinaryDerivative_offspringMean_gt (div_nonneg hx hρ.le)
  simpa only [criticalBinaryDerivative_offspringMean, ν, ρ, sharedShiftCriticalBinaryLaw] using h

/-- The unnormalized renewal-weighted sum killed on crossing an upper barrier in the original
positions. In BK coordinates, the same condition keeps the paths above a lower barrier. -/
private def criticalBinaryDerivativeUpperTruncated
    (ρ c a : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ :=
  ∑ u ∈ generation (tree ω) n,
    if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
      (1 + c * (a - position 0 ω u)) * Real.exp (ρ * position 0 ω u)
    else 0

private theorem criticalBinaryDerivative_present_take {T : Tree} {u : Address}
    (hu : Present T u) (k : ℕ) : Present T (u.take k) := by
  induction k generalizing T u with
  | zero => simp
  | succ k ih =>
      cases u with
      | nil => simp
      | cons j u =>
          change Present T (j :: u.take k)
          rw [present_cons] at hu ⊢
          exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

private theorem criticalBinaryDerivative_upperWeight_sum (ρ c a : ℝ) (n : ℕ) (ω : ReproductionField) :
    (∑ u ∈ generation (tree ω) n,
      (1 + c * (a - position 0 ω u)) * Real.exp (ρ * position 0 ω u)) =
    (1 + c * a) *
      (∑ u ∈ generation (tree ω) n, Real.exp (ρ * position 0 ω u)) +
      c * (-(∑ u ∈ generation (tree ω) n,
        position 0 ω u * Real.exp (ρ * position 0 ω u))) := by
  rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  ring

private theorem criticalBinaryDerivative_upperTruncated_eq_on_cap (ρ c a : ℝ) (n : ℕ)
    (ω : ReproductionField) (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a) :
    criticalBinaryDerivativeUpperTruncated ρ c a n ω =
      (1 + c * a) *
        (∑ u ∈ generation (tree ω) n, Real.exp (ρ * position 0 ω u)) +
        c * (-(∑ u ∈ generation (tree ω) n,
          position 0 ω u * Real.exp (ρ * position 0 ω u))) := by
  rw [← criticalBinaryDerivative_upperWeight_sum]
  unfold criticalBinaryDerivativeUpperTruncated
  apply Finset.sum_congr rfl
  intro u hu
  have hp := ((mem_generation (tree ω) n u).mp hu).1
  exact ite_eq_left (fun k _ => hcap _ (criticalBinaryDerivative_present_take hp k))

private theorem criticalBinaryDerivative_upperTruncated_le_of_endpoints {ρ c a : ℝ}
    (hc : 0 ≤ c) (n : ℕ) (ω : ReproductionField)
    (hcap : ∀ u ∈ generation (tree ω) n, position 0 ω u ≤ a) :
    criticalBinaryDerivativeUpperTruncated ρ c a n ω ≤
      (1 + c * a) *
        (∑ u ∈ generation (tree ω) n, Real.exp (ρ * position 0 ω u)) +
        c * (-(∑ u ∈ generation (tree ω) n,
          position 0 ω u * Real.exp (ρ * position 0 ω u))) := by
  rw [← criticalBinaryDerivative_upperWeight_sum]
  unfold criticalBinaryDerivativeUpperTruncated
  apply Finset.sum_le_sum
  intro u hu
  split
  · exact le_rfl
  · exact mul_nonneg
      (add_nonneg zero_le_one (mul_nonneg hc (sub_nonneg.mpr (hcap u hu))))
      (Real.exp_pos _).le

private theorem criticalBinaryDerivative_eventually_endpoints_nonpos
    {ρ : ℝ} (hρ : 0 < ρ) {ω : ReproductionField}
    (hW : Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (ρ * position 0 ω u)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ u ∈ generation (tree ω) n, position 0 ω u ≤ 0 := by
  filter_upwards [hW.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn u hu
  have hterm := Finset.single_le_sum (f := fun v => Real.exp (ρ * position 0 ω v))
    (fun v _ => (Real.exp_pos _).le) hu
  have he := Real.exp_lt_exp.mp ((hterm.trans_lt hn).trans_eq Real.exp_zero.symm)
  exact nonpos_of_mul_nonpos_right he.le hρ

private theorem criticalBinaryDerivative_tendsto_of_truncated
    {ρ c a l : ℝ} (hc : 0 < c) {ω : ReproductionField}
    (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a)
    (hW : Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (ρ * position 0 ω u)) atTop (𝓝 0))
    (hH : Tendsto (fun n => criticalBinaryDerivativeUpperTruncated ρ c a n ω) atTop (𝓝 l)) :
    Tendsto (fun n => -(∑ u ∈ generation (tree ω) n,
      position 0 ω u * Real.exp (ρ * position 0 ω u))) atTop (𝓝 (l / c)) := by
  have heq (n : ℕ) : (criticalBinaryDerivativeUpperTruncated ρ c a n ω -
      (1 + c * a) * (∑ u ∈ generation (tree ω) n, Real.exp (ρ * position 0 ω u))) / c =
      -(∑ u ∈ generation (tree ω) n, position 0 ω u * Real.exp (ρ * position 0 ω u)) := by
    rw [criticalBinaryDerivative_upperTruncated_eq_on_cap ρ c a n ω hcap, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hc.ne']
  have ht := (hH.sub (tendsto_const_nhds.mul hW : Tendsto
    (fun n => (1 + c * a) * ∑ u ∈ generation (tree ω) n,
      Real.exp (ρ * position 0 ω u)) atTop (𝓝 ((1 + c * a) * 0)))).div_const c
  simpa only [heq, mul_zero, sub_zero] using ht

end BGW.BranchingRandomWalk
