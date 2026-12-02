/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.Probability.Distributions.Gamma
import BGW.Probability.ExponentialResidual

/-!
# Elementary clock-density and Gamma-weight calculations
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.RandomStartProgenyTail

private theorem integral_expMeasure_Iio_eq {lam : ℝ} (hlam : 0 < lam)
    (R : ℝ) (F : ℝ → ℝ) :
    (∫ e in Set.Iio R, F e ∂expMeasure lam) =
      ∫ e in Set.Ico 0 R, lam * Real.exp (-lam * e) * F e := by
  rw [← integral_indicator measurableSet_Iio]
  change (∫ e, (Set.Iio R).indicator F e ∂volume.withDensity (exponentialPDF lam)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := exponentialPDF lam)
    (measurable_exponentialPDFReal lam).ennreal_ofReal (by simp [exponentialPDF])]
  rw [← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with e
  by_cases heR : e < R
  · by_cases he0 : 0 ≤ e
    · have heI : e ∈ Set.Ico 0 R := ⟨he0, heR⟩
      have hpdf : (exponentialPDF lam e).toReal = lam * Real.exp (-lam * e) := by
        rw [exponentialPDF_of_nonneg he0]
        simp [neg_mul]
        positivity
      rw [hpdf]
      simp [Set.indicator, heR, heI, smul_eq_mul]
    · have hn0 : e < 0 := lt_of_not_ge he0
      simp [Set.indicator, he0, exponentialPDF_of_neg hn0]
  · simp [Set.indicator, heR]


private theorem clock_primitive_integral {C a ρ lam R : ℝ} (ha : a = ρ + lam) :
    (∫ e in 0..R, C * (1 + a * (R - e)) * Real.exp (ρ * (R - e) - lam * e)) =
      C * R * Real.exp (ρ * R) := by
  let F : ℝ → ℝ := fun e => -C * (R - e) * Real.exp (a * (R - e) - lam * R)
  let f : ℝ → ℝ := fun e => C * (1 + a * (R - e)) *
    Real.exp (a * (R - e) - lam * R)
  have hx (e : ℝ) : HasDerivAt (fun e : ℝ => R - e) (-1) e := by
    convert (hasDerivAt_const e R).sub (hasDerivAt_id e) using 1
    · funext x
      simp
    · norm_num
  have hd (e : ℝ) : HasDerivAt F (f e) e := by
    have he := (HasDerivAt.const_mul a (hx e)).sub_const (lam * R)
    have hm := ((HasDerivAt.mul (hx e) he.exp)).neg.const_mul C
    convert hm using 1
    · funext x
      dsimp [F, f]
      ring
    · dsimp [f]
      ring
  have hi : IntervalIntegrable f MeasureTheory.volume 0 R := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun e _ => hd e) hi
  calc
    _ = ∫ e in 0..R, f e := by
      apply intervalIntegral.integral_congr
      intro e _
      dsimp [f]
      congr 2
      rw [ha]
      ring
    _ = F R - F 0 := hv
    _ = _ := by
      dsimp [F]
      simp only [sub_self, sub_zero]
      rw [ha]
      ring_nf

private theorem integral_clock_fixed_weight_eq {C ρ lam : ℝ} (hlam : 0 < lam) (R : ℝ) :
    (∫ e in Set.Iio R, (if 0 ≤ R - e then
        C * (1 + (ρ + lam) * (R - e)) * Real.exp (ρ * (R - e)) else 0)
      ∂expMeasure lam) = if 0 ≤ R then C * lam * R * Real.exp (ρ * R) else 0 := by
  by_cases hR : 0 ≤ R
  · rw [integral_expMeasure_Iio_eq hlam]
    simp only [hR, ite_true]
    have hconvert : (∫ e in Set.Ico 0 R, lam * Real.exp (-lam * e) *
        (if 0 ≤ R - e then C * (1 + (ρ + lam) * (R - e)) *
          Real.exp (ρ * (R - e)) else 0)) =
        ∫ e in Set.Ico 0 R, lam * Real.exp (-lam * e) *
          (C * (1 + (ρ + lam) * (R - e)) * Real.exp (ρ * (R - e))) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro e he
      simp only [show 0 ≤ R - e by linarith [he.2], ite_true]
    rw [hconvert, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hR]
    have hprim := clock_primitive_integral (C := C) (a := ρ + lam) (ρ := ρ)
      (lam := lam) (R := R) rfl
    calc
      _ = ∫ e in 0..R, lam * (C * (1 + (ρ + lam) * (R - e)) *
        Real.exp (ρ * (R - e) - lam * e)) := by
        apply intervalIntegral.integral_congr
        intro e _
        dsimp only
        rw [show ρ * (R - e) - lam * e = ρ * (R - e) + (-lam * e) by ring,
          Real.exp_add]
        ring
      _ = lam * (∫ e in 0..R, C * (1 + (ρ + lam) * (R - e)) *
        Real.exp (ρ * (R - e) - lam * e)) := by
        rw [intervalIntegral.integral_const_mul]
      _ = _ := by rw [hprim]; ring
  · simp only [hR, ite_false]
    apply integral_eq_zero_of_ae
    have henonneg : ∀ᵐ e ∂(expMeasure lam).restrict (Set.Iio R), 0 ≤ e :=
      (ae_restrict_iff' measurableSet_Iio).mpr
        ((BGW.Probability.expMeasure_ae_nonneg hlam).mono fun _ he _ => he)
    filter_upwards [ae_restrict_mem measurableSet_Iio, henonneg] with e heR he
    change e < R at heR
    exfalso
    linarith
end BGW.BranchingRandomWalk.RandomStartProgenyTail
