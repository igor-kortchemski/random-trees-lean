/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxBoundary
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTaylor
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCompactTests

/-!
# Continuous compact approximations of the [BertoinKortchemski2016] Taylor remainder

The approximation suppresses the neutral jump and the extreme tail, and replaces the sharp
compensation indicator by a continuous transition near its endpoints.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace BGW.Probability.TimeChange

private def jumpIncrement (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (x + y) - f x

private noncomputable def jumpTaylor (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv f x * y + deriv (deriv f) x * (y ^ 2 / 2)

private noncomputable def jumpRemainder (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  jumpIncrement f x y - (Icc (-1 : ℝ) 1).indicator (jumpTaylor f x) y

private noncomputable def jumpWindow (δ R : ℝ) (y : ℝ) : ℝ :=
  clipUnit (|y| / δ - 1) * clipUnit (R + 1 - |y|)

private noncomputable def jumpApprox (δ η R : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  jumpWindow δ R y *
    (jumpIncrement f x y - clipUnit ((1 - |y|) / η) * jumpTaylor f x y)

private theorem continuous_jumpWindow (δ R : ℝ) : Continuous (jumpWindow δ R) :=
  (continuous_clipUnit.comp ((continuous_abs.div_const δ).sub continuous_const)).mul
    (continuous_clipUnit.comp (continuous_const.sub continuous_abs))

private theorem jumpWindow_nonneg (δ R y : ℝ) : 0 ≤ jumpWindow δ R y :=
  mul_nonneg (clipUnit_nonneg _) (clipUnit_nonneg _)

private theorem jumpWindow_le_one (δ R y : ℝ) : jumpWindow δ R y ≤ 1 := by
  unfold jumpWindow
  exact (mul_le_mul_of_nonneg_right (clipUnit_le_one _)
    (clipUnit_nonneg _)).trans (by simpa using clipUnit_le_one (R + 1 - |y|))

private theorem jumpWindow_zero_near {δ R y : ℝ} (hδ : 0 < δ) (hy : |y| ≤ δ) :
    jumpWindow δ R y = 0 := by
  rw [jumpWindow, clipUnit_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).2 hy)), zero_mul]

private theorem jumpWindow_zero_far {δ R y : ℝ} (hy : R + 1 ≤ |y|) :
    jumpWindow δ R y = 0 := by
  rw [jumpWindow, clipUnit_of_nonpos (sub_nonpos.mpr hy), mul_zero]

private theorem jumpWindow_one {δ R y : ℝ} (hδ : 0 < δ) (hy : 2 * δ ≤ |y|)
    (hy' : |y| ≤ R) :
    jumpWindow δ R y = 1 := by
  have h₁ : 1 ≤ |y| / δ - 1 := by linarith [(le_div_iff₀ hδ).2 hy]
  have h₂ : 1 ≤ R + 1 - |y| := by linarith
  rw [jumpWindow, clipUnit_of_one_le h₁, clipUnit_of_one_le h₂, one_mul]

private theorem hasCompactSupport_jumpWindow (δ R : ℝ) :
    HasCompactSupport (jumpWindow δ R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1))
  intro y hy
  by_contra hout
  exact hy (jumpWindow_zero_far (le_of_lt (lt_of_not_ge (fun hh => hout (abs_le.mp hh)))))

private theorem continuous_jumpApprox {f : ℝ → ℝ} (hf : Continuous f) (δ η R x : ℝ) :
    Continuous (jumpApprox δ η R f x) := by
  apply (continuous_jumpWindow δ R).mul
  exact ((hf.comp (continuous_const.add continuous_id)).sub continuous_const).sub
    ((continuous_clipUnit.comp ((continuous_const.sub continuous_abs).div_const η)).mul
      ((continuous_const.mul continuous_id).add
        (continuous_const.mul ((continuous_id.pow 2).div_const 2))))

private theorem smoothedCompensation_zero {η y : ℝ} (hη : 0 < η) (hy : 1 ≤ |y|) :
    clipUnit ((1 - |y|) / η) = 0 :=
  clipUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hη.le)

private theorem smoothedCompensation_one {η y : ℝ} (hη : 0 < η) (hy : |y| ≤ 1 - η) :
    clipUnit ((1 - |y|) / η) = 1 :=
  clipUnit_of_one_le ((le_div_iff₀ hη).2 (by linarith))

private theorem abs_error_jumpApprox {f : ℝ → ℝ} {C δ η R : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hR : 1 ≤ R)
    (hTaylor : ∀ x y, |jumpIncrement f x y - jumpTaylor f x y| ≤ C * |y| ^ 3)
    (hInc : ∀ x y, |jumpIncrement f x y| ≤ C)
    (hPoly : ∀ x y, |y| ≤ 1 → |jumpTaylor f x y| ≤ C) (x y : ℝ) :
    |jumpRemainder f x y - jumpApprox δ η R f x y| ≤
      C * (2 * δ * ((Icc (-1 : ℝ) 1).indicator (fun z => z ^ 2) y) +
        compensationBump η y + {z : ℝ | R < |z|}.indicator (fun _ => (1 : ℝ)) y) := by
  have hbump : 0 ≤ compensationBump η y := clipUnit_nonneg _
  have hquad : 0 ≤ (Icc (-1 : ℝ) 1).indicator (fun z => z ^ 2) y :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  have htail : 0 ≤ {z : ℝ | R < |z|}.indicator (fun _ => (1 : ℝ)) y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hq : 0 ≤ 2 * δ * (Icc (-1 : ℝ) 1).indicator (fun z => z ^ 2) y :=
    mul_nonneg (by positivity) hquad
  have hw : 0 ≤ 1 - jumpWindow δ R y := sub_nonneg.mpr (jumpWindow_le_one δ R y)
  have hw' : 1 - jumpWindow δ R y ≤ 1 := by linarith [jumpWindow_nonneg δ R y]
  by_cases hsmall : |y| ≤ 2 * δ
  · have hy : |y| ≤ 1 := by linarith
    have hy' : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
    have hproxy := smoothedCompensation_one hη (show |y| ≤ 1 - η by linarith)
    rw [jumpRemainder, indicator_of_mem hy', jumpApprox, hproxy, one_mul,
      show jumpIncrement f x y - jumpTaylor f x y -
          jumpWindow δ R y * (jumpIncrement f x y - jumpTaylor f x y) =
        (1 - jumpWindow δ R y) * (jumpIncrement f x y - jumpTaylor f x y) by ring,
      abs_mul, abs_of_nonneg hw, indicator_of_mem hy']
    calc
      _ ≤ 1 * (C * |y| ^ 3) := mul_le_mul hw' (hTaylor x y) (abs_nonneg _) zero_le_one
      _ ≤ C * (2 * δ * y ^ 2 + compensationBump η y +
          {z : ℝ | R < |z|}.indicator (fun _ => (1 : ℝ)) y) := by
        rw [one_mul, pow_succ, sq_abs]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_le_mul_of_nonneg_left hsmall (sq_nonneg y), hbump, htail]) hC
  · by_cases hlarge : R < |y|
    · have hy : 1 < |y| := hR.trans_lt hlarge
      have hy' : y ∉ Icc (-1 : ℝ) 1 := fun h => (not_le_of_gt hy) (abs_le.mpr h)
      rw [jumpRemainder, indicator_of_notMem hy', sub_zero, jumpApprox,
        smoothedCompensation_zero hη hy.le, zero_mul, sub_zero,
        show jumpIncrement f x y - jumpWindow δ R y * jumpIncrement f x y =
          (1 - jumpWindow δ R y) * jumpIncrement f x y by ring,
        abs_mul, abs_of_nonneg hw,
        indicator_of_mem (show y ∈ {z : ℝ | R < |z|} from hlarge)]
      calc
        _ ≤ 1 * C := mul_le_mul hw' (hInc x y) (abs_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          exact le_mul_of_one_le_right hC (by linarith)
    · rw [jumpApprox, jumpWindow_one hδ (le_of_not_ge hsmall) (le_of_not_gt hlarge), one_mul]
      by_cases hy : |y| ≤ 1
      · have hy' : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
        rw [jumpRemainder, indicator_of_mem hy',
          show jumpIncrement f x y - jumpTaylor f x y -
              (jumpIncrement f x y - clipUnit ((1 - |y|) / η) * jumpTaylor f x y) =
            (clipUnit ((1 - |y|) / η) - 1) * jumpTaylor f x y by ring,
          abs_mul]
        by_cases hprox : |y| ≤ 1 - η
        · rw [smoothedCompensation_one hη hprox, sub_self, abs_zero, zero_mul]
          exact mul_nonneg hC (by linarith)
        · have hs : y ∈ compensationStrip η := by
            change |(|y| - 1)| ≤ η
            rw [abs_of_nonpos (sub_nonpos.mpr hy)]
            linarith
          calc
            _ ≤ 1 * C := by
              apply mul_le_mul _ (hPoly x y hy) (abs_nonneg _) zero_le_one
              rw [abs_of_nonpos (sub_nonpos.mpr (clipUnit_le_one _))]
              linarith [clipUnit_nonneg ((1 - |y|) / η)]
            _ ≤ _ := by
              rw [one_mul, compensationBump_one hη hs]
              exact le_mul_of_one_le_right hC (by linarith)
      · rw [jumpRemainder, indicator_of_notMem (fun (h : y ∈ Icc (-1 : ℝ) 1) =>
          hy (abs_le.mpr h)), smoothedCompensation_zero hη (le_of_not_ge hy), zero_mul,
          sub_zero, sub_self, abs_zero]
        exact mul_nonneg hC (by linarith)

private theorem exists_lipschitzWith_of_smooth_compactSupport {f : ℝ → ℝ}
    (hf : f ∈ smoothCompactSupportTestSet) : ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨B, hB, hb⟩ := exists_bound_of_compactSupport
    (contDiff_deriv_top hf.1).continuous hf.2.deriv
  refine ⟨⟨B, hB⟩, lipschitzWith_of_nnnorm_deriv_le
    (hf.1.differentiable (by simp)) fun x => ?_⟩
  exact_mod_cast (show ‖deriv f x‖ ≤ B from by rw [Real.norm_eq_abs]; exact hb x)

private theorem abs_jumpApprox_le {f : ℝ → ℝ} {B δ η R : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (hf' : ∀ x, |deriv f x| ≤ B)
    (hf'' : ∀ x, |deriv (deriv f) x| ≤ B) (x y : ℝ) :
    |jumpApprox δ η R f x y| ≤
      (2 * B + B * (R + 1) + B * ((R + 1) ^ 2 / 2)) * jumpWindow δ R y := by
  by_cases hy : R + 1 ≤ |y|
  · simp [jumpApprox, jumpWindow_zero_far (δ := δ) hy]
  rw [jumpApprox, abs_mul, abs_of_nonneg (jumpWindow_nonneg _ _ _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (jumpWindow_nonneg _ _ _)
  have hs : y ^ 2 ≤ (R + 1) ^ 2 := by
    rw [← sq_abs y]
    gcongr
    exact le_of_not_ge hy
  have hInc : |jumpIncrement f x y| ≤ 2 * B := by
    exact (abs_sub _ _).trans (by linarith [hf (x + y), hf x])
  have hPoly : |jumpTaylor f x y| ≤ B * (R + 1) + B * ((R + 1) ^ 2 / 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 2)]
    gcongr
    · exact hf' x
    · exact le_of_not_ge hy
    · exact hf'' x
  calc
    _ ≤ |jumpIncrement f x y| +
        clipUnit ((1 - |y|) / η) * |jumpTaylor f x y| := by
      simpa only [abs_mul, abs_of_nonneg (clipUnit_nonneg _)] using
        abs_sub (jumpIncrement f x y) (clipUnit ((1 - |y|) / η) * jumpTaylor f x y)
    _ ≤ 2 * B + 1 * (B * (R + 1) + B * ((R + 1) ^ 2 / 2)) :=
      add_le_add hInc (mul_le_mul (clipUnit_le_one _) hPoly (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem abs_jumpApprox_sub_le {f : ℝ → ℝ} {L : ℝ≥0} {δ η R : ℝ}
    (hf : LipschitzWith L f) (hf' : LipschitzWith L (deriv f))
    (hf'' : LipschitzWith L (deriv (deriv f))) (x z y : ℝ) :
    |jumpApprox δ η R f x y - jumpApprox δ η R f z y| ≤
      (2 * (L : ℝ) + L * (R + 1) + L * ((R + 1) ^ 2 / 2)) *
        dist x z * jumpWindow δ R y := by
  by_cases hy : R + 1 ≤ |y|
  · simp [jumpApprox, jumpWindow_zero_far (δ := δ) hy]
  have hs : y ^ 2 ≤ (R + 1) ^ 2 := by
    rw [← sq_abs y]
    gcongr
    exact le_of_not_ge hy
  have bound (g : ℝ → ℝ) (hg : LipschitzWith L g) (u v : ℝ) :
      |g u - g v| ≤ (L : ℝ) * dist u v := by
    simpa only [Real.dist_eq] using hg.dist_le_mul u v
  have hi : |jumpIncrement f x y - jumpIncrement f z y| ≤ 2 * (L : ℝ) * dist x z := by
    unfold jumpIncrement
    rw [show f (x + y) - f x - (f (z + y) - f z) =
        (f (x + y) - f (z + y)) - (f x - f z) by ring]
    have hxy : dist (x + y) (z + y) = dist x z := by simp [Real.dist_eq]
    have h := bound f hf (x + y) (z + y)
    rw [hxy] at h
    exact (abs_sub _ _).trans (by linarith [bound f hf x z])
  have hp : |jumpTaylor f x y - jumpTaylor f z y| ≤
      ((L : ℝ) * (R + 1) + L * ((R + 1) ^ 2 / 2)) * dist x z := by
    unfold jumpTaylor
    rw [show deriv f x * y + deriv (deriv f) x * (y ^ 2 / 2) -
        (deriv f z * y + deriv (deriv f) z * (y ^ 2 / 2)) =
        (deriv f x - deriv f z) * y +
        (deriv (deriv f) x - deriv (deriv f) z) * (y ^ 2 / 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 2)]
    calc
      _ ≤ ((L : ℝ) * dist x z) * (R + 1) + ((L : ℝ) * dist x z) * ((R + 1) ^ 2 / 2) := by
        gcongr
        · exact bound _ hf' x z
        · exact le_of_not_ge hy
        · exact bound _ hf'' x z
      _ = _ := by ring
  unfold jumpApprox
  let q := clipUnit ((1 - |y|) / η)
  change |jumpWindow δ R y * (jumpIncrement f x y - q * jumpTaylor f x y) -
    jumpWindow δ R y * (jumpIncrement f z y - q * jumpTaylor f z y)| ≤ _
  rw [show jumpWindow δ R y * (jumpIncrement f x y - q * jumpTaylor f x y) -
      jumpWindow δ R y * (jumpIncrement f z y - q * jumpTaylor f z y) =
      ((jumpIncrement f x y - jumpIncrement f z y) -
        q * (jumpTaylor f x y - jumpTaylor f z y)) * jumpWindow δ R y by ring,
    abs_mul, abs_of_nonneg (jumpWindow_nonneg _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (jumpWindow_nonneg _ _ _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (clipUnit_nonneg _)]
  calc
    _ ≤ 2 * (L : ℝ) * dist x z +
        1 * (((L : ℝ) * (R + 1) + L * ((R + 1) ^ 2 / 2)) * dist x z) :=
      add_le_add hi (mul_le_mul (clipUnit_le_one _) hp (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem tendstoUniformlyOn_jumpApprox (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportTestSet) {K : Set ℝ} (hK : IsCompact K)
    {δ η R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) :
    TendstoUniformlyOn
      (fun j x => data.a j * ∫ y, jumpApprox δ η R f x y ∂logRatioJumpLaw data.P j)
      (fun x => ∫ y, jumpApprox δ η R f x y ∂data.Pi) atTop K := by
  have hf' : deriv f ∈ smoothCompactSupportTestSet := ⟨contDiff_deriv_top hf.1, hf.2.deriv⟩
  have hf'' : deriv (deriv f) ∈ smoothCompactSupportTestSet :=
    ⟨contDiff_deriv_top hf'.1, hf'.2.deriv⟩
  obtain ⟨B₀, hB₀, hb₀⟩ := exists_bound_of_compactSupport hf.1.continuous hf.2
  obtain ⟨B₁, _, hb₁⟩ := exists_bound_of_compactSupport hf'.1.continuous hf'.2
  obtain ⟨B₂, _, hb₂⟩ := exists_bound_of_compactSupport hf''.1.continuous hf''.2
  obtain ⟨L₀, hL₀⟩ := exists_lipschitzWith_of_smooth_compactSupport hf
  obtain ⟨L₁, hL₁⟩ := exists_lipschitzWith_of_smooth_compactSupport hf'
  obtain ⟨L₂, hL₂⟩ := exists_lipschitzWith_of_smooth_compactSupport hf''
  let B := max B₀ (max B₁ B₂)
  let L := max L₀ (max L₁ L₂)
  let W := fun r : ℝ => 2 * r + r * (R + 1) + r * ((R + 1) ^ 2 / 2)
  have hB : 0 ≤ B := hB₀.trans (le_max_left _ _)
  have hR' : 0 ≤ R + 1 := by linarith only [hR]
  apply tendstoUniformlyOn_integral_of_compactSupport data hdata hA1 hK
    (jumpApprox δ η R f) (jumpWindow δ R) (W B) (W L) (by dsimp [W]; positivity)
    (continuous_jumpApprox hf.1.continuous δ η R) (continuous_jumpWindow δ R)
    (hasCompactSupport_jumpWindow δ R) (jumpWindow_nonneg δ R)
    ⟨δ, hδ, fun _ => jumpWindow_zero_near hδ⟩
  · exact fun x _ y => abs_jumpApprox_le hB
      (fun v => (hb₀ v).trans (le_max_left _ _))
      (fun v => (hb₁ v).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun v => (hb₂ v).trans ((le_max_right _ _).trans (le_max_right _ _))) x y
  · exact fun x _ z _ y => abs_jumpApprox_sub_le
      (hL₀.weaken (le_max_left _ _))
      (hL₁.weaken ((le_max_left _ _).trans (le_max_right _ _)))
      (hL₂.weaken ((le_max_right _ _).trans (le_max_right _ _))) x z y

end BGW.Probability.TimeChange
