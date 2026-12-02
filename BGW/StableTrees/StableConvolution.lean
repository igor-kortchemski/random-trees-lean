/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Levy.Convolution
public import BGW.Probability.Stable.Power
public import BGW.StableTrees.StableLaw
public import BGW.StableTrees.StableLevyMeasure
import all BGW.StableTrees.StableLaw
import BGW.StableTrees.StableConvolutionAux
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Stable convolution

For `1 < θ < 2`, the stable Lévy triple has jump density `c_θ x^(-1-θ)` on `(0, ∞)`, where
`c_θ = levyConst θ = Γ(-θ)⁻¹`, drift `-c_θ / (θ - 1)` in the closed-unit compensation
convention, and zero Gaussian standard deviation. At `θ = 2`, the drift and jump measure are
zero and the standard deviation is `√2`.

For `1 < θ ≤ 2`, the stable marginals have characteristic function `exp (t * (-i u)^θ)` at
nonnegative time, and the triple has compensated Lévy exponent `(-i u)^θ`. Outside
`1 < θ ≤ 2`, the drift, jump measure, and Gaussian standard deviation are totalized to zero;
these are junk values.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BGW.StableTrees

open BGW.Probability.Levy BGW.Probability.Stable

noncomputable section

/-- The nonnegative-time family of stable marginals. On the stable range, time zero is the
Dirac law at zero. Invalid indices inherit the Dirac fallback of `stableLawAt` at every time. -/
def stableMarginalFamily (θ : ℝ) (t : ℝ≥0) : ProbabilityMeasure ℝ :=
  stableLawAt θ (t : ℝ)

/-- The family is the nonnegative-time adapter of `stableLawAt` by definition. -/
theorem stableMarginalFamily_apply (θ : ℝ) (t : ℝ≥0) :
    stableMarginalFamily θ t = stableLawAt θ (t : ℝ) := rfl

/-- At time zero the stable marginal is the Dirac law at zero. -/
theorem stableMarginalFamily_zero {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    (stableMarginalFamily θ 0 : Measure ℝ) = Measure.dirac 0 := by
  change Measure.map (fun x : ℝ => (0 : ℝ) ^ (1 / θ) * x)
    (stableLaw θ : Measure ℝ) = Measure.dirac 0
  have hpow : (0 : ℝ) ^ (1 / θ) = 0 :=
    Real.zero_rpow (one_div_pos.mpr (zero_lt_one.trans hθ.1)).ne'
  simp only [one_div] at hpow ⊢
  simp [hpow]

/-- Addition of nonnegative times gives convolution of the corresponding stable marginals. -/
private theorem stableMarginalFamily_add {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (s t : ℝ≥0) :
    (stableMarginalFamily θ (s + t) : Measure ℝ) =
      (stableMarginalFamily θ s : Measure ℝ).conv
        (stableMarginalFamily θ t : Measure ℝ) := by
  by_cases hs : s = 0
  · subst s
    simp only [zero_add]
    rw [stableMarginalFamily_zero hθ, Measure.dirac_zero_conv]
  by_cases ht : t = 0
  · subst t
    simp only [add_zero]
    rw [stableMarginalFamily_zero hθ, Measure.conv_dirac_zero]
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  exact (stableLawAt_conv hθ hs' ht').symm

/-- The characteristic function has the stable form at every nonnegative time, including zero. -/
theorem charFun_stableMarginalFamily {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (t : ℝ≥0) (u : ℝ) :
    charFun (stableMarginalFamily θ t : Measure ℝ) u =
      Complex.exp ((t : ℝ) * (-((u : ℂ) * Complex.I)) ^ (θ : ℂ)) := by
  by_cases ht : t = 0
  · subst t
    rw [stableMarginalFamily_zero hθ]
    simp
  · have ht' : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
    exact charFun_stableLawAt_aux hθ ht' u

/-- The stable marginal family depends continuously on its nonnegative time parameter. -/
private theorem continuous_stableMarginalFamily {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    Continuous (stableMarginalFamily θ) := by
  apply continuous_iff_seqContinuous.mpr
  intro u t hu
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro z
  simp only [Function.comp_apply, charFun_stableMarginalFamily hθ]
  exact (ContinuousAt.tendsto (by fun_prop : ContinuousAt (fun v : ℝ≥0 =>
    Complex.exp ((v : ℝ) * (-((z : ℂ) * Complex.I)) ^ (θ : ℂ))) t)).comp hu

/-- The stable Lévy triple in the closed-unit compensation convention. -/
def stableLevyTriple (θ : ℝ) : RealLevyTriple where
  b := if 1 < θ ∧ θ < 2 then -levyConst θ / (θ - 1) else 0
  σ := if θ = 2 then NNReal.sqrt 2 else 0
  Pi := if 1 < θ ∧ θ < 2 then stableLevyMeasure θ else 0

/-- The stable marginals form a continuous convolution semigroup, including time zero. -/
theorem isContinuousConvolutionSemigroup_stableMarginalFamily {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) :
    IsContinuousConvolutionSemigroup (stableMarginalFamily θ) := by
  exact ⟨stableMarginalFamily_zero hθ, stableMarginalFamily_add hθ,
    continuous_stableMarginalFamily hθ⟩

/-- The compensated Lévy exponent is the stable exponent `(-i u)^θ`. -/
theorem levyExponent_stableLevyTriple {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (u : ℝ) :
    levyExponent (stableLevyTriple θ) u = (-((u : ℂ) * Complex.I)) ^ (θ : ℂ) := by
  by_cases hθ₂ : θ < 2
  · have hopen : 1 < θ ∧ θ < 2 := ⟨hθ.1, hθ₂⟩
    let r : ℂ := -((u : ℂ) * Complex.I)
    have hr : 0 ≤ r.re := by simp [r]
    have hk := integral_complex_compensated_stableKernel hopen hr
    rw [levyExponent]
    simp only [stableLevyTriple, hθ.1, hθ₂, hθ₂.ne, and_self, ↓reduceIte,
      NNReal.coe_zero, Complex.ofReal_zero]
    rw [stableLevyMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [show (∫ y, (ENNReal.ofReal (levyConst θ * y ^ (-1 - θ))).toReal •
        (Complex.exp (Complex.I * u * y) - 1 -
          Set.indicator (Icc (-1 : ℝ) 1) (fun z => Complex.I * u * z) y)
          ∂(volume.restrict (Ioi 0))) =
        ∫ x in Ioi (0 : ℝ),
          (Complex.exp (-r * x) - 1 + if x ≤ 1 then r * x else 0) *
            ((levyConst θ * x ^ (-1 - θ) : ℝ) : ℂ) by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := hx
      rw [ENNReal.toReal_ofReal (mul_nonneg (levyConst_pos hopen.1 hopen.2).le
        (Real.rpow_nonneg hx.le _)), Complex.real_smul]
      by_cases hx1 : x ≤ 1
      · have hxmem : x ∈ Icc (-1 : ℝ) 1 := ⟨(by linarith [hxpos] : (-1 : ℝ) < x).le, hx1⟩
        rw [indicator_of_mem hxmem]
        simp only [hx1, ↓reduceIte, r]
        push_cast
        ring_nf
      · have hxmem : x ∉ Icc (-1 : ℝ) 1 := by
          intro hxmem
          exact hx1 hxmem.2
        rw [indicator_of_notMem hxmem]
        simp only [hx1, ↓reduceIte, r, sub_zero]
        push_cast
        ring_nf]
    rw [hk]
    dsimp [r]
    push_cast
    ring
  · have hθ₂' : θ = 2 := le_antisymm hθ.2 (not_lt.mp hθ₂)
    subst θ
    norm_num [stableLevyTriple, levyExponent, Real.coe_sqrt, Complex.cpow_two,
      Real.sq_sqrt]
    calc
      -(1 / 2 * ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) ^ 2 * (u : ℂ) ^ 2) = -(u : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        push_cast
        ring
      _ = ((u : ℂ) * Complex.I) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring

/-- The stable family has the exponent of `stableLevyTriple` at every nonnegative time. -/
theorem hasLevyExponent_stableMarginalFamily {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    HasLevyExponent (stableLevyTriple θ) (stableMarginalFamily θ) := by
  intro t u
  rw [charFun_stableMarginalFamily hθ, levyExponent_stableLevyTriple hθ]

private theorem stableLevyMeasure_singleton_zero (θ a : ℝ) :
    stableLevyMeasure θ {a} = 0 := by
  apply withDensity_absolutelyContinuous _
  simp

private theorem integrable_min_one_sq_stableLevyMeasure {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    Integrable (fun y => min 1 (y ^ 2)) (stableLevyMeasure θ) := by
  let c := levyConst θ
  have hc : 0 < c := levyConst_pos hθ.1 hθ.2
  have hlocal : IntegrableOn
      (fun x => min 1 (x ^ 2) * (c * x ^ (-1 - θ))) (Ioc 0 1) := by
    have hp : IntegrableOn (fun x : ℝ => c * x ^ (1 - θ)) (Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).2
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith : (-1 : ℝ) < 1 - θ)).const_mul _)
    apply hp.congr_fun
    · intro x hx
      have hx0 : 0 < x := hx.1
      have hx2 : x ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx.2)]
      change c * x ^ (1 - θ) = min 1 (x ^ 2) * (c * x ^ (-1 - θ))
      rw [min_eq_right hx2]
      calc
        c * x ^ (1 - θ) = c * x ^ (2 + (-1 - θ)) := by ring_nf
        _ = c * (x ^ (2 : ℝ) * x ^ (-1 - θ)) := by rw [Real.rpow_add hx0]
        _ = x ^ 2 * (c * x ^ (-1 - θ)) := by rw [Real.rpow_two]; ring
    · exact measurableSet_Ioc
  have htail : IntegrableOn
      (fun x => min 1 (x ^ 2) * (c * x ^ (-1 - θ))) (Ioi 1) := by
    have hp : IntegrableOn (fun x : ℝ => c * x ^ (-1 - θ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1]) zero_lt_one).const_mul _
    apply hp.congr_fun
    · intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hx2 : 1 ≤ x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hx) hx0]
      change c * x ^ (-1 - θ) = min 1 (x ^ 2) * (c * x ^ (-1 - θ))
      rw [min_eq_left hx2, one_mul]
    · exact measurableSet_Ioi
  have hweighted : IntegrableOn
      (fun x => min 1 (x ^ 2) * (c * x ^ (-1 - θ))) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    exact ⟨hlocal, htail⟩
  rw [stableLevyMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply hweighted.congr_fun
  · intro x hx
    change min 1 (x ^ 2) * (c * x ^ (-1 - θ)) =
      (ENNReal.ofReal (c * x ^ (-1 - θ))).toReal • min 1 (x ^ 2)
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hx.le _))]
    simp only [smul_eq_mul]
    exact mul_comm _ _
  · exact measurableSet_Ioi

/-- The stable triple has no atoms at the compensation points and has a Lévy-integrable jump
measure throughout the stable range. -/
theorem isValidRealLevyTriple_stableLevyTriple {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    IsValidRealLevyTriple (stableLevyTriple θ) := by
  by_cases hθ₂ : θ < 2
  · have hopen : 1 < θ ∧ θ < 2 := ⟨hθ.1, hθ₂⟩
    simp only [stableLevyTriple, hθ.1, hθ₂, and_self, ↓reduceIte]
    exact ⟨stableLevyMeasure_singleton_zero θ 0, stableLevyMeasure_singleton_zero θ (-1),
      stableLevyMeasure_singleton_zero θ 1, integrable_min_one_sq_stableLevyMeasure hopen⟩
  · have hθ₂' : θ = 2 := le_antisymm hθ.2 (not_lt.mp hθ₂)
    subst θ
    norm_num [stableLevyTriple, IsValidRealLevyTriple]


end

end BGW.StableTrees
