/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxMoments
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import Mathlib.MeasureTheory.Measure.Support
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
import BGW.BranchingRandomWalk.CriticalDaryFieldAux
import BGW.Probability.ExponentialSums
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The critical deterministic `d`-ary field

This module defines the critical shared-shift law with `d` children and its tilted Laplace walk.
It proves the parameter and sibling-moment identities, the killed-renewal and undershoot formulas,
the affine harmonic identities, and the inputs required by the Biggins--Kyprianou convergence
theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- The critical shared-litter reproduction law with exactly `d` children. One unit exponential
displacement is shared by the whole litter and the sibling clocks have the critical rate. -/
def sharedShiftCriticalDaryLaw (d : ℕ) (hd : 2 ≤ d) : Measure Reproduction :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by
      norm_num [offspringMean]
      exact_mod_cast (show 1 < d by omega)))
  sharedShiftLaw (Measure.dirac d) (expMeasure 1)
    (expMeasure (sharedShiftCriticalRate d))

/-- The deterministic d-ary critical reproduction law is a probability measure. -/
scoped instance sharedShiftCriticalDaryLaw_probability (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (sharedShiftCriticalDaryLaw d hd) := by
  unfold sharedShiftCriticalDaryLaw
  infer_instance

/-- At `d = 2`, the general shared-litter construction is equal (after rewriting the cast of
`2`) to the critical binary law; proof irrelevance identifies the domain certificates. -/
theorem sharedShiftCriticalDaryLaw_two :
    sharedShiftCriticalDaryLaw 2 (by omega) = sharedShiftCriticalBinaryLaw := by
  norm_num [sharedShiftCriticalDaryLaw, sharedShiftCriticalBinaryLaw]

/-- The tilted one-step law of the critical `d`-ary auxiliary walk. -/
def criticalDaryStepLaw (d : ℕ) (hd : 2 ≤ d) : Measure ℝ :=
  tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)

private theorem criticalDaryField_one_lt_mean {d : ℕ} (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal :=
  one_lt_offspringMean_dirac hd

private theorem criticalDaryField_laplaceRate_eq (d : ℕ) :
    1 - sharedShiftCriticalTilt d = (1 + sharedShiftCriticalRate d) / 2 := by
  rw [sharedShiftCriticalTilt_eq]
  ring

private theorem criticalDaryField_law_eq (d : ℕ) (hd : 2 ≤ d) :
    sharedShiftCriticalDaryLaw d hd = criticalDaryLaw d hd := rfl

/-- The critical `d`-ary tilted step law is a probability measure. -/
theorem criticalDaryStepLaw_probability (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (criticalDaryStepLaw d hd) := by
  apply isProbabilityMeasure_tiltedStepLaw_of_eq_one
  have hmean := offspringMean_dirac_natCast d
  simpa only [sharedShiftCriticalDaryLaw, hmean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) (criticalDaryField_one_lt_mean hd)

/-- The `d`-ary tilted step is the symmetric Laplace law of rate `1 - ρ`. -/
theorem criticalDaryStepLaw_eq_laplaceLaw (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryStepLaw d hd = laplaceLaw (1 - sharedShiftCriticalTilt d) := by
  simp only [criticalDaryStepLaw, criticalDaryField_law_eq, criticalDaryField_laplaceRate_eq]
  exact criticalDaryLaw_tilted d hd

/-- The critical `d`-ary law satisfies the generic two-barrier `CriticalLaw` interface,
transported from the Aux assembly by the definitional law equality and the rate bridge. -/
theorem criticalDaryLaw_isCriticalLaw (d : ℕ) (hd : 2 ≤ d) :
    CriticalLaw (sharedShiftCriticalDaryLaw d hd) d
      (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) := by
  simp only [criticalDaryField_law_eq, criticalDaryField_laplaceRate_eq]
  exact ⟨criticalDaryLaw_count d hd, criticalDaryLaw_params d hd,
    criticalDaryLaw_intensity d hd, criticalDaryLaw_tilted d hd⟩

private theorem criticalDaryField_sqrt_sq (d : ℕ) :
    Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 = (d : ℝ) * ((d : ℝ) - 1) := by
  apply Real.sq_sqrt
  rcases d with _ | d
  · simp
  · have heq : ((Nat.succ d : ℕ) : ℝ) * (((Nat.succ d : ℕ) : ℝ) - 1) =
        (d : ℝ) * ((d : ℝ) + 1) := by
      push_cast
      ring
    rw [heq]
    positivity

/-- The critical parameters satisfy `(d - 1) λ = ρ²`. -/
theorem criticalDary_rate_mul_sub_one_eq_tilt_sq (d : ℕ) :
    ((d : ℝ) - 1) * sharedShiftCriticalRate d = (sharedShiftCriticalTilt d) ^ 2 := by
  have hs := criticalDaryField_sqrt_sq d
  simp only [sharedShiftCriticalRate, sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  nlinarith

/-- The critical tilt satisfies `ρ² + 2(d - 1)ρ - (d - 1) = 0`. -/
theorem criticalDary_tilt_quadratic (d : ℕ) :
    (sharedShiftCriticalTilt d) ^ 2 +
      2 * ((d : ℝ) - 1) * sharedShiftCriticalTilt d - ((d : ℝ) - 1) = 0 := by
  have hs := criticalDaryField_sqrt_sq d
  simp only [sharedShiftCriticalTilt, ENNReal.toReal_natCast] at hs ⊢
  nlinarith

/-- The critical Laplace rate satisfies `dλ = a²`. -/
theorem criticalDary_rate_mul_eq_laplaceRate_sq (d : ℕ) :
    (d : ℝ) * sharedShiftCriticalRate d = (1 - sharedShiftCriticalTilt d) ^ 2 := by
  have hs := criticalDaryField_sqrt_sq d
  simp only [sharedShiftCriticalRate, sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  nlinarith

/-- The high-start constant `c* = ρa/(a-ρ)` equals `√(d(d-1))`. -/
theorem criticalDary_criticalConstant_eq_sqrt (d : ℕ) :
    sharedShiftCriticalTilt d * (1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d) =
      Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
  have hs := criticalDaryField_sqrt_sq d
  have hden : ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d) ≠ 0 := by
    rw [show (1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d =
      sharedShiftCriticalRate d by rw [sharedShiftCriticalTilt_eq]; ring]
    rcases show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega with rfl | rfl | hd
    · norm_num [sharedShiftCriticalRate]
    · norm_num [sharedShiftCriticalRate]
    · exact (sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)).ne'
  apply (div_eq_iff hden).mpr
  simp only [sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  nlinarith

/-- With the convention `C_R = a`, the constant ratio `c*/C_R` equals `ρ/λ`. -/
theorem criticalDary_criticalConstant_div_laplaceRate (d : ℕ) (hd : 2 ≤ d) :
    Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) / (1 - sharedShiftCriticalTilt d) =
      sharedShiftCriticalTilt d / sharedShiftCriticalRate d := by
  have hs := criticalDaryField_sqrt_sq d
  have hlam := sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd))
  apply (div_eq_div_iff ha.ne' hlam.ne').mpr
  simp only [sharedShiftCriticalRate, sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  nlinarith

/-- With `C_R = a`, the ratio `c*/C_R` equals `d - 1 + √(d(d-1))`. -/
theorem criticalDary_criticalConstant_div_laplaceRate_eq (d : ℕ) (hd : 2 ≤ d) :
    Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) / (1 - sharedShiftCriticalTilt d) =
      (d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
  have hs := criticalDaryField_sqrt_sq d
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd))
  apply (div_eq_iff ha.ne').mpr
  simp only [sharedShiftCriticalTilt, ENNReal.toReal_natCast]
  nlinarith

private theorem criticalDaryField_lintegral_clock {lam s t₀ t₁ : ℝ} (hlam : 0 < lam)
    (hs : s < 1) (h₀ : -t₀ < lam) (h₁ : -t₁ < lam) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (s * p.1 - t₀ * p.2.1 - t₁ * p.2.2))
      ∂(expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure lam))) =
      ENNReal.ofReal (1 / (1 - s) * (lam / (lam + t₀)) * (lam / (lam + t₁))) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hpt : (fun p : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (Real.exp (s * p.1 - t₀ * p.2.1 - t₁ * p.2.2))) = fun p =>
      ENNReal.ofReal (Real.exp (s * p.1)) * (ENNReal.ofReal (Real.exp (-t₀ * p.2.1)) *
        ENNReal.ofReal (Real.exp (-t₁ * p.2.2))) := by
    funext p
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hE : AEMeasurable (fun e : ℝ => ENNReal.ofReal (Real.exp (s * e))) (expMeasure 1) := by
    fun_prop
  have hI₀ : AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-t₀ * y))) (expMeasure lam) := by
    fun_prop
  have hI₁ : AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-t₁ * y))) (expMeasure lam) := by
    fun_prop
  have hpair : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-t₀ * p.1)) *
      ENNReal.ofReal (Real.exp (-t₁ * p.2))) ((expMeasure lam).prod (expMeasure lam)) := by
    fun_prop
  rw [hpt, lintegral_prod_mul hE hpair, lintegral_prod_mul hI₀ hI₁,
    lintegral_expMeasure_exp_mul zero_lt_one hs,
    lintegral_expMeasure_exp_mul hlam (by linarith),
    lintegral_expMeasure_exp_mul hlam (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      have : 0 < 1 - s := by linarith
      positivity)]
  congr 1
  rw [sub_neg_eq_add, sub_neg_eq_add, mul_assoc]

private theorem criticalDaryField_exp_pair_moment (d : ℕ) (hd : 2 ≤ d) {i j : ℕ} (hij : i ≠ j) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (r.2 i + r.2 j)))
      ∂sharedShiftCriticalDaryLaw d hd) = ENNReal.ofReal (1 / (d : ℝ)) := by
  have hlam := sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)
  have hρ := (criticalDaryLaw_params d hd).rho_pos
  have hρhalf := (criticalDaryLaw_params d hd).rho_lt_half
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure hlam
  have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal
      (Real.exp (sharedShiftCriticalTilt d * (p.1 + p.2)))) := by fun_prop
  have h := lintegral_sharedShiftLaw_pair (Measure.dirac d) (expMeasure 1)
    (expMeasure (sharedShiftCriticalRate d)) hij hf
  change (∫⁻ r, _ ∂sharedShiftCriticalDaryLaw d hd) = _ at h
  have hfun : (fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (Real.exp
      (sharedShiftCriticalTilt d * ((p.1 - p.2.1) + (p.1 - p.2.2))))) = fun p =>
      ENNReal.ofReal (Real.exp ((2 * sharedShiftCriticalTilt d) * p.1 -
        sharedShiftCriticalTilt d * p.2.1 - sharedShiftCriticalTilt d * p.2.2)) := by
    funext p
    congr 2
    ring
  rw [hfun] at h
  refine h.trans ?_
  rw [criticalDaryField_lintegral_clock hlam (by linarith) (by linarith) (by linarith)]
  congr 1
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hda := criticalDary_rate_mul_eq_laplaceRate_sq d
  have hrate : 1 - 2 * sharedShiftCriticalTilt d = sharedShiftCriticalRate d := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  rw [hrate]
  field_simp [hlam.ne', hd0]
  nlinarith

/-- The ordered-pair exponential cross moment is `d - 1`. -/
theorem criticalDaryLaw_exp_orderedPair_moment (d : ℕ) (hd : 2 ≤ d) :
    (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d *
        (r.2 i.val + r.2 j.val))) ∂sharedShiftCriticalDaryLaw d hd) =
      ENNReal.ofReal ((d : ℝ) - 1) := by
  have hm (i j : ℕ) : Measurable (fun r : Reproduction => ENNReal.ofReal
      (Real.exp (sharedShiftCriticalTilt d * (r.2 i + r.2 j)))) := by fun_prop
  rw [lintegral_finsetSum _ (fun (i : Fin d) _ => Finset.measurable_fun_sum _
    (fun (j : Fin d) _ => hm i j))]
  have hpair (i j : Fin d) (hj : j ∈ Finset.univ.erase i) :
      (∫⁻ r, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (r.2 i + r.2 j)))
        ∂sharedShiftCriticalDaryLaw d hd) = ENNReal.ofReal (1 / (d : ℝ)) :=
    criticalDaryField_exp_pair_moment d hd (fun h => Finset.ne_of_mem_erase hj (Fin.ext h.symm))
  trans ∑ i : Fin d, ∑ _j ∈ Finset.univ.erase i, ENNReal.ofReal (1 / (d : ℝ))
  · apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_finsetSum _ (fun (j : Fin d) _ => hm i j)]
    exact Finset.sum_congr rfl (fun j hj => hpair i j hj)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  simp only [Finset.sum_const, Finset.card_erase_of_mem, Finset.mem_univ, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  field_simp

private theorem criticalDaryField_ae_count (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ u, (ω u).1 = d := by
  refine ae_forall_count_eq _ d ?_
  exact criticalDaryLaw_count d hd

private theorem criticalDaryField_ae_totalSurviving_ne_top (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), totalSurvivingProgeny x ω ≠ ⊤ := by
  by_cases hx : 0 ≤ x
  · have hm := criticalDaryField_one_lt_mean hd
    have hmean := offspringMean_dirac_natCast d
    have hI : exponentialIntensity (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) = 1 := by
      have hmean := offspringMean_dirac_natCast d
      simpa only [sharedShiftCriticalDaryLaw, hmean] using
        exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) hm
    have : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d)) := isProbabilityMeasure_tiltedStepLaw_of_eq_one _ hI
    have hwalk : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)),
        firstNegative (walkPositions x ξ) ≠ ⊤ := by
      simpa only [sharedShiftCriticalDaryLaw, hmean] using
        critical_firstNegative_ne_top_ae (Measure.dirac d) hm hx
    exact ae_totalSurvivingProgeny_ne_top_of_tendsto _ x
      (tendsto_lintegral_card_survivingGeneration _
        (CriticalDaryAHZAux.criticalDary_tilt_pos d hd).le hI hwalk)
  · exact Filter.Eventually.of_forall fun ω => by
      rw [totalSurvivingProgeny_eq_zero_of_neg (lt_of_not_ge hx)]
      exact ENNReal.zero_ne_top

/-- First strict lower-exit progeny is almost surely finite at every real start. -/
theorem ae_criticalDaryFirstNegativeProgeny_ne_top (d : ℕ) (hd : 2 ≤ d) (t : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      firstNegativeProgeny t ω ≠ ⊤ := by
  filter_upwards [criticalDaryField_ae_count d hd, criticalDaryField_ae_totalSurviving_ne_top d hd t] with ω hdeg hfin
  rw [firstNegativeProgeny_eq_one_add_mul (by omega) hdeg hfin]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by finiteness) hfin⟩

/-- The critical `d`-ary strict undershoot has exponential law `Exp(a)`. The zero value assigned
when no strict entrance exists is a totalization convention: that event is null by
`critical_firstNegative_ne_top_ae` at `dirac d`, and the proof uses the existing map theorem. -/
theorem criticalDaryStepLaw_map_undershoot (d : ℕ) (hd : 2 ≤ d) :
    (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) =
        expMeasure (1 - sharedShiftCriticalTilt d) := by
  have hm := criticalDaryField_one_lt_mean hd
  have hmean := offspringMean_dirac_natCast d
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd))
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  have h := map_firstNegativeUndershoot_sharedShiftCritical (Measure.dirac d) hm (x := 0) le_rfl
  rw [criticalDaryField_laplaceRate_eq]
  simpa only [criticalDaryStepLaw, sharedShiftCriticalDaryLaw, hmean] using h

/-- For every `a > 0`, the affine weight is killed-harmonic for `laplaceLaw a`: it is measurable,
vanishes below zero, is positive on nonnegative starts, satisfies the unnormalized killed
integral identity, and is bounded on every compact nonnegative interval. -/
theorem isKilledHarmonic_laplaceLaw_affine {a : ℝ} (ha : 0 < a) :
    let h : ℝ → ℝ := fun y => if 0 ≤ y then 1 + a * y else 0
    Measurable h ∧
      (∀ y < 0, h y = 0) ∧
      (∀ y, 0 ≤ y → 0 < h y) ∧
      (∀ y, 0 ≤ y →
        (∫⁻ z, ENNReal.ofReal (if 0 ≤ y + z then h (y + z) else 0) ∂laplaceLaw a) =
          ENNReal.ofReal (h y)) ∧
      ∀ L, BddAbove (h '' Set.Icc 0 L) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const
  · intro y hy
    simp [not_le_of_gt hy]
  · intro y hy
    simp only [hy, ite_true]
    positivity
  · intro y hy
    simp only [hy, ite_true]
    have heq (z : ℝ) : (if 0 ≤ y + z then
        (if 0 ≤ y + z then 1 + a * (y + z) else 0) else 0) =
        (if 0 ≤ y + z then 1 + a * (y + z) else 0) := by
      by_cases hz : 0 ≤ y + z
      · simp [hz]
      · simp [hz]
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (CriticalDaryField.integrable ha hy) (ae_of_all _ fun z => by
        by_cases hz : 0 ≤ y + z
        · simp only [hz, ite_true]
          positivity
        · simp [hz])]
    rw [CriticalDaryField.total_integral ha hy]
  · intro L
    refine ⟨1 + a * L, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [hy.1, ite_true]
    have := mul_le_mul_of_nonneg_left hy.2 ha.le
    linarith

/-- The critical affine weight satisfies all five killed-harmonic clauses for the critical
`d`-ary step law, by the generic Laplace theorem and `criticalDaryStepLaw_eq_laplaceLaw`. -/
theorem criticalDary_laplaceLaw_killedHarmonic (d : ℕ) (hd : 2 ≤ d) :
    let a := 1 - sharedShiftCriticalTilt d
    let h : ℝ → ℝ := fun y => if 0 ≤ y then 1 + a * y else 0
    Measurable h ∧
      (∀ y < 0, h y = 0) ∧
      (∀ y, 0 ≤ y → 0 < h y) ∧
      (∀ y, 0 ≤ y →
        (∫⁻ z, ENNReal.ofReal (if 0 ≤ y + z then h (y + z) else 0)
          ∂criticalDaryStepLaw d hd) = ENNReal.ofReal (h y)) ∧
      ∀ L, BddAbove (h '' Set.Icc 0 L) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd))
  rw [criticalDaryStepLaw_eq_laplaceLaw d hd]
  exact isKilledHarmonic_laplaceLaw_affine ha

private theorem criticalDaryField_laplace_singleton {a x : ℝ} : laplaceLaw a {x} = 0 := by
  rw [laplaceLaw, withDensity_apply _ (measurableSet_singleton x)]
  simp

private theorem criticalDaryField_laplace_symm {a : ℝ} (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂laplaceLaw a) = ∫⁻ z, F (-z) ∂laplaceLaw a := by
  let D : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (a / 2 * Real.exp (-a * |z|))
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hneg (G : ℝ → ℝ≥0∞) (hG : Measurable G) : (∫⁻ z, G (-z)) = ∫⁻ z, G z := by
    nth_rewrite 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    exact (lintegral_map hG measurable_neg).symm
  rw [laplaceLaw]
  change (∫⁻ z, F z ∂volume.withDensity D) = ∫⁻ z, (F ∘ Neg.neg) z ∂volume.withDensity D
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF,
    lintegral_withDensity_eq_lintegral_mul _ hD (hF.comp measurable_neg)]
  have h := hneg (fun z => D (-z) * F (-z))
    ((hD.comp measurable_neg).mul (hF.comp measurable_neg))
  simpa only [neg_neg, D, abs_neg, Pi.mul_apply, Function.comp_apply] using h

/-- The affine weight is strictly killed-harmonic for the reflected critical `d`-ary walk. Only
positive arguments are constrained; Laplace symmetry and zero endpoint mass give the identity. -/
theorem criticalDaryStepLaw_strictlyKilledHarmonic_reflected (d : ℕ) (hd : 2 ≤ d) :
    let a := 1 - sharedShiftCriticalTilt d
    let h : ℝ → ℝ := fun y => if 0 ≤ y then 1 + a * y else 0
    Measurable h ∧
      (∀ y, 0 < y → 0 < h y) ∧
      ∀ y, 0 < y →
        (∫⁻ z, ENNReal.ofReal (if 0 < y + z then h (y + z) else 0)
          ∂(criticalDaryStepLaw d hd).map (fun z => -z)) = ENNReal.ofReal (h y) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd))
  obtain ⟨hmeas, -, hpos, hharm, -⟩ := criticalDary_laplaceLaw_killedHarmonic d hd
  dsimp only at hmeas hpos hharm
  rw [criticalDaryStepLaw_eq_laplaceLaw d hd] at hharm
  refine ⟨hmeas, fun y hy => hpos y hy.le, fun y hy => ?_⟩
  rw [criticalDaryStepLaw_eq_laplaceLaw d hd]
  let F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (if 0 < y + z then (if 0 ≤ y + z then
      1 + (1 - sharedShiftCriticalTilt d) * (y + z) else 0) else 0)
  let G : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (if 0 ≤ y + z then (if 0 ≤ y + z then
      1 + (1 - sharedShiftCriticalTilt d) * (y + z) else 0) else 0)
  have hF : Measurable F := by
    dsimp [F]
    apply ENNReal.measurable_ofReal.comp
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.add measurable_id))
      (Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_id))
        (by fun_prop) measurable_const) measurable_const
  have hG : Measurable G := by
    dsimp [G]
    apply ENNReal.measurable_ofReal.comp
    exact Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_id))
      (Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_id))
        (by fun_prop) measurable_const) measurable_const
  change (∫⁻ z, F z ∂(laplaceLaw (1 - sharedShiftCriticalTilt d)).map (fun z => -z)) = _
  rw [lintegral_map hF measurable_neg]
  change (∫⁻ z, F (-z) ∂laplaceLaw (1 - sharedShiftCriticalTilt d)) = _
  rw [← criticalDaryField_laplace_symm F hF]
  have hne : ∀ᵐ z ∂laplaceLaw (1 - sharedShiftCriticalTilt d), z ≠ -y := by
    apply ae_iff.mpr
    simpa using (criticalDaryField_laplace_singleton (a := 1 - sharedShiftCriticalTilt d) (x := -y))
  have hFG : F =ᵐ[laplaceLaw (1 - sharedShiftCriticalTilt d)] G := by
    filter_upwards [hne] with z hz
    by_cases hp : 0 < y + z
    · simp [F, G, hp, hp.le]
    · have hn : ¬0 ≤ y + z := by
        intro hn
        apply hz
        have : y + z = 0 := le_antisymm (le_of_not_gt hp) hn
        linarith
      simp [F, G, hp, hn]
  rw [lintegral_congr_ae hFG]
  have h := hharm y hy.le
  change (∫⁻ z, G z ∂laplaceLaw (1 - sharedShiftCriticalTilt d)) =
    ENNReal.ofReal (if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) at h
  rw [h]

/-- Corollary of `stoppedRenewal_sharedShiftCritical_eq`, transported through the step-law and
rate identities: the stopped-renewal value is `R(x) = 1 + a*x` for nonnegative `x`. -/
theorem criticalDary_stoppedRenewal_eq_affine (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
      criticalDaryStepLaw_probability d hd
    stoppedRenewal (criticalDaryStepLaw d hd) x =
      ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * x) := by
  have hm := criticalDaryField_one_lt_mean hd
  have hmean := offspringMean_dirac_natCast d
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  have h := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac d) hm hx
  rw [criticalDaryField_laplaceRate_eq]
  have harith : 1 + (1 + sharedShiftCriticalRate d) * x / 2 =
      1 + (1 + sharedShiftCriticalRate d) / 2 * x := by ring
  dsimp only at h
  simp only [hmean] at h
  rw [harith] at h
  simpa only [criticalDaryStepLaw, sharedShiftCriticalDaryLaw, hmean] using h

private theorem criticalDaryField_integral_expMeasure_eq_integral_Ioi {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ x, g x ∂expMeasure r) = ∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * g x := by
  change (∫ x, g x ∂volume.withDensity (exponentialPDF r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (exponentialPDF r) from (measurable_exponentialPDFReal r).ennreal_ofReal)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  calc
    (∫ x, (exponentialPDF r x).toReal • g x) =
        ∫ x in Set.Ici 0, r * Real.exp (-(r * x)) * g x := by
      conv_rhs => rw [← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx)]
        simp only [smul_eq_mul]
        rw [exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le)]
      · have hxneg : x < 0 := lt_of_not_ge hx
        rw [exponentialPDF_of_neg hxneg]
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
    _ = _ := integral_Ici_eq_integral_Ioi

private theorem criticalDaryField_memLp_id_expMeasure {r : ℝ} (hr : 0 < r) : MemLp id 2 (expMeasure r) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact integrable_pow_of_integrable_exp_mul (X := id) (t := r / 2) (by positivity)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr (by linarith : r / 2 < r)).1)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr
      (by linarith : -(r / 2) < r)).1) 2

private theorem criticalDaryField_integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    (∫ x, x ∂expMeasure r) = 1 / r := by
  rw [show (∫ x, x ∂expMeasure r) = ∫ x, id x ∂expMeasure r from rfl,
    criticalDaryField_integral_expMeasure_eq_integral_Ioi hr]
  calc
    (∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * id x) =
        r * ∫ x in Set.Ioi 0, x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [id_eq]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    _ = r * ((1 / r) ^ (2 : ℝ) * Real.Gamma 2) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    _ = 1 / r := by
      rw [show Real.Gamma 2 = 1 by norm_num [Real.Gamma_add_one, Real.Gamma_one]]
      rw [Real.rpow_two]
      field_simp

private theorem criticalDaryField_undershootRate_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
      (sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd))

/-- The strict undershoot is integrable under the iid critical `d`-ary step law. -/
theorem integrable_criticalDaryHighStartUndershoot (d : ℕ) (hd : 2 ≤ d) :
    Integrable (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
      (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 - sharedShiftCriticalTilt d)) :=
    isProbabilityMeasure_expMeasure (criticalDaryField_undershootRate_pos d hd)
  have h := (criticalDaryField_memLp_id_expMeasure (criticalDaryField_undershootRate_pos d hd)).integrable (by norm_num)
  rw [← criticalDaryStepLaw_map_undershoot d hd] at h
  change Integrable (id ∘ fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
    (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd))
  exact h.comp_measurable (measurable_firstNegativeUndershoot_walkPositions 0)

/-- The exponentially weighted strict undershoot is integrable. -/
theorem integrable_criticalDaryHighStartExpUndershoot (d : ℕ) (hd : 2 ≤ d) :
    Integrable (fun ξ : ℕ → ℝ => Real.exp (sharedShiftCriticalTilt d *
      firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) := by
  have hp := criticalDaryLaw_params d hd
  have hlt : sharedShiftCriticalTilt d < 1 - sharedShiftCriticalTilt d := by
    rw [← hp.a_eq]
    exact hp.rho_lt_a
  let _ : IsProbabilityMeasure (expMeasure (1 - sharedShiftCriticalTilt d)) :=
    isProbabilityMeasure_expMeasure (criticalDaryField_undershootRate_pos d hd)
  have h := (BGW.Probability.integral_exp_mul_expMeasure (criticalDaryField_undershootRate_pos d hd) hlt).1
  rw [← criticalDaryStepLaw_map_undershoot d hd] at h
  change Integrable ((fun x : ℝ => Real.exp (sharedShiftCriticalTilt d * x)) ∘
    fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
      (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd))
  exact h.comp_measurable (measurable_firstNegativeUndershoot_walkPositions 0)

/-- The mean strict undershoot is strictly positive under the iid step law. -/
theorem criticalDaryHighStartMeanUndershoot_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd) := by
  calc
    0 < 1 / (1 - sharedShiftCriticalTilt d) := one_div_pos.mpr (criticalDaryField_undershootRate_pos d hd)
    _ = ∫ x, x ∂expMeasure (1 - sharedShiftCriticalTilt d) :=
      (criticalDaryField_integral_id_expMeasure (criticalDaryField_undershootRate_pos d hd)).symm
    _ = ∫ x, x ∂(Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)).map
        (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) := by
      rw [criticalDaryStepLaw_map_undershoot d hd]
    _ = _ := integral_map (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
      aestronglyMeasurable_id

/-- For each `d`, one finite bound holds for the ordered distinct pairs in a root litter. This
is a corollary of `criticalDaryLaw_sibling_bound`, transported by the `rfl` law equality and
`a = (1 + λ)/2`, and supplies exactly the premise of `lower_exit_sq_bound`. -/
theorem criticalDaryLaw_sibling_sum_moment_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
      (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        ENNReal.ofReal
          (jumpWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d)
              (r.2 i.val) *
            jumpWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d)
              (r.2 j.val)) ∂sharedShiftCriticalDaryLaw d hd) ≤
        ENNReal.ofReal K := by
  simp only [criticalDaryField_law_eq, criticalDaryField_laplaceRate_eq]
  exact criticalDaryLaw_sibling_bound d hd

private theorem criticalDaryField_generation_card (d : ℕ) (ω : ReproductionField)
    (hω : ∀ u, (ω u).1 = d) (n : ℕ) : (generation (tree ω) n).card = d ^ n := by
  induction n generalizing ω with
  | zero => simp [generation]
  | succ n ih =>
    change generationSize (tree ω) (n + 1) = d ^ (n + 1)
    rw [generationSize_succ_eq_sum]
    have hdeg : degree (tree ω) = d := hω []
    rw [hdeg]
    calc
      (∑ j : Fin d, generationSize (child (tree ω) (j.val + 1)) n) = ∑ _j : Fin d, d ^ n := by
        apply Finset.sum_congr rfl
        intro j _
        rw [child_tree_eq ω (by rw [hω []]; omega)]
        change (generation (tree (subfield ω (j.val + 1))) n).card = d ^ n
        exact ih (subfield ω (j.val + 1)) (fun u => hω ((j.val + 1) :: u))
      _ = d ^ (n + 1) := by simp [pow_succ, Nat.mul_comm]

/-- Almost surely, every generation of the critical deterministic `d`-ary field is nonempty. -/
theorem ae_criticalDary_generation_nonempty (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      ∀ n : ℕ, (generation (tree ω) n).Nonempty := by
  filter_upwards [criticalDaryField_ae_count d hd] with ω hω n
  rw [← Finset.card_pos, criticalDaryField_generation_card d ω hω n]
  positivity

/-- Deterministic `d`-ary reproduction has every finite offspring moment. -/
theorem criticalDary_offspring_memLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0) :
    MemLp (fun r : Reproduction => (r.1 : ℝ)) p (sharedShiftCriticalDaryLaw d hd) := by
  have h : MemLp (fun n : ℕ => (n : ℝ)) p (Measure.dirac d) := memLp_dirac (by simp)
  rw [← criticalDaryLaw_count d hd, ← criticalDaryField_law_eq] at h
  change MemLp ((fun n : ℕ => (n : ℝ)) ∘ Prod.fst) p (sharedShiftCriticalDaryLaw d hd)
  exact h.comp_of_map measurable_fst.aemeasurable

private theorem criticalDaryField_exponentialIntensity_eq (d : ℕ) (hd : 2 ≤ d) {t : ℝ}
    (ht : -sharedShiftCriticalRate d < t ∧ t < 1) :
    exponentialIntensity (sharedShiftCriticalDaryLaw d hd) t = (d : ℝ≥0∞) * ENNReal.ofReal
      (sharedShiftCriticalRate d / ((1 - t) * (sharedShiftCriticalRate d + t))) := by
  have hlam := sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure hlam
  simpa only [sharedShiftCriticalDaryLaw, offspringMean_dirac_natCast] using
    exponentialIntensity_sharedShiftLaw_exp (Measure.dirac d) hlam ht

/-- The exponential intensity is uniformly bounded on a closed neighbourhood of zero and the
critical tilt, discharging the BK exponential-moment hypothesis. -/
theorem criticalDary_exponentialMoment_bounded (d : ℕ) (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0,
      ∀ t ∈ Set.Icc (-δ) (sharedShiftCriticalTilt d + δ),
        exponentialIntensity (sharedShiftCriticalDaryLaw d hd) t ≤ (M : ℝ≥0∞) := by
  have hlam := sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)
  have hρ := sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd)
  let δ := min (sharedShiftCriticalRate d / 2) ((1 - sharedShiftCriticalTilt d) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδlam : δ < sharedShiftCriticalRate d := (min_le_left _ _).trans_lt (by linarith)
  have hδρ : δ < 1 - sharedShiftCriticalTilt d := (min_le_right _ _).trans_lt (by linarith)
  let B := sharedShiftCriticalRate d /
    ((1 - sharedShiftCriticalTilt d - δ) * (sharedShiftCriticalRate d - δ))
  have hBden : 0 < (1 - sharedShiftCriticalTilt d - δ) * (sharedShiftCriticalRate d - δ) :=
    mul_pos (by linarith) (by linarith)
  have hB : 0 < B := div_pos hlam hBden
  let C := (d : ℝ) * B
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hB.le
  refine ⟨δ, hδ, ⟨⟨C, hC⟩, ?_⟩⟩
  intro t ht
  have ht' : -sharedShiftCriticalRate d < t ∧ t < 1 := by
    rw [Set.mem_Icc] at ht
    constructor <;> linarith [ht.1, ht.2]
  have h₁ : 1 - sharedShiftCriticalTilt d - δ ≤ 1 - t := by
    rw [Set.mem_Icc] at ht
    linarith [ht.2]
  have h₂ : sharedShiftCriticalRate d - δ ≤ sharedShiftCriticalRate d + t := by
    rw [Set.mem_Icc] at ht
    linarith [ht.1]
  have hq : sharedShiftCriticalRate d / ((1 - t) * (sharedShiftCriticalRate d + t)) ≤ B :=
    div_le_div_of_nonneg_left hlam.le hBden
      (mul_le_mul h₁ h₂ (by linarith) (by linarith [ht'.2]))
  rw [criticalDaryField_exponentialIntensity_eq d hd ht']
  calc
    (d : ℝ≥0∞) * ENNReal.ofReal
        (sharedShiftCriticalRate d / ((1 - t) * (sharedShiftCriticalRate d + t))) ≤
        (d : ℝ≥0∞) * ENNReal.ofReal B :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hq)
    _ = ENNReal.ofReal C := by
      rw [show C = (d : ℝ) * B from rfl, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ = ENNReal.ofNNReal (NNReal.mk C hC) := ENNReal.ofReal_eq_coe_nnreal hC

/-- The critical `d`-ary tilted step law has full topological support. -/
theorem criticalDaryStepLaw_support (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryStepLaw d hd).support = Set.univ := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := criticalDaryField_undershootRate_pos d hd
  rw [criticalDaryStepLaw_eq_laplaceLaw d hd, laplaceLaw]
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal
    ((1 - sharedShiftCriticalTilt d) / 2 * Real.exp (-(1 - sharedShiftCriticalTilt d) * |u|))
  change (volume.withDensity f).support = Set.univ
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hfpos (u : ℝ) : f u ≠ 0 := by
    dsimp [f]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (Real.exp_pos _))).ne'
  let _ : Measure.IsOpenPosMeasure (volume.withDensity f) := ⟨fun U hU hUne hzero => by
    have hnull := (withDensity_apply_eq_zero hf).mp hzero
    simp only [hfpos, ne_eq, not_false_eq_true, Set.ofPred_true, Set.univ_inter] at hnull
    exact hU.measure_ne_zero volume hUne hnull⟩
  exact Measure.support_eq_univ

private theorem criticalDaryField_hasDerivAt_sharedShiftPsi (d : ℕ) (hd : 2 ≤ d) {t : ℝ}
    (ht : -sharedShiftCriticalRate d < t ∧ t < 1) :
    HasDerivAt (sharedShiftPsi d (sharedShiftCriticalRate d))
      (1 / (1 - t) - 1 / (sharedShiftCriticalRate d + t)) t := by
  have hlam := sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)
  have h₁ : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
  have h₂ : sharedShiftCriticalRate d + t ≠ 0 := by linarith [ht.1]
  have hq := ((hasDerivAt_const t (sharedShiftCriticalRate d)).div
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
      ((hasDerivAt_const t (sharedShiftCriticalRate d)).add (hasDerivAt_id t)))
    (mul_ne_zero h₁ h₂)).log (div_ne_zero hlam.ne' (mul_ne_zero h₁ h₂))
  have h := (hasDerivAt_const t (Real.log (d : ℝ))).add hq
  simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_mul, zero_sub, zero_add, mul_one] at h
  unfold sharedShiftPsi
  simp only [ENNReal.toReal_natCast]
  convert h using 1
  · funext y
    rfl
  · have h₃ : sharedShiftCriticalRate d - sharedShiftCriticalRate d * t + t - t ^ 2 ≠ 0 := by
      rw [show sharedShiftCriticalRate d - sharedShiftCriticalRate d * t + t - t ^ 2 =
        (1 - t) * (sharedShiftCriticalRate d + t) by ring]
      exact mul_ne_zero h₁ h₂
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, id_eq]
    field_simp [hlam.ne', h₁, h₂, h₃]
    ring

/-- The critical `d`-ary tilt is a zero of the derivative of `sharedShiftPsi d λ`. -/
theorem hasDerivAt_sharedShiftPsi_criticalDaryTilt (d : ℕ) (hd : 2 ≤ d) :
    HasDerivAt (sharedShiftPsi d (sharedShiftCriticalRate d)) 0
      (sharedShiftCriticalTilt d) := by
  have h := criticalDaryField_hasDerivAt_sharedShiftPsi d hd
    (t := sharedShiftCriticalTilt d)
    ⟨neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt (one_lt_toReal_natCast hd),
      sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd)⟩
  have heq : 1 - sharedShiftCriticalTilt d =
      sharedShiftCriticalRate d + sharedShiftCriticalTilt d := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  rw [heq, sub_self] at h
  exact h

end BGW.BranchingRandomWalk
