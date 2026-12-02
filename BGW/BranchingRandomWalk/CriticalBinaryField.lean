/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import BGW.BranchingRandomWalk.CriticalBinaryRate
public import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.Probability.ExponentialSums
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The critical binary derivative martingale field

For the critical binary shared-shift branching random walk started at zero, the derivative
martingale sums the weighted positions in each generation at the critical exponential tilt.
Its totalized pointwise limit is selected by `limUnder`; on divergent paths this is an
unspecified deterministic choice.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The critical exponential tilt for deterministic binary reproduction. -/
@[expose] def criticalBinaryTilt : ℝ := sharedShiftCriticalTilt 2

/-- The tilted one-step law of the critical-binary auxiliary walk. -/
@[expose] def criticalBinaryStepLaw : Measure ℝ :=
  tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)

/-- The critical-binary tilted step law is a probability measure. -/
theorem criticalBinaryStepLaw_probability :
    IsProbabilityMeasure criticalBinaryStepLaw := by
  apply isProbabilityMeasure_tiltedStepLaw_of_eq_one
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [offspringMean]
  simpa [criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, offspringMean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm

/-! ## Shared critical binary rate and undershoot -/

/-- The critical binary rate is `3 - 2 * sqrt 2`. -/
theorem criticalBinaryRate_eq : criticalBinaryRate = 3 - 2 * Real.sqrt 2 := by
  norm_num [criticalBinaryRate, sharedShiftCriticalRate]

/-- The critical binary tilt is `sqrt 2 - 1`. -/
theorem criticalBinaryTilt_eq : criticalBinaryTilt = Real.sqrt 2 - 1 := by
  norm_num [criticalBinaryTilt, sharedShiftCriticalTilt]
  ring

/-- The critical binary tilt is positive. -/
theorem criticalBinaryTilt_pos : 0 < criticalBinaryTilt := by
  exact sharedShiftCriticalTilt_pos (by norm_num)

/-- For every real start, the number of first strict lower exits is almost surely finite under
the critical binary field law. -/
theorem ae_firstNegativeProgeny_ne_top (t : ℝ) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, firstNegativeProgeny t ω ≠ ⊤ := by
  have hbin : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
    rw [ae_all_iff]
    intro u
    have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
        sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
    have h : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => (ω u).1) =
        Measure.dirac 2 := by
      rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
        sharedShiftCriticalBinaryLaw_map_fst]
    have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
      measurable_fst.comp (measurable_pi_apply u)
    have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
    rw [← ae_map_iff hm.aemeasurable hs, h, ae_dirac_iff hs]
  filter_upwards [hbin, ae_totalSurvivingProgeny_ne_top t] with ω hb hf
  rw [firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary hb hf]
  exact ENNReal.add_ne_top.mpr ⟨hf, ENNReal.one_ne_top⟩

/-- The critical-binary strict undershoot has an exponential law. -/
theorem criticalBinaryStepLaw_map_undershoot :
    (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) =
        expMeasure ((1 + criticalBinaryRate) / 2) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by
    simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [hmean]
    norm_num
  simpa only [criticalBinaryStepLaw, criticalBinaryRate, criticalBinaryTilt,
    sharedShiftCriticalBinaryLaw, hmean] using
    map_firstNegativeUndershoot_sharedShiftCritical
      (Measure.dirac (2 : ℕ)) hm (x := 0) le_rfl

private theorem criticalBinaryUndershootRate_pos : 0 < (1 + criticalBinaryRate) / 2 := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  positivity

private theorem criticalBinaryTilt_lt_undershootRate :
    criticalBinaryTilt < (1 + criticalBinaryRate) / 2 := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  rw [show criticalBinaryTilt = (1 - criticalBinaryRate) / 2 from sharedShiftCriticalTilt_eq _]
  linarith

private theorem derivativeMartingaleLeaf_integral_expMeasure_eq_integral_Ioi
    {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ x, g x ∂expMeasure r) = ∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * g x := by
  change (∫ x, g x ∂volume.withDensity (exponentialPDF r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (exponentialPDF r) from
      (measurable_exponentialPDFReal r).ennreal_ofReal)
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

private theorem derivativeMartingaleLeaf_memLp_id_expMeasure
    {r : ℝ} (hr : 0 < r) : MemLp id 2 (expMeasure r) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact integrable_pow_of_integrable_exp_mul (X := id) (t := r / 2) (by positivity)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr (by linarith : r / 2 < r)).1)
    (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr
      (by linarith : -(r / 2) < r)).1) 2

private theorem derivativeMartingaleLeaf_integral_id_expMeasure
    {r : ℝ} (hr : 0 < r) : (∫ x, x ∂expMeasure r) = 1 / r := by
  rw [show (∫ x, x ∂expMeasure r) = ∫ x, id x ∂expMeasure r from rfl,
    derivativeMartingaleLeaf_integral_expMeasure_eq_integral_Ioi hr]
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

/-- The strict undershoot is integrable under the infinite iid critical binary step law. -/
theorem integrable_criticalHighStartUndershoot :
    Integrable (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) := by
  let _ : IsProbabilityMeasure (expMeasure ((1 + criticalBinaryRate) / 2)) :=
    isProbabilityMeasure_expMeasure criticalBinaryUndershootRate_pos
  have h := (derivativeMartingaleLeaf_memLp_id_expMeasure
    criticalBinaryUndershootRate_pos).integrable (by norm_num)
  rw [← criticalBinaryStepLaw_map_undershoot] at h
  change Integrable (id ∘ fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
    (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw))
  exact h.comp_measurable (measurable_firstNegativeUndershoot_walkPositions 0)

/-- The exponentially weighted strict undershoot is integrable under the same iid step law. -/
theorem integrable_criticalHighStartExpUndershoot :
    Integrable (fun ξ : ℕ → ℝ => Real.exp (criticalBinaryTilt *
      firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) := by
  let _ : IsProbabilityMeasure (expMeasure ((1 + criticalBinaryRate) / 2)) :=
    isProbabilityMeasure_expMeasure criticalBinaryUndershootRate_pos
  have h := (BGW.Probability.integral_exp_mul_expMeasure criticalBinaryUndershootRate_pos
    criticalBinaryTilt_lt_undershootRate).1
  rw [← criticalBinaryStepLaw_map_undershoot] at h
  change Integrable ((fun x : ℝ => Real.exp (criticalBinaryTilt * x)) ∘
    fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw))
  exact h.comp_measurable (measurable_firstNegativeUndershoot_walkPositions 0)

/-- The mean strict undershoot is strictly positive under the infinite iid critical binary law. -/
theorem criticalHighStartMeanUndershoot_pos :
    0 < ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  calc
    0 < 1 / ((1 + criticalBinaryRate) / 2) := one_div_pos.mpr criticalBinaryUndershootRate_pos
    _ = ∫ x, x ∂expMeasure ((1 + criticalBinaryRate) / 2) :=
      (derivativeMartingaleLeaf_integral_id_expMeasure criticalBinaryUndershootRate_pos).symm
    _ = ∫ x, x ∂(Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
        (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) := by
      rw [criticalBinaryStepLaw_map_undershoot]
    _ = _ := integral_map (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
      aestronglyMeasurable_id

/-- The derivative martingale at generation `n`, in the original positions and at the actual
critical tilt. It sums over the unkilled branching random walk started at zero. Generation zero
contributes only the root at position zero, hence is zero; every empty generation also gives the
empty sum zero. -/
@[expose] def criticalDerivativeMartingale (n : ℕ) (ω : ReproductionField) : ℝ :=
  -(∑ u ∈ generation (tree ω) n,
    position 0 ω u * Real.exp (criticalBinaryTilt * position 0 ω u))

/-- The totalized generation derivative-martingale limit. On convergent paths, `limUnder` selects
the unique limit; on divergent paths, it is an unspecified deterministic `Classical.epsilon`
choice, not an independent random limit or a liminf. The almost-sure convergence theorem gives it
probabilistic meaning. -/
@[expose] def criticalDerivativeMartingaleLimit (ω : ReproductionField) : ℝ :=
  limUnder atTop (fun n : ℕ => criticalDerivativeMartingale n ω)

end BGW.BranchingRandomWalk
