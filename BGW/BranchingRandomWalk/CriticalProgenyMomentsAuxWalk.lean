/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAux
import BGW.BranchingRandomWalk.CriticalUndershoot

/-!
# Change of measure for critical binary progeny estimates
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

private theorem lintegral_pathIntensity_tilt
    (R : Measure Reproduction) [IsProbabilityMeasure R] (t : ℝ)
    (ht : exponentialIntensity R t = 1) (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ y, F y ∂pathIntensity R n) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * F y
        ∂Measure.pi (fun _ : Fin n => tiltedStepLaw R t) := by
  let ν := tiltedStepLaw R t
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one R ht
  have hstep {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ y, f y ∂intensity R) = ∫⁻ y, ENNReal.ofReal (Real.exp (-t * y)) * f y ∂ν := by
    rw [show ν = weightedIntensity R t from
      tiltedStepLaw_of_exponentialIntensity_eq_one R ht, weightedIntensity,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    apply lintegral_congr
    intro y
    simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  change _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * F y
    ∂Measure.pi (fun _ : Fin n => ν)
  induction n with
  | zero =>
    rw [pathIntensity_zero, Measure.pi_of_empty (fun _ : Fin 0 => ν) Fin.elim0]
    simp
  | succ n ih =>
    have hpi : Measure.pi (fun _ : Fin (n + 1) => ν) =
        (ν.prod (Measure.pi fun _ : Fin n => ν)).map (fun p => Fin.cons p.1 p.2) := by
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm.map_eq
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using h.symm
    rw [pathIntensity_succ, hpi, lintegral_map hF (by fun_prop),
      lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop),
      lintegral_prod _ (by fun_prop), hstep (by fun_prop)]
    apply lintegral_congr
    intro y
    have hm : Measurable (fun z : Fin n → ℝ => F (Fin.cons y z)) := by fun_prop
    rw [ih hm, ← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr
    intro z
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Fin.sum_cons]
    congr 3
    ring

private theorem binaryOffspringMean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by
  simp [offspringMean]

private theorem exponentialIntensity_binary :
    exponentialIntensity sharedShiftCriticalBinaryLawAux (sharedShiftCriticalTilt 2) = 1 := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [binaryOffspringMean]
    norm_num
  simpa only [binaryOffspringMean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac (2 : ℕ)) hm

private abbrev ν := tiltedStepLaw sharedShiftCriticalBinaryLawAux (sharedShiftCriticalTilt 2)

local instance : IsProbabilityMeasure ν :=
  isProbabilityMeasure_tiltedStepLaw_of_eq_one _ exponentialIntensity_binary

private theorem firstNegative_binary_ae {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν),
      firstNegative (walkPositions x ξ) ≠ ⊤ := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [binaryOffspringMean]
    norm_num
  simpa only [binaryOffspringMean] using
    critical_firstNegative_ne_top_ae (Measure.dirac (2 : ℕ)) hm hx

private def walkSurvival (x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ξ | ∀ k ≤ n, 0 ≤ walkPositions x ξ k}

private theorem measurableSet_walkSurvival (x : ℝ) (n : ℕ) :
    MeasurableSet (walkSurvival x n) := by
  unfold walkSurvival
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_walkPositions x k)

private theorem tendsto_walkSurvival (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => ν)) (walkSurvival x n))
      atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  have hzero : P (⋂ n, walkSurvival x n) = 0 := by
    rw [show (⋂ n, walkSurvival x n) = {ξ | ¬ξ ∉ ⋂ n, walkSurvival x n} by
      ext ξ; simp]
    rw [← ae_iff]
    filter_upwards [firstNegative_binary_ae hx] with ξ hξ
    intro hmem
    have hall (n : ℕ) : (n : ℕ∞) < firstNegative (walkPositions x ξ) :=
      (nonnegative_prefix_iff_lt_firstNegative _ n).mp (Set.mem_iInter.mp hmem n)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hξ
    exact (ne_of_lt (hall n)) hn
  rw [← hzero]
  exact tendsto_measure_iInter_atTop (fun n => (measurableSet_walkSurvival x n).nullMeasurableSet)
    (fun _ _ hnm _ hξ k hk => hξ k (hk.trans hnm)) ⟨0, measure_ne_top _ _⟩

private theorem pi_survivingPath_eq (x : ℝ) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => ν)) {y | SurvivingPath x y} =
      (Measure.infinitePi (fun _ : ℕ => ν)) (walkSurvival x n) := by
  have hm : Measurable (fun ξ : ℕ → ℝ => fun i : Fin n => ξ i) := by fun_prop
  have hmap : Measure.map (fun ξ : ℕ → ℝ => fun i : Fin n => ξ i)
      (Measure.infinitePi fun _ : ℕ => ν) = Measure.pi (fun _ : Fin n => ν) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => (i : ℕ))
      Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [← hmap, Measure.map_apply hm (measurableSet_survivingPath x n)]
  congr 1
  ext ξ
  exact (survivingPath_iff_lt_firstNegative x ξ n).trans
    (nonnegative_prefix_iff_lt_firstNegative _ n).symm

private theorem tendsto_lintegral_card_survivingGeneration (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => ∫⁻ ω, (survivingGeneration x ω n).card
      ∂fieldLaw sharedShiftCriticalBinaryLawAux) atTop (𝓝 0) := by
  let t := sharedShiftCriticalTilt 2
  have ht : 0 ≤ t := (sharedShiftCriticalTilt_pos (by norm_num)).le
  have hlim := ENNReal.Tendsto.const_mul (tendsto_walkSurvival x hx)
    (a := ENNReal.ofReal (Real.exp (t * x))) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro n
  dsimp only
  have hm : Measurable ({y | SurvivingPath x y}.indicator (1 : (Fin n → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_survivingPath x n)
  rw [lintegral_card_survivingGeneration, ← pi_survivingPath_eq,
    ← lintegral_indicator_one (measurableSet_survivingPath x n),
    ← lintegral_indicator_one (measurableSet_survivingPath x n),
    lintegral_pathIntensity_tilt _ t exponentialIntensity_binary n hm,
    ← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ {y | SurvivingPath x y}
  · have hlast := hy (Fin.last n)
    rw [pathPositions_last] at hlast
    simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  · simp [Set.indicator_of_notMem hy]

end BGW.BranchingRandomWalk.CriticalProgenyMoments
