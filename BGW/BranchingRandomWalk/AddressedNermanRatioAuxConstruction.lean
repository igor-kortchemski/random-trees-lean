/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract

import BGW.BranchingRandomWalk.FirstNegativeLineExpectationAux
import BGW.Probability.ExponentialRace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Intensity calculations for the addressed critical ladder

The strict undershoot law determines the tilt-one age distribution and its moments.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory BGW.LocallyFinite BGW.Probability
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- The critical binary tilt is strictly positive. -/
theorem ladderTilt_pos : 0 < criticalBinaryTilt :=
  sharedShiftCriticalTilt_pos (by norm_num)

/-- Discounting a measure that was weighted by the inverse discount restores the measure. -/
theorem withDensity_exp_neg_cancel (μ : Measure ℝ) :
    (μ.withDensity (fun u => ENNReal.ofReal (Real.exp u))).withDensity
      (fun u => ENNReal.ofReal (Real.exp (-u))) = μ := by
  rw [← withDensity_mul μ (by fun_prop) (by fun_prop)]
  have h : (fun u : ℝ => ENNReal.ofReal (Real.exp u)) *
      (fun u : ℝ => ENNReal.ofReal (Real.exp (-u))) = 1 := by
    funext u
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      add_neg_cancel, Real.exp_zero]
    simp
  rw [h, withDensity_one]

/-- The law of the tilt-one strict descending overshoot. -/
@[expose] def ageLaw : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map (fun ξ =>
    criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))

/-- The undiscounted tilt-one strict descending intensity. -/
@[expose] def intensity : Measure ℝ :=
  ageLaw.withDensity (fun u => ENNReal.ofReal (Real.exp u))

private theorem measurable_age :
    Measurable (fun ξ : ℕ → ℝ =>
      criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)) :=
  measurable_const.mul (measurable_firstNegativeUndershoot_walkPositions 0)

private theorem probability_ageLaw : IsProbabilityMeasure ageLaw := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  exact Measure.isProbabilityMeasure_map_iff
    measurable_age.aemeasurable |>.2
      inferInstance

private theorem map_undershoot :
    (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
      (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) =
        expMeasure (2 - Real.sqrt 2) := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by norm_num [hmean]
  have hr : (1 + sharedShiftCriticalRate 2) / 2 = 2 - Real.sqrt 2 := by
    norm_num [sharedShiftCriticalRate]
    ring
  simpa only [criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, hmean, hr] using
    map_firstNegativeUndershoot_sharedShiftCritical (Measure.dirac (2 : ℕ)) hm (le_refl 0)

private theorem ageLaw_eq :
    ageLaw = (expMeasure (2 - Real.sqrt 2)).map (fun x => criticalBinaryTilt * x) := by
  rw [← map_undershoot, Measure.map_map (by fun_prop)
    (measurable_firstNegativeUndershoot_walkPositions 0)]
  rfl

private theorem ageLaw_pos : ∀ᵐ u ∂ageLaw, 0 < u := by
  have hr : 0 < 2 - Real.sqrt 2 := by
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  let _ : IsProbabilityMeasure (expMeasure (2 - Real.sqrt 2)) :=
    isProbabilityMeasure_expMeasure hr
  have h : ∀ᵐ x ∂expMeasure (2 - Real.sqrt 2), x ∈ Set.Ioi (0 : ℝ) :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 <| by
      rw [expMeasure_Ioi_of_nonneg hr le_rfl]
      simp
  rw [ageLaw_eq, ae_map_iff (show Measurable (fun x : ℝ => criticalBinaryTilt * x) by
    fun_prop).aemeasurable measurableSet_Ioi]
  exact h.mono fun x hx => mul_pos ladderTilt_pos hx

/-- The exponential moment of the strict undershoot gives finite expected litter size. -/
theorem criticalLadderIntensity_finite : intensity Set.univ ≠ ⊤ := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by norm_num [offspringMean]
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have h := lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (Measure.dirac (2 : ℕ)) hm
  rw [intensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ageLaw, lintegral_map (by fun_prop) measurable_age]
  rw [show (∫⁻ ξ, ENNReal.ofReal (Real.exp
      (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ)))
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) =
        ENNReal.ofReal ((1 + sharedShiftCriticalRate 2) / (2 * sharedShiftCriticalRate 2)) by
    simpa only [criticalBinaryTilt, criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, hmean]
      using h]
  exact ENNReal.ofReal_ne_top

/-- No countable set carries the intensity, since scaling preserves the absence of atoms. -/
theorem criticalLadderIntensity_nonLattice :
    ∀ h : ℝ, 0 < h → intensity ((Set.range (fun n : ℕ => (n : ℝ) * h))ᶜ) ≠ 0 := by
  intro h _
  let L := Set.range (fun n : ℕ => (n : ℝ) * h)
  have hL : L.Countable := Set.countable_range _
  let _ : NullSingletonClass (expMeasure (2 - Real.sqrt 2)) :=
    nullSingletonClass_withDensity _
  have hm : Measurable fun x : ℝ => criticalBinaryTilt * x := by fun_prop
  have hi : Function.Injective fun x : ℝ => criticalBinaryTilt * x :=
    mul_right_injective₀ ladderTilt_pos.ne'
  have hzero : ageLaw L = 0 := by
    rw [ageLaw_eq, Measure.map_apply hm hL.measurableSet]
    exact (hL.preimage hi).measure_zero _
  intro hz
  have hz' : ageLaw Lᶜ = 0 := by
    rw [← withDensity_exp_neg_cancel ageLaw]
    exact withDensity_absolutelyContinuous _ _ hz
  let _ : IsProbabilityMeasure ageLaw := probability_ageLaw
  exact zero_ne_one (hzero.symm.trans
    ((prob_compl_eq_zero_iff hL.measurableSet).mp hz'))

/-- Discounting the reproduction intensity cancels its exponential density. -/
theorem discounted_lintegral_of_measurable (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u * ENNReal.ofReal (Real.exp (-u)) ∂intensity) = ∫⁻ u, f u ∂ageLaw := by
  rw [← withDensity_exp_neg_cancel ageLaw,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  exact lintegral_congr fun x => mul_comm _ _

/-- The discounted mean age is positive and finite. -/
theorem criticalLadderIntensity_meanAge :
    (∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂intensity) ≠ ⊤ ∧
      0 < ∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂intensity := by
  rw [discounted_lintegral_of_measurable _ (by fun_prop)]
  let _ : IsProbabilityMeasure ageLaw := probability_ageLaw
  constructor
  · have hbound : ∀ u : ℝ, ENNReal.ofReal u ≤ ENNReal.ofReal (Real.exp u) :=
      fun u => ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp u])
    have hfinite := criticalLadderIntensity_finite
    rw [intensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfinite
    exact ne_top_of_le_ne_top hfinite (lintegral_mono hbound)
  · rw [lintegral_pos_iff_support (by fun_prop)]
    have h := ageLaw_pos.mono fun u hu => show u ∈ Function.support ENNReal.ofReal from
      (ENNReal.ofReal_pos.mpr hu).ne'
    rw [(mem_ae_iff_prob_eq_one (measurableSet_support (by fun_prop))).mp h]
    exact zero_lt_one

/-- The second discounted moment is strictly below one because ages are positive. -/
theorem criticalLadderIntensity_secondMoment_lt_one :
    (∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u)) ∂intensity) < 1 := by
  have he : (fun u : ℝ => ENNReal.ofReal (Real.exp (-2 * u))) =
      fun u => ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (Real.exp (-u)) := by
    funext u
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [he, discounted_lintegral_of_measurable _ (by fun_prop)]
  let _ : IsProbabilityMeasure ageLaw := probability_ageLaw
  have hs : ∀ᵐ u ∂ageLaw, ENNReal.ofReal (Real.exp (-u)) < 1 :=
    ageLaw_pos.mono fun u hu => by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  calc
    _ < ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ageLaw :=
      lintegral_strict_mono (NeZero.ne ageLaw) (by fun_prop)
        (ne_top_of_le_ne_top (by simp) (lintegral_mono_ae (ae_le_of_ae_lt hs))) hs
    _ = 1 := by simp

private theorem totalSurvivingProgeny_mono {x y : ℝ} (hxy : x ≤ y)
    (ω : ReproductionField) : totalSurvivingProgeny x ω ≤ totalSurvivingProgeny y ω := by
  unfold totalSurvivingProgeny
  apply ENNReal.tsum_le_tsum
  intro n
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  rw [mem_survivingGeneration] at hu ⊢
  refine ⟨hu.1, fun k => ?_⟩
  have hk := hu.2 k
  rw [position_eq_add_sum_increments] at hk ⊢
  linarith

/-- The first strict descending line of the critical binary field has positive count. -/
theorem ae_criticalStoppedLineCount_pos :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ t : ℝ, 0 < criticalStoppedLineCount t ω := by
  have hbin : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
    rw [ae_all_iff]
    intro u
    have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
      measurable_fst.comp (measurable_pi_apply u)
    have hmap : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => (ω u).1) =
        Measure.dirac 2 := by
      have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
          sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
      rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
        sharedShiftCriticalBinaryLaw_map_fst]
    have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
    rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]
  have hfin : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ n : ℕ, totalSurvivingProgeny n ω ≠ ⊤ :=
    ae_all_iff.mpr fun n => ae_totalSurvivingProgeny_ne_top n
  filter_upwards [hbin, hfin] with ω hb hf
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have h := ne_top_of_le_ne_top (hf n) (totalSurvivingProgeny_mono hn ω)
  rw [criticalStoppedLineCount_eq_firstNegativeProgeny,
    firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary hb h]
  simp

/-- The intensity of strict lower exits is the exponential unweighting of the undershoot law. -/
theorem intensity_apply_eq_line (A : Set ℝ) (hA : MeasurableSet A) :
    intensity A = ∫⁻ ω, ∑' u : BGW.LocallyFinite.Address,
      (criticalStoppedLine 0 ω).indicator
        (fun v => A.indicator (fun _ => (1 : ℝ≥0∞))
          (-(criticalBinaryTilt * position 0 ω v))) u
      ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  classical
  let f : ℝ → ℝ := fun x => if x < 0 ∧ -(criticalBinaryTilt * x) ∈ A then 1 else 0
  let W : (ℕ → ℝ) → ℝ := fun ξ =>
    Real.exp (criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))
  have hm : Measurable f := measurable_const.ite
    ((measurableSet_lt measurable_id measurable_const).inter (hA.preimage (by fun_prop)))
    measurable_const
  have h0 : f 0 = 0 := by simp [f]
  have hnonneg : ∀ x, 0 ≤ f x := by intro x; unfold f; split <;> positivity
  have hbound : ∀ x, f x ≤ 1 := by intro x; unfold f; split <;> norm_num
  let P := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  have hw : Measurable W :=
    (measurable_const.mul (measurable_firstNegativeUndershoot_walkPositions 0)).exp
  have hWfinite := criticalLadderIntensity_finite
  rw [intensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ageLaw, lintegral_map (by fun_prop) measurable_age] at hWfinite
  have hW : Integrable W P :=
    (lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable
      (.of_forall fun _ => (Real.exp_pos _).le)).mp hWfinite
  let G : (ℕ → ℝ) → ℝ := fun ξ =>
    f (-firstNegativeUndershoot (walkPositions 0 ξ)) * W ξ
  have hG : Integrable G P := by
    refine hW.mono' ((hm.comp (measurable_firstNegativeUndershoot_walkPositions 0).neg).mul
      hw).aestronglyMeasurable (.of_forall fun ξ => ?_)
    have hpos : 0 ≤ G ξ := mul_nonneg (hnonneg _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hpos]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hbound _)
  have hi : exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt = 1 := by
    have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
    have hgt : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by norm_num [hmean]
    simpa only [criticalBinaryTilt, sharedShiftCriticalBinaryLaw, hmean] using
      exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac (2 : ℕ)) hgt
  obtain ⟨hI, hEq⟩ := NermanRatiosAux.integral_firstNegativeLine_aux
    sharedShiftCriticalBinaryLaw criticalBinaryTilt hi (criticalStoppedLine 0)
    (by intro ω; simp [criticalStoppedLine]) f hm h0 hnonneg hG
  let H : ReproductionField → ℝ := fun ω => ∑' u : BGW.LocallyFinite.Address,
    (criticalStoppedLine 0 ω).indicator (fun u => f (position 0 ω u)) u
  have hHnonneg : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, 0 ≤ H ω :=
    .of_forall fun ω => tsum_nonneg fun u => by
      by_cases hu : u ∈ criticalStoppedLine 0 ω <;> simp [hu, hnonneg]
  have hGnonneg : ∀ᵐ ξ ∂P, 0 ≤ G ξ :=
    .of_forall fun ξ => mul_nonneg (hnonneg _) (Real.exp_pos _).le
  change (∫ ω, H ω ∂fieldLaw sharedShiftCriticalBinaryLaw) = ∫ ξ, G ξ ∂P at hEq
  have hEq' := congrArg ENNReal.ofReal hEq
  rw [ofReal_integral_eq_lintegral_ofReal hI hHnonneg,
    ofReal_integral_eq_lintegral_ofReal hG hGnonneg] at hEq'
  rw [intensity, withDensity_apply _ hA, ← lintegral_indicator hA,
    ageLaw, lintegral_map (by fun_prop) measurable_age]
  calc
    _ = ∫⁻ ξ, ENNReal.ofReal (G ξ) ∂P := by
      have hage := ageLaw_pos
      rw [ageLaw, ae_map_iff measurable_age.aemeasurable measurableSet_Ioi]
        at hage
      apply lintegral_congr_ae
      filter_upwards [hage] with ξ hξ
      have hU : 0 < firstNegativeUndershoot (walkPositions 0 ξ) :=
        pos_of_mul_pos_right hξ ladderTilt_pos.le
      by_cases ha : criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ) ∈ A
      all_goals simp [G, f, W, mul_neg, hU, ha]
    _ = ∫⁻ ω, ENNReal.ofReal (H ω) ∂fieldLaw sharedShiftCriticalBinaryLaw := hEq'.symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_criticalStoppedLine_finite] with ω hω
      have hsupp : (Function.support (fun u : BGW.LocallyFinite.Address =>
          (criticalStoppedLine 0 ω).indicator (fun u => f (position 0 ω u)) u)).Finite :=
        (hω 0).subset Set.support_indicator_subset
      rw [show H ω = _ from rfl, ENNReal.ofReal_tsum_of_nonneg
        (fun u => by by_cases hu : u ∈ criticalStoppedLine 0 ω <;> simp [hu, hnonneg])
        (summable_of_ne_finset_zero (s := hsupp.toFinset) fun u hu => by
          exact Function.notMem_support.mp (fun h => hu (hsupp.mem_toFinset.mpr h)))]
      apply tsum_congr
      intro u
      by_cases hu : u ∈ criticalStoppedLine 0 ω
      · have hp : position 0 ω u < 0 := by simpa [criticalStoppedLine] using hu.2.2
        by_cases ha : -(criticalBinaryTilt * position 0 ω u) ∈ A <;> simp [f, hu, hp, ha]
      · simp [hu]

/-- A finite enumeration retains the point measure of all child ages, including coincidences. -/
theorem litterMeasure_sorted_apply {S : Set BGW.LocallyFinite.Address} (hS : S.Finite)
    (age : BGW.LocallyFinite.Address → ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    AddressedReproduction.litterMeasure
        (ofActive (hS.toFinset.sort (· ≤ ·)).length
          (fun i => age ((hS.toFinset.sort (· ≤ ·)).get i)))
        A =
      ∑' u, S.indicator (fun v => A.indicator (fun _ => (1 : ℝ≥0∞)) (age v)) u := by
  classical
  let l := hS.toFinset.sort (· ≤ ·)
  let g := fun v => A.indicator (fun _ => (1 : ℝ≥0∞)) (age v)
  change AddressedReproduction.litterMeasure (ofActive l.length (fun i => age (l.get i))) A =
    ∑' u, S.indicator g u
  have hsum : (∑' u, S.indicator g u) = ∑ u ∈ hS.toFinset, g u := by
    rw [sum_eq_tsum_indicator, hS.coe_toFinset]
  rw [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply _ _ A, hsum]
  simp only [active_ofActive, Measure.dirac_apply' _ hA]
  change (∑ i : Fin l.length, g l[i]) = ∑ u ∈ hS.toFinset, g u
  refine Finset.sum_bij (fun i _ => l.get i) ?_ ?_ ?_ ?_
  · intro i _
    exact (Finset.mem_sort _).mp (List.get_mem l i)
  · intro i _ j _ hij
    exact (Finset.sort_nodup _ _).injective_get hij
  · intro v hv
    have hv' : v ∈ l := (Finset.mem_sort _).mpr hv
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv'
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intro i _
    rfl

/-- Evaluation of a finite reproduction point measure on a measurable set is measurable. -/
theorem measurable_litterMeasure_apply {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun r : Reproduction => AddressedReproduction.litterMeasure r A) := by
  classical
  have hg : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hA
  simpa only [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply _ _ A,
    active, Measure.dirac_apply' _ hA] using measurable_activeSum hg

private theorem integral_expMeasure_natPow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂expMeasure a) = (n.factorial : ℝ) / a ^ n := by
  have hmeas : Measurable (gammaPDF 1 a) :=
    (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 a x < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas htop]
  calc
    _ = ∫ x : ℝ in Set.Ici 0, (gammaPDF 1 a x).toReal • x ^ n := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge hx
      have hzero : gammaPDF 1 a x = 0 := gammaPDF_of_neg hxneg
      simp [hzero]
    _ = ∫ x : ℝ in Set.Ici 0, (a * Real.exp (-(a * x))) * x ^ n := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      change (gammaPDF 1 a x).toReal • x ^ n = _
      rw [gammaPDF_of_nonneg hx]
      simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one]
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ a * Real.exp (-(a * x)))]
      simp [mul_comm]
    _ = ∫ x : ℝ in Set.Ioi 0, (a * Real.exp (-(a * x))) * x ^ n := by
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    _ = a * ∫ x : ℝ in Set.Ioi 0, x ^ n * Real.exp (-(a * x)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      ring
    _ = a * ((1 / a) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by
      congr 1
      convert Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (n : ℝ) + 1) (by positivity) ha using 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change x ^ n * Real.exp (-(a * x)) =
        x ^ ((n : ℝ) + 1 - 1) * Real.exp (-(a * x))
      rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]
    _ = (n.factorial : ℝ) / a ^ n := by
      have hfact : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
        simpa using Real.Gamma_nat_eq_factorial n
      rw [hfact, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      rw [one_div, pow_succ]
      have hmul : a * (a⁻¹ ^ n * a⁻¹) = a⁻¹ ^ n := by
        calc
          _ = (a * a⁻¹) * a⁻¹ ^ n := by ring
          _ = _ := by rw [mul_inv_cancel₀ ha.ne', one_mul]
      calc
        _ = (a * (a⁻¹ ^ n * a⁻¹)) * (n.factorial : ℝ) := by ring
        _ = a⁻¹ ^ n * (n.factorial : ℝ) := by rw [hmul]
        _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

/-- The tilt-one intensity is carried by strictly positive ages. -/
theorem intensity_ae_positive : ∀ᵐ a ∂intensity, 0 < a :=
  (withDensity_absolutelyContinuous ageLaw _).ae_le ageLaw_pos

/-- The total mass of the undiscounted reproduction intensity. -/
theorem intensity_mass_eq : intensity Set.univ = ENNReal.ofReal (2 + Real.sqrt 2) := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by norm_num [offspringMean]
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have h := lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (Measure.dirac (2 : ℕ)) hm
  rw [intensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ageLaw, lintegral_map (by fun_prop) measurable_age]
  have he : (1 + sharedShiftCriticalRate 2) / (2 * sharedShiftCriticalRate 2) =
      2 + Real.sqrt 2 := by
    have hrate : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
    field_simp [hrate.ne']
    norm_num [sharedShiftCriticalRate]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← he]
  simpa only [criticalBinaryTilt, criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, hmean]
    using h

private theorem ageLaw_moment_real (n : ℕ) :
    (∫ x, x ^ n ∂ageLaw) = (n.factorial : ℝ) / (Real.sqrt 2) ^ n := by
  have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hr : 0 < 2 - Real.sqrt 2 := by linarith
  have hρ : criticalBinaryTilt * Real.sqrt 2 = 2 - Real.sqrt 2 := by
    norm_num [criticalBinaryTilt, sharedShiftCriticalTilt, sharedShiftCriticalRate]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ageLaw_eq, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_expMeasure_natPow _ hr, ← hρ, mul_pow]
  field_simp [ladderTilt_pos.ne', (show 0 < Real.sqrt 2 by positivity).ne']

/-- The discounted age law has total mass one. -/
theorem ageLaw_mass : ageLaw Set.univ = 1 := by
  let : IsProbabilityMeasure ageLaw := probability_ageLaw
  exact measure_univ

/-- All nonnegative integer moments of the tilt-one discounted age law. -/
theorem ageLaw_lintegral_pow (n : ℕ) :
    (∫⁻ a, ENNReal.ofReal (a ^ n) ∂ageLaw) =
      ENNReal.ofReal ((n.factorial : ℝ) / (Real.sqrt 2) ^ n) := by
  have he := ageLaw_moment_real n
  rw [integral_eq_lintegral_of_nonneg_ae
    (ageLaw_pos.mono fun a ha => pow_nonneg ha.le _) (by fun_prop)] at he
  have ht : (∫⁻ a, ENNReal.ofReal (a ^ n) ∂ageLaw) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at he
    exact (show 0 < (n.factorial : ℝ) / (Real.sqrt 2) ^ n by positivity).ne' he.symm
  exact (ENNReal.ofReal_toReal ht).symm.trans (congrArg ENNReal.ofReal he)

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
