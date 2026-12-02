/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxScaled
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxUpperLine
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRestrictedKernelAux
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitJointMeasurability
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitWindowMeasurability
import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxComparison

/-! # The finite-barrier truncation bound

The normalized joint transform is the marked expectation of the affine renewal ratio. Removing
the additive renewal one costs `1 / (C_R L)`, and outside the bad window event the linear ratio
is the retained-window ratio, whose conditional average is the finite window functional. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

open BGW.LocallyFinite

private theorem jointLaplace_eq_hit (κ : Option ℝ) (L x : ℝ) (f : ℝ → ℝ) :
    jointLaplace κ L x f = (∫⁻ ω in highBarrierHitEvent L x, ENNReal.ofReal (numValue κ L x f ω)
      ∂fieldLaw sharedShiftCriticalBinaryLaw).toReal := by
  cases κ <;> rfl

/-- The affine renewal ratio of the full field. -/
private def ratioAff (κ : Option ℝ) (L x : ℝ) (f : ℝ → ℝ) (ω : ReproductionField) : ℝ :=
  numValue κ L x f ω / ((1 + 1 / (criticalHighBarrierCR * L)) * (expMass L x ω).toReal +
    (corMass L x ω).toReal / L)

/-- The linear renewal ratio of the full field. -/
private def ratioLin (κ : Option ℝ) (L x : ℝ) (f : ℝ → ℝ) (ω : ReproductionField) : ℝ :=
  numValue κ L x f ω / ((expMass L x ω).toReal + (corMass L x ω).toReal / L)

/-- The retained-window finite ratio of a marked field. -/
private def windowRatio (κ : Option ℝ) (L x : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (m : CriticalMarkedField) : ℝ :=
  criticalFiniteWindowRatio κ L K f (markedStrictAboveReverseExit L x K m) (retained L x K m)

private theorem numValue_mem_Icc (κ : Option ℝ) (L x : ℝ) (f : ℝ → ℝ) (ω : ReproductionField) :
    numValue κ L x f ω ∈ Set.Icc 0 1 := by
  unfold numValue laplaceValueOfMeasure
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

private theorem ratio_mem_Icc {A B D L : ℝ} (hA : A ∈ Set.Icc 0 1) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hL : 0 < L) : A / (B + D / L) ∈ Set.Icc 0 1 := by
  have hden : 1 ≤ B + D / L := le_add_of_le_of_nonneg hB (div_nonneg hD hL.le)
  exact ⟨div_nonneg hA.1 (zero_le_one.trans hden),
    (div_le_one (zero_lt_one.trans_le hden)).2 (hA.2.trans hden)⟩

private theorem finiteWindowRatio_mem_Icc (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalFiniteWindowRatio κ L K f z w ∈ Set.Icc 0 1 := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  by_cases hw : criticalReverseWindowDataOK κ L K f z w
  · have hw' := (criticalReverseWindowDataOK_iff κ L K f z w).mp hw
    have hmark : ENNReal.ofReal (Real.exp (criticalBinaryTilt * z.1)) ≤
        criticalReverseWindowDenominatorMass L K z w := by
      simp only [criticalReverseWindowDenominatorMass_def]
      exact le_add_right le_rfl
    have hBreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hw'.2.2.2.2).2 hmark
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hBreal
    have hBone : 1 ≤ criticalReverseWindowDenominator L K z w :=
      (Real.one_le_exp (mul_nonneg hρ.le hw'.2.1.le)).trans
        (by rw [criticalReverseWindowDenominator_def]; exact hBreal)
    rw [criticalFiniteWindowRatio_def, ite_eq_left hw]
    exact ratio_mem_Icc (criticalReverseWindowNumerator_mem_Icc κ L K f z w) hBone
      (by rw [criticalReverseWindowCorrection_def]; exact ENNReal.toReal_nonneg) hw'.1
  · rw [criticalFiniteWindowRatio_def, ite_eq_right hw]
    exact ⟨le_rfl, zero_le_one⟩

/-! ## The joint transform as a marked expectation -/

private theorem normalizedJoint_eq_integral (κ : Option ℝ) {x L : ℝ} (hx : 0 ≤ x)
    (hxL : x < L) (hL : 0 < L) {f : ℝ → ℝ} (hf : Measurable f) :
    normalizedJoint κ x f L = ∫ m, ratioAff κ L x f m.1 ∂criticalPositiveMarkedFieldLaw x := by
  let μ := criticalPositiveMarkedFieldLaw x
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability hx
  let Dst := criticalPositiveStoppedDensity L x
  let F : CriticalMarkedField → ℝ≥0∞ := fun m => ENNReal.ofReal (numValue κ L x f m.1) / Dst m.1
  have hDm : Measurable Dst :=
    (measurable_criticalPositiveStoppedDensity L x).mono (criticalUpperLineMeasurableSpace_le L x)
      le_rfl
  have hFm : Measurable F :=
    ((measurable_numValue κ L x hf).ennreal_ofReal.comp measurable_fst).div
      (hDm.comp measurable_fst)
  have hC := criticalHighBarrierCR_pos'
  have hR := criticalHighBarrierStartWeight_pos hx
  have hren (ω : ReproductionField) : Dst ω =
      (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ *
        ENNReal.ofReal (Real.exp (criticalBinaryTilt * L)) *
        (ENNReal.ofReal (1 + criticalHighBarrierCR * L) * expMass L x ω +
          ENNReal.ofReal criticalHighBarrierCR * corMass L x ω) :=
    stoppedDensity_renewal hL ω
  have hfin : ∀ᵐ m ∂μ, F m < ⊤ := by
    filter_upwards [ae_renewalMasses hx hxL hL] with m ⟨_, _, h1⟩
    refine ENNReal.div_lt_top ENNReal.ofReal_ne_top ?_
    rw [hren]
    refine mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))) ?_
    refine (lt_of_lt_of_le (ENNReal.mul_pos ?_ (zero_lt_one.trans_le h1).ne') le_self_add).ne'
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hpt : ∀ᵐ m ∂μ, (L * Real.exp (criticalBinaryTilt * L) *
      (criticalHighBarrierCR / criticalHighBarrierStartWeight x)) * (F m).toReal =
        ratioAff κ L x f m.1 := by
    filter_upwards [ae_renewalMasses hx hxL hL] with m ⟨hB, hD, h1⟩
    have hA := numValue_mem_Icc κ L x f m.1
    have hB1 : 1 ≤ (expMass L x m.1).toReal := by
      have := ENNReal.toReal_mono hB h1
      rwa [ENNReal.toReal_one] at this
    have hD0 : 0 ≤ (corMass L x m.1).toReal := ENNReal.toReal_nonneg
    have hDst : (Dst m.1).toReal = (criticalHighBarrierStartWeight x)⁻¹ *
        Real.exp (criticalBinaryTilt * L) * ((1 + criticalHighBarrierCR * L) *
          (expMass L x m.1).toReal + criticalHighBarrierCR * (corMass L x m.1).toReal) := by
      rw [hren, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hC.le]
    have hE := Real.exp_pos (criticalBinaryTilt * L)
    have hS : 0 < (1 + criticalHighBarrierCR * L) * (expMass L x m.1).toReal +
        criticalHighBarrierCR * (corMass L x m.1).toReal := by positivity
    have hS' : 0 < (1 + 1 / (criticalHighBarrierCR * L)) * (expMass L x m.1).toReal +
        (corMass L x m.1).toReal / L := by positivity
    simp only [F, ratioAff]
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hA.1, hDst]
    field_simp
    ring
  calc
    normalizedJoint κ x f L = (L * Real.exp (criticalBinaryTilt * L) *
        (criticalHighBarrierCR / criticalHighBarrierStartWeight x)) * ∫ m, (F m).toReal ∂μ := by
      rw [integral_toReal hFm.aemeasurable hfin, normalizedJoint, jointLaplace_eq_hit,
        lintegral_hit_numValue hx hxL κ hf]
      simp only [criticalBinaryTilt]
      ring
    _ = ∫ m, ratioAff κ L x f m.1 ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae hpt

/-! ## The finite mean as a retained-window expectation -/

private theorem finiteMean_eq_integral (κ : Option ℝ) {x : ℝ} (hx : 0 ≤ x) (L : ℝ) {K : ℕ}
    (hK : K ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) :
    finiteMean κ x f K L = ∫ m, (markedStrictAboveHistoryEvent L x K).indicator
      (windowRatio κ L x K f) m ∂criticalPositiveMarkedFieldLaw x := by
  let _ : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) := StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  let μ := criticalPositiveMarkedFieldLaw x
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability hx
  let X := markedStrictAboveReverseExit L x K
  let W := criticalReverseWindowData L x
  let H := markedStrictAboveHistoryEvent L x K
  let T := retainedHistoryObservation L x K hK
  let C := criticalReverseWindowConditionalKernel L x hx K
  let _ : IsMarkovKernel C := by
    simp only [C, criticalReverseWindowConditionalKernel_def]
    infer_instance
  let G : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData → ℝ := fun q =>
    criticalFiniteWindowRatio κ L K f q.1 (criticalReverseWindowRetain L K q.1 q.2)
  let Φ := criticalFiniteWindowFunctional κ L K f
  have hX : Measurable X := measurable_markedStrictAboveReverseExit L x K
  have hW : Measurable W := measurable_criticalReverseWindowData L x
  have hT : MeasurableSet T := measurableSet_retainedHistoryObservation L x K hK
  have hHT : H =ᵐ[μ] X ⁻¹' T := historyEvent_ae_eq_observation_preimage hx L K hK
  have hG : Measurable G := (measurableFiniteWindowRatio_joint κ L K f hf).comp
    (measurable_fst.prodMk (measurable_criticalReverseWindowRetain_uncurry L K))
  have hGb (q) : ‖G q‖ ≤ 1 := by
    have h := finiteWindowRatio_mem_Icc κ L K f q.1 (criticalReverseWindowRetain L K q.1 q.2)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hΦ : Measurable Φ := measurable_criticalFiniteWindowFunctional κ L K f hf
  have hΦb (z) : ‖Φ z‖ ≤ 1 := by
    let _ : IsProbabilityMeasure (criticalReverseWindowSiblingMarkMeasure L K z) := by
      simp only [criticalReverseWindowSiblingMarkMeasure_def,
        criticalSelectedIncrementSiblingKernel]
      infer_instance
    simp only [Φ, criticalFiniteWindowFunctional_def]
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun w => ?_)).trans
      (by rw [probReal_univ, mul_one])
    have h := finiteWindowRatio_mem_Icc κ L K f z w
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hcomp : (μ.map X) ⊗ₘ C = μ.map (fun m => (X m, W m)) := by
    simp only [C, criticalReverseWindowConditionalKernel_def]
    exact compProd_map_condDistrib hX.aemeasurable hW.aemeasurable
  have hcond : ∀ᵐ z ∂μ.map X, z ∈ T → ∫ w, G (z, w) ∂C z = Φ z := by
    have h := ae_criticalFiniteWindowFunctional_eq_conditional κ L x hx K f hf
    have hres : (μ.restrict H).map X = (μ.map X).restrict T := by
      rw [Measure.restrict_congr_set hHT, Measure.restrict_map hX hT]
    rw [hres, ae_restrict_iff' hT] at h
    exact h
  have hind : (T ×ˢ (Set.univ : Set CriticalReverseWindowData)).indicator G =
      fun q => T.indicator (fun z => G (z, q.2)) q.1 := by
    funext q
    by_cases hq : q.1 ∈ T
    · rw [Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ _)), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem (fun h => hq h.1), Set.indicator_of_notMem hq]
  have hint : Integrable ((T ×ˢ (Set.univ : Set CriticalReverseWindowData)).indicator G)
      ((μ.map X) ⊗ₘ C) := by
    refine (Integrable.of_bound hG.aestronglyMeasurable 1 (Eventually.of_forall hGb)).indicator
      (hT.prod MeasurableSet.univ)
  calc
    finiteMean κ x f K L = ∫ m in X ⁻¹' T, Φ (X m) ∂μ := by
      rw [finiteMean]
      exact setIntegral_congr_set hHT
    _ = ∫ z, T.indicator Φ z ∂μ.map X := by
      rw [← integral_indicator (hT.preimage hX), integral_map hX.aemeasurable
        (hΦ.indicator hT).aestronglyMeasurable]
      rfl
    _ = ∫ z, T.indicator (fun z => ∫ w, G (z, w) ∂C z) z ∂μ.map X := by
      refine integral_congr_ae ?_
      filter_upwards [hcond] with z hz
      by_cases h : z ∈ T
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hz h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    _ = ∫ q, (T ×ˢ (Set.univ : Set CriticalReverseWindowData)).indicator G q
        ∂((μ.map X) ⊗ₘ C) := by
      rw [Measure.integral_compProd hint, hind]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases h : z ∈ T
      · simp only [Set.indicator_of_mem h]
      · simp only [Set.indicator_of_notMem h, integral_zero]
    _ = ∫ m, (X ⁻¹' T).indicator (fun m => G (X m, W m)) m ∂μ := by
      rw [hcomp, integral_map (hX.prodMk hW).aemeasurable
        ((hG.indicator (hT.prod MeasurableSet.univ)).aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun m => ?_)
      dsimp only
      by_cases h : X m ∈ T
      · rw [Set.indicator_of_mem (Set.mk_mem_prod h (Set.mem_univ _)),
          Set.indicator_of_mem (show m ∈ X ⁻¹' T from h)]
      · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_prod.mp h').1),
          Set.indicator_of_notMem (show m ∉ X ⁻¹' T from h)]
    _ = ∫ m, H.indicator (windowRatio κ L x K f) m ∂μ := by
      rw [integral_indicator (hT.preimage hX), integral_indicator
        (measurableSet_markedStrictAboveHistoryEvent L x K)]
      exact (setIntegral_congr_set hHT).symm

/-! ## The pathwise comparison -/

private theorem ratioLin_eq_windowRatio {κ : Option ℝ} (hκ : ∀ c, κ = some c → 1 ≤ c)
    {L x : ℝ} (hL : 0 < L) {K : ℕ} {m : CriticalMarkedField} {f : ℝ → ℝ} (hf : Measurable f)
    (hw : WindowRegular L x K m) (hg : WindowGood L x K m) (hB : expMass L x m.1 ≠ ⊤) :
    ratioLin κ L x f m.1 = windowRatio κ L x K f m := by
  have hτ := hw.window
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hnum : criticalReverseWindowNumeratorMass κ L K f (markedStrictAboveReverseExit L x K m)
      (retained L x K m) = ∫⁻ y, ENNReal.ofReal (f y) ∂numMeasure κ L x m.1 := by
    cases κ with
    | none =>
      simp only [criticalReverseWindowNumeratorMass_def]
      exact (fullMass_eq_window hw hg hf.ennreal_ofReal).symm
    | some c =>
      simp only [criticalReverseWindowNumeratorMass_def]
      exact (goodMass_eq_window hw hg (hκ c rfl) hf.ennreal_ofReal).symm
  have hden : criticalReverseWindowDenominatorMass L K (markedStrictAboveReverseExit L x K m)
      (retained L x K m) = expMass L x m.1 := by
    rw [criticalReverseWindowDenominatorMass_def]
    exact (fullMass_eq_window (g := fun y => ENNReal.ofReal (Real.exp (criticalBinaryTilt * y)))
      hw hg (by fun_prop)).symm
  have hcor : criticalReverseWindowCorrectionMass L K (markedStrictAboveReverseExit L x K m)
      (retained L x K m) = corMass L x m.1 := by
    rw [criticalReverseWindowCorrectionMass_def]
    exact (fullMass_eq_window (g := fun y => ENNReal.ofReal (y * Real.exp (criticalBinaryTilt * y)))
      hw hg (by fun_prop)).symm
  have hz1 : 0 < (markedStrictAboveReverseExit L x K m).1 := by
    rw [reverseExit_fst hw]
    linarith [hw.spine.cross]
  have hz2 (j : Fin K) : 0 ≤ (markedStrictAboveReverseExit L x K m).2 j := by
    have h1 := reverseExit_snd hw j
    have h2 := markedPosition_le_of_lt (L := L) (x := x) (m := m)
      (show criticalUpperSpineTime L x m - (j.val + 1) < criticalUpperSpineTime L x m by omega)
    linarith
  unfold windowRatio ratioLin
  simp only [criticalFiniteWindowRatio_def]
  by_cases hN : ∫⁻ y, ENNReal.ofReal (f y) ∂numMeasure κ L x m.1 = ⊤
  · have hv : numValue κ L x f m.1 = 0 := by
      simp only [numValue, laplaceValueOfMeasure, laplaceMassOfMeasure, hN, ite_true]
    rw [hv, zero_div, ite_eq_right]
    intro h
    obtain ⟨-, -, -, hn, -⟩ := (criticalReverseWindowDataOK_iff _ _ _ _ _ _).mp h
    exact hn (hnum.trans hN)
  · have hok : criticalReverseWindowDataOK κ L K f (markedStrictAboveReverseExit L x K m)
        (retained L x K m) :=
      (criticalReverseWindowDataOK_iff _ _ _ _ _ _).mpr ⟨hL, hz1, hz2, hnum ▸ hN, hden ▸ hB⟩
    rw [ite_eq_left hok]
    simp only [criticalReverseWindowNumerator_def, criticalReverseWindowDenominator_def,
      criticalReverseWindowCorrection_def, hnum, hden, hcor, numValue, laplaceValueOfMeasure,
      laplaceMassOfMeasure, hN, ↓reduceIte]

/-! ## The truncation bound -/

private theorem measurable_expMass (L x : ℝ) : Measurable (expMass L x) :=
  measurable_numMass (g := fun y => ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))) none L x
    (by fun_prop)

private theorem measurable_corMass (L x : ℝ) : Measurable (corMass L x) :=
  measurable_numMass (g := fun y => ENNReal.ofReal (y * Real.exp (criticalBinaryTilt * y)))
    none L x (by fun_prop)

private theorem truncationBound_holds : truncationBound := by
  intro κ hκ x hx f hfc _ _ K hK
  filter_upwards [eventually_gt_atTop x, eventually_gt_atTop (0 : ℝ)] with L hxL hL
  let μ := criticalPositiveMarkedFieldLaw x
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability hx
  have hf := hfc.measurable
  have hC := criticalHighBarrierCR_pos'
  obtain ⟨S, hSμ, hSgood⟩ := exists_windowBadSet hx L K
  let H := markedStrictAboveHistoryEvent L x K
  have hH : MeasurableSet H := measurableSet_markedStrictAboveHistoryEvent L x K
  let S' := toMeasurable μ S
  let a : CriticalMarkedField → ℝ := fun m => ratioAff κ L x f m.1
  let b : CriticalMarkedField → ℝ := fun m => ratioLin κ L x f m.1
  let c : CriticalMarkedField → ℝ := H.indicator (windowRatio κ L x K f)
  have hmA := measurable_numValue κ L x hf
  have hmB := (measurable_expMass L x).ennreal_toReal
  have hmD := (measurable_corMass L x).ennreal_toReal
  have hma : Measurable a :=
    (hmA.div (((hmB.const_mul _).add (hmD.div_const _)))).comp measurable_fst
  have hmb : Measurable b := (hmA.div (hmB.add (hmD.div_const _))).comp measurable_fst
  have hmw : Measurable (windowRatio κ L x K f) :=
    (measurableFiniteWindowRatio_joint κ L K f hf).comp
      ((measurable_markedStrictAboveReverseExit L x K).prodMk
        ((measurable_criticalReverseWindowRetain_uncurry L K).comp
          ((measurable_markedStrictAboveReverseExit L x K).prodMk
            (measurable_criticalReverseWindowData L x))))
  have hmc : Measurable c := hmw.indicator hH
  have hcI (m) : c m ∈ Set.Icc 0 1 := by
    by_cases hm : m ∈ H
    · rw [show c m = windowRatio κ L x K f m from Set.indicator_of_mem hm _]
      exact finiteWindowRatio_mem_Icc _ _ _ _ _ _
    · rw [show c m = 0 from Set.indicator_of_notMem hm _]
      exact ⟨le_rfl, zero_le_one⟩
  have hreg := ae_renewalMasses hx hxL hL
  have hab : ∀ᵐ m ∂μ, |a m - b m| ≤ 1 / (criticalHighBarrierCR * L) ∧ b m ∈ Set.Icc 0 1 := by
    filter_upwards [hreg] with m ⟨hB, _, h1⟩
    have hB1 : 1 ≤ (expMass L x m.1).toReal := by
      have := ENNReal.toReal_mono hB h1
      rwa [ENNReal.toReal_one] at this
    exact ⟨affine_ratio_error (numValue_mem_Icc κ L x f m.1) hB1 ENNReal.toReal_nonneg hC hL,
      ratio_mem_Icc (numValue_mem_Icc κ L x f m.1) hB1 ENNReal.toReal_nonneg hL⟩
  have hbc : ∀ᵐ m ∂μ, |b m - c m| ≤ S'.indicator (fun _ => (1 : ℝ)) m := by
    filter_upwards [hreg, hab, ae_criticalPositiveMarkedRay hx,
      ae_criticalPositiveMarkedFieldLaw_crossing hx hxL,
      ae_criticalUpperSpineTime_eq_firstStrictAbove hx hxL] with m ⟨hB, _, _⟩ ⟨_, hbI⟩
      ⟨hray, hnonneg⟩ hcross ⟨hfin, htime⟩
    by_cases hm : m ∈ S'
    · rw [Set.indicator_of_mem hm, abs_le]
      have h1 := hcI m
      constructor <;> linarith [hbI.1, hbI.2, h1.1, h1.2]
    · have hmS : m ∉ S := fun h => hm (subset_toMeasurable μ S h)
      obtain ⟨hKτ, hd, he, hr⟩ := hSgood m hmS
      have hw : WindowRegular L x K m :=
        ⟨⟨hray, hnonneg, Nat.sInf_mem hcross⟩, hfin, htime, hKτ⟩
      have hg : WindowGood L x K m := ⟨hd, he, hr⟩
      have hmH : m ∈ H := by
        rw [mem_markedStrictAboveHistoryEvent, ← ENat.natCast_toNat hfin, htime]
        exact_mod_cast hKτ
      rw [Set.indicator_of_notMem hm, show c m = windowRatio κ L x K f m from
        Set.indicator_of_mem hmH _]
      change |ratioLin κ L x f m.1 - windowRatio κ L x K f m| ≤ 0
      rw [ratioLin_eq_windowRatio hκ hL hf hw hg hB, sub_self, abs_zero]
  have hia : Integrable a μ := Integrable.of_bound hma.aestronglyMeasurable
    (1 / (criticalHighBarrierCR * L) + 1) (by
      filter_upwards [hab] with m ⟨h1, h2⟩
      rw [Real.norm_eq_abs]
      have := abs_le.mp h1
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2])
  have hic : Integrable c μ := Integrable.of_bound hmc.aestronglyMeasurable 1
    (Eventually.of_forall fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hcI m).1]
      exact (hcI m).2)
  have hS'm : MeasurableSet S' := measurableSet_toMeasurable μ S
  have hiS : Integrable (fun m => 1 / (criticalHighBarrierCR * L) +
      S'.indicator (fun _ => (1 : ℝ)) m) μ :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hS'm)
  change |normalizedJoint κ x f L - finiteMean κ x f K L| ≤ _
  rw [normalizedJoint_eq_integral κ hx hxL hL hf, finiteMean_eq_integral κ hx L (by omega) hf]
  calc
    |∫ m, a m ∂μ - ∫ m, c m ∂μ| = |∫ m, (a m - c m) ∂μ| := by rw [integral_sub hia hic]
    _ ≤ ∫ m, |a m - c m| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ m, (1 / (criticalHighBarrierCR * L) + S'.indicator (fun _ => (1 : ℝ)) m) ∂μ := by
      refine integral_mono_ae (hia.sub hic).abs hiS ?_
      filter_upwards [hab, hbc] with m h1 h2
      exact (abs_sub_le (a m) (b m) (c m)).trans (add_le_add h1.1 h2)
    _ = 1 / (criticalHighBarrierCR * L) + μ.real S' := by
      rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hS'm),
        integral_const, integral_indicator hS'm, setIntegral_const, probReal_univ, one_smul,
        smul_eq_mul, mul_one]
    _ ≤ windowErrorProbability x K L + 1 / (criticalHighBarrierCR * L) := by
      have : μ.real S' = (μ S).toReal := by
        rw [measureReal_def, measure_toMeasurable]
      rw [this]
      linarith

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
