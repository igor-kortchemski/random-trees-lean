/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowProduct
import BGW.BranchingRandomWalk.LaplaceReverseExitCoordinates
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWeightedExit

/-! Almost-sure finiteness of the retained nonkilled window masses. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux CriticalDaryOvershootMoments

set_option maxHeartbeats 600000 in
-- Converting the weighted-exit series to the overshoot integral exceeds the default budget.
private theorem lintegral_nonkilled_exp_le (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
    (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * y))
      ∂nonkilledHighBarrierOvershootMeasure L x ω
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) ≤
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (x - L))) := by
  let R := (sharedShiftCriticalDaryLaw d hd)
  let ρ := sharedShiftCriticalTilt d
  let F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (ρ * (z - L)))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hstep : ∀ z ∈ Iic L, (∫⁻ u, F (z + u) ∂intensity R) ≤ F z := by
    intro z _hz
    have h := (criticalDaryLaw_isCriticalLaw d hd).lintegral_step
      (z - L) (g := fun _ => (1 : ℝ≥0∞)) measurable_const
    have hfun : (fun u => F (z + u)) = fun u =>
        ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) := by
      funext u
      dsimp only [F]
      congr 2
      ring
    rw [hfun]
    dsimp only [F]
    let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
      laplaceLaw_probability (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
    calc
      _ = ENNReal.ofReal (Real.exp (ρ * (z - L))) *
          ∫⁻ u, (1 : ℝ≥0∞) ∂laplaceLaw (1 - sharedShiftCriticalTilt d) := by
        simpa only [mul_one, R, ρ, criticalDaryStepLaw] using h
      _ ≤ _ := by simp
  have hb : (∫⁻ ω, ∑' n, ∑ u ∈ testedGeneration ω
      (ExitAt (Iic L) (Ioi L) x ω) n, F (position x ω u) ∂fieldLaw R) ≤ F x := by
    have hm (n : ℕ) : Measurable (weightedUpperExitCount (Iic L) (Ioi L) F n x) := by
      simpa only [Function.comp_def, id_eq] using
        ((measurable_weightedUpperExitCount measurableSet_Iic measurableSet_Ioi hF n).comp
          (show Measurable (fun ω : ReproductionField => (x, ω)) from
            measurable_const.prodMk measurable_id))
    simp_rw [← iSup_weightedUpperExitCount]
    rw [lintegral_iSup hm (fun _ _ hnm ω => weightedUpperExitCount_mono _ _ _ _ _ hnm)]
    exact iSup_le fun n => by
      apply lintegral_weightedUpperExitCount_le (criticalDaryLaw_isCriticalLaw d hd).count
        measurableSet_Iic measurableSet_Ioi hF (fun _ _ => le_rfl) hstep
      intro y hybox hyexit
      exact (not_lt_of_ge hybox hyexit).elim
  have hnon (ω : ReproductionField) (n : ℕ) :
      testedGeneration ω (ExitAt (Iic L) (Ioi L) x ω) n =
        (generation (tree ω) n).filter (fun u =>
          (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) := by
    ext u
    simp [testedGeneration, ExitAt]
  simp_rw [hnon] at hb
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (ρ * y))) := by fun_prop
  refine le_trans ?_ hb
  apply le_of_eq
  apply lintegral_congr
  intro ω
  exact lintegral_windowNonkilled L x ω _ hg


private theorem lintegral_windowNonkilled_le_exp_mul (ρ : ℝ) (hρ : 0 < ρ) (L x : ℝ)
    (ω : ReproductionField)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hfC : ∀ y, |f y| ≤ C) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure L x ω) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y))
        ∂nonkilledHighBarrierOvershootMeasure L x ω := by
  rw [lintegral_windowNonkilled _ _ _ _ hf.ennreal_ofReal,
    lintegral_windowNonkilled _ _ _ _ (by fun_prop),
    ←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have hy : 0 < position x ω u - L := sub_pos.mpr (Finset.mem_filter.mp hu).2.2
  have he : 1 ≤ Real.exp (ρ * (position x ω u - L)) :=
    Real.one_le_exp (mul_nonneg hρ.le hy.le)
  calc
    ENNReal.ofReal (f (position x ω u - L)) ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfC _))
    _ = ENNReal.ofReal C * 1 := by rw [mul_one]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp
        (ρ * (position x ω u - L))) :=
      mul_le_mul_of_nonneg_left (by simpa using ENNReal.ofReal_le_ofReal he) (by simp)

private theorem lintegral_nonkilledTiltedGood_le_exp_mul (ρ : ℝ)
    (hρ : 0 < ρ) (κ L x : ℝ) (ω : ReproductionField)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hfC : ∀ y, |f y| ≤ C) :
    (∫⁻ y, ENNReal.ofReal (f y)
      ∂nonkilledTiltedHighBarrierGoodOvershootMeasure ρ κ L x ω) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y))
        ∂nonkilledHighBarrierOvershootMeasure L x ω := by
  rw [nonkilledGoodOvershoot_eq_sum ρ, lintegral_sum_measure]
  simp_rw [lintegral_finsetSum_measure]
  rw [lintegral_windowNonkilled _ _ _ _ (by fun_prop),
    ←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
          GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) x ω u),
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp
          (ρ * (position x ω u - L))) := by
      apply Finset.sum_le_sum
      intro u hu
      have hy : 0 < position x ω u - L := sub_pos.mpr (Finset.mem_filter.mp hu).2.1.2
      rw [lintegral_dirac' _ hf.ennreal_ofReal]
      have he : 1 ≤ Real.exp (ρ * (position x ω u - L)) :=
        Real.one_le_exp (mul_nonneg hρ.le hy.le)
      calc
        ENNReal.ofReal (f (position x ω u - L)) ≤ ENNReal.ofReal C :=
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfC _))
        _ = ENNReal.ofReal C * 1 := by rw [mul_one]
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp
            (ρ * (position x ω u - L))) :=
          mul_le_mul_of_nonneg_left (by simpa using ENNReal.ofReal_le_ofReal he) (by simp)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩

public section

theorem windowDataOK_of_sibling_finite (ρ : ℝ) (hρ : 0 < ρ) (κ : Option ℝ)
    (L : ℝ) (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ y, |f y| ≤ C)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j)
    (w : CriticalReverseWindowData) (hp : ∀ kj, criticalReverseWindowDataSibling K w.1 kj →
      (∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)) ≠ ⊤) :
    windowDataOK ρ κ L K f z w ∧
        windowCorrectionMass ρ L K z w ≠ ⊤ := by
  classical
  have hden : windowDenominatorMass ρ L K z w ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      window_tsum_sibling_ne_top K w.1 _ hp⟩
  have hnum : windowNumeratorMass ρ κ L K f z w ≠ ⊤ := by
    cases κ with
    | none =>
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          window_tsum_sibling_ne_top K w.1 _ fun kj hkj =>
            ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp kj hkj))
              (lintegral_windowNonkilled_le_exp_mul ρ hρ L _ _ f hf C hC)⟩
    | some c =>
        apply ENNReal.add_ne_top.mpr
        constructor
        · change (if windowRootGood ρ c K z w.1
            then ENNReal.ofReal (f z.1) else 0) ≠ ⊤
          by_cases hg : windowRootGood ρ c K z w.1
          · rw [ite_eq_left hg]
            exact ENNReal.ofReal_ne_top
          · rw [ite_eq_right hg]
            exact ENNReal.zero_ne_top
        · apply window_tsum_sibling_ne_top K w.1
          intro kj hkj
          change (if windowSiblingGood ρ c K z w.1 kj then
            ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledTiltedHighBarrierGoodOvershootMeasure ρ
              c L (w.2.2 kj) (w.2.1 kj)
          else 0) ≠ ⊤
          by_cases hg : windowSiblingGood ρ c K z w.1 kj
          · rw [ite_eq_left hg]
            exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp kj hkj))
              (lintegral_nonkilledTiltedGood_le_exp_mul ρ hρ c L _ _ f hf C hC)
          · rw [ite_eq_right hg]
            exact ENNReal.zero_ne_top
  have hcorr : windowCorrectionMass ρ L K z w ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    apply window_tsum_sibling_ne_top K w.1
    intro kj hkj
    exact (nonkilled_correction_le ρ L _ _
      hρ (hp kj hkj)).1
  exact ⟨⟨hL, hz.1, hz.2, hnum, hden⟩, hcorr⟩

end

private abbrev Fields := (ℕ × ℕ) → ReproductionField

private abbrev exitExpMass (ρ L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y)) ∂nonkilledHighBarrierOvershootMeasure L x ω

private theorem measurable_exitExpMass (ρ L : ℝ) :
    Measurable (Function.uncurry (exitExpMass ρ L)) :=
  measurable_nonkilled_integral L _ (by fun_prop)

theorem ae_exitExpMass_ne_top (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      exitExpMass (sharedShiftCriticalTilt d) L x ω ≠ ⊤ := by
  have hm := (measurable_exitExpMass (sharedShiftCriticalTilt d) L).comp
    (show Measurable (fun ω : ReproductionField => (x, ω)) from
      measurable_const.prodMk measurable_id)
  exact (ae_lt_top' hm.aemeasurable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_nonkilled_exp_le d hd L x))).mono fun _ h => h.ne

private abbrev siblingMassFinite (ρ L : ℝ) (K : ℕ) (w : CriticalReverseWindowData) : Prop :=
  ∀ kj, criticalReverseWindowDataSibling K w.1 kj →
    exitExpMass ρ L (w.2.2 kj) (w.2.1 kj) ≠ ⊤

private theorem measurableSet_siblingMassFinite (ρ L : ℝ) (K : ℕ) :
    MeasurableSet {w | siblingMassFinite ρ L K w} := by
  rw [show {w | siblingMassFinite ρ L K w} = ⋂ kj, {w : CriticalReverseWindowData |
      criticalReverseWindowDataSibling K w.1 kj →
        exitExpMass ρ L (w.2.2 kj) (w.2.1 kj) ≠ ⊤} from by
    ext w
    simp only [siblingMassFinite, mem_ofPred_eq, mem_iInter]]
  apply MeasurableSet.iInter
  intro kj
  have ha : MeasurableSet {w : CriticalReverseWindowData |
      criticalReverseWindowDataSibling K w.1 kj} :=
    (measurableSet_windowSibling K kj).preimage measurable_fst
  have hm := measurable_nonkilled_integral_window L (fun y => Real.exp (ρ * y))
    (by fun_prop) kj
  convert ha.compl.union ((measurableSet_singleton ⊤).compl.preimage hm) using 1
  ext w
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
  tauto

private theorem ae_assembledSiblingMassFinite (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (a : Fin K → Reproduction × ℕ) :
    ∀ᵐ fields ∂Measure.infinitePi
        (fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw d hd)),
      siblingMassFinite (sharedShiftCriticalTilt d) L K
        (criticalReverseWindowAssemble L K z a fields) := by
  let w := criticalReverseWindowAssemble L K z a (fun _ => criticalEmptyField)
  apply ae_all_iff.2
  intro kj
  have ht : MeasurableSet {ω | exitExpMass (sharedShiftCriticalTilt d) L (w.2.2 kj) ω ≠ ⊤} :=
    (measurableSet_singleton ⊤).compl.preimage
      ((measurable_exitExpMass (sharedShiftCriticalTilt d) L).comp
        (measurable_const.prodMk measurable_id))
  have hv : ∀ᵐ fields ∂Measure.infinitePi
      (fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw d hd)),
      exitExpMass (sharedShiftCriticalTilt d) L (w.2.2 kj) (fields kj) ≠ ⊤ := by
    have heval : Measurable (fun g : Fields => g kj) := measurable_pi_apply kj
    apply (ae_map_iff heval.aemeasurable ht).1
    rw [Measure.infinitePi_map_eval]
    exact ae_exitExpMass_ne_top d hd L _
  filter_upwards [hv] with fields hf
  intro hs
  have hstart : (criticalReverseWindowAssemble L K z a fields).2.2 kj = w.2.2 kj := by
    simp only [w, criticalReverseWindowAssemble_def]
  have hfield : (criticalReverseWindowAssemble L K z a fields).2.1 kj = fields kj := by
    rw [criticalReverseWindowAssemble_def] at hs ⊢
    exact ite_eq_left hs
  rwa [hstart, hfield]

private theorem ae_siblingMassFinite_product (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) :
    ∀ᵐ w ∂daryWindowProduct d hd L K z,
      siblingMassFinite (sharedShiftCriticalTilt d) L K w := by
  let _ := daryWindowMarkKernel_markov d hd
  let assemble := fun p : (Fin K → Reproduction × ℕ) × Fields =>
    criticalReverseWindowAssemble L K z p.1 p.2
  have hassemble : Measurable assemble :=
    (measurable_assemble_uncurry L K).comp (measurable_const.prodMk measurable_id)
  rw [daryWindowProduct, ae_map_iff hassemble.aemeasurable
    (measurableSet_siblingMassFinite _ _ _)]
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_siblingMassFinite
    (sharedShiftCriticalTilt d) L K).preimage hassemble)).2
  exact ae_of_all _ (ae_assembledSiblingMassFinite d hd L K z)

public section

theorem ae_windowDataOK_product (d : ℕ) (hd : 2 ≤ d) (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) :
    ∀ᵐ w ∂daryWindowProduct d hd L K z,
      windowDataOK (sharedShiftCriticalTilt d) κ L K f z w ∧
        windowCorrectionMass (sharedShiftCriticalTilt d) L K z w ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hfb
  filter_upwards [ae_siblingMassFinite_product d hd L K z] with w hw
  exact windowDataOK_of_sibling_finite (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos κ L hL K f hf C hC z hz w hw

end

end BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow
