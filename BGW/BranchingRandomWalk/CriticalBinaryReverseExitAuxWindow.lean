/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxSeries
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowRatio
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowData
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowKernel

/-!
# Critical binary reverse-window functionals

The explicit sibling-averaged functionals and their finite-to-infinite error bound.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## `lemvarphi-infinity`: explicit sibling-averaged functionals -/

/-- The regular conditional law of stopped data given the reverse observation. -/
private abbrev criticalReverseWindowConditionalKernel (L x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
  letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  letI : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  ProbabilityTheory.condDistrib (criticalReverseWindowData L x)
    (markedStrictAboveReverseExit L x K) (criticalPositiveMarkedFieldLaw x)

private theorem binaryReverseExit_ae_windowKernel_zero (L x : ℝ) (hx : 0 ≤ x) :
    ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x 0)).map (markedStrictAboveReverseExit L x 0),
      (criticalReverseWindowConditionalKernel L x hx 0 z).map
          (criticalReverseWindowRetain L 0 z) =
        criticalReverseWindowSiblingMarkMeasure L 0 z := by
  let _ : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  let _ : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  let _ : IsMarkovKernel (criticalReverseWindowConditionalKernel L x hx 0) := by
    unfold criticalReverseWindowConditionalKernel
    infer_instance
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    unfold criticalSelectedIncrementSiblingKernel
    infer_instance
  apply Eventually.of_forall
  intro z
  let w₀ := criticalReverseWindowAssemble L 0 z
    (fun i => Fin.elim0 i) (fun _ => criticalEmptyField)
  have hconstant (litters : Fin 0 → Reproduction × ℕ)
      (fields : (ℕ × ℕ) → ReproductionField) :
      criticalReverseWindowAssemble L 0 z litters fields = w₀ := by
    simp [criticalReverseWindowAssemble, criticalReverseWindowDataSibling,
      criticalReverseWindowOffSpineSibling, w₀]
  have hretain : criticalReverseWindowRetain L 0 z = fun _ => w₀ := by
    funext w
    exact hconstant _ _
  unfold criticalReverseWindowSiblingMarkMeasure
  let P := (Fin 0 → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)
  have hassemble : (fun p : P => criticalReverseWindowAssemble L 0 z p.1 p.2) =
      fun _ => w₀ := funext fun p => hconstant p.1 p.2
  rw [hretain, hassemble]
  rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]

/-- The numerator belongs to `[0,1]` because `ENNReal.ofReal` clips negative tests. -/
private theorem criticalReverseWindowNumerator_mem_Icc (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowNumerator κ L K f z w ∈ Set.Icc 0 1 := by
  unfold criticalReverseWindowNumerator
  split_ifs
  · simp
  · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- The full and good masses are finite almost surely under the selected law on a retained
history, for bounded measurable tests. -/
private theorem ae_criticalReverseWindowDataOK {x : ℝ} (hx : 0 ≤ x) {L : ℝ} (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      m ∈ markedStrictAboveHistoryEvent L x K →
        criticalReverseWindowDataOK (some 1) L K f
          (markedStrictAboveReverseExit L x K m) (criticalReverseWindowData L x m) ∧
        criticalReverseWindowCorrectionMass L K
          (markedStrictAboveReverseExit L x K m)
          (criticalReverseWindowData L x m) ≠ ⊤ := by
  filter_upwards [ae_criticalReverseWindowDataOK_direct hx hL K f hf hfb] with m hm
  exact fun _ => hm

/-- The full and good masses are finite almost surely under the fixed product law. -/
private theorem ae_criticalReverseWindowDataOK_product (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C) (z : ℝ × (Fin K → ℝ))
    (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) :
    ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure L K z,
      criticalReverseWindowDataOK κ L K f z w ∧
        criticalReverseWindowCorrectionMass L K z w ≠ ⊤ := by
  exact binaryReverseExit_ae_dataOK_product κ L hL K f hf hfb z hz

/-- On the finite positive source domain, `D ≤ B²/ρ`. -/
private theorem criticalReverseWindowCorrection_le (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData)
    (hw : criticalReverseWindowDataOK none L K 0 z w) :
    criticalReverseWindowCorrection L K z w ≤
      (criticalReverseWindowDenominator L K z w) ^ 2 / criticalBinaryTilt := by
  classical
  let ρ := criticalBinaryTilt
  let Bmass (kj : ℕ × ℕ) := ∫⁻ y, ENNReal.ofReal (Real.exp (ρ * y))
    ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
  let Dmass (kj : ℕ × ℕ) := ∫⁻ y, ENNReal.ofReal (y * Real.exp (ρ * y))
    ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)
  let b : Unit ⊕ (ℕ × ℕ) → ℝ
    | .inl () => Real.exp (ρ * z.1)
    | .inr kj => if criticalReverseWindowDataSibling K w.1 kj then (Bmass kj).toReal else 0
  let d : Unit ⊕ (ℕ × ℕ) → ℝ
    | .inl () => z.1 * Real.exp (ρ * z.1)
    | .inr kj => if criticalReverseWindowDataSibling K w.1 kj then (Dmass kj).toReal else 0
  have hρ : 0 < ρ := sharedShiftCriticalTilt_pos (by norm_num)
  have hsumfin : (∑' kj : ℕ × ℕ,
      if criticalReverseWindowDataSibling K w.1 kj then Bmass kj else 0) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hw.2.2.2.2
    exact le_add_left le_rfl
  have htermB (kj : ℕ × ℕ) :
      (if criticalReverseWindowDataSibling K w.1 kj then Bmass kj else 0) ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top hsumfin kj
  have hfinB (kj : ℕ × ℕ) (hkj : criticalReverseWindowDataSibling K w.1 kj) :
      Bmass kj ≠ ⊤ := by
    have h := htermB kj
    rw [ite_eq_left hkj] at h
    exact h
  have hinner (kj : ℕ × ℕ) (hkj : criticalReverseWindowDataSibling K w.1 kj) :
      Dmass kj ≠ ⊤ ∧ (Dmass kj).toReal ≤ (Bmass kj).toReal ^ 2 / ρ := by
    exact binaryReverseExit_nonkilled_correction_le ρ L (w.2.2 kj) (w.2.1 kj) hρ (hfinB kj hkj)
  have htermD (kj : ℕ × ℕ) :
      (if criticalReverseWindowDataSibling K w.1 kj then Dmass kj else 0) ≠ ⊤ := by
    by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
    · rw [ite_eq_left hkj]
      exact (hinner kj hkj).1
    · simp [hkj]
  have hb (i : Unit ⊕ (ℕ × ℕ)) : 0 ≤ b i := by
    cases i with
    | inl u => exact (Real.exp_pos _).le
    | inr kj =>
        simp only [b]
        split_ifs <;> positivity
  have hd (i : Unit ⊕ (ℕ × ℕ)) : 0 ≤ d i := by
    cases i with
    | inl u => exact mul_nonneg hw.2.1.le (Real.exp_pos _).le
    | inr kj =>
        simp only [d]
        split_ifs <;> positivity
  have hbd (i : Unit ⊕ (ℕ × ℕ)) : d i ≤ b i ^ 2 / ρ := by
    cases i with
    | inl u =>
        rcases u with ⟨⟩
        have hexp : ρ * z.1 ≤ Real.exp (ρ * z.1) := by
          have h := Real.add_one_le_exp (ρ * z.1)
          linarith
        apply (le_div_iff₀ hρ).2
        calc
          d (.inl ()) * ρ = (ρ * z.1) * Real.exp (ρ * z.1) := by
            dsimp only [d]
            ring
          _ ≤ Real.exp (ρ * z.1) * Real.exp (ρ * z.1) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ = b (.inl ()) ^ 2 := by
            dsimp only [b]
            ring
    | inr kj =>
        by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
        · rw [show b (.inr kj) = (Bmass kj).toReal by simp [b, hkj],
            show d (.inr kj) = (Dmass kj).toReal by simp [d, hkj]]
          exact (hinner kj hkj).2
        · simp [b, d, hkj]
  have hBm : criticalReverseWindowDenominatorMass L K z w =
      ∑' i : Unit ⊕ (ℕ × ℕ), ENNReal.ofReal (b i) := by
    change ENNReal.ofReal (Real.exp (ρ * z.1)) +
      (∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then Bmass kj else 0) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, b]
    congr 1
    apply tsum_congr
    intro kj
    by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
    · rw [ite_eq_left hkj, ite_eq_left hkj]
      exact (ENNReal.ofReal_toReal (hfinB kj hkj)).symm
    · simp [hkj]
  have hDm : criticalReverseWindowCorrectionMass L K z w =
      ∑' i : Unit ⊕ (ℕ × ℕ), ENNReal.ofReal (d i) := by
    change ENNReal.ofReal (z.1 * Real.exp (ρ * z.1)) +
      (∑' kj : ℕ × ℕ, if criticalReverseWindowDataSibling K w.1 kj then Dmass kj else 0) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, d]
    congr 1
    apply tsum_congr
    intro kj
    by_cases hkj : criticalReverseWindowDataSibling K w.1 kj
    · rw [ite_eq_left hkj, ite_eq_left hkj]
      exact (ENNReal.ofReal_toReal (hinner kj hkj).1).symm
    · simp [hkj]
  have hbs : Summable b := by
    have hsum : (∑' i : Unit ⊕ (ℕ × ℕ), ENNReal.ofReal (b i)) ≠ ⊤ := by
      rw [← hBm]
      exact hw.2.2.2.2
    have h := ENNReal.summable_toReal hsum
    convert h using 1
    ext i
    exact (ENNReal.toReal_ofReal (hb i)).symm
  have hseries := binaryReverseExit_summable_and_tsum_le_sq_div b d ρ hρ hb hd hbd hbs
  have hBreal : criticalReverseWindowDenominator L K z w = ∑' i : Unit ⊕ (ℕ × ℕ), b i := by
    change (criticalReverseWindowDenominatorMass L K z w).toReal = _
    rw [hBm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hb i)
  have hDreal : criticalReverseWindowCorrection L K z w = ∑' i : Unit ⊕ (ℕ × ℕ), d i := by
    change (criticalReverseWindowCorrectionMass L K z w).toReal = _
    rw [hDm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hd i)
  rw [hBreal, hDreal]
  exact hseries.2

private theorem binaryReverseExit_ratio_error_algebra (A B D L ρ : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hB : 0 < B) (hD0 : 0 ≤ D) (hDle : D ≤ B ^ 2 / ρ) (hL : 0 < L) (hρ : 0 < ρ) :
    |A / (B + D / L) - A / B| ≤ 1 / (ρ * L) := by
  have hden : 0 < B + D / L := by positivity
  have hf_le : A / (B + D / L) ≤ A / B := by
    apply div_le_div_of_nonneg_left hA0 hB
    exact le_add_of_nonneg_right (div_nonneg hD0 hL.le)
  rw [abs_of_nonpos (sub_nonpos.mpr hf_le)]
  have hexpand : A / B - A / (B + D / L) =
      A * (D / L) / (B * (B + D / L)) := by
    field_simp [hB.ne', hden.ne']
    ring
  rw [neg_sub, hexpand]
  apply (div_le_div_iff₀ (mul_pos hB hden) (mul_pos hρ hL)).2
  field_simp [hL.ne', hρ.ne']
  have hDle' : ρ * D ≤ B ^ 2 := by
    have h := (le_div_iff₀ hρ).mp hDle
    simpa [mul_comm] using h
  nlinarith [mul_le_mul_of_nonneg_left hDle' (mul_nonneg hA0 hL.le),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hL.le) (sq_nonneg B),
    mul_nonneg hB.le hD0]
/-- The two actual ratios differ by at most `1/(ρL)` on the source domain. -/
private theorem criticalReverseWindowRatioError_le (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData)
    (hw : criticalReverseWindowDataOK κ L K f z w) :
    |criticalFiniteWindowRatio κ L K f z w -
      criticalInfiniteWindowRatio κ L K f z w| ≤ 1 / (criticalBinaryTilt * L) := by

  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  let Bm := criticalReverseWindowDenominatorMass L K z w
  let A := criticalReverseWindowNumerator κ L K f z w
  let B := criticalReverseWindowDenominator L K z w
  let D := criticalReverseWindowCorrection L K z w
  have hBm0 : Bm ≠ 0 := by
    apply ne_of_gt
    calc
      0 < ENNReal.ofReal (Real.exp (criticalBinaryTilt * z.1)) :=
        ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      _ ≤ Bm := by
        unfold Bm criticalReverseWindowDenominatorMass
        exact le_add_right le_rfl
  have hB : 0 < B := ENNReal.toReal_pos hBm0 hw.2.2.2.2
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hw0 : criticalReverseWindowDataOK none L K 0 z w := by
    refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_, hw.2.2.2.2⟩
    simp [criticalReverseWindowNumeratorMass]
  have hDle : D ≤ B ^ 2 / criticalBinaryTilt := criticalReverseWindowCorrection_le L K z w hw0
  have hA := criticalReverseWindowNumerator_mem_Icc κ L K f z w
  rw [criticalFiniteWindowRatio, criticalInfiniteWindowRatio, ite_eq_left hw, ite_eq_left hw]
  exact binaryReverseExit_ratio_error_algebra A B D L criticalBinaryTilt hA.1 hA.2 hB hD0 hDle hL hρ


/-- The concrete finite-level AHZ functional averaged over the selected-increment product law. -/
private abbrev criticalFiniteWindowFunctional
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  ∫ w, criticalFiniteWindowRatio κ L K f z w
    ∂criticalReverseWindowSiblingMarkMeasure L K z

/-- The concrete infinite-level functional uses the same product law and absolute barrier. -/
private abbrev criticalInfiniteWindowFunctional
    (κ : Option ℝ) (L : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  ∫ w, criticalInfiniteWindowRatio κ L K f z w
    ∂criticalReverseWindowSiblingMarkMeasure L K z

/-- The full fixed-window functional, with its absolute barrier dependence. -/
private abbrev criticalFullReverseWindowFunctional (f : ℝ → ℝ) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  criticalInfiniteWindowFunctional none L K f z

/-- The good fixed-window functional with the same full denominator and product law. -/
private abbrev criticalGoodReverseWindowFunctional (κ : ℝ) (f : ℝ → ℝ) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : ℝ :=
  criticalInfiniteWindowFunctional (some κ) L K f z

private theorem measurable_integral_siblingMarkMeasure (L : ℝ) (K : ℕ)
    (r : (ℝ × (Fin K → ℝ)) → CriticalReverseWindowData → ℝ)
    (hr : Measurable (Function.uncurry r)) :
    Measurable (fun z => ∫ w, r z w ∂criticalReverseWindowSiblingMarkMeasure L K z) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  let κ : Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
    ⟨criticalReverseWindowSiblingMarkMeasure L K,
      measurable_criticalReverseWindowSiblingMarkMeasure L K⟩
  let _ : IsMarkovKernel κ := ⟨fun z => by
    dsimp [κ, criticalReverseWindowSiblingMarkMeasure]
    infer_instance⟩
  exact (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := κ)
    hr.stronglyMeasurable).measurable

/-- The full fixed-window functional is measurable in the reverse observation. -/
private theorem measurable_criticalFullReverseWindowFunctional (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalFullReverseWindowFunctional f L K) := by
  exact measurable_integral_siblingMarkMeasure L K (criticalInfiniteWindowRatio none L K f)
    (binaryReverseExit_measurable_infiniteRatio none L K f hf)

/-- The good fixed-window functional is measurable in the reverse observation. -/
private theorem measurable_criticalGoodReverseWindowFunctional (κ : ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalGoodReverseWindowFunctional κ f L K) := by
  exact measurable_integral_siblingMarkMeasure L K (criticalInfiniteWindowRatio (some κ) L K f)
    (binaryReverseExit_measurable_infiniteRatio (some κ) L K f hf)

/-- The finite functional is measurable in the reverse observation. -/
private theorem measurable_criticalFiniteWindowFunctional (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalFiniteWindowFunctional κ L K f) := by
  exact measurable_integral_siblingMarkMeasure L K (criticalFiniteWindowRatio κ L K f)
    (binaryReverseExit_measurable_finiteRatio κ L K f hf)

/-- The infinite functional is measurable in the reverse observation. -/
private theorem measurable_criticalInfiniteWindowFunctional (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalInfiniteWindowFunctional κ L K f) := by
  exact measurable_integral_siblingMarkMeasure L K (criticalInfiniteWindowRatio κ L K f)
    (binaryReverseExit_measurable_infiniteRatio κ L K f hf)

/-- Averaging preserves the pathwise `1/(ρL)` error under the fixed product law. -/
private theorem binaryReverseExit_functionalError_le_of_domain (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) :
    |criticalFiniteWindowFunctional κ L K f z -
      criticalInfiniteWindowFunctional κ L K f z| ≤ 1 / (criticalBinaryTilt * L) := by
  let μ := criticalReverseWindowSiblingMarkMeasure L K z
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ, criticalReverseWindowSiblingMarkMeasure]
    let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
      unfold criticalSelectedIncrementSiblingKernel
      infer_instance
    infer_instance
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hbound (w : CriticalReverseWindowData) :
      |criticalFiniteWindowRatio κ L K f z w| ≤ 1 ∧
        |criticalInfiniteWindowRatio κ L K f z w| ≤ 1 := by
    by_cases hw : criticalReverseWindowDataOK κ L K f z w
    swap
    · simp [criticalFiniteWindowRatio, criticalInfiniteWindowRatio, hw]
    have hBmass : ENNReal.ofReal (Real.exp (criticalBinaryTilt * z.1)) ≤
        criticalReverseWindowDenominatorMass L K z w := by
      unfold criticalReverseWindowDenominatorMass
      exact le_add_right le_rfl
    have hBexp : Real.exp (criticalBinaryTilt * z.1) ≤
        criticalReverseWindowDenominator L K z w := by
      have h := ENNReal.toReal_mono hw.2.2.2.2 hBmass
      simpa only [criticalReverseWindowDenominator,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
    have hexp : 1 ≤ Real.exp (criticalBinaryTilt * z.1) :=
      Real.one_le_exp (mul_nonneg hρ.le hz.1.le)
    have hB : 1 ≤ criticalReverseWindowDenominator L K z w := hexp.trans hBexp
    have hD : 0 ≤ criticalReverseWindowCorrection L K z w / L :=
      div_nonneg ENNReal.toReal_nonneg hL.le
    have hA := criticalReverseWindowNumerator_mem_Icc κ L K f z w
    rw [criticalFiniteWindowRatio, criticalInfiniteWindowRatio, ite_eq_left hw, ite_eq_left hw]
    constructor
    · rw [abs_of_nonneg (div_nonneg hA.1 (by linarith))]
      exact (div_le_one (by linarith)).2 (by linarith [hA.2])
    · rw [abs_of_nonneg (div_nonneg hA.1 (by linarith))]
      exact (div_le_one (by linarith)).2 (by linarith [hA.2])
  have hFi : Integrable (criticalFiniteWindowRatio κ L K f z) μ := by
    apply Integrable.of_bound
      (measurable_criticalFiniteWindowRatio κ L K f hf z).aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      simpa only [Real.norm_eq_abs] using (hbound w).1
  have hIi : Integrable (criticalInfiniteWindowRatio κ L K f z) μ := by
    apply Integrable.of_bound
      (measurable_criticalInfiniteWindowRatio κ L K f hf z).aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      simpa only [Real.norm_eq_abs] using (hbound w).2
  change |∫ w, criticalFiniteWindowRatio κ L K f z w ∂μ -
    ∫ w, criticalInfiniteWindowRatio κ L K f z w ∂μ| ≤ _
  rw [← integral_sub hFi hIi]
  calc
    |∫ w, (criticalFiniteWindowRatio κ L K f z w -
        criticalInfiniteWindowRatio κ L K f z w) ∂μ| =
        ‖∫ w, (criticalFiniteWindowRatio κ L K f z w -
          criticalInfiniteWindowRatio κ L K f z w) ∂μ‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ (1 / (criticalBinaryTilt * L)) * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      exact ae_of_all _ fun w => by
        by_cases hw : criticalReverseWindowDataOK κ L K f z w
        · simpa only [Real.norm_eq_abs] using
            criticalReverseWindowRatioError_le κ L hL K f z w hw
        · simp only [criticalFiniteWindowRatio, criticalInfiniteWindowRatio, hw,
            ↓reduceIte, sub_self, abs_zero, Real.norm_eq_abs]
          positivity
    _ = 1 / (criticalBinaryTilt * L) := by rw [probReal_univ, mul_one]

/-- Averaging preserves the pathwise `1/(ρL)` error under the fixed product law. `_hdata` keeps
the almost-sure data domain: its coordinates are nonnegative reverse partial sums, while
successive selected increments may still be negative. -/
private theorem criticalReverseWindowFunctionalError_le (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j)
    (_hdata : ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure L K z,
      criticalReverseWindowDataOK κ L K f z w) :
    |criticalFiniteWindowFunctional κ L K f z -
      criticalInfiniteWindowFunctional κ L K f z| ≤ 1 / (criticalBinaryTilt * L) := by
  exact binaryReverseExit_functionalError_le_of_domain κ L hL K f hf z hz

/-- A finite first strict exit has positive overshoot and nonnegative reversed increments. -/
private theorem binaryReverseExit_pathReverseExit_domain (L : ℝ) (K : ℕ) (S : ℕ → ℝ)
    (hτ : firstStrictAbove L S ≠ ⊤) :
    0 < (pathStrictAboveReverseExit L K S).1 ∧
      ∀ j, 0 ≤ (pathStrictAboveReverseExit L K S).2 j := by
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hτ
  change S (firstStrictAbove L S).untopA ∈ Set.Ioi L at hmem
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hτ
  rw [← hn] at hmem
  have hnat : (↑n : ℕ∞).untopA = n := by
    have hcoe : ((↑n : ℕ∞).untopA : ℕ∞) = ↑n := by
      rw [WithTop.untopA_eq_untop (ENat.natCast_ne_top n)]
      exact WithTop.coe_untop (α := ℕ) (↑n) (ENat.natCast_ne_top n)
    exact ENat.natCast_inj.mp hcoe
  have hm : L < S n := by simpa only [Set.mem_Ioi, hnat] using hmem
  constructor
  · change 0 < (if firstStrictAbove L S = ⊤ then 0
      else S (firstStrictAbove L S).toNat - L)
    rw [ite_eq_right hτ, ← hn]
    simp only [ENat.toNat_natCast]
    linarith
  · intro j
    change (if firstStrictAbove L S = ⊤ then 0 else
      if j.val + 1 ≤ (firstStrictAbove L S).toNat then
        S (firstStrictAbove L S).toNat - S ((firstStrictAbove L S).toNat - (j.val + 1))
      else 0) ≥ 0
    rw [ite_eq_right hτ]
    split_ifs with hj
    · rw [← hn] at hj ⊢
      simp only [ENat.toNat_natCast] at hj ⊢
      have hprev : S (n - (j.val + 1)) ≤ L := by
        by_contra hcon
        have hmem' : S (n - (j.val + 1)) ∈ Set.Ioi L := lt_of_not_ge hcon
        have hle : firstStrictAbove L S ≤ (n - (j.val + 1) : ℕ) := by
          apply MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _)
          exact hmem'
        rw [← hn] at hle
        have hle' : n ≤ n - (j.val + 1) := by exact_mod_cast hle
        omega
      linarith
    · exact le_rfl

/-- The unnormalized AHZ error between the two concrete `κ = 1` functionals on `K < τ`. -/
private abbrev criticalReverseWindowError (L x : ℝ) (K : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ m in markedStrictAboveHistoryEvent L x K,
    |criticalFiniteWindowFunctional (some 1) L K f
        (markedStrictAboveReverseExit L x K m) -
      criticalInfiniteWindowFunctional (some 1) L K f
        (markedStrictAboveReverseExit L x K m)|
    ∂criticalPositiveMarkedFieldLaw x

/-- AHZ `lemvarphi-infinity`: the unnormalized fixed-to-infinite-window error tends to zero. `_hK`
preserves the nonempty-window domain and `_hfnonneg` its nonnegative-test domain;
`ENNReal.ofReal` makes the proof independent of the latter. -/
private theorem tendsto_criticalReverseWindowError {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (_hK : 1 ≤ K)
    (f : ℝ → ℝ) (hf : Measurable f) (_hfnonneg : ∀ y, 0 ≤ f y) :
    Tendsto (fun L : ℝ => criticalReverseWindowError L x K f) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hnonneg (L : ℝ) : 0 ≤ criticalReverseWindowError L x K f := by
    apply integral_nonneg
    intro m
    exact abs_nonneg _
  have hbound : ∀ᶠ L : ℝ in atTop,
      criticalReverseWindowError L x K f ≤ 1 / (criticalBinaryTilt * L) := by
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop x] with L hL hxL
    let μ := (criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x K)
    have hle : ∀ᵐ m ∂μ, ‖|criticalFiniteWindowFunctional (some 1) L K f
          (markedStrictAboveReverseExit L x K m) -
        criticalInfiniteWindowFunctional (some 1) L K f
          (markedStrictAboveReverseExit L x K m)|‖ ≤ 1 / (criticalBinaryTilt * L) := by
      apply ae_restrict_of_ae
      filter_upwards [ae_criticalUpperSpineTime_eq_firstStrictAbove hx hxL]
        with m hm
      rw [Real.norm_eq_abs, abs_abs]
      exact binaryReverseExit_functionalError_le_of_domain (some 1) L hL K f hf
        (markedStrictAboveReverseExit L x K m)
        (binaryReverseExit_pathReverseExit_domain L K (criticalMarkedPath x m) hm.1)
    have hmass : μ.real Set.univ ≤ 1 := by
      dsimp only [μ]
      rw [measureReal_restrict_apply_univ]
      exact measureReal_le_one
    calc
      _ ≤ (1 / (criticalBinaryTilt * L)) * μ.real Set.univ := by
        have hint := norm_integral_le_of_norm_le_const hle
        rwa [Real.norm_of_nonneg (hnonneg L)] at hint
      _ ≤ (1 / (criticalBinaryTilt * L)) * 1 := by
        apply mul_le_mul_of_nonneg_left hmass
        positivity
      _ = 1 / (criticalBinaryTilt * L) := mul_one _
  apply squeeze_zero' (Eventually.of_forall hnonneg) hbound
  have hden : Tendsto (fun L : ℝ => criticalBinaryTilt * L) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hρ tendsto_id
  exact tendsto_const_nhds.div_atTop hden


namespace CriticalBinaryReverseExitWindow

private abbrev legacySibling := @criticalReverseWindowDataSibling
private abbrev legacyIncrement := @criticalReverseWindowIncrement
private abbrev legacyAssemble := @criticalReverseWindowAssemble
private abbrev legacyRetain := @criticalReverseWindowRetain
private abbrev legacyProduct := @criticalReverseWindowSiblingMarkMeasure
private abbrev legacyCond := @criticalReverseWindowConditionalKernel
private abbrev legacyGoodEdge := @criticalReverseWindowGoodEdge
private abbrev legacyGoodFrom := @criticalReverseWindowGoodFrom
private abbrev legacyRootGood := @criticalReverseWindowRootGood
private abbrev legacySiblingGood := @criticalReverseWindowSiblingGood
private abbrev legacyNumeratorMass := @criticalReverseWindowNumeratorMass
private abbrev legacyDenominatorMass := @criticalReverseWindowDenominatorMass
private abbrev legacyCorrectionMass := @criticalReverseWindowCorrectionMass
private abbrev legacyDataOK := @criticalReverseWindowDataOK
private abbrev legacyNumerator := @criticalReverseWindowNumerator
private abbrev legacyDenominator := @criticalReverseWindowDenominator
private abbrev legacyCorrection := @criticalReverseWindowCorrection
private abbrev legacyFiniteRatio := @criticalFiniteWindowRatio
private abbrev legacyInfiniteRatio := @criticalInfiniteWindowRatio
private abbrev legacyObservation := @markedStrictAboveReverseExit
private abbrev legacyHistory := @markedStrictAboveHistoryEvent
private abbrev legacyData := @criticalReverseWindowData
private abbrev legacyOvershootMeasure := @nonkilledHighBarrierOvershootMeasure
private abbrev legacyGoodOvershootMeasure := @nonkilledHighBarrierGoodOvershootMeasure

end CriticalBinaryReverseExitWindow

end BGW.BranchingRandomWalk
