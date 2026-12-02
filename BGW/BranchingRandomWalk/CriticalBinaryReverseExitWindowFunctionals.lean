/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxMarked
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowComparisons
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowPartition
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxSeries
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions

/-!
# Critical binary reverse-window functionals

Conditional sibling kernels, reverse-window ratios, and the functional error bound.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance : MeasurableSpace (List ℕ) := ⊤

/-! ## `lemvarphi-infinity`: explicit sibling-averaged functionals -/

/-- The fixed product law is measurable in the reverse observation. -/
theorem measurable_criticalReverseWindowSiblingMarkMeasure (L : ℝ) (K : ℕ) :
    Measurable (criticalReverseWindowSiblingMarkMeasure L K) := by
  exact CriticalBinaryReverseExitWindow.measurable_windowProduct L K

/-- On the retained-history observation law, the conditional stopped data reduce to the fixed
product of tilted sibling-mark kernels and original descendant fields. -/
theorem ae_criticalReverseWindowConditionalKernel_eq_product (L x : ℝ)
    (hx : 0 ≤ x) (K : ℕ) :
    ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (criticalReverseWindowConditionalKernel L x hx K z).map
          (criticalReverseWindowRetain L K z) =
        criticalReverseWindowSiblingMarkMeasure L K z := by
  cases K with
  | zero =>
    rw [CriticalBinaryReverseExitWindow.history_eq L x 0, CriticalBinaryReverseExitWindow.observation_eq L x 0]
    filter_upwards [binaryReverseExit_ae_windowKernel_zero L x hx] with z hz
    rw [CriticalBinaryReverseExitWindow.cond_eq L x hx 0, CriticalBinaryReverseExitWindow.retain_eq L 0 z, CriticalBinaryReverseExitWindow.product_eq L 0 z]
    exact hz
  | succ K =>
    rw [CriticalBinaryReverseExitWindow.history_eq L x (K + 1), CriticalBinaryReverseExitWindow.observation_eq L x (K + 1)]
    filter_upwards [CriticalBinaryReverseExitWindow.ae_windowKernel_positive L x hx (K + 1) (Nat.succ_ne_zero K)]
      with z hz
    rw [CriticalBinaryReverseExitWindow.cond_eq L x hx (K + 1), CriticalBinaryReverseExitWindow.retain_eq L (K + 1) z,
      CriticalBinaryReverseExitWindow.product_eq L (K + 1) z]
    exact hz

/-- The numerator belongs to `[0,1]` because `ENNReal.ofReal` clips negative tests. -/
theorem criticalReverseWindowNumerator_mem_Icc (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    criticalReverseWindowNumerator κ L K f z w ∈ Set.Icc 0 1 := by
  unfold criticalReverseWindowNumerator
  split_ifs
  · simp
  · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- The full and good masses are finite almost surely under the selected law on a retained
history, for bounded measurable tests. -/
theorem ae_criticalReverseWindowDataOK {x : ℝ} (hx : 0 ≤ x) {L : ℝ} (hL : 0 < L)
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
  intro
  simpa only [CriticalBinaryReverseExitWindow.observation_eq, CriticalBinaryReverseExitWindow.data_eq, CriticalBinaryReverseExitWindow.dataOK_eq,
    CriticalBinaryReverseExitWindow.correctionMass_eq] using hm

/-- The full and good masses are finite almost surely under the fixed product law. -/
theorem ae_criticalReverseWindowDataOK_product (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C) (z : ℝ × (Fin K → ℝ))
    (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) :
    ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure L K z,
      criticalReverseWindowDataOK κ L K f z w ∧
        criticalReverseWindowCorrectionMass L K z w ≠ ⊤ := by
  simpa only [CriticalBinaryReverseExitWindow.product_eq, CriticalBinaryReverseExitWindow.dataOK_eq, CriticalBinaryReverseExitWindow.correctionMass_eq] using
    binaryReverseExit_ae_dataOK_product κ L hL K f hf hfb z hz

/-- Finite-level ratio measurability in the retained data. -/
theorem measurable_criticalFiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalFiniteWindowRatio κ L K f z) := by
  exact (CriticalBinaryReverseExitWindow.measurable_finiteRatio_uncurry κ L K f hf).comp
    (measurable_const.prodMk measurable_id)

/-- Infinite-level ratio measurability in the retained data. -/
theorem measurable_criticalInfiniteWindowRatio (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalInfiniteWindowRatio κ L K f z) := by
  exact (CriticalBinaryReverseExitWindow.measurable_infiniteRatio_uncurry κ L K f hf).comp
    (measurable_const.prodMk measurable_id)

/-- The Laplace correction of one nonkilled atomic exit measure is bounded by its mass squared. -/
private theorem reverseExitWindow_nonkilled_correction_le (ρ L y : ℝ) (field : ReproductionField)
    (hρ : 0 < ρ)
    (hfin : (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field) ≠ ⊤) :
    (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
        ∂nonkilledHighBarrierOvershootMeasure L y field) ≠ ⊤ ∧
      (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
          ∂nonkilledHighBarrierOvershootMeasure L y field).toReal ≤
        (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
          ∂nonkilledHighBarrierOvershootMeasure L y field).toReal ^ 2 / ρ := by
  classical
  let _ : MeasurableSpace Address := ⊤
  let _ : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  let exits (n : ℕ) := (generation (tree field) n).filter (fun u =>
    (∀ k < u.length, position y field (u.take k) ≤ L) ∧ L < position y field u)
  let ι := Σ n, {u // u ∈ exits n}
  let b : ι → ℝ := fun i => Real.exp (ρ * (position y field i.2.1 - L))
  let d : ι → ℝ := fun i =>
    (position y field i.2.1 - L) * Real.exp (ρ * (position y field i.2.1 - L))
  have hpos (i : ι) : 0 < position y field i.2.1 - L := by
    have hi := (Finset.mem_filter.mp i.2.2).2.2
    exact sub_pos.mpr hi
  have hb (i : ι) : 0 ≤ b i := (Real.exp_pos _).le
  have hd (i : ι) : 0 ≤ d i := mul_nonneg (hpos i).le (Real.exp_pos _).le
  have hbd (i : ι) : d i ≤ b i ^ 2 / ρ := by
    have hexp : ρ * (position y field i.2.1 - L) ≤
        Real.exp (ρ * (position y field i.2.1 - L)) := by
      have h := Real.add_one_le_exp (ρ * (position y field i.2.1 - L))
      linarith
    apply (le_div_iff₀ hρ).2
    calc
      d i * ρ = (ρ * (position y field i.2.1 - L)) *
          Real.exp (ρ * (position y field i.2.1 - L)) := by
        dsimp only [d]
        ring
      _ ≤ Real.exp (ρ * (position y field i.2.1 - L)) *
          Real.exp (ρ * (position y field i.2.1 - L)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = b i ^ 2 := by
        dsimp only [b]
        ring
  have hformula (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ r, g r ∂nonkilledHighBarrierOvershootMeasure L y field) =
        ∑' i : ι, g (position y field i.2.1 - L) := by
    unfold nonkilledHighBarrierOvershootMeasure
    rw [lintegral_map hg (measurable_of_countable _)]
    unfold nonkilledHighBarrierExitAddressMeasure
    rw [lintegral_sum_measure]
    simp_rw [lintegral_finsetSum_measure, lintegral_dirac]
    change (∑' n : ℕ, ∑ u ∈ exits n, g (position y field u - L)) = _
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro n
    simp only [tsum_fintype, exits, Finset.univ_eq_attach]
    exact (Finset.sum_attach _ _).symm
  have hBm : (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field) =
      ∑' i : ι, ENNReal.ofReal (b i) := by
    rw [hformula _ (by fun_prop)]
  have hDm : (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field) =
      ∑' i : ι, ENNReal.ofReal (d i) := by
    rw [hformula _ (by fun_prop)]
  have hbs : Summable b := by
    have hsum : (∑' i : ι, ENNReal.ofReal (b i)) ≠ ⊤ := by rwa [← hBm]
    have h := ENNReal.summable_toReal hsum
    convert h using 1
    ext i
    exact (ENNReal.toReal_ofReal (hb i)).symm
  have hseries := binaryReverseExit_summable_and_tsum_le_sq_div b d ρ hρ hb hd hbd hbs
  have hBreal : (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field).toReal = ∑' i : ι, b i := by
    rw [hBm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hb i)
  have hDreal : (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field).toReal = ∑' i : ι, d i := by
    rw [hDm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hd i)
  constructor
  · rw [hDm]
    exact hseries.1.tsum_ofReal_ne_top
  · rw [hBreal, hDreal]
    exact hseries.2


/-- On the finite positive source domain, `D ≤ B²/ρ`. -/
theorem criticalReverseWindowCorrection_le (L : ℝ) (K : ℕ)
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
    exact reverseExitWindow_nonkilled_correction_le ρ L (w.2.2 kj) (w.2.1 kj) hρ (hfinB kj hkj)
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
theorem criticalReverseWindowRatioError_le (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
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


/-- The full fixed-window functional is measurable in the reverse observation. -/
theorem measurable_criticalFullReverseWindowFunctional (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalFullReverseWindowFunctional f L K) := by
  exact CriticalBinaryReverseExitWindow.measurable_integral_windowProduct L K _
    (CriticalBinaryReverseExitWindow.measurable_infiniteRatio_uncurry none L K f hf)

/-- The good fixed-window functional is measurable in the reverse observation. -/
theorem measurable_criticalGoodReverseWindowFunctional (κ : ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalGoodReverseWindowFunctional κ f L K) := by
  exact CriticalBinaryReverseExitWindow.measurable_integral_windowProduct L K _
    (CriticalBinaryReverseExitWindow.measurable_infiniteRatio_uncurry (some κ) L K f hf)

private theorem reverseExitWindow_measurableSet_reverseWindowSibling (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {d : CriticalReverseWindowStoppedData |
      criticalReverseWindowDataSibling K d kj} := by
  classical
  by_cases hj : 1 ≤ kj.2
  · have htime : MeasurableSet {d : CriticalReverseWindowStoppedData | kj.1 < d.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hdir : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.1 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_fst.comp measurable_snd)
    have hne : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≠ d.2.1 kj.1} := (measurableSet_eq_fun measurable_const hdir).compl
    have hobs : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.2 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_snd.comp measurable_snd)
    have hbool : MeasurableSet {d : CriticalReverseWindowStoppedData |
        (d.2.2 kj.1).2} := measurableSet_eq_fun (measurable_snd.comp hobs) measurable_const
    have hcount : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≤ (d.2.2 kj.1).1.1} := measurableSet_le measurable_const
      (measurable_fst.comp (measurable_fst.comp hobs))
    have hlast : MeasurableSet {d : CriticalReverseWindowStoppedData |
        d.1 - K < kj.1 + 1 ∧ kj.1 + 1 ≤ d.1} :=
      (measurableSet_lt (measurable_fst.sub measurable_const) measurable_const).inter
        (measurableSet_le measurable_const measurable_fst)
    simpa only [criticalReverseWindowDataSibling, criticalReverseWindowOffSpineSibling,
      hj, true_and, Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
    ((((htime.inter hne).inter hbool).inter hcount).inter hlast)
  · simp [criticalReverseWindowDataSibling, criticalReverseWindowOffSpineSibling, hj]

private theorem reverseExitWindow_measurable_reverseWindowRetain
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalReverseWindowRetain L K z) := by
  classical
  let reverse (k : ℕ) (hk : k < K) : Fin K := ⟨K - (k + 1), by omega⟩
  let litter : CriticalReverseWindowData → Fin K → Reproduction × ℕ := fun w i =>
    ((w.1.2.2 (w.1.1 - (i.val + 1))).1, w.1.2.1 (w.1.1 - (i.val + 1)))
  let fields : CriticalReverseWindowData → (ℕ × ℕ) → ReproductionField := fun w kj =>
    w.2.1 (kj.1 + (w.1.1 - K), kj.2)
  let d : CriticalReverseWindowData → CriticalReverseWindowStoppedData := fun w =>
    (K, fun k => if hk : k < K then (litter w (reverse k hk)).2 else 0,
      fun k => if hk : k < K then ((litter w (reverse k hk)).1, true)
        else ((0, fun _ => 0), false))
  have hobsSeq : Measurable (fun w : CriticalReverseWindowData => w.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hdirSeq : Measurable (fun w : CriticalReverseWindowData => w.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have htime : Measurable (fun w : CriticalReverseWindowData => w.1.1) :=
    measurable_fst.comp measurable_fst
  have hlit : Measurable litter := by
    apply Measurable.of_eval
    intro i
    have hobs : Measurable (fun w : CriticalReverseWindowData =>
        w.1.2.2 (w.1.1 - (i.val + 1))) :=
      (measurable_from_prod_countable_left (f := fun p :
        (ℕ → CriticalReverseWindowObservedReproduction) × ℕ => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp
        (hobsSeq.prodMk (htime.sub measurable_const))
    have hdir : Measurable (fun w : CriticalReverseWindowData =>
        w.1.2.1 (w.1.1 - (i.val + 1))) :=
      (measurable_from_prod_countable_left (f := fun p : (ℕ → ℕ) × ℕ => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp
        (hdirSeq.prodMk (htime.sub measurable_const))
    exact (measurable_fst.comp hobs).prodMk hdir
  have hfields : Measurable fields := by
    apply Measurable.of_eval
    intro kj
    have hidx : Measurable (fun w : CriticalReverseWindowData =>
        (kj.1 + (w.1.1 - K), kj.2)) :=
      (measurable_const.add (htime.sub measurable_const)).prodMk measurable_const
    exact (measurable_from_prod_countable_left (f := fun p :
      ((ℕ × ℕ) → ReproductionField) × (ℕ × ℕ) => p.1 p.2)
      (fun n => measurable_pi_apply n)).comp
      ((measurable_fst.comp measurable_snd).prodMk hidx)
  have hd : Measurable d := by
    apply Measurable.prodMk measurable_const
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro k
      by_cases hk : k < K
      · simp only [hk, dite_true]
        exact measurable_snd.comp ((measurable_pi_apply (reverse k hk)).comp hlit)
      · simp [hk]
    · apply Measurable.of_eval
      intro k
      by_cases hk : k < K
      · simp only [hk, dite_true]
        exact (measurable_fst.comp ((measurable_pi_apply (reverse k hk)).comp hlit)).prodMk
          measurable_const
      · simp [hk]
  change Measurable (fun w => (d w,
    (fun kj => if criticalReverseWindowDataSibling K (d w) kj then fields w kj
      else criticalEmptyField,
      fun kj => if h : criticalReverseWindowDataSibling K (d w) kj then
        L - (z.2 (reverse kj.1 h.1.1) - z.1) +
          (litter w (reverse kj.1 h.1.1)).1.2 (kj.2 - 1) else 0)))
  apply Measurable.prodMk hd
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro kj
    exact Measurable.ite ((reverseExitWindow_measurableSet_reverseWindowSibling K kj).preimage hd)
      ((measurable_pi_apply kj).comp hfields) measurable_const
  · apply Measurable.of_eval
    intro kj
    refine Measurable.dite (s := {w | criticalReverseWindowDataSibling K (d w) kj})
      (f := fun w => L - (z.2 (reverse kj.1 w.2.1.1) - z.1) +
        (litter w.1 (reverse kj.1 w.2.1.1)).1.2 (kj.2 - 1))
      (g := fun _ => 0) ?_ measurable_const
      ((reverseExitWindow_measurableSet_reverseWindowSibling K kj).preimage hd)
    have hrev : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        reverse kj.1 w.2.1.1) := by
      by_cases hs : ∃ w : CriticalReverseWindowData,
          criticalReverseWindowDataSibling K (d w) kj
      · obtain ⟨w0, hw0⟩ := hs
        rw [show (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
            reverse kj.1 w.2.1.1) = fun _ => reverse kj.1 hw0.1.1 by
          funext w
          apply Fin.ext
          rfl]
        exact measurable_const
      · let _ : IsEmpty {w | criticalReverseWindowDataSibling K (d w) kj} :=
          ⟨fun w => hs ⟨w.1, w.2⟩⟩
        exact measurable_of_empty _
    have hlitAt : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        litter w.1 (reverse kj.1 w.2.1.1)) :=
      (measurable_from_prod_countable_left (f := fun p :
        (Fin K → Reproduction × ℕ) × Fin K => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp
        ((hlit.comp measurable_subtype_coe).prodMk hrev)
    have hdisp : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        (litter w.1 (reverse kj.1 w.2.1.1)).1.2 (kj.2 - 1)) :=
      (measurable_pi_apply (kj.2 - 1)).comp
        ((measurable_snd.comp measurable_fst).comp hlitAt)
    have hz : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        z.2 (reverse kj.1 w.2.1.1)) :=
      (measurable_from_prod_countable_left (f := fun p : (Fin K → ℝ) × Fin K => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp (measurable_const.prodMk hrev)
    have hterm : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        L - (z.2 (reverse kj.1 w.2.1.1) - z.1)) :=
      measurable_const.sub (hz.sub measurable_const)
    exact hterm.add hdisp

/-- The finite functional is the conditional average on the retained-history observation law. -/
theorem ae_criticalFiniteWindowFunctional_eq_conditional (κ : Option ℝ) (L x : ℝ)
    (hx : 0 ≤ x) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (∫ w, criticalFiniteWindowRatio κ L K f z
        (criticalReverseWindowRetain L K z w)
        ∂criticalReverseWindowConditionalKernel L x hx K z) =
      criticalFiniteWindowFunctional κ L K f z := by
  filter_upwards [ae_criticalReverseWindowConditionalKernel_eq_product L x hx K] with z hz
  unfold criticalFiniteWindowFunctional
  rw [← hz, integral_map (reverseExitWindow_measurable_reverseWindowRetain L K z).aemeasurable
    (measurable_criticalFiniteWindowRatio κ L K f hf z).aestronglyMeasurable]

/-- The infinite functional is the conditional average on the retained-history observation law. -/
theorem ae_criticalInfiniteWindowFunctional_eq_conditional (κ : Option ℝ) (L x : ℝ)
    (hx : 0 ≤ x) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (∫ w, criticalInfiniteWindowRatio κ L K f z
        (criticalReverseWindowRetain L K z w)
        ∂criticalReverseWindowConditionalKernel L x hx K z) =
      criticalInfiniteWindowFunctional κ L K f z := by
  filter_upwards [ae_criticalReverseWindowConditionalKernel_eq_product L x hx K] with z hz
  unfold criticalInfiniteWindowFunctional
  rw [← hz, integral_map (reverseExitWindow_measurable_reverseWindowRetain L K z).aemeasurable
    (measurable_criticalInfiniteWindowRatio κ L K f hf z).aestronglyMeasurable]

/-- The finite functional is measurable in the reverse observation. -/
theorem measurable_criticalFiniteWindowFunctional (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalFiniteWindowFunctional κ L K f) := by
  exact CriticalBinaryReverseExitWindow.measurable_integral_windowProduct L K _
    (CriticalBinaryReverseExitWindow.measurable_finiteRatio_uncurry κ L K f hf)

/-- The infinite functional is measurable in the reverse observation. -/
theorem measurable_criticalInfiniteWindowFunctional (κ : Option ℝ) (L : ℝ) (K : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (criticalInfiniteWindowFunctional κ L K f) := by
  exact CriticalBinaryReverseExitWindow.measurable_integral_windowProduct L K _
    (CriticalBinaryReverseExitWindow.measurable_infiniteRatio_uncurry κ L K f hf)

/-- Averaging preserves the ratio error for every valid observation. -/
private theorem reverseExitWindow_functionalError_le_of_domain (κ : Option ℝ) (L : ℝ)
    (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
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

/-- Averaging preserves the pathwise `1/(ρL)` error under the fixed product law. The
almost-sure data premise preserves the domain with positive level and overshoot,
nonnegative coordinates interpreted as reverse partial sums, and finite numerator and denominator
masses. Successive selected increments may be negative. The bound holds for every window datum;
`_hdata` records the corresponding domain exemption. -/
@[nolint unusedArguments]
theorem criticalReverseWindowFunctionalError_le (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j)
    (_hdata : ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure L K z,
      criticalReverseWindowDataOK κ L K f z w) :
    |criticalFiniteWindowFunctional κ L K f z -
      criticalInfiniteWindowFunctional κ L K f z| ≤ 1 / (criticalBinaryTilt * L) := by
  exact reverseExitWindow_functionalError_le_of_domain κ L hL K f hf z hz

/-- The unnormalized AHZ error between the two concrete `κ = 1` functionals on `K < τ`. -/
def criticalReverseWindowError (L x : ℝ) (K : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ m in markedStrictAboveHistoryEvent L x K,
    |criticalFiniteWindowFunctional (some 1) L K f
        (markedStrictAboveReverseExit L x K m) -
      criticalInfiniteWindowFunctional (some 1) L K f
        (markedStrictAboveReverseExit L x K m)|
    ∂criticalPositiveMarkedFieldLaw x

/-- AHZ `lemvarphi-infinity`: the unnormalized fixed-to-infinite-window error tends to zero.
The `1 ≤ K` premise preserves the source's nonempty retained-window domain, and nonnegativity of
`f` preserves the source test domain before `ENNReal.ofReal` clipping. The proof needs neither
premise; both premises are retained for source correspondence. -/
@[nolint unusedArguments]
theorem tendsto_criticalReverseWindowError {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (_hK : 1 ≤ K)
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
      exact reverseExitWindow_functionalError_le_of_domain (some 1) L hL K f hf
        (markedStrictAboveReverseExit L x K m)
        (markedStrictAboveReverseExit_domain L x K m hm.1)
    have hmass : μ.real Set.univ ≤ 1 := by
      dsimp only [μ]
      rw [measureReal_restrict_apply_univ]
      exact measureReal_le_one
    calc
      _ ≤ (1 / (criticalBinaryTilt * L)) * μ.real Set.univ := by
        have hint := norm_integral_le_of_norm_le_const hle
        have hintnonneg : 0 ≤ ∫ m, |criticalFiniteWindowFunctional (some 1) L K f
            (markedStrictAboveReverseExit L x K m) -
          criticalInfiniteWindowFunctional (some 1) L K f
            (markedStrictAboveReverseExit L x K m)| ∂μ := by
          apply integral_nonneg
          intro m
          exact abs_nonneg _
        rw [Real.norm_of_nonneg hintnonneg] at hint
        simpa only [criticalReverseWindowError] using hint
      _ ≤ (1 / (criticalBinaryTilt * L)) * 1 := by
        apply mul_le_mul_of_nonneg_left hmass
        positivity
      _ = 1 / (criticalBinaryTilt * L) := mul_one _
  apply squeeze_zero' (Eventually.of_forall hnonneg) hbound
  have hden : Tendsto (fun L : ℝ => criticalBinaryTilt * L) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hρ tendsto_id
  exact tendsto_const_nhds.div_atTop hden

end BGW.BranchingRandomWalk
