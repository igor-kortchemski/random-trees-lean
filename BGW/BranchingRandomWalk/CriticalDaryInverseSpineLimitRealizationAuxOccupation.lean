/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxInner
import BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutEstimates
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxStoppedData
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Summable occupation on the limiting reverse spine

The finite-barrier occupation bound passes to the reverse-path law by bounded
window tests and monotone convergence.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

private def windowOccupation (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (b : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) : ℝ :=
  ∑ j : Fin K, Real.exp (-b * max 0 (z.2 j))

private theorem windowOccupation_mem_Icc (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {b : ℝ} (hb : 0 ≤ b) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : windowOccupation _d₀ _hd₀ b K z ∈ Set.Icc 0 (K : ℝ) := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.exp_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _ : Fin K, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
        (le_max_left _ _))
    _ = _ := by simp

private theorem reverseExitTest_windowOccupation (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {b : ℝ} (hb : 0 ≤ b) (K
  :
  ℕ) :
    ReverseExitTest K (windowOccupation _d₀ _hd₀ b K) := by
  refine (reverseExitTest_iff K _).mpr ⟨?_, ⟨K, fun z => ?_⟩, ?_⟩
  · unfold windowOccupation
    fun_prop
  · have h := windowOccupation_mem_Icc _d₀ _hd₀ hb K z
    simpa [abs_of_nonneg h.1] using h.2
  · intro z _
    apply Set.countable_empty.mono
    rintro t ⟨_, ht⟩
    exact (ht continuousAt_const).elim

private theorem windowOccupation_le_stopped (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L b : ℝ} (hL : 0 < L) (hb :
  0
  ≤ b) (K : ℕ) :
    ∀ᵐ m ∂(criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0).restrict (markedStrictAboveHistoryEvent L
      0
      K),
      ENNReal.ofReal (windowOccupation _d₀ _hd₀ b K (markedStrictAboveReverseExit L 0 K m)) ≤
        ∑' k : ℕ, if k < criticalUpperSpineTime L 0 m then
          ENNReal.ofReal (Real.exp (b * (criticalMarkedPosition 0 m k - L))) else 0 := by
  classical
  have hh := ae_restrict_of_ae (s := markedStrictAboveHistoryEvent L 0 K)
    (ae_criticalDaryUpperSpineTime_eq_firstStrictAbove _d₀ _hd₀ (le_refl (0 : ℝ)) hL)
  have hcrossLaw : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0,
      ∃ n, L < criticalMarkedPosition 0 m n := by
    rw [criticalDaryPositiveMarkedFieldLaw_eq]
    exact ae_positiveMarkedFieldLaw_crossing (sharedShiftCriticalDaryLaw _d₀ _hd₀)
      (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt _d₀) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic _d₀ _hd₀)
      (criticalDary_tiltedWalkCrossing _d₀ _hd₀) (le_refl (0 : ℝ)) hL
  have hx := ae_restrict_of_ae (s := markedStrictAboveHistoryEvent L 0 K) hcrossLaw
  filter_upwards [hh, hx, ae_restrict_mem (measurableSet_markedStrictAboveHistoryEvent L 0 K)]
    with m ⟨hfin, htime⟩ hcross hk
  let τ := criticalUpperSpineTime L 0 m
  have hk' : K < τ := by
    rw [mem_markedStrictAboveHistoryEvent] at hk
    rw [← ENat.natCast_toNat_eq_self.mpr hfin, ENat.natCast_lt_natCast, htime] at hk
    exact hk
  have hτ : L < criticalMarkedPosition 0 m τ := Nat.sInf_mem (Set.nonempty_def.mpr hcross)
  let G (k : ℕ) := if k < τ then
    ENNReal.ofReal (Real.exp (b * (criticalMarkedPosition 0 m k - L))) else 0
  let j (i : Fin K) := τ - (i.val + 1)
  have hj : Function.Injective j := fun i i' h => by
    apply Fin.ext
    have hi := i.isLt
    have hi' := i'.isLt
    dsimp [j] at h
    omega
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hj G)
  unfold windowOccupation
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _), tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  have hi := i.isLt
  have hle : i.val + 1 ≤ criticalUpperSpineTime L 0 m := by omega
  have hjτ : j i < τ := by dsimp [j]; omega
  simp only [G, ite_eq_left hjτ]
  simp only [markedStrictAboveReverseExit_def, pathReversedStrictAboveIncrements_def, hfin, htime,
    ite_false, ite_eq_left hle, CriticalDaryInverseSpineRealization.criticalMarkedPath_apply _d₀ _hd₀]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change -b * max 0 (criticalMarkedPosition 0 m τ - criticalMarkedPosition 0 m (j i)) ≤ _
  calc
    _ ≤ -b * (criticalMarkedPosition 0 m τ - criticalMarkedPosition 0 m (j i)) :=
      mul_le_mul_of_nonpos_left (le_max_right _ _) (neg_nonpos.mpr hb)
    _ = b * (criticalMarkedPosition 0 m (j i) - criticalMarkedPosition 0 m τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hτ.le _) hb

private theorem ae_reverseSpine_occupation_summable (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (Λ : Measure (ℝ × (ℕ → ℝ))) [IsProbabilityMeasure Λ]
    (hlim : ∀ (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ), ReverseExitTest K F →
      Tendsto (fun L : ℝ => criticalDaryMarkedReverseExitConditionalExpectation _d₀ _hd₀ L 0 K F)
        atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)))
    (hpath : ∀ᵐ p ∂Λ, ∀ n : ℕ, 0 ≤ p.2 (n + 1)) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ p ∂Λ, (∑' n : ℕ, ENNReal.ofReal (Real.exp (-b * p.2 (n + 1)))) ≠ ⊤ := by
  let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ (le_refl (0 : ℝ))
  obtain ⟨C, hC, hOcc⟩ := exists_criticalDaryMarkedOccupation_bound _d₀ _hd₀ (le_refl (0 : ℝ)) hb
  let W (K : ℕ) (p : ℝ × (ℕ → ℝ)) :=
    windowOccupation _d₀ _hd₀ b K (reverseExitLimitObservation K p)
  have htest (K : ℕ) := reverseExitTest_windowOccupation _d₀ _hd₀ hb.le K
  have hW (K : ℕ) : Measurable (W K) := by
    have hWK : W K = fun p : ℝ × (ℕ → ℝ) =>
        ∑ j : Fin K, Real.exp (-b * max 0 (p.2 (j.val + 1))) := by
      funext p
      simp only [W, windowOccupation, reverseExitLimitObservation_eq_height]
    rw [hWK]
    fun_prop
  have hInt (K : ℕ) : Integrable (W K) Λ :=
    Integrable.of_bound (hW K).aestronglyMeasurable K
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (windowOccupation_mem_Icc _d₀ _hd₀ hb.le K _).1]
        exact (windowOccupation_mem_Icc _d₀ _hd₀ hb.le K _).2)
  have hbound (K : ℕ) : (∫⁻ p, ENNReal.ofReal (W K p) ∂Λ) ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt K)
      (Eventually.of_forall fun p => (windowOccupation_mem_Icc _d₀ _hd₀ hb.le K _).1)]
    have ht := (hlim K _ (htest K)).mul (tendsto_criticalDaryMarkedStrictAboveHistoryMass _d₀ _hd₀
      (le_refl (0 : ℝ)) K)
    have hlim' : Tendsto (fun L : ℝ => ∫ m in markedStrictAboveHistoryEvent L 0 K,
        windowOccupation _d₀ _hd₀ b K (markedStrictAboveReverseExit L 0 K m)
        ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0) atTop (𝓝 (∫ p, W K p ∂Λ)) := by
      simp only [mul_one] at ht
      apply ht.congr'
      filter_upwards [eventually_criticalDaryMarkedStrictAboveHistoryMass_pos _d₀ _hd₀ (le_refl (0 :
        ℝ)) K]
        with L hL
      refine (integral_eq_criticalDaryMarkedReverseExitConditionalExpectation_mul _d₀ _hd₀ hL
        (measure_ne_top _ _) ?_).symm
      exact (Integrable.of_bound (((reverseExitTest_iff K _).mp (htest K)).1.comp
        (measurable_markedStrictAboveReverseExit L 0 K)).aestronglyMeasurable K
        (Eventually.of_forall fun m => by
          rw [Real.norm_eq_abs, Function.comp_apply,
            abs_of_nonneg (windowOccupation_mem_Icc _d₀ _hd₀ hb.le K _).1]
          exact (windowOccupation_mem_Icc _d₀ _hd₀ hb.le K _).2)).integrableOn
    apply le_of_tendsto (ENNReal.tendsto_ofReal hlim')
    filter_upwards [eventually_gt_atTop (0 : ℝ), hOcc] with L hL hO
    have hm := ((reverseExitTest_iff K _).mp (htest K)).1.comp
      (measurable_markedStrictAboveReverseExit L 0 K)
    have hn := fun m => (windowOccupation_mem_Icc _d₀ _hd₀ hb.le K
      (markedStrictAboveReverseExit L 0 K m)).1
    have hI : Integrable (fun m => windowOccupation _d₀ _hd₀ b K (markedStrictAboveReverseExit L 0 K
      m))
        ((criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ 0).restrict (markedStrictAboveHistoryEvent L 0
          K)) :=
      Integrable.of_bound hm.aestronglyMeasurable K (Eventually.of_forall fun m => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn m)]
        exact (windowOccupation_mem_Icc _d₀ _hd₀ hb.le K _).2)
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)]
    exact ((lintegral_mono_ae (windowOccupation_le_stopped _d₀ _hd₀ hL hb.le K)).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)).trans hO
  let X (n : ℕ) (p : ℝ × (ℕ → ℝ)) :=
    ENNReal.ofReal (Real.exp (-b * p.2 (n + 1)))
  have hX (n : ℕ) : Measurable (X n) := by
    dsimp [X]
    fun_prop
  have hsum : (∫⁻ p, ∑' n, X n p ∂Λ) ≤ C := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    rw [lintegral_iSup (fun K => Finset.measurable_sum _ fun n _ => hX n)
      (fun K J hKJ p => Finset.sum_le_sum_of_subset (Finset.range_mono hKJ))]
    apply iSup_le
    intro K
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hbound K)
    filter_upwards [hpath] with p hp
    unfold W windowOccupation
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      simp [X, reverseExitLimitObservation_eq_height, max_eq_right (hp j)]
  exact (ae_lt_top (Measurable.tsum hX) (hsum.trans_lt hC).ne).mono fun _ h => h.ne

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
