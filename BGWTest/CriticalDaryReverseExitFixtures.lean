/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Notation
import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindowFunctionals
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.GiryMonad
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCarriers

/-!
# Fixtures for critical d-ary reverse exits

Checks ternary Lhut0 interfaces, a positive-mass two-step history, the empty window, and the
nonzero fixed-to-infinite ratio error through ordinary public defining equations.
-/

noncomputable section

local instance : MeasurableSpace (List ℕ) := ⊤

open BGW.BranchingRandomWalk BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitNarrow

private theorem hd2 : 2 ≤ 2 := le_refl 2
private theorem hd3 : 2 ≤ 3 := by norm_num

example := criticalDaryLhut0_distant 3 hd3 (le_refl 0)
example := criticalDaryLhut0_spine 3 hd3 (le_refl 0)
example := expanded_criticalDaryLhut0_spine 3 hd3 (le_refl 0)
example := eventually_criticalDaryMarkedStrictAboveHistoryMass_pos 3 hd3 (le_refl 0) 1
example := ae_criticalDaryReverseWindowConditionalKernel_eq_product
  3 hd3 2 0 (le_refl 0) 1
example := exists_criticalDaryMarkedSiblingWeight_conditional_moment 3 hd3
example := tendsto_criticalDaryReverseWindowError 3 hd3 (le_refl 0)
  (K := 1) (le_refl 1) (fun _ => 0) measurable_const (fun _ => le_rfl)

example :
    let a := 1 - sharedShiftCriticalTilt 3
    let ha : 0 < a := (criticalDaryLaw_isCriticalLaw 3 hd3).params.a_pos
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∃ Λ : Measure (ℝ × (ℕ → ℝ)), IsProbabilityMeasure Λ ∧
      Λ.map Prod.snd = laplaceRenewalBiasedPathLaw ha ∧
      ((∀ x : ℝ, 0 ≤ x → ∀ Q : Measure (ℕ → ℝ),
        IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x →
        ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      (∀ x : ℝ, 0 ≤ x → ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ,
        ReverseExitTest K F →
        Tendsto (fun L : ℝ =>
          criticalDaryMarkedReverseExitConditionalExpectation 3 hd3 L x K F) atTop
          (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)))) := by
  obtain ⟨Λ, hprob, -, -, hsnd, -, -, hpositive, hmarked⟩ :=
    exists_criticalDaryReverseExitLimitLaw 3 hd3
  exact ⟨Λ, hprob, hsnd, hpositive, hmarked⟩

example := ae_criticalDaryFiniteWindowFunctional_eq_conditional 3 hd3 (some 1) 2 0
  (le_refl 0) 1 (fun _ => 0) measurable_const
example := ae_criticalDaryInfiniteWindowFunctional_eq_conditional 3 hd3 (some 1) 2 0
  (le_refl 0) 1 (fun _ => 0) measurable_const

example : criticalDaryMarkedSiblingWeight 3 hd3
    ((fun _ => (0, fun _ => 0)), fun _ => 1) 0 = 0 := by
  have hρ : 0 < sharedShiftCriticalTilt 3 :=
    (criticalDaryLaw_isCriticalLaw 3 hd3).params.rho_pos
  simp [criticalDaryMarkedSiblingWeight, criticalSpineAddress, active]
  exact hρ

private def ternaryMarked : CriticalMarkedField :=
  ((fun _ => (3, fun _ => 0)), fun _ => 1)

example :
    let u := criticalSpineAddress ternaryMarked.2 0
    let s := Finset.univ.filter (fun i : Fin (ternaryMarked.1 u).1 =>
      (i : ℕ) + 1 ≠ ternaryMarked.2 0)
    s = ({1, 2} : Finset (Fin 3)) ∧ ∀ i ∈ s, active (ternaryMarked.1 u) i = 0 := by
  constructor
  · change (Finset.univ.filter (fun i : Fin 3 => (i : ℕ) + 1 ≠ 1)) = {1, 2}
    decide
  · intro i hi
    rfl

private def onlyChildMarked : CriticalMarkedField :=
  ((fun _ => (1, fun _ => 0)), fun _ => 1)

example : criticalDaryMarkedSiblingWeight 3 hd3 onlyChildMarked 0 = 0 := by
  have hρ : 0 < sharedShiftCriticalTilt 3 :=
    (criticalDaryLaw_isCriticalLaw 3 hd3).params.rho_pos
  simp [criticalDaryMarkedSiblingWeight, onlyChildMarked, criticalSpineAddress, active]
  exact hρ

private def leafF : ReproductionField := fun _ => (0, fun _ => 0)

private theorem leafF_generation (n : ℕ) : generation (tree leafF) (n + 1) = ∅ := by
  simp [generation, tree, leafF]

private theorem sum_dirac_empty (F : ℕ → Finset Address) (h : ∀ n, F n = ∅) :
    Measure.sum (fun n => ∑ u ∈ F n, Measure.dirac u) = 0 := by
  ext s hs
  simp [h]


/-! ## Empty-window and concrete two-step ternary fixtures -/

/-- Retention in an empty window discards both stopped-data arguments. -/
example (L : ℝ) (z : ℝ × (Fin 0 → ℝ)) (w v : CriticalReverseWindowData) :
    criticalReverseWindowRetain L 0 z w = criticalReverseWindowRetain L 0 z v := by
  rw [criticalReverseWindowRetain_def, criticalReverseWindowRetain_def,
    criticalReverseWindowAssemble_def, criticalReverseWindowAssemble_def]
  ext <;> simp [criticalReverseWindowDataSibling_iff]

private def historySteps : ℕ → ℝ := fun i => if i = 0 then 1 / 2 else 3

private theorem firstStrictAbove_eq_of {L : ℝ} {S : ℕ → ℝ} {n : ℕ} (hn : L < S n)
    (hlt : ∀ k < n, S k ≤ L) : firstStrictAbove L S = (n : ℕ∞) := by
  rw [firstStrictAbove_eq_hittingAfter]
  refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le n) hn) ?_
  apply le_of_not_gt
  intro h
  obtain ⟨j, ⟨_, hj⟩, hmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp h
  exact (not_lt_of_ge (hlt j (by exact_mod_cast hj))) hmem

private theorem historySteps_hit : firstStrictAbove 2 (walkPositions 0 historySteps) = 2 := by
  apply firstStrictAbove_eq_of
  · norm_num [historySteps, walkPositions_succ]
  · intro k hk
    have hk' : k < 2 := hk
    interval_cases k <;> norm_num [historySteps, walkPositions_succ]

private def historyObservation : ℝ × (Fin 1 → ℝ) := (3 / 2, fun _ => 3)

example : strictAboveReverseExit 2 0 1 historySteps = historyObservation := by
  rw [strictAboveReverseExit_eq_of_hit 2 0 1 2 historySteps historySteps_hit (by norm_num)]
  apply Prod.ext
  · norm_num [historyObservation, historySteps, walkPositions_succ]
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num [historyObservation, historySteps, walkPositions_succ]

example : historySteps 0 ∈ Set.Ioo 0 (2 / 2) := by
  norm_num [historySteps]

example : 2 < walkPositions 0 historySteps 2 := by
  norm_num [historySteps, walkPositions_succ]

/-- The selected reverse increment at the concrete history is the second step. -/
example : criticalReverseWindowIncrement 1 historyObservation 0 = 3 := by
  norm_num [historyObservation, criticalReverseWindowIncrement_def]

/-- A ternary retained litter with selected child one and one common descendant-field family. -/
private def ternaryJointMark : Reproduction × ℕ := ((3, fun _ => 0), 1)

private def ternaryJointData : CriticalReverseWindowData :=
  criticalReverseWindowAssemble 2 1 historyObservation (fun _ => ternaryJointMark) (fun _ => leafF)

/-- Both active siblings are present in the retained data used by the conditional joint law. -/
example : criticalReverseWindowDataSibling 1 ternaryJointData.1 (0, 2) ∧
    criticalReverseWindowDataSibling 1 ternaryJointData.1 (0, 3) := by
  norm_num [ternaryJointData, ternaryJointMark, historyObservation,
    criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
    criticalReverseWindowOffSpineSibling_iff]

/-- The two active retained siblings read the same original-field clock family. -/
example : ternaryJointData.2.1 (0, 2) = ternaryJointData.2.1 (0, 3) := by
  norm_num [ternaryJointData, ternaryJointMark, historyObservation,
    criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
    criticalReverseWindowOffSpineSibling_iff]

/-! ## Positive mass of the concrete history -/

private theorem daryStepLaw_Ioo_pos (d : ℕ) (hd : 2 ≤ d) {a b : ℝ} (hab : a < b) :
    0 < criticalDaryStepLaw d hd (Set.Ioo a b) := by
  have hs : (a + b) / 2 ∈ (criticalDaryStepLaw d hd).support := by
    rw [criticalDaryStepLaw_support]
    trivial
  exact (Measure.mem_support_iff_forall _).mp hs _ (Ioo_mem_nhds (by linarith) (by linarith))

private def daryCyl (n : ℕ) (a b : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {ξ | ∀ i < n, ξ i ∈ Set.Ioo (a i) (b i)}

private theorem daryCyl_eq_pi (n : ℕ) (a b : ℕ → ℝ) :
    daryCyl n a b = Set.pi (Finset.range n : Set ℕ) (fun i => Set.Ioo (a i) (b i)) := by
  ext ξ
  simp [daryCyl]

private theorem measurableSet_daryCyl (n : ℕ) (a b : ℕ → ℝ) :
    MeasurableSet (daryCyl n a b) := by
  rw [daryCyl_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) fun i _ => measurableSet_Ioo

private theorem infinitePi_daryCyl_pos (d : ℕ) (hd : 2 ≤ d)
    (n : ℕ) (a b : ℕ → ℝ) (hab : ∀ i, a i < b i) :
    0 < Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd) (daryCyl n a b) := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  rw [daryCyl_eq_pi, Measure.infinitePi_pi (μ := fun _ : ℕ => criticalDaryStepLaw d hd)
    (s := Finset.range n) (t := fun i => Set.Ioo (a i) (b i))
    (fun i _ => measurableSet_Ioo)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (daryStepLaw_Ioo_pos d hd (hab i)).ne')

private def daryAffineWeight (d : ℕ) (y : ℝ) : ℝ :=
  if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0

private theorem one_le_daryAffineWeight (d : ℕ) (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ daryAffineWeight d y := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  rw [daryAffineWeight, ite_eq_left hy]
  have : 0 ≤ (1 - sharedShiftCriticalTilt d) * y := mul_nonneg ha.le hy
  linarith

private theorem daryAffineWeight_le (d : ℕ) (hd : 2 ≤ d) {y B : ℝ}
    (hy : 0 ≤ y) (hyB : y ≤ B) :
    daryAffineWeight d y ≤ 1 + (1 - sharedShiftCriticalTilt d) * B := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  rw [daryAffineWeight, ite_eq_left hy]
  linarith [mul_le_mul_of_nonneg_left hyB ha.le]

private theorem dary_transform_cyl_pos (d : ℕ) (hd : 2 ≤ d) {Q : Measure (ℕ → ℝ)}
    (hQ : @IsPositiveWalkTransform (criticalDaryStepLaw d hd)
      (criticalDaryStepLaw_probability d hd) (daryAffineWeight d) Q 0)
    (n : ℕ) (a b : ℕ → ℝ) (hab : ∀ i, a i < b i) (B : ℝ) (hB0 : 0 ≤ B)
    (hnn : ∀ ξ ∈ daryCyl (n + 1) a b, ∀ k ≤ n + 1, 0 ≤ walkPositions 0 ξ k)
    (hB : ∀ ξ ∈ daryCyl (n + 1) a b, walkPositions 0 ξ (n + 1) ≤ B) :
    0 < Q (daryCyl (n + 1) a b) := by
  let _ : IsProbabilityMeasure Q := hQ.1
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  let P := Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)
  let C := daryCyl (n + 1) a b
  have hC : MeasurableSet C := measurableSet_daryCyl _ _ _
  let A : Set (Fin (n + 1 + 1) → ℝ) :=
    {p | ∀ i : Fin (n + 1), p i.succ - p i.castSucc ∈ Set.Ioo (a i) (b i)}
  have hA : MeasurableSet A := by
    have : A = ⋂ i : Fin (n + 1),
        (fun p : Fin (n + 1 + 1) → ℝ => p i.succ - p i.castSucc) ⁻¹'
          Set.Ioo (a i) (b i) := by
      ext p
      simp [A]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (by fun_prop)
  let g : (Fin (n + 1 + 1) → ℝ) → ℝ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  have hgb : ∃ C : ℝ, ∀ y, |g y| ≤ C := ⟨1, fun y => by
    by_cases hy : y ∈ A <;> simp [g, hy]⟩
  have hgC (ξ : ℕ → ℝ) :
      g (fun i : Fin (n + 1 + 1) => walkPositions 0 ξ i.val) = C.indicator 1 ξ := by
    have hiff : (fun i : Fin (n + 1 + 1) => walkPositions 0 ξ i.val) ∈ A ↔ ξ ∈ C := by
      simp only [A, C, daryCyl, Set.mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc,
        walkPositions_succ, add_sub_cancel_left]
      exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
    by_cases hξ : ξ ∈ C
    · simp [g, hξ, hiff.mpr hξ]
    · simp [g, hξ, mt hiff.mp hξ]
  have hL : ∫ ξ, g (fun i : Fin (n + 1 + 1) => walkPositions 0 ξ i.val) ∂Q = Q.real C := by
    simp only [hgC]
    exact integral_indicator_one hC
  let W : (ℕ → ℝ) → ℝ := fun ξ => daryAffineWeight d (walkPositions 0 ξ (n + 1))
  have hW0 : daryAffineWeight d 0 = 1 := by norm_num [daryAffineWeight]
  have key : Q.real C = ∫ ξ, C.indicator W ξ ∂P := by
    rw [← hL, hQ.2 (n + 1) g hg hgb, hW0, div_one]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ C
    · simp only [hgC, Set.indicator_of_mem hξ, Pi.one_apply, mul_one, W]
      rw [ite_eq_left (hnn ξ hξ)]
    · simp only [hgC, Set.indicator_of_notMem hξ, mul_zero]
  have hWm : Measurable W := by
    apply Measurable.ite (measurableSet_le measurable_const (measurable_walkPositions 0 (n + 1)))
    · exact (measurable_const.add (measurable_const.mul (measurable_walkPositions 0 (n + 1))))
    · exact measurable_const
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  have hWi : Integrable (C.indicator W) P := by
    refine Integrable.mono' (integrable_const (1 + (1 - sharedShiftCriticalTilt d) * B))
      (hWm.indicator hC).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ C
    · have h0 := hnn ξ hξ (n + 1) le_rfl
      have h1 := one_le_daryAffineWeight d hd h0
      simp only [Set.indicator_of_mem hξ, W, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ daryAffineWeight d (walkPositions 0 ξ (n + 1)))]
      exact daryAffineWeight_le d hd h0 (hB ξ hξ)
    · have hB1 : 0 ≤ 1 + (1 - sharedShiftCriticalTilt d) * B := by positivity
      simp [hξ, hB1]
  have hP : 0 < P.real C := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (infinitePi_daryCyl_pos d hd _ _ _ hab).ne' (measure_ne_top _ _)
  have hle : P.real C ≤ ∫ ξ, C.indicator W ξ ∂P := by
    rw [← integral_indicator_one hC]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hC) hWi fun ξ => ?_
    by_cases hξ : ξ ∈ C
    · simp only [Set.indicator_of_mem hξ, Pi.one_apply, W]
      exact one_le_daryAffineWeight d hd (hnn ξ hξ (n + 1) le_rfl)
    · simp [hξ]
  have hQpos : 0 < Q.real C := by rw [key]; linarith
  exact (ENNReal.toReal_pos_iff.mp hQpos).1

private theorem dary_marked_cyl_pos (d : ℕ) (hd : 2 ≤ d)
    (n : ℕ) (a b : ℕ → ℝ) (hab : ∀ i, a i < b i) (B : ℝ) (hB0 : 0 ≤ B)
    (hnn : ∀ ξ ∈ daryCyl (n + 1) a b, ∀ k ≤ n + 1, 0 ≤ walkPositions 0 ξ k)
    (hB : ∀ ξ ∈ daryCyl (n + 1) a b, walkPositions 0 ξ (n + 1) ≤ B) :
    0 < criticalDaryPositiveMarkedFieldLaw d hd 0
      (criticalMarkedIncrements 0 ⁻¹' daryCyl (n + 1) a b) := by
  have hwalk : @IsPositiveWalkTransform (criticalDaryStepLaw d hd)
      (criticalDaryStepLaw_probability d hd) (daryAffineWeight d)
      ((criticalDaryPositiveMarkedFieldLaw d hd 0).map (criticalMarkedIncrements 0)) 0 := by
    rw [criticalDaryPositiveMarkedFieldLaw_eq]
    exact positiveMarkedFieldLaw_walkTransform (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
      (daryAffineWeight d) (criticalDary_laplaceLaw_killedHarmonic d hd) (le_refl 0)
  have hpos := dary_transform_cyl_pos d hd hwalk n a b hab B hB0 hnn hB
  have hinc : Measurable (criticalMarkedIncrements (0 : ℝ)) := Measurable.of_eval fun n =>
    (LhutTransform.measurable_markedPosition 0 (n + 1)).sub
      (LhutTransform.measurable_markedPosition 0 n)
  rwa [Measure.map_apply hinc (measurableSet_daryCyl _ _ _)] at hpos

private def historyLow : ℕ → ℝ := fun i => if i = 0 then 1 / 4 else 5 / 2
private def historyHigh : ℕ → ℝ := fun i => if i = 0 then 3 / 4 else 7 / 2

/-- The open two-step history cylinder has positive marked mass at `d = 3`. Its first step is in
`(0,L/2)` and its second step drives the walk above `L = 2` at time two. -/
private theorem positive_history_mass_dary :
    0 < criticalDaryPositiveMarkedFieldLaw 3 hd3 0 (markedStrictAboveHistoryEvent 2 0 1) := by
  have hpos : 0 < criticalDaryPositiveMarkedFieldLaw 3 hd3 0
      (criticalMarkedIncrements 0 ⁻¹' daryCyl 2 historyLow historyHigh) := by
    apply dary_marked_cyl_pos 3 hd3 1 historyLow historyHigh
      (fun i => by unfold historyLow historyHigh; split_ifs <;> norm_num) 5 (by norm_num)
    · intro ξ hξ k hk
      have h0 := hξ 0 (by norm_num)
      have h1 := hξ 1 (by norm_num)
      norm_num [historyLow, historyHigh] at h0 h1
      interval_cases k
      · simp
      · simp only [walkPositions_succ, walkPositions_zero, zero_add]
        linarith
      · simp only [walkPositions_succ, walkPositions_zero, zero_add]
        linarith
    · intro ξ hξ
      have h0 := hξ 0 (by norm_num)
      have h1 := hξ 1 (by norm_num)
      norm_num [historyLow, historyHigh] at h0 h1
      simp only [walkPositions_succ, walkPositions_zero, zero_add]
      linarith
  refine hpos.trans_le (measure_mono fun m hm => ?_)
  have h0 := hm 0 (by norm_num)
  have h1 := hm 1 (by norm_num)
  norm_num [historyLow, historyHigh] at h0 h1
  have hhit : firstStrictAbove 2 (walkPositions 0 (criticalMarkedIncrements 0 m)) = 2 := by
    apply firstStrictAbove_eq_of
    · simp only [walkPositions_succ, walkPositions_zero, zero_add]
      linarith
    · intro k hk
      have hk' : k < 2 := hk
      interval_cases k <;> simp only [walkPositions_succ, walkPositions_zero, zero_add] <;>
        linarith
  rw [mem_markedStrictAboveHistoryEvent, ← walkPositions_criticalMarkedIncrements, hhit]
  norm_num

/-- Public consumer assertion for the prescribed positive-mass history. -/
example : 0 < criticalDaryPositiveMarkedFieldLaw 3 hd3 0 (markedStrictAboveHistoryEvent 2 0 1) :=
  positive_history_mass_dary

private def ratioWindow : CriticalReverseWindowData :=
  ((1, fun _ => 1, fun _ => ((2, fun _ => 0), true)), (fun _ => leafF, fun _ => 1 / 2))

private theorem ratio_noAtoms (kj : ℕ × ℕ) :
    nonkilledHighBarrierOvershootMeasure 1 (ratioWindow.2.2 kj) (ratioWindow.2.1 kj) = 0 := by
  dsimp [ratioWindow]
  have h : nonkilledHighBarrierExitAddressMeasure 1 (1 / 2) leafF = 0 := by
    unfold nonkilledHighBarrierExitAddressMeasure
    apply sum_dirac_empty
    intro n
    cases n with
    | zero => norm_num [generation, tree, leafF, position]
    | succ n => simp [leafF_generation]
  rw [nonkilledHighBarrierOvershootMeasure, h, Measure.map_zero]

private theorem ratioN :
    criticalDaryReverseWindowNumeratorMass 2 hd2 none 1 1 (fun _ => 0)
      (1, fun _ => 0) ratioWindow = 0 := by
  rw [criticalDaryReverseWindowNumeratorMass_def]
  simp [ratio_noAtoms]

private theorem ratioB :
    criticalDaryReverseWindowDenominatorMass 2 hd2 1 1 (1, fun _ => 0) ratioWindow =
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2)) := by
  rw [criticalDaryReverseWindowDenominatorMass_def]
  simp [ratio_noAtoms]

private theorem ratioD :
    criticalDaryReverseWindowCorrectionMass 2 hd2 1 1 (1, fun _ => 0) ratioWindow =
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2)) := by
  rw [criticalDaryReverseWindowCorrectionMass_def]
  simp [ratio_noAtoms]

private theorem ratioA : criticalDaryReverseWindowNumerator 2 hd2 none 1 1 (fun _ => 0)
    (1, fun _ => 0) ratioWindow = 1 := by
  simp [criticalDaryReverseWindowNumerator_def, ratioN]

private theorem ratioBr : criticalDaryReverseWindowDenominator 2 hd2 1 1
    (1, fun _ => 0) ratioWindow = Real.exp (sharedShiftCriticalTilt 2) := by
  rw [criticalDaryReverseWindowDenominator_def, ratioB,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem ratioDr : criticalDaryReverseWindowCorrection 2 hd2 1 1
    (1, fun _ => 0) ratioWindow = Real.exp (sharedShiftCriticalTilt 2) := by
  rw [criticalDaryReverseWindowCorrection_def, ratioD,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem ratioOK : criticalDaryReverseWindowDataOK 2 hd2 none 1 1 (fun _ => 0)
    (1, fun _ => 0) ratioWindow := by
  rw [criticalDaryReverseWindowDataOK_iff]
  exact ⟨one_pos, one_pos, fun _ => le_rfl, ratioN.symm ▸ ENNReal.zero_ne_top,
    ratioB.symm ▸ ENNReal.ofReal_ne_top⟩

private theorem ratioFinite : criticalDaryFiniteWindowRatio 2 hd2 none 1 1 (fun _ => 0)
    (1, fun _ => 0) ratioWindow = 1 / (2 * Real.exp (sharedShiftCriticalTilt 2)) := by
  rw [criticalDaryFiniteWindowRatio_def, ite_eq_left ratioOK, ratioA, ratioBr, ratioDr]
  ring

private theorem ratioInfinite : criticalDaryInfiniteWindowRatio 2 hd2 none 1 1 (fun _ => 0)
    (1, fun _ => 0) ratioWindow = 1 / Real.exp (sharedShiftCriticalTilt 2) := by
  rw [criticalDaryInfiniteWindowRatio_def, ite_eq_left ratioOK, ratioA, ratioBr]

/-- The error is `1 / (2 exp ρ)`, hence strictly positive. -/
theorem ratio_error_nonzero : 0 < |criticalDaryFiniteWindowRatio 2 hd2 none 1 1 (fun _ => 0)
    (1, fun _ => 0) ratioWindow -
    criticalDaryInfiniteWindowRatio 2 hd2 none 1 1 (fun _ => 0)
      (1, fun _ => 0) ratioWindow| := by
  rw [ratioFinite, ratioInfinite]
  rw [show 1 / (2 * Real.exp (sharedShiftCriticalTilt 2)) -
      1 / Real.exp (sharedShiftCriticalTilt 2) =
    -(1 / (2 * Real.exp (sharedShiftCriticalTilt 2))) by field_simp; ring,
    abs_neg, abs_of_pos (by positivity)]
  positivity

private def acceptanceRatioObservation : ℝ × (Fin 1 → ℝ) := (1, fun _ => 0)

private theorem observation_domain :
    0 < acceptanceRatioObservation.1 ∧ ∀ j, 0 ≤ acceptanceRatioObservation.2 j := by
  constructor
  · norm_num [acceptanceRatioObservation]
  · intro j
    norm_num [acceptanceRatioObservation]

example :
    |criticalDaryFiniteWindowFunctional 2 hd2 none 1 1 (fun _ => 0) acceptanceRatioObservation -
      criticalDaryInfiniteWindowFunctional 2 hd2 none 1 1 (fun _ => 0)
        acceptanceRatioObservation| ≤ 1 / (sharedShiftCriticalTilt 2 * 1) := by
  apply criticalDaryReverseWindowFunctionalError_le 2 hd2 none 1 zero_lt_one 1 (fun _ => 0)
    measurable_const acceptanceRatioObservation observation_domain
  filter_upwards [ae_criticalDaryReverseWindowDataOK_product 2 hd2 none 1 zero_lt_one 1
    (fun _ => 0) measurable_const ⟨0, by simp⟩ acceptanceRatioObservation
    observation_domain] with w hw
  exact hw.1

end BGW.BranchingRandomWalk.CriticalDaryReverseExitNarrow
