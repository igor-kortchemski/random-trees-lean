/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowJoint

/-! # The retained window law from the first-exit cells -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindow

private theorem lintegral_retained_window {L x : ℝ} (hx : 0 ≤ x) (K : ℕ)
    {F : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData → ℝ≥0∞} (hF : Measurable F) :
    let E := markedStrictAboveHistoryEvent L x K
    let X := markedStrictAboveReverseExit L x K
    let Y := criticalReverseWindowData L x
    ∫⁻ m in E, F (X m, criticalReverseWindowRetain L K (X m) (Y m))
        ∂criticalPositiveMarkedFieldLaw x =
      ∫⁻ m in E, ∫⁻ w, F (X m, w) ∂criticalReverseWindowSiblingMarkMeasure L K (X m)
        ∂criticalPositiveMarkedFieldLaw x := by
  classical
  let μ := criticalPositiveMarkedFieldLaw x
  let E := markedStrictAboveHistoryEvent L x K
  -- The higher levels make attachment available even at x = L.
  let B (j : ℕ) : ℝ := L + 1 / ((j : ℝ) + 1)
  let U := disjointed (fun j => Set.Ioi (B j))
  let S (i : ℕ × ℕ) := {m : CriticalMarkedField |
    K < i.1 ∧ depthCell L (B i.2) i.1 (U i.2) (criticalMarkedPosition x m)}
  have hLB (j : ℕ) : L < B j := by
    exact lt_add_of_pos_right _ (by positivity)
  have hU (j : ℕ) : MeasurableSet (U j) :=
    MeasurableSet.disjointed (fun _ => measurableSet_Ioi) j
  have hS (i : ℕ × ℕ) : MeasurableSet (S i) :=
    MeasurableSet.inter (MeasurableSet.const (K < i.1))
      (measurableSet_depthCell L (B i.2) i.1 (hU i.2) (criticalMarkedPosition x)
        (binaryReverseExit_measurable_markedPosition x))
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro m hi hj
    have hi' := time_eq_of_depthCell (B := L) le_rfl (m := m)
      (n := i.1) (U := U i.2) ⟨hi.2.1, (hLB _).trans hi.2.2.1, hi.2.2.2⟩
    have hj' := time_eq_of_depthCell (B := L) le_rfl (m := m)
      (n := j.1) (U := U j.2) ⟨hj.2.1, (hLB _).trans hj.2.2.1, hj.2.2.2⟩
    have he : i.1 = j.1 := hi'.symm.trans hj'
    have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext he h)
    exact Set.disjoint_left.mp (disjoint_disjointed _ hne) hi.2.2.2 (he ▸ hj.2.2.2)
  have hEx : E =ᵐ[μ] ⋃ i, S i := by
    let C := max L x + 1
    have hxC : x < C := (le_max_right L x).trans_lt (lt_add_one _)
    have hLC : L < C := (le_max_left L x).trans_lt (lt_add_one _)
    filter_upwards [ae_criticalPositiveMarkedFieldLaw_crossing hx hxC] with m hm
    have hhit : ∃ n, L < criticalMarkedPosition x m n :=
      ⟨hm.choose, hLC.trans hm.choose_spec⟩
    let t := criticalUpperSpineTime L x m
    have hstop := firstStrictAbove_eq_upperSpineTime_of_cross m hhit
    have ht : L < criticalMarkedPosition x m t :=
      Nat.sInf_mem (s := {j : ℕ | L < criticalMarkedPosition x m j}) hhit
    have hbefore (k : ℕ) (hk : k < t) : criticalMarkedPosition x m k ≤ L :=
      not_lt.mp (Nat.notMem_of_lt_sInf (s := {j : ℕ | L < criticalMarkedPosition x m j}) hk)
    apply propext
    change ((K : ℕ∞) < firstStrictAbove L (criticalMarkedPath x m)) ↔ m ∈ ⋃ i, S i
    rw [hstop, ENat.natCast_lt_natCast]
    constructor
    · intro hK
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      have hmem : criticalMarkedPosition x m t ∈ ⋃ j, Set.Ioi (B j) := by
        apply Set.mem_iUnion.mpr
        use j
        change B j < criticalMarkedPosition x m t
        dsimp [B]
        linarith
      rw [← iUnion_disjointed] at hmem
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      have hk' : criticalMarkedPosition x m t ∈ Set.Ioi (B k) :=
        disjointed_subset (fun j : ℕ => Set.Ioi (B j)) k hk
      exact Set.mem_iUnion.mpr ⟨(t, k), hK, hbefore, hk', hk⟩
    · intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      rw [show criticalUpperSpineTime L x m = i.1 from time_eq_of_depthCell (B := L) le_rfl
        ⟨hi.2.1, (hLB _).trans hi.2.2.1, hi.2.2.2⟩]
      exact hi.1
  dsimp only
  rw [Measure.restrict_congr_set hEx, lintegral_iUnion hS hd, lintegral_iUnion hS hd]
  apply tsum_congr
  intro i
  by_cases h : K < i.1 ∧ x ≤ L
  · have hSe : S i = {m : CriticalMarkedField |
        depthCell L (B i.2) i.1 (U i.2) (criticalMarkedPosition x m)} := by
      ext m
      exact ⟨And.right, fun hm => ⟨h.1, hm⟩⟩
    rw [hSe]
    exact lintegral_window_depthCell hx (h.2.trans_lt (hLB i.2)) (hLB i.2).le h.1.le
      (hU i.2) hF
  · have he : S i = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro m hm
      apply h
      refine ⟨hm.1, ?_⟩
      have hp := hm.2.1 0 (Nat.zero_lt_of_lt hm.1)
      simpa only [criticalMarkedPosition, criticalSpineAddress_zero, position_nil] using hp
    simp only [he, Measure.restrict_empty, lintegral_zero_measure]

private def retainedWindowKernel (L : ℝ) (K : ℕ) :
    Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
  ⟨criticalReverseWindowSiblingMarkMeasure L K,
    measurable_criticalReverseWindowSiblingMarkMeasure L K⟩

private theorem retainedWindowKernel_markov (L : ℝ) (K : ℕ) :
    IsMarkovKernel (retainedWindowKernel L K) := by
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    unfold criticalSelectedIncrementSiblingKernel
    infer_instance
  exact ⟨fun z => by
    change IsProbabilityMeasure (criticalReverseWindowSiblingMarkMeasure L K z)
    unfold criticalReverseWindowSiblingMarkMeasure
    infer_instance⟩

private theorem retained_window_joint {L x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    let E := markedStrictAboveHistoryEvent L x K
    let X := markedStrictAboveReverseExit L x K
    let Y := criticalReverseWindowData L x
    let η := (criticalPositiveMarkedFieldLaw x).restrict E
    η.map (fun m => (X m, criticalReverseWindowRetain L K (X m) (Y m))) =
      (η.map X) ⊗ₘ retainedWindowKernel L K := by
  let _ : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  let _ := retainedWindowKernel_markov L K
  let E := markedStrictAboveHistoryEvent L x K
  let X := markedStrictAboveReverseExit L x K
  let Y := criticalReverseWindowData L x
  let η := (criticalPositiveMarkedFieldLaw x).restrict E
  let κ := retainedWindowKernel L K
  let J := fun m => (X m, criticalReverseWindowRetain L K (X m) (Y m))
  have hX := measurable_markedStrictAboveReverseExit L x K
  have hY := measurable_criticalReverseWindowData L x
  have hJ : Measurable J := hX.prodMk
    ((measurable_criticalReverseWindowRetain_uncurry L K).comp (hX.prodMk hY))
  change η.map J = (η.map X) ⊗ₘ κ
  ext A hA
  let F := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hA
  change η.map J A = ((η.map X) ⊗ₘ κ) A
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  change (∫⁻ p, F p ∂η.map J) = ∫⁻ p, F p ∂(η.map X) ⊗ₘ κ
  rw [lintegral_map hF hJ, Measure.lintegral_compProd hF,
    lintegral_map (hF.lintegral_kernel_prod_right' (κ := κ)) hX]
  exact lintegral_retained_window hx K hF

private theorem ae_windowKernel_positive (L x : ℝ)
    (hx : 0 ≤ x) (K : ℕ) (hK : K ≠ 0) :
    letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
      StandardBorelSpace.pi_countable
    letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
    letI : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
      criticalPositiveMarkedFieldLaw_probability hx
    ∀ᵐ z ∂((criticalPositiveMarkedFieldLaw x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (condDistrib (criticalReverseWindowData L x) (markedStrictAboveReverseExit L x K)
        (criticalPositiveMarkedFieldLaw x) z).map (criticalReverseWindowRetain L K z) =
        criticalReverseWindowSiblingMarkMeasure L K z := by
  let _ : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  let _ : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  let _ := CriticalBinaryReverseExitWindow.retainedWindowKernel_markov L K
  exact ae_map_condDistrib_of_restricted_joint (measurable_markedStrictAboveReverseExit L x K)
    (measurable_criticalReverseWindowData L x)
    (measurable_criticalReverseWindowRetain_uncurry L K)
    (measurableSet_retainedHistoryObservation L x K hK)
    (historyEvent_ae_eq_observation_preimage hx L K hK)
    (CriticalBinaryReverseExitWindow.retained_window_joint hx K)

end BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindow
