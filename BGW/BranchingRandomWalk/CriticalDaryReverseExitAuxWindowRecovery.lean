/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowProduct
public import BGW.BranchingRandomWalk.PositiveSpinalChange
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw

import all BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowTransport
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCarriers
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowKernel
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform
import BGW.Probability.RealWalk
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Retained conditional kernel recovery for the critical d-ary positive law. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitRecovery

open BGW.LocallyFinite CriticalDaryMarkedField CriticalDaryReverseExitWindow
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

private theorem iid_walkPositions_succ_ne (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (n : ℕ) (z : ℝ) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν), walkPositions 0 ξ (n + 1) ≠ z := by
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let S := fun ξ => walkPositions 0 ξ n
  let X := fun (ξ : ℕ → ℝ) => ξ n
  let P := (BGW.Probability.RealWalk.iidLaw νp : Measure (ℕ → ℝ))
  have hS : Measurable S := measurable_walkPositions 0 n
  have hX : Measurable X := measurable_pi_apply n
  have hsum : S = ∑ j ∈ Finset.range n, fun ξ : ℕ → ℝ => ξ j := by
    ext ξ
    simp [S, walkPositions_eq, BGW.Probability.RealWalk.partialSum, Finset.sum_apply]
  have hind : IndepFun S X P := by
    rw [hsum]
    exact (BGW.Probability.RealWalk.iIndepFun_coord νp).indepFun_finsetSum_of_notMem
      measurable_pi_apply Finset.notMem_range_self
  have hlaw : P.map (fun ξ => (S ξ, X ξ)) = (P.map S).prod ν := by
    rw [hind.map_prod_eq_prod_map_map hS.aemeasurable hX.aemeasurable,
      BGW.Probability.RealWalk.map_coord νp n]
    rfl
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≠ z} :=
    (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl
  have hprod : ∀ᵐ p ∂(P.map S).prod ν, p.1 + p.2 ≠ z := by
    apply (Measure.ae_prod_iff_ae_ae hA).2
    refine ae_of_all _ fun a => ?_
    have hne : ∀ᵐ b ∂ν, b ≠ z - a := by simp [ae_iff]
    filter_upwards [hne] with b hb hab
    exact hb (by linarith)
  rw [← hlaw, ae_map_iff (hS.prodMk hX).aemeasurable hA] at hprod
  have hP : P = Measure.infinitePi (fun _ : ℕ => ν) :=
    BGW.Probability.RealWalk.coe_iidLaw νp
  rw [← hP]
  simpa only [S, X, walkPositions_succ] using hprod

private theorem ae_daryMarkedPosition_ne_start (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      ∀ n : ℕ, criticalMarkedPosition x m (n + 1) ≠ x := by
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  let inc := criticalMarkedIncrements x
  let Q := μ.map inc
  let ν := criticalDaryStepLaw d hd
  let W := fun y : ℝ => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0
  let _ : IsProbabilityMeasure ν := criticalDaryStepLaw_probability d hd
  have hν (z : ℝ) : ν {z} = 0 := by
    change criticalDaryStepLaw d hd {z} = 0
    rw [criticalDaryStepLaw_eq_laplaceLaw]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton z)
  let _ : NullSingletonClass ν := ⟨hν⟩
  have hinc : Measurable inc := Measurable.of_eval fun n =>
    (LhutTransform.measurable_markedPosition x (n + 1)).sub
      (LhutTransform.measurable_markedPosition x n)
  have htr : IsPositiveWalkTransform ν W Q x :=
    criticalDaryPositiveMarkedFieldLaw_walkTransform d hd hx
  let _ : IsProbabilityMeasure Q := htr.1
  apply ae_all_iff.2
  intro n
  have hP : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν),
      walkPositions x ξ (n + 1) ≠ x := by
    filter_upwards [iid_walkPositions_succ_ne ν n 0] with ξ hξ
    intro he
    apply hξ
    simp only [walkPositions_eq, zero_add] at he ⊢
    linarith
  let g : (Fin ((n + 1) + 1) → ℝ) → ℝ := fun p =>
    if p (Fin.last (n + 1)) = x then 1 else 0
  have hg : Measurable g :=
    measurable_const.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
      measurable_const
  have hgb : ∃ C : ℝ, ∀ p, |g p| ≤ C :=
    ⟨1, fun p => by dsimp [g]; split_ifs <;> simp⟩
  have hzero :
      (∫ ξ, (if ∀ k ≤ n + 1, 0 ≤ walkPositions x ξ k then
          W (walkPositions x ξ (n + 1)) else 0) *
        g (fun i => walkPositions x ξ i.val) ∂Measure.infinitePi (fun _ : ℕ => ν)) = 0 := by
    calc
      _ = ∫ _ξ, (0 : ℝ) ∂Measure.infinitePi (fun _ : ℕ => ν) := by
        apply integral_congr_ae
        filter_upwards [hP] with ξ hξ
        have hg0 : g (fun i => walkPositions x ξ i.val) = 0 := by
          simp only [g, Fin.val_last, ite_eq_right hξ]
        rw [hg0, mul_zero]
      _ = 0 := integral_zero _ _
  have hint := htr.2 (n + 1) g hg hgb
  rw [hzero, zero_div] at hint
  let A := {ξ | walkPositions x ξ (n + 1) = x}
  have hA : MeasurableSet A :=
    (measurableSet_singleton x).preimage (measurable_walkPositions x (n + 1))
  have hI : (fun ξ => g (fun i => walkPositions x ξ i.val)) =
      A.indicator (1 : (ℕ → ℝ) → ℝ) := by
    funext ξ
    simp [g, A, Set.indicator_apply]
  rw [hI, integral_indicator_one hA, measureReal_def] at hint
  have hQA : Q A = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hint).resolve_right (measure_ne_top _ _)
  have hae : ∀ᵐ ξ ∂Q, walkPositions x ξ (n + 1) ≠ x :=
    measure_eq_zero_iff_ae_notMem.mp hQA
  filter_upwards [ae_of_ae_map hinc.aemeasurable hae] with m hm
  rw [← markedPath_apply, ← congrFun (walkPositions_criticalMarkedIncrements x m)]
  exact hm

private def retainedHistoryObservation (L x : ℝ) (K : ℕ) (hK : K ≠ 0) :
    Set (ℝ × (Fin K → ℝ)) :=
  let i : Fin K := ⟨K - 1, by omega⟩
  {z | 0 < z.1 ∧ 0 < z.2 i ∧ z.2 i ≠ L + z.1 - x}

private theorem measurableSet_retainedHistoryObservation (L x : ℝ) (K : ℕ) (hK : K ≠ 0) :
    MeasurableSet (retainedHistoryObservation L x K hK) := by
  let i : Fin K := ⟨K - 1, by omega⟩
  have hi : Measurable (fun z : ℝ × (Fin K → ℝ) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const hi).inter
      (measurableSet_eq_fun hi ((measurable_const.add measurable_fst).sub_const x)).compl)

private theorem historyEvent_ae_eq_observation_preimage (d₀ : ℕ) (hd₀ : 2 ≤ d₀)
    {x : ℝ} (hx : 0 ≤ x) (L : ℝ) (K : ℕ) (hK : K ≠ 0) :
    markedStrictAboveHistoryEvent L x K =ᵐ[criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x]
      markedStrictAboveReverseExit L x K ⁻¹' retainedHistoryObservation L x K hK := by
  let B := max L x + 1
  have hxB : x < B := (le_max_right L x).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hLB : L ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [ae_criticalDaryPositiveMarkedFieldLaw_crossing d₀ hd₀ hx hxB,
    ae_daryMarkedPosition_ne_start d₀ hd₀ hx] with m hm hne
  have hcross : ∃ n, L < criticalMarkedPosition x m n :=
    ⟨hm.choose, hLB.trans_lt hm.choose_spec⟩
  let τ := criticalUpperSpineTime L x m
  have hhit : firstStrictAbove L (criticalMarkedPath x m) = (τ : ℕ∞) :=
    firstStrictAbove_eq_time m hcross
  have hexit : L < criticalMarkedPosition x m τ := Nat.sInf_mem (Set.nonempty_def.mpr hcross)
  have hbefore {k : ℕ} (hk : k < τ) : criticalMarkedPosition x m k ≤ L :=
    not_lt.mp (Nat.notMem_of_lt_sInf (s := {n : ℕ | L < criticalMarkedPosition x m n}) hk)
  let i : Fin K := ⟨K - 1, by omega⟩
  have hi : i.val + 1 = K := by dsimp [i]; omega
  let o := criticalMarkedPosition x m τ - L
  have ho : 0 < o := sub_pos.mpr hexit
  have hfst : (markedStrictAboveReverseExit L x K m).1 = o := by
    rw [markedStrictAboveReverseExit_def]
    simp [pathStrictAboveOvershoot_def, hhit, ENat.natCast_ne_top, o, markedPath_apply]
  have hsnd : (markedStrictAboveReverseExit L x K m).2 i =
      if K ≤ τ then criticalMarkedPosition x m τ - criticalMarkedPosition x m (τ - K)
      else 0 := by
    rw [markedStrictAboveReverseExit_def]
    simp only [pathReversedStrictAboveIncrements_def, hhit, ENat.natCast_ne_top, ENat.toNat_natCast,
      hi, ↓reduceIte, markedPath_apply]
  apply propext
  show m ∈ markedStrictAboveHistoryEvent L x K ↔
    m ∈ markedStrictAboveReverseExit L x K ⁻¹' retainedHistoryObservation L x K hK
  rw [mem_markedStrictAboveHistoryEvent, Set.mem_preimage]
  change ((K : ℕ∞) < firstStrictAbove L (criticalMarkedPath x m)) ↔
    0 < (markedStrictAboveReverseExit L x K m).1 ∧
    0 < (markedStrictAboveReverseExit L x K m).2 i ∧
    (markedStrictAboveReverseExit L x K m).2 i ≠
      L + (markedStrictAboveReverseExit L x K m).1 - x
  rw [hhit, ENat.natCast_lt_natCast, hfst, hsnd]
  by_cases hle : K ≤ τ
  · rw [ite_eq_left hle]
    constructor
    · intro hlt
      have hidx : τ - K - 1 + 1 = τ - K := by omega
      have hne' : criticalMarkedPosition x m (τ - K) ≠ x := hidx ▸ hne (τ - K - 1)
      refine ⟨ho, sub_pos.mpr ((hbefore (by omega)).trans_lt hexit), ?_⟩
      intro h
      apply hne'
      dsimp only [o] at h
      linarith
    · intro hz
      by_contra! hle'
      have hzero : τ - K = 0 := by omega
      apply hz.2.2
      rw [hzero]
      change criticalMarkedPosition x m τ - position x m.1 [] = _
      rw [position_nil]
      dsimp only [o]
      ring
  · have hnot : ¬K < τ := fun h => hle h.le
    simp [hle, hnot]

private theorem lintegral_retained_window (d₀ : ℕ) (hd₀ : 2 ≤ d₀)
    {L x : ℝ} (hx : 0 ≤ x) (K : ℕ)
    {F : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData → ℝ≥0∞} (hF : Measurable F) :
    let E := markedStrictAboveHistoryEvent L x K
    let X := markedStrictAboveReverseExit L x K
    let Y := criticalReverseWindowData L x
    ∫⁻ m in E, F (X m, criticalReverseWindowRetain L K (X m) (Y m))
        ∂criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x =
      ∫⁻ m in E, ∫⁻ w, F (X m, w) ∂daryWindowProduct d₀ hd₀ L K (X m)
        ∂criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x := by
  classical
  let μ := criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x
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
        (LhutTransform.measurable_markedPosition x))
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
    filter_upwards [ae_criticalDaryPositiveMarkedCrossing d₀ hd₀ hx hxC] with m hm
    have hhit : ∃ n, L < criticalMarkedPosition x m n :=
      ⟨hm.choose, hLC.trans hm.choose_spec⟩
    let t := criticalUpperSpineTime L x m
    have hstop := firstStrictAbove_eq_time m hhit
    have ht : L < criticalMarkedPosition x m t :=
      Nat.sInf_mem (s := {j : ℕ | L < criticalMarkedPosition x m j}) hhit
    have hbefore (k : ℕ) (hk : k < t) : criticalMarkedPosition x m k ≤ L :=
      not_lt.mp (Nat.notMem_of_lt_sInf (s := {j : ℕ | L < criticalMarkedPosition x m j}) hk)
    apply propext
    change (m ∈ markedStrictAboveHistoryEvent L x K) ↔ m ∈ ⋃ i, S i
    rw [mem_markedStrictAboveHistoryEvent, hstop, ENat.natCast_lt_natCast]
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
    exact lintegral_window_depthCell d₀ hd₀ hx (h.2.trans_lt (hLB i.2)) (hLB i.2).le h.1.le
      (hU i.2) hF
  · have he : S i = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro m hm
      apply h
      refine ⟨hm.1, ?_⟩
      have hp := hm.2.1 0 (Nat.zero_lt_of_lt hm.1)
      simpa only [criticalMarkedPosition, criticalSpineAddress_zero, position_nil] using hp
    simp only [he, Measure.restrict_empty, lintegral_zero_measure]

private def retainedWindowKernel (d₀ : ℕ) (hd₀ : 2 ≤ d₀) (L : ℝ) (K : ℕ) :
    Kernel (ℝ × (Fin K → ℝ)) CriticalReverseWindowData :=
  ⟨daryWindowProduct d₀ hd₀ L K,
    measurable_daryWindowProduct d₀ hd₀ L K⟩

private theorem retainedWindowKernel_markov (d₀ : ℕ) (hd₀ : 2 ≤ d₀) (L : ℝ) (K : ℕ) :
    IsMarkovKernel (retainedWindowKernel d₀ hd₀ L K) := by
  exact ⟨daryWindowProduct_probability d₀ hd₀ L K⟩

private theorem retained_window_joint (d₀ : ℕ) (hd₀ : 2 ≤ d₀)
    {L x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    let E := markedStrictAboveHistoryEvent L x K
    let X := markedStrictAboveReverseExit L x K
    let Y := criticalReverseWindowData L x
    let η := (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x).restrict E
    η.map (fun m => (X m, criticalReverseWindowRetain L K (X m) (Y m))) =
      (η.map X) ⊗ₘ retainedWindowKernel d₀ hd₀ L K := by
  let _ : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d₀ hd₀ hx
  let _ := retainedWindowKernel_markov d₀ hd₀ L K
  let E := markedStrictAboveHistoryEvent L x K
  let X := markedStrictAboveReverseExit L x K
  let Y := criticalReverseWindowData L x
  let η := (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x).restrict E
  let κ := retainedWindowKernel d₀ hd₀ L K
  let J := fun m => (X m, criticalReverseWindowRetain L K (X m) (Y m))
  have hX := measurable_markedStrictAboveReverseExit L x K
  have hY := measurable_criticalReverseWindowData L x
  have hJ : Measurable J := hX.prodMk
    ((measurable_retain_uncurry L K).comp (hX.prodMk hY))
  change η.map J = (η.map X) ⊗ₘ κ
  ext A hA
  let F := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hA
  change η.map J A = ((η.map X) ⊗ₘ κ) A
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  change (∫⁻ p, F p ∂η.map J) = ∫⁻ p, F p ∂(η.map X) ⊗ₘ κ
  rw [lintegral_map hF hJ, Measure.lintegral_compProd hF,
    lintegral_map (hF.lintegral_kernel_prod_right' (κ := κ)) hX]
  exact lintegral_retained_window d₀ hd₀ hx K hF

/-- Transport the conditional representative across equality of finite measures. -/
public theorem window_condDistrib_law_congr {α β Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Y : α → Ω) (X : α → β) (h : μ = ν) :
    condDistrib Y X μ = condDistrib Y X ν := by
  subst ν
  rfl

/-- Public interface copy of the specialized positive law. It reduces to the proof-only
`CriticalDaryMarkedField` law, preserving the kernel type expected by downstream callers. -/
public abbrev criticalDaryPositiveMarkedFieldLaw (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    Measure CriticalMarkedField :=
  if 0 ≤ x then positiveMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic d hd) x else 0

public theorem criticalDaryPositiveMarkedFieldLaw_probability
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) := by
  exact CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw_probability d hd hx

public theorem ae_windowKernel_positive (d₀ : ℕ) (hd₀ : 2 ≤ d₀) (L x : ℝ)
    (hx : 0 ≤ x) (K : ℕ) (hK : K ≠ 0) :
    letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
      StandardBorelSpace.pi_countable
    letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
    letI : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) :=
      criticalDaryPositiveMarkedFieldLaw_probability d₀ hd₀ hx
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (condDistrib (criticalReverseWindowData L x) (markedStrictAboveReverseExit L x K)
        (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) z).map
          (criticalReverseWindowRetain L K z) =
        daryWindowProduct d₀ hd₀ L K z := by
  let _ : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  let _ : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d₀ hd₀ hx
  let _ : IsProbabilityMeasure (CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) :=
    CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw_probability d₀ hd₀ hx
  let _ := retainedWindowKernel_markov d₀ hd₀ L K
  exact ae_map_condDistrib_of_restricted_joint (measurable_markedStrictAboveReverseExit L x K)
    (measurable_criticalReverseWindowData L x)
    (measurable_retain_uncurry L K)
    (measurableSet_retainedHistoryObservation L x K hK)
    (historyEvent_ae_eq_observation_preimage d₀ hd₀ hx L K hK)
    (retained_window_joint d₀ hd₀ hx K)


/-- The edgeless retained conditional law is constant. -/
public theorem ae_windowKernel_zero (d₀ : ℕ) (hd₀ : 2 ≤ d₀) (L x : ℝ) (hx : 0 ≤ x) :
    letI : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
      StandardBorelSpace.pi_countable
    letI : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
    letI : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) :=
      criticalDaryPositiveMarkedFieldLaw_probability d₀ hd₀ hx
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x).restrict
      (markedStrictAboveHistoryEvent L x 0)).map (markedStrictAboveReverseExit L x 0),
      (condDistrib (criticalReverseWindowData L x) (markedStrictAboveReverseExit L x 0)
        (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) z).map
          (criticalReverseWindowRetain L 0 z) = daryWindowProduct d₀ hd₀ L 0 z := by
  let _ : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) :=
    StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  let _ : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d₀ hd₀ hx
  let _ : IsProbabilityMeasure (CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x) :=
    CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw_probability d₀ hd₀ hx
  apply Eventually.of_forall
  intro z
  let w₀ := criticalReverseWindowAssemble L 0 z
    (fun i => Fin.elim0 i) (fun _ => criticalEmptyField)
  have hconstant (litters : Fin 0 → Reproduction × ℕ)
      (fields : (ℕ × ℕ) → ReproductionField) :
      criticalReverseWindowAssemble L 0 z litters fields = w₀ := by
    simp [criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
      criticalReverseWindowOffSpineSibling_iff, w₀]
  have hretain : criticalReverseWindowRetain L 0 z = fun _ => w₀ := by
    funext w
    rw [criticalReverseWindowRetain_def]
    exact hconstant _ _
  unfold daryWindowProduct
  let P := (Fin 0 → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)
  have hassemble : (fun p : P => criticalReverseWindowAssemble L 0 z p.1 p.2) =
      fun _ => w₀ := funext fun p => hconstant p.1 p.2
  let _ := daryWindowMarkKernel_markov d₀ hd₀
  rw [hretain, hassemble, Measure.map_const, Measure.map_const, measure_univ, measure_univ]

end BGW.BranchingRandomWalk.CriticalDaryReverseExitRecovery
