/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveWalk
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositivePrefix
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveKernel
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxWalk
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable

/-!
# Existence of the assembled positive marked field

Generation densities and almost-sure upper crossing for the positive marked field.
-/

noncomputable section

open scoped Classical

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalPositiveExistenceAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalPositiveExistenceAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem binarySpinal_positive_generation_density {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    let hle := (binarySpinal_measurable_criticalGenerationRestriction n).comap_le
    ((binarySpinalPositiveAssembledLaw x).map Prod.fst).trim hle =
      ((fieldLaw sharedShiftCriticalBinaryLaw).trim hle).withDensity
        (binarySpinal_criticalPositiveGenerationDensity x n) := by
  intro hle
  refine @Measure.ext ReproductionField (binarySpinal_criticalGenerationMeasurableSpace n) _ _
    (fun A hA => ?_)
  have hA' := hle A hA
  let E (u : Address) : Set (ReproductionField × (ℕ → ℕ)) :=
    {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u}
  have hE (u : Address) : MeasurableSet (E u) :=
    (measurable_fst hA').inter (measurableSet_eq_fun
      ((measurable_binarySpinalSpineAddress n).comp measurable_snd) measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun m hi hj => hij ?_
    exact hi.2.symm.trans hj.2
  have hcover : Prod.fst ⁻¹' A = ⋃ u, E u := by
    ext m
    simp [E]
  let w (u : Address) (ω : ReproductionField) : ℝ≥0∞ :=
    if u.length = n then ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) else 0
  have hw (u : Address) : Measurable (w u) := by
    by_cases hu : u.length = n
    · simp only [w, hu, ite_true, binarySpinal_criticalPositiveVertexWeight]
      apply ENNReal.measurable_ofReal.comp
      exact Measurable.ite ((measurableSet_present u).preimage measurable_tree |>.inter
        (measurableSet_survivesAt x u))
        (binarySpinal_measurable_startWeight.comp (measurable_position x u)) measurable_const
    · simp [w, hu]
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (binarySpinal_measurable_criticalPositiveGenerationDensity x n) hA]
  let c := (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹
  change _ = ∫⁻ ω in A, c * ∑' u, w u ω ∂fieldLaw sharedShiftCriticalBinaryLaw
  simp_rw [ENNReal.tsum_mul_left.symm]
  have hc (u : Address) : Measurable (fun ω => c * w u ω) := measurable_const.mul (hw u)
  rw [lintegral_tsum (fun u => (hc u).aemeasurable)]
  exact tsum_congr fun u => binarySpinal_positive_generation_selection hx n u A hA

private theorem ae_binarySpinalTiltedSequence_crossing {x L : ℝ} (hxL : x ≤ L) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw),
      ∃ n : ℕ, L < walkPositions x (binarySpinalMarkSequenceIncrements ξ) (n + 1) := by
  let _ := binarySpinalMarkedStepLaw_probability
  let P := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let E : Set binarySpinal_CriticalMarkedField :=
    {m | ∃ n : ℕ, L < position x m.1 (binarySpinalSpineAddress m.2 n)}
  have hE : MeasurableSet E := by
    change MeasurableSet {m : binarySpinal_CriticalMarkedField |
      ∃ n : ℕ, L < position x m.1 (binarySpinalSpineAddress m.2 n)}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const ((measurable_binarySpinal_position_address x).comp
        (measurable_fst.prodMk ((measurable_binarySpinalSpineAddress n).comp measurable_snd)))
  have h : ∀ᵐ z ∂P.prod μ, binarySpinalAssemble z ∈ E :=
    (ae_map_iff measurable_binarySpinalAssemble.aemeasurable hE).mp
      (ae_binarySpinalTiltedMarkedFieldLaw_crossing x L)
  have hcross : ∀ᵐ ξ ∂P, ∃ n : ℕ,
      L < walkPositions x (binarySpinalMarkSequenceIncrements ξ) n := by
    rw [← (measurePreserving_fst (μ := P) (ν := μ)).map_eq]
    have hs : MeasurableSet {ξ | ∃ n : ℕ,
        L < walkPositions x (binarySpinalMarkSequenceIncrements ξ) n} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const
        ((measurable_walkPositions x n).comp measurable_binarySpinalMarkSequenceIncrements)
    refine (ae_map_iff measurable_fst.aemeasurable hs).mpr ?_
    filter_upwards [h] with z ⟨n, hn⟩
    exact ⟨n, (binarySpinal_position_spine x z.1 z.2 n) ▸ hn⟩
  filter_upwards [hcross] with ξ ⟨n, hn⟩
  cases n with
  | zero => exact (not_lt_of_ge hxL (by simpa using hn)).elim
  | succ n => exact ⟨n, hn⟩

private theorem ae_binarySpinalPositiveSequence_crossing {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ ξ ∂binarySpinalPositiveSequenceLaw x,
      ∃ n : ℕ, L < walkPositions x (binarySpinalMarkSequenceIncrements ξ) (n + 1) := by
  let _ := binarySpinalMarkedStepLaw_probability
  let P := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
  let Q := binarySpinalPositiveSequenceLaw x
  let B (n : ℕ) : Set (ℕ → BinarySpinalMarkedStep) :=
    {ξ | ∀ k ≤ n + 1, walkPositions x (binarySpinalMarkSequenceIncrements ξ) k ≤ L}
  let C (n : ℕ) : Set (BinarySpinalHistory n) :=
    {p | ∀ k ≤ n + 1, walkPositions x (binarySpinalHistoryIncrements n p) k ≤ L}
  have hC (n : ℕ) : MeasurableSet (C n) := by
    change MeasurableSet {p : BinarySpinalHistory n | ∀ k ≤ n + 1,
      walkPositions x (binarySpinalHistoryIncrements n p) k ≤ L}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_walkPositions x k).comp
        (measurable_binarySpinalHistoryIncrements n)) measurable_const
  have hpre (n : ℕ) : frestrictLe n ⁻¹' C n = B n := by
    ext ξ
    change (∀ k ≤ n + 1, walkPositions x
      (binarySpinalHistoryIncrements n (frestrictLe n ξ)) k ≤ L) ↔ _
    exact forall_congr' fun k => forall_congr' fun hk =>
      Iff.of_eq (congrArg (· ≤ L) (binarySpinalHistory_walkPositions x n k hk ξ))
  have hB (n : ℕ) : MeasurableSet (B n) :=
    hpre n ▸ (measurable_frestrictLe n) (hC n)
  have hAnti : Antitone B := fun _ _ hab _ h k hk => h k (hk.trans (Nat.succ_le_succ hab))
  have hPzero : P (⋂ n, B n) = 0 := by
    have hmiss : ∀ᵐ ξ ∂P, ξ ∉ ⋂ n, B n := by
      filter_upwards [ae_binarySpinalTiltedSequence_crossing hxL.le] with ξ ⟨n, hn⟩
      exact fun h => not_lt_of_ge (Set.mem_iInter.mp h n (n + 1) le_rfl) hn
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp hmiss)
  let c := ENNReal.ofReal
    (binarySpinal_criticalPositiveWalkWeight L / binarySpinal_criticalPositiveWalkWeight x)
  have hbound (n : ℕ) : Q (B n) ≤ c * P (B n) := by
    have hmap (M : Measure (ℕ → BinarySpinalMarkedStep)) : (M.map (frestrictLe n)) (C n) = M (B n) :=
      (Measure.map_apply (measurable_frestrictLe n) (hC n)).trans (congrArg M (hpre n))
    rw [← hmap Q, ← hmap P, show Q = binarySpinalPositiveSequenceLaw x from rfl,
      binarySpinal_positive_prefix_density hx n, withDensity_apply _ (hC n), ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hC n)] with p hp
    unfold binarySpinalHistoryWeight binarySpinalPositivePrefixWeight
    split_ifs with hs
    · let y := walkPositions x (binarySpinalHistoryIncrements n p) (n + 1)
      have hy : 0 ≤ y := hs _ le_rfl
      have hyL : y ≤ L := hp (n + 1) le_rfl
      have hR : binarySpinal_criticalPositiveWalkWeight y ≤
          binarySpinal_criticalPositiveWalkWeight L := by
        change binarySpinalPositiveWalkWeight y ≤ binarySpinalPositiveWalkWeight L
        rw [binarySpinalPositiveWalkWeight_eq hy, binarySpinalPositiveWalkWeight_eq (hy.trans hyL)]
        have hr := sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
        gcongr
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right hR (binarySpinal_walkWeight_pos hx).le)
    · exact bot_le
  have hle (n : ℕ) : Q (⋂ j, B j) ≤ c * P (B n) :=
    (measure_mono (Set.iInter_subset B n)).trans (hbound n)
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hB n).nullMeasurableSet) hAnti ⟨0, measure_ne_top P _⟩
  rw [hPzero] at hlim
  have hlim' : Filter.Tendsto (fun n => c * P (B n)) Filter.atTop (𝓝 (c * 0)) :=
    (ENNReal.continuous_const_mul (a := c) (by simp [c])).continuousAt.tendsto.comp hlim
  rw [mul_zero] at hlim'
  have hzero : Q (⋂ j, B j) = 0 :=
    le_antisymm (ge_of_tendsto hlim' (Filter.Eventually.of_forall hle)) bot_le
  have hmiss : ∀ᵐ ξ ∂Q, ξ ∉ ⋂ j, B j :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hzero)
  filter_upwards [hmiss] with ξ hξ
  by_contra h
  push Not at h
  refine hξ (Set.mem_iInter.mpr fun n k hk => ?_)
  cases k with
  | zero => simpa using hxL.le
  | succ k => exact h k

private theorem ae_binarySpinalPositiveAssembledLaw_ray {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂binarySpinalPositiveAssembledLaw x,
      (∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n)) ∧
        ∀ n, 0 ≤ position x m.1 (binarySpinalSpineAddress m.2 n) := by
  rw [binarySpinalPositiveAssembledLaw, ae_map_iff measurable_binarySpinalAssemble.aemeasurable]
  · let hp := (measurePreserving_fst (μ := binarySpinalPositiveSequenceLaw x)
      (ν := fieldLaw sharedShiftCriticalBinaryLaw)).quasiMeasurePreserving
    filter_upwards [hp.ae (ae_binarySpinalPositiveSequenceLaw_valid hx),
      hp.ae (ae_binarySpinalPositiveSequenceLaw_nonnegative hx)] with z hv hn
    exact ⟨binarySpinal_present_spine z.1 hv z.2,
      fun n => (binarySpinal_position_spine x z.1 z.2 n).symm ▸ hn n⟩
  · change MeasurableSet ({m : binarySpinal_CriticalMarkedField |
        ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n)} ∩
        {m | ∀ n, 0 ≤ position x m.1 (binarySpinalSpineAddress m.2 n)})
    simp only [Set.ofPred_forall]
    refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun n => ?_)
    · have hp : MeasurableSet {p : ReproductionField × Address | Present (tree p.1) p.2} := by
        rw [show {p : ReproductionField × Address | Present (tree p.1) p.2} =
          ⋃ u : Address, {p | p.2 = u ∧ Present (tree p.1) u} by
          ext p; simp [eq_comm]]
        apply MeasurableSet.iUnion
        intro u
        exact ((measurableSet_singleton u).preimage measurable_snd).inter
          ((measurableSet_present u).preimage (measurable_tree.comp measurable_fst))
      exact hp.preimage (measurable_fst.prodMk
        ((measurable_binarySpinalSpineAddress n).comp measurable_snd))
    · exact measurableSet_le measurable_const ((measurable_binarySpinal_position_address x).comp
        (measurable_fst.prodMk ((measurable_binarySpinalSpineAddress n).comp measurable_snd)))

private theorem ae_binarySpinalPositiveAssembledLaw_crossing {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂binarySpinalPositiveAssembledLaw x,
      ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n) := by
  rw [binarySpinalPositiveAssembledLaw, ae_map_iff measurable_binarySpinalAssemble.aemeasurable]
  · let hp := (measurePreserving_fst (μ := binarySpinalPositiveSequenceLaw x)
      (ν := fieldLaw sharedShiftCriticalBinaryLaw)).quasiMeasurePreserving
    filter_upwards [hp.ae (ae_binarySpinalPositiveSequence_crossing hx hxL)] with z ⟨n, hn⟩
    exact ⟨n + 1, (binarySpinal_position_spine x z.1 z.2 (n + 1)).symm ▸ hn⟩
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const ((measurable_binarySpinal_position_address x).comp
        (measurable_fst.prodMk ((measurable_binarySpinalSpineAddress n).comp measurable_snd)))

end BGW.BranchingRandomWalk
