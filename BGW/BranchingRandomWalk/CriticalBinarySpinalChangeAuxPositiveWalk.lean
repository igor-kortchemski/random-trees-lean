/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositivePrefix
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveKernel
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxAttach
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxExitSelection

/-!
# Positive marked-litter walks

Finite-prefix densities yield the harmonic transform and the support of the marked-litter
trajectory. The original field is sampled independently before its spine is overwritten.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite BGW.Probability

private local instance binarySpinalPositiveWalkAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalPositiveWalkAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private local instance binarySpinalPositiveWalkBaseRowProbability :
    IsProbabilityMeasure binarySpinalMarkedStepLaw := binarySpinalMarkedStepLaw_probability

private def binarySpinalMarkSequenceIncrements (ξ : ℕ → BinarySpinalMarkedStep) (n : ℕ) : ℝ :=
  binarySpinalMarkedIncrement (ξ n)

private theorem measurable_binarySpinalMarkSequenceIncrements : Measurable binarySpinalMarkSequenceIncrements :=
  Measurable.of_eval fun n => measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply n)

private def binarySpinalPositiveIncrements (x : ℝ) : Measure (ℕ → ℝ) :=
  (binarySpinalPositiveSequenceLaw x).map binarySpinalMarkSequenceIncrements

private theorem binarySpinalPositiveIncrements_probability (x : ℝ) :
    IsProbabilityMeasure (binarySpinalPositiveIncrements x) :=
  let _ := binarySpinalPositiveSequenceLaw_probability x
  (Measure.isProbabilityMeasure_map_iff measurable_binarySpinalMarkSequenceIncrements.aemeasurable).2
    (binarySpinalPositiveSequenceLaw_probability x)

private theorem binarySpinalHistoryWeight_finite (x : ℝ) (n : ℕ) (h : BinarySpinalHistory n) :
    binarySpinalHistoryWeight x n h ≠ ⊤ := by
  unfold binarySpinalHistoryWeight binarySpinalPositivePrefixWeight
  split_ifs <;> simp

private theorem binarySpinal_infinitePi_markedIncrements :
    (Measure.infinitePi fun _ : ℕ => binarySpinalMarkedStepLaw).map binarySpinalMarkSequenceIncrements =
      Measure.infinitePi fun _ : ℕ => binarySpinal_criticalBinaryStepLaw :=
  binarySpinal_infinitePi_increments

private theorem binarySpinal_positive_walk_transform {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) (g : (Fin (n + 1) → ℝ) → ℝ) (hg : Measurable g) :
    ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂binarySpinalPositiveIncrements x =
      (∫ ξ, (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then
          binarySpinal_criticalPositiveWalkWeight (walkPositions x ξ n) else 0) *
          g (fun i : Fin (n + 1) => walkPositions x ξ i.val)
        ∂Measure.infinitePi (fun _ : ℕ => binarySpinal_criticalBinaryStepLaw)) /
        binarySpinal_criticalPositiveWalkWeight x := by
  let _ : IsProbabilityMeasure binarySpinal_criticalBinaryStepLaw :=
    binarySpinal_criticalBinaryStepLaw_probability
  let _ := binarySpinalPositiveIncrements_probability x
  have hR : 0 < binarySpinal_criticalPositiveWalkWeight x := binarySpinal_walkWeight_pos hx
  cases n with
  | zero =>
    simp [hx, integral_const, hR.ne']
  | succ n =>
    let F (ξ : ℕ → ℝ) : Fin (n + 2) → ℝ := fun i => walkPositions x ξ i.val
    let H (p : BinarySpinalHistory n) : ℝ := g (F (binarySpinalHistoryIncrements n p))
    have hF : Measurable F := Measurable.of_eval fun i => measurable_walkPositions x i.val
    have hH : Measurable H := hg.comp (hF.comp (measurable_binarySpinalHistoryIncrements n))
    have hfac (ξ : ℕ → BinarySpinalMarkedStep) :
        H (frestrictLe n ξ) = g (F (binarySpinalMarkSequenceIncrements ξ)) := by
      change g (F (binarySpinalHistoryIncrements n (frestrictLe n ξ))) =
        g (F (binarySpinalMarkSequenceIncrements ξ))
      apply congrArg g
      funext i
      exact binarySpinalHistory_walkPositions x n _ (Nat.le_of_lt_succ i.isLt) ξ
    have hmain (ξ : ℕ → ℝ) : (binarySpinalPositivePrefixWeight x (n + 1) ξ).toReal =
        (if ∀ k ≤ n + 1, 0 ≤ walkPositions x ξ k then
          binarySpinal_criticalPositiveWalkWeight (walkPositions x ξ (n + 1)) else 0) /
            binarySpinal_criticalPositiveWalkWeight x := by
      unfold binarySpinalPositivePrefixWeight
      split_ifs with h
      · exact ENNReal.toReal_ofReal (div_nonneg
          (binarySpinal_walkWeight_pos (h _ le_rfl)).le hR.le)
      · simp
    let R := binarySpinalPositiveSequenceLaw x
    let P := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
    let μ := Measure.infinitePi (fun _ : ℕ => binarySpinal_criticalBinaryStepLaw)
    let w (ξ : ℕ → ℝ) := (binarySpinalPositivePrefixWeight x (n + 1) ξ).toReal
    have hw : Measurable w := by
      unfold w binarySpinalPositivePrefixWeight
      apply Measurable.ennreal_toReal
      have hp (k : ℕ) : Measurable (fun ξ => walkPositions x ξ k) :=
        measurable_walkPositions x k
      apply Measurable.ite
      · rw [show {ξ : ℕ → ℝ | ∀ k ≤ n + 1, 0 ≤ walkPositions x ξ k} =
          ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1), {ξ | 0 ≤ walkPositions x ξ k} by ext ξ; simp]
        exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          measurableSet_le measurable_const (hp k)
      · exact ENNReal.measurable_ofReal.comp
          ((binarySpinal_measurable_walkWeight.comp (hp (n + 1))).div measurable_const)
      · exact measurable_const
    calc
      _ = ∫ ξ, g (F (binarySpinalMarkSequenceIncrements ξ)) ∂R :=
        integral_map measurable_binarySpinalMarkSequenceIncrements.aemeasurable
          (hg.comp hF).aestronglyMeasurable
      _ = ∫ p, H p ∂R.map (frestrictLe n) := by
        rw [integral_map (measurable_frestrictLe _).aemeasurable hH.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun ξ => (hfac ξ).symm)
      _ = ∫ h, (binarySpinalHistoryWeight x n h).toReal * H h ∂P.map (frestrictLe n) := by
        rw [binarySpinal_positive_prefix_density hx n]
        exact integral_withDensity_eq_integral_toReal_smul (measurable_binarySpinalHistoryWeight x n)
          (ae_of_all _ fun h => lt_top_iff_ne_top.mpr (binarySpinalHistoryWeight_finite x n h)) _
      _ = ∫ ξ, w (binarySpinalMarkSequenceIncrements ξ) *
          g (F (binarySpinalMarkSequenceIncrements ξ)) ∂P := by
        have hm := (measurable_binarySpinalHistoryWeight x n).ennreal_toReal.mul hH
        rw [integral_map (measurable_frestrictLe _).aemeasurable hm.aestronglyMeasurable]
        apply integral_congr_ae
        exact ae_of_all _ fun ξ => by
          change (binarySpinalHistoryWeight x n (frestrictLe n ξ)).toReal * H (frestrictLe n ξ) =
            w (binarySpinalMarkSequenceIncrements ξ) * g (F (binarySpinalMarkSequenceIncrements ξ))
          rw [hfac, binarySpinalHistoryWeight_prefix]
          rfl
      _ = ∫ ξ, w ξ * g (F ξ) ∂μ := by
        rw [show μ = P.map binarySpinalMarkSequenceIncrements from binarySpinal_infinitePi_markedIncrements.symm]
        exact (integral_map measurable_binarySpinalMarkSequenceIncrements.aemeasurable
          (hw.mul (hg.comp hF)).aestronglyMeasurable).symm
      _ = _ := by
        simp_rw [w, hmain, div_mul_eq_mul_div]
        rw [integral_div]

private theorem ae_binarySpinalPositiveSequenceLaw_valid {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ξ ∂binarySpinalPositiveSequenceLaw x, ∀ n, binarySpinalValidMarkedStep (ξ n) := by
  rw [ae_all_iff]
  intro n
  let i : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have he : Measurable (fun h : BinarySpinalHistory n => h i) := measurable_pi_apply i
  have hvalid : MeasurableSet {h : BinarySpinalHistory n | binarySpinalValidMarkedStep (h i)} :=
    measurableSet_binarySpinalValidMarkedStep.preimage he
  have hrestrict : Measurable (frestrictLe n : (ℕ → BinarySpinalMarkedStep) → BinarySpinalHistory n) :=
    measurable_frestrictLe _
  let T := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
  have heval := measurePreserving_eval_infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw) n
  have hT : ∀ᵐ ξ ∂T, binarySpinalValidMarkedStep (ξ n) :=
    heval.quasiMeasurePreserving.ae ae_binarySpinalMarkedStepLaw_valid
  have hTr : ∀ᵐ h ∂T.map (frestrictLe n), binarySpinalValidMarkedStep (h i) :=
    (ae_map_iff hrestrict.aemeasurable hvalid).mpr hT
  have hPr : ∀ᵐ h ∂(binarySpinalPositiveSequenceLaw x).map (frestrictLe n),
      binarySpinalValidMarkedStep (h i) := by
    rw [binarySpinal_positive_prefix_density hx n]
    exact (withDensity_absolutelyContinuous _ _) hTr
  exact (ae_map_iff hrestrict.aemeasurable hvalid).mp hPr

private theorem ae_binarySpinalPositiveSequenceLaw_nonnegative {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ξ ∂binarySpinalPositiveSequenceLaw x, ∀ n,
      0 ≤ walkPositions x (fun j => binarySpinalMarkedIncrement (ξ j)) n := by
  rw [ae_all_iff]
  intro n
  cases n with
  | zero => simp [hx]
  | succ n =>
    have hset : MeasurableSet {p : BinarySpinalHistory n |
        0 ≤ walkPositions x (binarySpinalHistoryIncrements n p) (n + 1)} :=
      measurableSet_le measurable_const
        ((measurable_walkPositions x (n + 1)).comp (measurable_binarySpinalHistoryIncrements n))
    have hpos : ∀ᵐ p ∂(binarySpinalPositiveSequenceLaw x).map (frestrictLe n),
        0 ≤ walkPositions x (binarySpinalHistoryIncrements n p) (n + 1) := by
      rw [binarySpinal_positive_prefix_density hx n,
        ae_withDensity_iff (measurable_binarySpinalHistoryWeight x n)]
      filter_upwards with p hp
      by_contra hneg
      have hkill : ¬ ∀ k ≤ n + 1, 0 ≤ walkPositions x (binarySpinalHistoryIncrements n p) k :=
        fun h => hneg (h _ le_rfl)
      exact hp (by simp [binarySpinalHistoryWeight, binarySpinalPositivePrefixWeight, hkill])
    filter_upwards [(ae_map_iff (measurable_frestrictLe n).aemeasurable hset).mp hpos] with ξ hξ
    exact (binarySpinalHistory_walkPositions x n (n + 1) le_rfl ξ) ▸ hξ

private def binarySpinalPositiveAssembledLaw (x : ℝ) : Measure binarySpinal_CriticalMarkedField :=
  ((binarySpinalPositiveSequenceLaw x).prod (fieldLaw sharedShiftCriticalBinaryLaw)).map binarySpinalAssemble

private theorem binarySpinalPositiveAssembledLaw_probability (x : ℝ) :
    IsProbabilityMeasure (binarySpinalPositiveAssembledLaw x) := by
  let _ := binarySpinalPositiveSequenceLaw_probability x
  unfold binarySpinalPositiveAssembledLaw
  infer_instance

private theorem binarySpinalPositiveAssembledLaw_offSpine_attach (L x : ℝ) :
    (binarySpinalPositiveAssembledLaw x).map (fun m => (binarySpinal_criticalStoppedSpineData L x m,
      binarySpinal_criticalOffSpineFields L x m)) =
    ((binarySpinalPositiveAssembledLaw x).map (binarySpinal_criticalStoppedSpineData L x)).bind
      binarySpinal_criticalOffSpineAttachLaw := by
  let _ := binarySpinalPositiveSequenceLaw_probability x
  exact binarySpinal_assembled_offSpine_attach L x (binarySpinalPositiveSequenceLaw x)

private def binarySpinalFillHistory (n : ℕ) (h : BinarySpinalHistory n) (k : ℕ) : BinarySpinalMarkedStep :=
  if hk : k ∈ Finset.Iic n then h ⟨k, hk⟩ else ((0, fun _ => 0), 0)

private theorem measurable_binarySpinalFillHistory (n : ℕ) :
    Measurable (binarySpinalFillHistory n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [binarySpinalFillHistory, dite_eq_left hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n)
  · simp only [binarySpinalFillHistory, dite_eq_right hk]
    exact measurable_const

private theorem binarySpinal_outsideAssembly_congr {u : Address} {ξ η : ℕ → BinarySpinalMarkedStep}
    (hξ : binarySpinalSpineAddress (fun j => (ξ j).2) u.length = u)
    (hη : binarySpinalSpineAddress (fun j => (η j).2) u.length = u)
    (heq : ∀ k < u.length, ξ k = η k) (ω : ReproductionField) :
    binarySpinalOutsideField u (binarySpinalField ξ ω) =
      binarySpinalOutsideField u (binarySpinalField η ω) := by
  funext v
  change binarySpinalField ξ ω v.val = binarySpinalField η ω v.val
  by_cases hp : ∃ k : Fin u.length, binarySpinalAncestor u k = v.val
  · obtain ⟨k, hk⟩ := hp
    rw [← hk, binarySpinal_spinalField_ancestor ξ ω hξ k, binarySpinal_spinalField_ancestor η ω hη k,
      heq k k.isLt]
  · have hn (k : Fin u.length) : binarySpinalAncestor u k ≠ v.val := fun h => hp ⟨k, h⟩
    rw [binarySpinal_spinalField_off_ancestors ξ ω hξ v.property hn,
      binarySpinal_spinalField_off_ancestors η ω hη v.property hn]

private def binarySpinalOutsideSelectionEvent (u : Address)
    (B : Set (BinarySpinalOutside u → Reproduction)) : Set binarySpinal_CriticalMarkedField :=
  {m | binarySpinalOutsideField u m.1 ∈ B ∧ binarySpinalSpineAddress m.2 u.length = u}

private theorem measurableSet_binarySpinalOutsideSelectionEvent (u : Address)
    {B : Set (BinarySpinalOutside u → Reproduction)} (hB : MeasurableSet B) :
    MeasurableSet (binarySpinalOutsideSelectionEvent u B) :=
  ((measurable_binarySpinalOutsideField u).comp measurable_fst hB).inter
    (measurableSet_eq_fun ((measurable_binarySpinalSpineAddress u.length).comp measurable_snd)
      measurable_const)

private def binarySpinalHistoryBackground (n : ℕ) (z : (ℕ → BinarySpinalMarkedStep) × ReproductionField) :
    BinarySpinalHistory n × ReproductionField :=
  (frestrictLe n z.1, z.2)

private theorem measurable_binarySpinalHistoryBackground (n : ℕ) :
    Measurable (binarySpinalHistoryBackground n) :=
  ((measurable_frestrictLe n).comp measurable_fst).prodMk measurable_snd

private def binarySpinalHistoryAssemble (n : ℕ) (p : BinarySpinalHistory n × ReproductionField) :
    binarySpinal_CriticalMarkedField :=
  binarySpinalAssemble (binarySpinalFillHistory n p.1, p.2)

private theorem measurable_binarySpinalHistoryAssemble (n : ℕ) :
    Measurable (binarySpinalHistoryAssemble n) :=
  measurable_binarySpinalAssemble.comp (((measurable_binarySpinalFillHistory n).comp measurable_fst).prodMk
    measurable_snd)

private theorem binarySpinalOutsideSelectionEvent_prefix (u : Address) (n : ℕ)
    (hu : u.length = n + 1) (B : Set (BinarySpinalOutside u → Reproduction)) :
    binarySpinalAssemble ⁻¹' binarySpinalOutsideSelectionEvent u B =
      binarySpinalHistoryBackground n ⁻¹' (binarySpinalHistoryAssemble n ⁻¹' binarySpinalOutsideSelectionEvent u B)
      := by
  ext ⟨ξ, ω⟩
  let η := binarySpinalFillHistory n (frestrictLe n ξ)
  have hη (k : ℕ) (hk : k < u.length) : η k = ξ k := by
    have hi : k ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
    simp only [η, binarySpinalFillHistory, dite_eq_left hi, frestrictLe_apply]
  have hdir :
      binarySpinalSpineAddress (fun j => (ξ j).2) u.length = u ↔
        binarySpinalSpineAddress (fun j => (η j).2) u.length = u := by
    rw [binarySpinal_spineAddress_eq_iff, binarySpinal_spineAddress_eq_iff]
    exact forall_congr' fun k => by rw [hη k k.isLt]
  change (binarySpinalOutsideField u (binarySpinalField ξ ω) ∈ B ∧
    binarySpinalSpineAddress (fun j => (ξ j).2) u.length = u) ↔
    (binarySpinalOutsideField u (binarySpinalField η ω) ∈ B ∧
      binarySpinalSpineAddress (fun j => (η j).2) u.length = u)
  constructor
  · rintro ⟨hBξ, hξ⟩
    have hEq := binarySpinal_outsideAssembly_congr hξ (hdir.mp hξ) (fun k hk => (hη k hk).symm) ω
    exact ⟨hEq ▸ hBξ, hdir.mp hξ⟩
  · rintro ⟨hBη, hη'⟩
    have hEq := binarySpinal_outsideAssembly_congr (hdir.mpr hη') hη'
      (fun k hk => (hη k hk).symm) ω
    exact ⟨hEq.symm ▸ hBη, hdir.mpr hη'⟩

private theorem binarySpinal_positive_outsideSelection_prefixWeight {x : ℝ} (hx : 0 ≤ x)
    (u : Address) (n : ℕ) (hu : u.length = n + 1)
    (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
    binarySpinalPositiveAssembledLaw x (binarySpinalOutsideSelectionEvent u B) =
      ∫⁻ z in binarySpinalAssemble ⁻¹' binarySpinalOutsideSelectionEvent u B,
        binarySpinalPositivePrefixWeight x u.length (binarySpinalMarkSequenceIncrements z.1)
        ∂(Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
          (fieldLaw sharedShiftCriticalBinaryLaw) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let T := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
  let P := binarySpinalPositiveSequenceLaw x
  let _ := binarySpinalPositiveSequenceLaw_probability x
  let f := binarySpinalHistoryBackground n
  let C := binarySpinalHistoryAssemble n ⁻¹' binarySpinalOutsideSelectionEvent u B
  have hC : MeasurableSet C :=
    (measurableSet_binarySpinalOutsideSelectionEvent u hB).preimage (measurable_binarySpinalHistoryAssemble n)
  have hf := measurable_binarySpinalHistoryBackground n
  have hmap (S : Measure (ℕ → BinarySpinalMarkedStep)) :
      (S.prod μ).map f = (S.map (frestrictLe n)).prod μ := by
    change (S.prod μ).map (Prod.map (frestrictLe n) id) = _
    simpa only [Measure.map_id] using
      (Measure.map_prod_map S μ (measurable_frestrictLe n) measurable_id).symm
  rw [binarySpinalPositiveAssembledLaw, Measure.map_apply measurable_binarySpinalAssemble
    (measurableSet_binarySpinalOutsideSelectionEvent u hB), binarySpinalOutsideSelectionEvent_prefix u n hu B]
  change (P.prod μ) (f ⁻¹' C) =
    ∫⁻ z in f ⁻¹' C, binarySpinalPositivePrefixWeight x u.length (binarySpinalMarkSequenceIncrements z.1)
      ∂T.prod μ
  have hw : Measurable (fun h : BinarySpinalHistory n × ReproductionField =>
      binarySpinalHistoryWeight x n h.1) := (measurable_binarySpinalHistoryWeight x n).comp measurable_fst
  rw [← Measure.map_apply hf hC, hmap, binarySpinal_positive_prefix_density hx n,
    prod_withDensity_left (measurable_binarySpinalHistoryWeight x n),
    withDensity_apply _ hC, ← hmap, Measure.restrict_map hf hC,
    lintegral_map hw hf]
  apply lintegral_congr
  intro z
  rw [hu]
  exact binarySpinalHistoryWeight_prefix x n z.1

private def binarySpinalFieldRatio (x : ℝ) (u : Address) (ω : ReproductionField) : ℝ≥0∞ :=
  if SurvivesAt x ω u then
    ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (position x ω u) /
      binarySpinal_criticalPositiveWalkWeight x) else 0

private theorem measurable_binarySpinalFieldRatio (x : ℝ) (u : Address) :
    Measurable (binarySpinalFieldRatio x u) := by
  have hm : MeasurableSet {ω | SurvivesAt x ω u} := by
    rw [show {ω | SurvivesAt x ω u} = ⋂ k : Fin (u.length + 1),
      {ω | 0 ≤ position x ω (u.take k.val)} by ext ω; simp [SurvivesAt]]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le measurable_const (measurable_position x _)
  exact Measurable.ite hm (ENNReal.measurable_ofReal.comp
    ((binarySpinal_measurable_walkWeight.comp (measurable_position x u)).div measurable_const))
    measurable_const

private theorem binarySpinalFieldRatio_extendOutside (x : ℝ) (u : Address) (ω : ReproductionField) :
    binarySpinalFieldRatio x u (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) =
      binarySpinalFieldRatio x u ω := by
  have hu (k : Fin u.length) : ¬ u <+: binarySpinalAncestor u k :=
    fun h => (not_le_of_gt k.isLt) (by simpa only [binarySpinalAncestor_length] using h.length_le)
  have hp (k : ℕ) :
      position x (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) (u.take k) =
        position x ω (u.take k) := binarySpinal_path_congr_prefix_extendOutside u u ω hu k x
  unfold binarySpinalFieldRatio
  rw [(binarySpinal_path_congr_extendOutside u u ω hu).2 x]
  exact if_congr (by simp only [SurvivesAt, hp]) rfl rfl

private theorem binarySpinalFieldRatio_assemble {x : ℝ} {u : Address}
    (z : (ℕ → BinarySpinalMarkedStep) × ReproductionField)
    (hu : binarySpinalSpineAddress (fun j => (z.1 j).2) u.length = u) :
    binarySpinalFieldRatio x u (binarySpinalAssemble z).1 =
      binarySpinalPositivePrefixWeight x u.length (binarySpinalMarkSequenceIncrements z.1) := by
  have hpre (k : ℕ) (hk : k ≤ u.length) :
      position x (binarySpinalAssemble z).1 (u.take k) =
        walkPositions x (binarySpinalMarkSequenceIncrements z.1) k := by
    rw [← hu, binarySpinal_take_spineAddress _ hk]
    exact binarySpinal_position_spine x z.1 z.2 k
  have hs : SurvivesAt x (binarySpinalAssemble z).1 u ↔
      ∀ k ≤ u.length, 0 ≤ walkPositions x (binarySpinalMarkSequenceIncrements z.1) k := by
    constructor
    · intro h k hk
      rw [← hpre k hk]
      exact h ⟨k, Nat.lt_succ_of_le hk⟩
    · intro h k
      have hk := Nat.le_of_lt_succ k.isLt
      rw [hpre k hk]
      exact h k hk
  have hend := hpre u.length le_rfl
  rw [List.take_of_length_le le_rfl] at hend
  unfold binarySpinalFieldRatio binarySpinalPositivePrefixWeight
  rw [hend]
  exact if_congr hs rfl rfl

private theorem binarySpinal_tiltedLaw_outside_selected_measure (x : ℝ) (u : Address) :
    let E : Set binarySpinal_CriticalMarkedField := {m | binarySpinalSpineAddress m.2 u.length = u}
    (binarySpinalTiltedMarkedFieldLaw.restrict E).map (binarySpinalOutsideField u ∘ Prod.fst) =
      ((fieldLaw sharedShiftCriticalBinaryLaw).withDensity
        (fun ω => binarySpinal_criticalTiltedVertexWeight x u.length ω u)).map
          (binarySpinalOutsideField u) := by
  intro E
  refine Measure.ext fun B hB => ?_
  have hout := measurable_binarySpinalOutsideField u
  rw [Measure.map_apply (hout.comp measurable_fst) hB,
    Measure.restrict_apply ((hout.comp measurable_fst) hB),
    Measure.map_apply hout hB, withDensity_apply _ (hout hB)]
  exact binarySpinal_tiltedLaw_selection_outside x u B hB

private theorem binarySpinal_positive_outside_eq_lintegral {x : ℝ} (hx : 0 ≤ x) (u : Address) (n : ℕ)
    (hu : u.length = n + 1) (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
    binarySpinalPositiveAssembledLaw x (binarySpinalOutsideSelectionEvent u B) =
      ∫⁻ ω in binarySpinalOutsideField u ⁻¹' B,
        binarySpinal_criticalTiltedVertexWeight x u.length ω u * binarySpinalFieldRatio x u ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let T := (Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod μ
  let E : Set binarySpinal_CriticalMarkedField := {m | binarySpinalSpineAddress m.2 u.length = u}
  let g : binarySpinal_CriticalMarkedField → BinarySpinalOutside u → Reproduction :=
    binarySpinalOutsideField u ∘ Prod.fst
  let w := binarySpinalFieldRatio x u ∘ binarySpinalExtendOutside u
  have hg : Measurable g := (measurable_binarySpinalOutsideField u).comp measurable_fst
  have hw : Measurable w :=
    (measurable_binarySpinalFieldRatio x u).comp (measurable_binarySpinalExtendOutside u)
  let F := binarySpinalOutsideSelectionEvent u B
  have hF : MeasurableSet F := measurableSet_binarySpinalOutsideSelectionEvent u hB
  calc
    _ = ∫⁻ z in binarySpinalAssemble ⁻¹' F,
        binarySpinalPositivePrefixWeight x u.length (binarySpinalMarkSequenceIncrements z.1) ∂T :=
      binarySpinal_positive_outsideSelection_prefixWeight hx u n hu B hB
    _ = ∫⁻ z in binarySpinalAssemble ⁻¹' F, (w ∘ g) (binarySpinalAssemble z) ∂T := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_binarySpinalAssemble hF)] with z hz
      have he : binarySpinalSpineAddress (fun j => (z.1 j).2) u.length = u := hz.2
      exact (binarySpinalFieldRatio_assemble z he).symm.trans
        (binarySpinalFieldRatio_extendOutside x u (binarySpinalAssemble z).1).symm
    _ = ∫⁻ m in F, (w ∘ g) m ∂binarySpinalTiltedMarkedFieldLaw := by
      rw [binarySpinalTiltedMarkedFieldLaw, Measure.restrict_map measurable_binarySpinalAssemble hF,
        lintegral_map (hw.comp hg) measurable_binarySpinalAssemble]
    _ = ∫⁻ b in B, w b ∂(binarySpinalTiltedMarkedFieldLaw.restrict E).map g := by
      have hF' : F = g ⁻¹' B ∩ E := rfl
      rw [hF', ← Measure.restrict_restrict (hg hB), Measure.restrict_map hg hB,
        lintegral_map hw hg]
      rfl
    _ = ∫⁻ b in B, w b ∂(μ.withDensity
          (fun ω => binarySpinal_criticalTiltedVertexWeight x u.length ω u)).map
            (binarySpinalOutsideField u) := by rw [binarySpinal_tiltedLaw_outside_selected_measure x u]
    _ = _ := by
      rw [Measure.restrict_map (measurable_binarySpinalOutsideField u) hB,
        lintegral_map hw (measurable_binarySpinalOutsideField u), restrict_withDensity
          (measurable_binarySpinalOutsideField u hB)]
      have hTilt : Measurable (fun ω => binarySpinal_criticalTiltedVertexWeight x u.length ω u) := by
        unfold binarySpinal_criticalTiltedVertexWeight
        apply Measurable.ite
        · simpa using (measurableSet_present u).preimage measurable_tree
        · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul ((measurable_position x u).sub_const x)))
        · exact measurable_const
      have hW : Measurable (fun ω => w (binarySpinalOutsideField u ω)) :=
        hw.comp (measurable_binarySpinalOutsideField u)
      rw [lintegral_withDensity_eq_lintegral_mul _ hTilt hW]
      exact lintegral_congr fun ω => congrArg (_ * ·) (binarySpinalFieldRatio_extendOutside x u ω)

private theorem binarySpinal_startWeight_eq_walk_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    binarySpinal_criticalHighBarrierStartWeight x =
      binarySpinal_criticalPositiveWalkWeight x * Real.exp (binarySpinal_criticalBinaryTilt * x) := by
  simp [binarySpinal_criticalHighBarrierStartWeight, hx, binarySpinal_criticalPositiveWalkWeight,
    binarySpinal_criticalBinaryStepLaw, binarySpinal_criticalBinaryTilt]

private theorem binarySpinal_tilt_mass_mul_FieldRatio {x : ℝ} (hx : 0 ≤ x)
    (u : Address) (ω : ReproductionField) :
    binarySpinal_criticalTiltedVertexWeight x u.length ω u * binarySpinalFieldRatio x u ω =
      (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
        ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) := by
  by_cases hp : Present (tree ω) u
  · by_cases hs : SurvivesAt x ω u
    · have hy : 0 ≤ position x ω u := by
        have h := hs ⟨u.length, Nat.lt_succ_self _⟩
        simpa only [List.take_of_length_le le_rfl] using h
      have hRx := binarySpinal_walkWeight_pos hx
      have hRy := binarySpinal_walkWeight_pos hy
      simp only [binarySpinal_criticalTiltedVertexWeight, binarySpinal_criticalPositiveVertexWeight,
        binarySpinalFieldRatio, hp, hs, eq_self, and_self, ite_true,
        binarySpinal_startWeight_eq_walk_mul_exp hx, binarySpinal_startWeight_eq_walk_mul_exp hy]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_inv_of_pos (mul_pos hRx (Real.exp_pos _)),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hRx.le (Real.exp_nonneg _))),
        mul_sub, Real.exp_sub]
      congr 1
      field_simp [hRx.ne', (Real.exp_pos _).ne']
    · simp [binarySpinalFieldRatio, binarySpinal_criticalPositiveVertexWeight, hs]
  · simp [binarySpinal_criticalTiltedVertexWeight, binarySpinal_criticalPositiveVertexWeight, hp]

private theorem binarySpinal_positive_selection_outside {x : ℝ} (hx : 0 ≤ x) (u : Address)
    (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
    binarySpinalPositiveAssembledLaw x (binarySpinalOutsideSelectionEvent u B) =
      ∫⁻ ω in binarySpinalOutsideField u ⁻¹' B,
        (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
          ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u)
      ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  cases u with
  | nil =>
    let _ := binarySpinalPositiveAssembledLaw_probability x
    let b : BinarySpinalOutside ([] : Address) → Reproduction :=
      binarySpinalOutsideField [] binarySpinal_criticalEmptyField
    have hb (ω : ReproductionField) : binarySpinalOutsideField [] ω = b := by
      funext v
      exact (v.property List.nil_prefix).elim
    have hW :
        (fun ω : ReproductionField =>
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
            ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω [])) = 1 := by
      funext ω
      have hp := (ENNReal.ofReal_pos.2 (binarySpinal_startWeight_pos hx)).ne'
      simp [binarySpinal_criticalPositiveVertexWeight, hx, ENNReal.inv_mul_cancel, hp]
    rw [hW]
    by_cases h : b ∈ B
    · have hpre : binarySpinalOutsideField ([] : Address) ⁻¹' B = Set.univ := by
        ext ω
        change binarySpinalOutsideField [] ω ∈ B ↔ True
        simpa only [hb] using iff_true_intro h
      rw [hpre]
      simp [binarySpinalOutsideSelectionEvent, hb, h, binarySpinalSpineAddress, Pi.one_def]
    · have hpre : binarySpinalOutsideField ([] : Address) ⁻¹' B = ∅ := by
        ext ω
        change binarySpinalOutsideField [] ω ∈ B ↔ False
        simpa only [hb] using iff_false_intro h
      rw [hpre]
      simp [binarySpinalOutsideSelectionEvent, hb, h, binarySpinalSpineAddress]
  | cons j u =>
    rw [binarySpinal_positive_outside_eq_lintegral hx (j :: u) u.length (List.length_cons) B hB]
    exact lintegral_congr fun ω => binarySpinal_tilt_mass_mul_FieldRatio hx (j :: u) ω

private theorem binarySpinal_positive_generation_selection {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A) :
    binarySpinalPositiveAssembledLaw x {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
        (if u.length = n then ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) else 0)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  by_cases hu : u.length = n
  · subst n
    obtain ⟨B, hB, rfl⟩ := hA
    let g := binarySpinal_criticalGenerationRestriction u.length ∘ binarySpinalExtendOutside u
    have hg : Measurable g := (binarySpinal_measurable_criticalGenerationRestriction u.length).comp
      (measurable_binarySpinalExtendOutside u)
    have hpre : binarySpinalOutsideField u ⁻¹' (g ⁻¹' B) =
        binarySpinal_criticalGenerationRestriction u.length ⁻¹' B := by
      ext ω
      change binarySpinal_criticalGenerationRestriction u.length
        (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) ∈ B ↔ _
      rw [binarySpinal_generationRestriction_extendOutside]
      rfl
    have h := binarySpinal_positive_selection_outside hx u (g ⁻¹' B) (hg hB)
    simp only [binarySpinalOutsideSelectionEvent, ← Set.mem_preimage (f := binarySpinalOutsideField u),
      hpre] at h
    simpa only [ite_true] using h
  · have hset : {m : binarySpinal_CriticalMarkedField |
        m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hm⟩
      exact hu (hm ▸ binarySpinal_length_spineAddress m.2 n)
    simp [hset, hu]

end BGW.BranchingRandomWalk
