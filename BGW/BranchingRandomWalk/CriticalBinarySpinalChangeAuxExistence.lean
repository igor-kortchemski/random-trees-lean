/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxAttach

/-!
# Private existence calculations for critical binary spinal changes

This module isolates finite-generation calculations for the assembled marked-litter law.
-/

@[expose] public section

noncomputable section

open scoped Classical

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalExistenceAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalExistenceAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem binarySpinal_tiltedLaw_selection_zero (x : ℝ) (u : Address)
    (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace 0] A) :
    binarySpinalTiltedMarkedFieldLaw {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 0 = u} =
      ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight x 0 ω u
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  rcases hA with ⟨B, hB, rfl⟩
  let _ : IsProbabilityMeasure binarySpinalTiltedMarkedFieldLaw :=
    binarySpinalTiltedMarkedFieldLaw_probability
  by_cases hmem : (fun _ => Sum.inr () :
      Address → binarySpinal_CriticalObservedReproduction) ∈ B
  · have hset : binarySpinal_criticalGenerationRestriction 0 ⁻¹' B = Set.univ := by
      ext ω
      have hobs : binarySpinal_criticalGenerationRestriction 0 ω = fun _ => Sum.inr () := by
        funext v
        simp [binarySpinal_criticalGenerationRestriction]
      change binarySpinal_criticalGenerationRestriction 0 ω ∈ B ↔ ω ∈ Set.univ
      simp [hobs, hmem]
    rw [hset]
    by_cases hu : u = []
    · subst u
      simp [binarySpinalSpineAddress, binarySpinal_criticalTiltedVertexWeight]
    · have hlen : u.length ≠ 0 := by simpa using hu
      simp [binarySpinalSpineAddress, binarySpinal_criticalTiltedVertexWeight, hu, hlen]
  · have hset : binarySpinal_criticalGenerationRestriction 0 ⁻¹' B =
        (∅ : Set ReproductionField) := by
      ext ω
      have hobs : binarySpinal_criticalGenerationRestriction 0 ω = fun _ => Sum.inr () := by
        funext v
        simp [binarySpinal_criticalGenerationRestriction]
      change binarySpinal_criticalGenerationRestriction 0 ω ∈ B ↔
        ω ∈ (∅ : Set ReproductionField)
      simp [hobs, hmem]
    rw [hset]
    simp

private theorem binarySpinal_tiltedLaw_generation_density (x : ℝ) (n : ℕ) :
    let hle := (binarySpinal_measurable_criticalGenerationRestriction n).comap_le
    (binarySpinalTiltedMarkedFieldLaw.map Prod.fst).trim hle =
      ((fieldLaw sharedShiftCriticalBinaryLaw).trim hle).withDensity
        (binarySpinal_criticalTiltedGenerationDensity x n) := by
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
  have hW (u : Address) :
      Measurable (fun ω => binarySpinal_criticalTiltedVertexWeight x n ω u) := by
    unfold binarySpinal_criticalTiltedVertexWeight
    apply Measurable.ite
    · by_cases hu : u.length = n
      · simpa [hu] using (measurableSet_present u).preimage measurable_tree
      · simp [hu]
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_position x u).sub_const x)))
    · exact measurable_const
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (binarySpinal_measurable_criticalTiltedGenerationDensity x n) hA]
  unfold binarySpinal_criticalTiltedGenerationDensity
  rw [lintegral_tsum (fun u => (hW u).aemeasurable)]
  exact tsum_congr fun u => binarySpinal_tiltedLaw_generation_selection x n u A hA

private theorem binarySpinal_exists_tilted_marked (x : ℝ) :
    ∃ Q : Measure binarySpinal_CriticalMarkedField, IsProbabilityMeasure Q ∧
      (∀ᵐ m ∂Q, ∀ n : ℕ, Present (tree m.1) (binarySpinal_criticalSpineAddress m.2 n)) ∧
      (∀ n : ℕ,
        let hle := (binarySpinal_measurable_criticalGenerationRestriction n).comap_le
        (Q.map Prod.fst).trim hle =
          ((fieldLaw sharedShiftCriticalBinaryLaw).trim hle).withDensity
          (binarySpinal_criticalTiltedGenerationDensity x n)) ∧
      (∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
        Q {m | m.1 ∈ A ∧ binarySpinal_criticalSpineAddress m.2 n = u} =
          ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight x n ω u
            ∂fieldLaw sharedShiftCriticalBinaryLaw) ∧
      (∀ L : ℝ, x ≤ L → ∀ᵐ m ∂Q, ∃ n : ℕ,
        L < binarySpinal_criticalMarkedPosition x m n) ∧
      ∀ L : ℝ, x ≤ L →
        Q.map (fun m => (binarySpinal_criticalStoppedSpineData L x m,
          binarySpinal_criticalOffSpineFields L x m)) =
            (Q.map (binarySpinal_criticalStoppedSpineData L x)).bind
              binarySpinal_criticalOffSpineAttachLaw := by
  refine ⟨binarySpinalTiltedMarkedFieldLaw, binarySpinalTiltedMarkedFieldLaw_probability, ?_,
    binarySpinal_tiltedLaw_generation_density x, ?_, ?_, ?_⟩
  · simpa only [← binarySpinalSpineAddress_eq_criticalSpineAddress] using ae_binarySpinalTiltedMarkedFieldLaw_ray
  · intro n u A hA
    simpa only [← binarySpinalSpineAddress_eq_criticalSpineAddress] using binarySpinal_tiltedLaw_generation_selection x n u A hA
  · intro L _
    simpa only [binarySpinal_criticalMarkedPosition, ← binarySpinalSpineAddress_eq_criticalSpineAddress] using
      ae_binarySpinalTiltedMarkedFieldLaw_crossing x L
  · intro L _
    let _ : IsProbabilityMeasure binarySpinalMarkedStepLaw := binarySpinalMarkedStepLaw_probability
    exact binarySpinal_assembled_offSpine_attach L x (Measure.infinitePi fun _ : ℕ => binarySpinalMarkedStepLaw)

private def binarySpinalStrictMarkSequenceIncrements (ξ : ℕ → BinarySpinalMarkedStep) (n : ℕ) : ℝ :=
  -binarySpinalMarkedIncrement (ξ n)

private theorem measurable_binarySpinalStrictMarkSequenceIncrements :
    Measurable binarySpinalStrictMarkSequenceIncrements :=
  Measurable.of_eval fun n => (measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply n)).neg

private def binarySpinalStrictAssembledLaw (hnorm : BinarySpinalStrictNormalization) (x : ℝ) :
    Measure binarySpinal_CriticalMarkedField :=
  ((binarySpinalStrictSequenceLaw hnorm x).prod (fieldLaw sharedShiftCriticalBinaryLaw)).map binarySpinalAssemble

private theorem binarySpinalStrictAssembledLaw_probability (hnorm : BinarySpinalStrictNormalization) (x : ℝ) :
    IsProbabilityMeasure (binarySpinalStrictAssembledLaw hnorm x) := by
  let _ := binarySpinalStrictSequenceLaw_probability hnorm x
  unfold binarySpinalStrictAssembledLaw
  infer_instance

private def binarySpinalStrictFillHistory (n : ℕ) (h : BinarySpinalStrictHistory n) (k : ℕ) :
    BinarySpinalMarkedStep :=
  if hk : k ∈ Finset.Iic n then h ⟨k, hk⟩ else ((0, fun _ => 0), 0)

private theorem measurable_binarySpinalStrictFillHistory (n : ℕ) :
    Measurable (binarySpinalStrictFillHistory n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [binarySpinalStrictFillHistory, dite_eq_left hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n)
  · simp only [binarySpinalStrictFillHistory, dite_eq_right hk]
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

private def binarySpinalStrictOutsideSelectionEvent (u : Address)
    (B : Set (BinarySpinalOutside u → Reproduction)) : Set binarySpinal_CriticalMarkedField :=
  {m | binarySpinalOutsideField u m.1 ∈ B ∧ binarySpinalSpineAddress m.2 u.length = u}

private theorem measurableSet_binarySpinalStrictOutsideSelectionEvent (u : Address)
    {B : Set (BinarySpinalOutside u → Reproduction)} (hB : MeasurableSet B) :
    MeasurableSet (binarySpinalStrictOutsideSelectionEvent u B) :=
  ((measurable_binarySpinalOutsideField u).comp measurable_fst hB).inter
    (measurableSet_eq_fun ((measurable_binarySpinalSpineAddress u.length).comp measurable_snd)
      measurable_const)

private def binarySpinalStrictHistoryBackground (n : ℕ)
    (z : (ℕ → BinarySpinalMarkedStep) × ReproductionField) :
    BinarySpinalStrictHistory n × ReproductionField :=
  (frestrictLe n z.1, z.2)

private theorem measurable_binarySpinalStrictHistoryBackground (n : ℕ) :
    Measurable (binarySpinalStrictHistoryBackground n) :=
  ((measurable_frestrictLe n).comp measurable_fst).prodMk measurable_snd

private def binarySpinalStrictHistoryAssemble (n : ℕ) (p : BinarySpinalStrictHistory n × ReproductionField) :
    binarySpinal_CriticalMarkedField :=
  binarySpinalAssemble (binarySpinalStrictFillHistory n p.1, p.2)

private theorem measurable_binarySpinalStrictHistoryAssemble (n : ℕ) :
    Measurable (binarySpinalStrictHistoryAssemble n) :=
  measurable_binarySpinalAssemble.comp (((measurable_binarySpinalStrictFillHistory n).comp measurable_fst).prodMk
    measurable_snd)

private theorem binarySpinalStrictOutsideSelectionEvent_prefix (u : Address) (n : ℕ)
    (hu : u.length = n + 1) (B : Set (BinarySpinalOutside u → Reproduction)) :
    binarySpinalAssemble ⁻¹' binarySpinalStrictOutsideSelectionEvent u B =
      binarySpinalStrictHistoryBackground n ⁻¹'
        (binarySpinalStrictHistoryAssemble n ⁻¹' binarySpinalStrictOutsideSelectionEvent u B) := by
  ext ⟨ξ, ω⟩
  let η := binarySpinalStrictFillHistory n (frestrictLe n ξ)
  have hη (k : ℕ) (hk : k < u.length) : η k = ξ k := by
    have hi : k ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
    simp only [η, binarySpinalStrictFillHistory, dite_eq_left hi, frestrictLe_apply]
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

private theorem binarySpinalStrict_outsideSelection_prefixWeight {x : ℝ} (hx : 0 < x)
    (hnorm : BinarySpinalStrictNormalization) (u : Address) (n : ℕ) (hu : u.length = n + 1)
    (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
    binarySpinalStrictAssembledLaw hnorm x (binarySpinalStrictOutsideSelectionEvent u B) =
      ∫⁻ z in binarySpinalAssemble ⁻¹' binarySpinalStrictOutsideSelectionEvent u B,
        binarySpinalStrictPrefixWeight x u.length (binarySpinalStrictMarkSequenceIncrements z.1)
        ∂(Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
          (fieldLaw sharedShiftCriticalBinaryLaw) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let T := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
  let P := binarySpinalStrictSequenceLaw hnorm x
  let _ := binarySpinalStrictSequenceLaw_probability hnorm x
  let f := binarySpinalStrictHistoryBackground n
  let C := binarySpinalStrictHistoryAssemble n ⁻¹' binarySpinalStrictOutsideSelectionEvent u B
  have hC : MeasurableSet C := (measurableSet_binarySpinalStrictOutsideSelectionEvent u hB).preimage
    (measurable_binarySpinalStrictHistoryAssemble n)
  have hf := measurable_binarySpinalStrictHistoryBackground n
  have hmap (S : Measure (ℕ → BinarySpinalMarkedStep)) :
      (S.prod μ).map f = (S.map (frestrictLe n)).prod μ := by
    change (S.prod μ).map (Prod.map (frestrictLe n) id) = _
    simpa only [Measure.map_id] using
      (Measure.map_prod_map S μ (measurable_frestrictLe n) measurable_id).symm
  unfold binarySpinalStrictAssembledLaw
  rw [Measure.map_apply measurable_binarySpinalAssemble
    (measurableSet_binarySpinalStrictOutsideSelectionEvent u hB),
    binarySpinalStrictOutsideSelectionEvent_prefix u n hu B]
  change (P.prod μ) (f ⁻¹' C) =
    ∫⁻ z in f ⁻¹' C, binarySpinalStrictPrefixWeight x u.length
      (binarySpinalStrictMarkSequenceIncrements z.1) ∂T.prod μ
  have hw : Measurable (fun h : BinarySpinalStrictHistory n × ReproductionField =>
      binarySpinalStrictHistoryWeight x n h.1) :=
    (measurable_binarySpinalStrictHistoryWeight x n).comp measurable_fst
  rw [← Measure.map_apply hf hC, hmap, binarySpinalStrict_prefix_density hx hnorm n,
    prod_withDensity_left (measurable_binarySpinalStrictHistoryWeight x n),
    withDensity_apply _ hC, ← hmap, Measure.restrict_map hf hC,
    lintegral_map hw hf]
  apply lintegral_congr
  intro z
  rw [hu]
  exact binarySpinalStrictHistoryWeight_prefix x n z.1

private def binarySpinalStrictFieldRatio (a : ℝ) (u : Address) (ω : ReproductionField) : ℝ≥0∞ :=
  if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
    ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (a - position 0 ω u) /
      binarySpinal_criticalPositiveWalkWeight a) else 0

private theorem measurable_binarySpinalStrictFieldRatio (a : ℝ) (u : Address) :
    Measurable (binarySpinalStrictFieldRatio a u) := by
  have hm : MeasurableSet {ω | ∀ k ≤ u.length, position 0 ω (u.take k) < a} := by
    have heq : {ω | ∀ k ≤ u.length, position 0 ω (u.take k) < a} =
        ⋂ k : Fin (u.length + 1), {ω | position 0 ω (u.take k.val) < a} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i
        exact h i.val (Nat.le_of_lt_succ i.isLt)
      · intro h k hk
        exact h ⟨k, Nat.lt_succ_of_le hk⟩
    rw [heq]
    exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_position 0 _) measurable_const
  exact Measurable.ite hm (ENNReal.measurable_ofReal.comp
    ((binarySpinal_measurable_walkWeight.comp
      (measurable_const.sub (measurable_position 0 u))).div measurable_const)) measurable_const

private theorem binarySpinalStrict_path_congr {ω η : ReproductionField} (v : Address)
    (heq : ∀ k : Fin v.length, ω (binarySpinalAncestor v k) = η (binarySpinalAncestor v k)) :
    (Present (tree ω) v ↔ Present (tree η) v) ∧ ∀ x, position x ω v = position x η v := by
  induction v generalizing ω η with
  | nil => simp
  | cons j v ih =>
    have hr : ω [] = η [] := heq ⟨0, by simp⟩
    have htail := ih (ω := subfield ω j) (η := subfield η j)
      (fun k => heq k.succ)
    constructor
    · simp only [present_cons, degree_tree, hr]
      by_cases hj : 1 ≤ j ∧ j ≤ (η []).1
      · have hj' : 1 ≤ j ∧ j ≤ (ω []).1 := hr ▸ hj
        rw [child_tree_eq _ hj, child_tree_eq _ hj']
        exact and_congr_right fun _ => and_congr_right fun _ => htail.1
      · tauto
    · intro x
      simp only [position_cons, hr]
      exact htail.2 _

private theorem binarySpinalStrict_path_congr_extendOutside (u v : Address) (ω : ReproductionField)
    (hv : ∀ k : Fin v.length, ¬ u <+: binarySpinalAncestor v k) :
    let η := binarySpinalExtendOutside u (binarySpinalOutsideField u ω)
    (Present (tree η) v ↔ Present (tree ω) v) ∧ ∀ x, position x η v = position x ω v := by
  apply binarySpinalStrict_path_congr
  intro k
  simp [binarySpinalExtendOutside, binarySpinalOutsideField, hv k]

private theorem binarySpinalStrict_path_congr_prefix_extendOutside (u v : Address) (ω : ReproductionField)
    (hv : ∀ k : Fin v.length, ¬ u <+: binarySpinalAncestor v k) (j : ℕ) :
    let η := binarySpinalExtendOutside u (binarySpinalOutsideField u ω)
    ∀ x, position x η (v.take j) = position x ω (v.take j) := by
  apply (binarySpinalStrict_path_congr_extendOutside u _ ω ?_).2
  intro k
  have hk : k.val < v.length := k.isLt.trans_le (by
    rw [List.length_take]
    exact Nat.min_le_right _ _)
  have hkj : k.val ≤ j := by
    exact k.isLt.le.trans (List.length_take_le j v)
  simpa only [binarySpinalAncestor, List.take_take, Nat.min_eq_left hkj] using hv ⟨k.val, hk⟩

private theorem binarySpinalStrictFieldRatio_extendOutside (a : ℝ) (u : Address)
    (ω : ReproductionField) :
    binarySpinalStrictFieldRatio a u (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) =
      binarySpinalStrictFieldRatio a u ω := by
  have hu (k : Fin u.length) : ¬ u <+: binarySpinalAncestor u k :=
    fun h => (not_le_of_gt k.isLt) (by simpa only [binarySpinalAncestor_length] using h.length_le)
  have hp (k : ℕ) :
      position 0 (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) (u.take k) =
        position 0 ω (u.take k) := binarySpinalStrict_path_congr_prefix_extendOutside u u ω hu k 0
  unfold binarySpinalStrictFieldRatio
  rw [(binarySpinalStrict_path_congr_extendOutside u u ω hu).2 0]
  exact if_congr (by simp only [hp]) rfl rfl

private theorem binarySpinalStrict_walkPositions_neg (a : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions a (fun k => -ξ k) n = a - walkPositions 0 ξ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [walkPositions_succ, walkPositions_succ, ih]; ring

private theorem binarySpinalStrictFieldRatio_assemble {a : ℝ} {u : Address}
    (z : (ℕ → BinarySpinalMarkedStep) × ReproductionField)
    (hu : binarySpinalSpineAddress (fun j => (z.1 j).2) u.length = u) :
    binarySpinalStrictFieldRatio a u (binarySpinalAssemble z).1 =
      binarySpinalStrictPrefixWeight a u.length (binarySpinalStrictMarkSequenceIncrements z.1) := by
  have hpre (k : ℕ) (hk : k ≤ u.length) :
      a - position 0 (binarySpinalAssemble z).1 (u.take k) =
        walkPositions a (binarySpinalStrictMarkSequenceIncrements z.1) k := by
    change a - position 0 (binarySpinalField z.1 z.2) (u.take k) =
      walkPositions a (fun j => -binarySpinalMarkedIncrement (z.1 j)) k
    rw [← hu, binarySpinal_take_spineAddress _ hk, binarySpinalStrict_walkPositions_neg,
      binarySpinal_position_spine]
  have hs : (∀ k ≤ u.length, position 0 (binarySpinalAssemble z).1 (u.take k) < a) ↔
      ∀ k ≤ u.length, 0 < walkPositions a (binarySpinalStrictMarkSequenceIncrements z.1) k := by
    constructor <;> intro h k hk
    · have hp := hpre k hk
      rw [← hp]
      exact sub_pos.mpr (h k hk)
    · have hp := hpre k hk
      exact sub_pos.mp (hp ▸ h k hk)
  have hend := hpre u.length le_rfl
  rw [List.take_of_length_le le_rfl] at hend
  unfold binarySpinalStrictFieldRatio binarySpinalStrictPrefixWeight
  rw [← hend]
  exact if_congr hs rfl rfl

private theorem binarySpinalStrict_tiltedLaw_outside_selected_measure (u : Address) :
    let E : Set binarySpinal_CriticalMarkedField := {m | binarySpinalSpineAddress m.2 u.length = u}
    (binarySpinalTiltedMarkedFieldLaw.restrict E).map (binarySpinalOutsideField u ∘ Prod.fst) =
      ((fieldLaw sharedShiftCriticalBinaryLaw).withDensity
        (fun ω => binarySpinal_criticalTiltedVertexWeight 0 u.length ω u)).map
          (binarySpinalOutsideField u) := by
  intro E
  refine Measure.ext fun B hB => ?_
  have hout := measurable_binarySpinalOutsideField u
  rw [Measure.map_apply (hout.comp measurable_fst) hB,
    Measure.restrict_apply ((hout.comp measurable_fst) hB),
    Measure.map_apply hout hB, withDensity_apply _ (hout hB)]
  exact binarySpinal_tiltedLaw_selection_outside 0 u B hB

private theorem binarySpinalStrict_outside_eq_lintegral {x : ℝ} (hx : 0 < x)
    (hnorm : BinarySpinalStrictNormalization) (u : Address) (n : ℕ)
    (hu : u.length = n + 1) (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
    binarySpinalStrictAssembledLaw hnorm x (binarySpinalStrictOutsideSelectionEvent u B) =
      ∫⁻ ω in binarySpinalOutsideField u ⁻¹' B,
        binarySpinal_criticalTiltedVertexWeight 0 u.length ω u * binarySpinalStrictFieldRatio x u ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let T := (Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod μ
  let E : Set binarySpinal_CriticalMarkedField := {m | binarySpinalSpineAddress m.2 u.length = u}
  let g : binarySpinal_CriticalMarkedField → BinarySpinalOutside u → Reproduction :=
    binarySpinalOutsideField u ∘ Prod.fst
  let w := binarySpinalStrictFieldRatio x u ∘ binarySpinalExtendOutside u
  have hg : Measurable g := (measurable_binarySpinalOutsideField u).comp measurable_fst
  have hw : Measurable w :=
    (measurable_binarySpinalStrictFieldRatio x u).comp (measurable_binarySpinalExtendOutside u)
  let F := binarySpinalStrictOutsideSelectionEvent u B
  have hF : MeasurableSet F := measurableSet_binarySpinalStrictOutsideSelectionEvent u hB
  calc
    _ = ∫⁻ z in binarySpinalAssemble ⁻¹' F,
        binarySpinalStrictPrefixWeight x u.length (binarySpinalStrictMarkSequenceIncrements z.1) ∂T :=
      binarySpinalStrict_outsideSelection_prefixWeight hx hnorm u n hu B hB
    _ = ∫⁻ z in binarySpinalAssemble ⁻¹' F, (w ∘ g) (binarySpinalAssemble z) ∂T := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_binarySpinalAssemble hF)] with z hz
      have he : binarySpinalSpineAddress (fun j => (z.1 j).2) u.length = u := hz.2
      exact (binarySpinalStrictFieldRatio_assemble z he).symm.trans
        (binarySpinalStrictFieldRatio_extendOutside x u (binarySpinalAssemble z).1).symm
    _ = ∫⁻ m in F, (w ∘ g) m ∂binarySpinalTiltedMarkedFieldLaw := by
      rw [binarySpinalTiltedMarkedFieldLaw, Measure.restrict_map measurable_binarySpinalAssemble hF,
        lintegral_map (hw.comp hg) measurable_binarySpinalAssemble]
    _ = ∫⁻ b in B, w b ∂(binarySpinalTiltedMarkedFieldLaw.restrict E).map g := by
      have hF' : F = g ⁻¹' B ∩ E := rfl
      rw [hF', ← Measure.restrict_restrict (hg hB), Measure.restrict_map hg hB,
        lintegral_map hw hg]
      rfl
    _ = ∫⁻ b in B, w b ∂(μ.withDensity
          (fun ω => binarySpinal_criticalTiltedVertexWeight 0 u.length ω u)).map
            (binarySpinalOutsideField u) := by rw [binarySpinalStrict_tiltedLaw_outside_selected_measure u]
    _ = _ := by
      rw [Measure.restrict_map (measurable_binarySpinalOutsideField u) hB,
        lintegral_map hw (measurable_binarySpinalOutsideField u), restrict_withDensity
          (measurable_binarySpinalOutsideField u hB)]
      have hTilt : Measurable (fun ω => binarySpinal_criticalTiltedVertexWeight 0 u.length ω u) := by
        unfold binarySpinal_criticalTiltedVertexWeight
        apply Measurable.ite
        · simpa using (measurableSet_present u).preimage measurable_tree
        · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul ((measurable_position 0 u).sub_const 0)))
        · exact measurable_const
      have hW : Measurable (fun ω => w (binarySpinalOutsideField u ω)) :=
        hw.comp (measurable_binarySpinalOutsideField u)
      rw [lintegral_withDensity_eq_lintegral_mul _ hTilt hW]
      exact lintegral_congr fun ω => congrArg (_ * ·) (binarySpinalStrictFieldRatio_extendOutside x u ω)

private theorem binarySpinalStrict_selection_outside {a : ℝ} (ha : 0 < a)
    (hnorm : BinarySpinalStrictNormalization) (u : Address)
    (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
    binarySpinalStrictAssembledLaw hnorm a (binarySpinalStrictOutsideSelectionEvent u B) =
      ∫⁻ ω in binarySpinalOutsideField u ⁻¹' B,
        binarySpinal_criticalTiltedVertexWeight 0 u.length ω u * binarySpinalStrictFieldRatio a u ω
      ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  cases u with
  | nil =>
    change binarySpinalStrictAssembledLaw hnorm a (binarySpinalStrictOutsideSelectionEvent [] B) =
      ∫⁻ ω in binarySpinalOutsideField [] ⁻¹' B, binarySpinal_criticalTiltedVertexWeight 0 0 ω [] *
        binarySpinalStrictFieldRatio a [] ω ∂fieldLaw sharedShiftCriticalBinaryLaw
    let _ := binarySpinalStrictAssembledLaw_probability hnorm a
    let b : BinarySpinalOutside ([] : Address) → Reproduction :=
      binarySpinalOutsideField [] binarySpinal_criticalEmptyField
    have hb (ω : ReproductionField) : binarySpinalOutsideField [] ω = b := by
      funext v
      exact (v.property List.nil_prefix).elim
    have hW : (fun ω : ReproductionField => binarySpinal_criticalTiltedVertexWeight 0 0 ω [] *
        binarySpinalStrictFieldRatio a [] ω) = 1 := by
      funext ω
      have hR := binarySpinal_walkWeight_pos ha.le
      simp [binarySpinal_criticalTiltedVertexWeight, binarySpinalStrictFieldRatio, ha, hR.ne']
    rw [hW]
    by_cases h : b ∈ B
    · have hpre : binarySpinalOutsideField ([] : Address) ⁻¹' B = Set.univ := by
        ext ω
        change binarySpinalOutsideField [] ω ∈ B ↔ True
        simpa only [hb] using iff_true_intro h
      rw [hpre]
      simp [binarySpinalStrictOutsideSelectionEvent, hb, h, binarySpinalSpineAddress, Pi.one_def]
    · have hpre : binarySpinalOutsideField ([] : Address) ⁻¹' B = ∅ := by
        ext ω
        change binarySpinalOutsideField [] ω ∈ B ↔ False
        simpa only [hb] using iff_false_intro h
      rw [hpre]
      simp [binarySpinalStrictOutsideSelectionEvent, hb, h, binarySpinalSpineAddress]
  | cons j u =>
    exact binarySpinalStrict_outside_eq_lintegral ha hnorm (j :: u) u.length List.length_cons B hB

private theorem binarySpinalStrict_generation_selection {a : ℝ} (ha : 0 < a)
    (hnorm : BinarySpinalStrictNormalization) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A) :
    binarySpinalStrictAssembledLaw hnorm a {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight 0 n ω u *
        (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
          ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (a - position 0 ω u) /
            binarySpinal_criticalPositiveWalkWeight a) else 0)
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
    have h := binarySpinalStrict_selection_outside ha hnorm u (g ⁻¹' B) (hg hB)
    simp only [binarySpinalStrictOutsideSelectionEvent, ← Set.mem_preimage (f := binarySpinalOutsideField u),
      hpre] at h
    simpa only [binarySpinal_criticalTiltedVertexWeight, binarySpinalStrictFieldRatio] using h
  · have hset : {m : binarySpinal_CriticalMarkedField |
        m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hm⟩
      exact hu (hm ▸ binarySpinal_length_spineAddress m.2 n)
    simp [hset, hu, binarySpinal_criticalTiltedVertexWeight]

private theorem binarySpinalStrict_addr (a : (ℕ → ℕ) → ℕ → Address)
    (h0 : ∀ spine, a spine 0 = []) (hs : ∀ spine n, a spine (n + 1) = a spine n ++ [spine n]) :
    ∀ spine n, a spine n = binarySpinalSpineAddress spine n :=
  binarySpinal_spineAddress_eq_of_recursion a h0 hs

private theorem binarySpinal_exists_strictUpper_marked (a : ℝ) (ha : 0 < a)
    (hnorm : BinarySpinalStrictNormalization)
    (addr : (ℕ → ℕ) → ℕ → Address)
    (haddr : ∀ spine n, addr spine n = binarySpinalSpineAddress spine n)
    (gen : ℕ → MeasurableSpace ReproductionField)
    (hgen : gen = binarySpinal_criticalGenerationMeasurableSpace)
    (tilt : ℝ → ℕ → ReproductionField → Address → ℝ≥0∞)
    (htilt : tilt = binarySpinal_criticalTiltedVertexWeight) :
    let R : ℝ → ℝ := fun x => 1 + (1 + sharedShiftCriticalRate 2) / 2 * x
    ∃ Q : Measure binarySpinal_CriticalMarkedField, IsProbabilityMeasure Q ∧
      ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[gen n] A →
        Q {m | m.1 ∈ A ∧ addr m.2 n = u} =
          ∫⁻ ω in A, tilt 0 n ω u *
            (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
              ENNReal.ofReal (R (a - position 0 ω u) / R a)
            else 0) ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let R : ℝ → ℝ := fun x => 1 + (1 + sharedShiftCriticalRate 2) / 2 * x
  refine ⟨binarySpinalStrictAssembledLaw hnorm a, binarySpinalStrictAssembledLaw_probability hnorm a, ?_⟩
  intro n u A hA
  have hR (x : ℝ) (hx : 0 < x) : 1 + (1 + sharedShiftCriticalRate 2) / 2 * x =
      binarySpinal_criticalPositiveWalkWeight x := by
    rw [show binarySpinal_criticalPositiveWalkWeight x = binarySpinalPositiveWalkWeight x from rfl,
      binarySpinalPositiveWalkWeight_eq hx.le]
    ring
  rw [hgen] at hA
  simp only [haddr]
  rw [htilt, binarySpinalStrict_generation_selection ha hnorm n u A hA]
  apply lintegral_congr
  intro ω
  split_ifs with hs
  · have hgap : 0 < a - position 0 ω u := sub_pos.mpr (by
      simpa only [List.take_of_length_le le_rfl] using hs u.length le_rfl)
    rw [hR _ hgap, hR _ ha]
  · rfl

end BGW.BranchingRandomWalk
