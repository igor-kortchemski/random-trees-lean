/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxObservation

/-!
# First-exit selection for the assembled tilted field

A first upper exit hides the complete subtree at its address. Selection there reduces to
fixed-address selection on the coordinates outside that subtree.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite BGW.Probability

private local instance binarySpinalExitSelectionAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalExitSelectionAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem binarySpinal_path_congr {ω η : ReproductionField} (v : Address)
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

private theorem binarySpinal_path_congr_extendOutside (u v : Address) (ω : ReproductionField)
    (hv : ∀ k : Fin v.length, ¬ u <+: binarySpinalAncestor v k) :
    let η := binarySpinalExtendOutside u (binarySpinalOutsideField u ω)
    (Present (tree η) v ↔ Present (tree ω) v) ∧ ∀ x, position x η v = position x ω v := by
  apply binarySpinal_path_congr
  intro k
  simp [binarySpinalExtendOutside, binarySpinalOutsideField, hv k]

private theorem binarySpinal_path_congr_prefix_extendOutside (u v : Address) (ω : ReproductionField)
    (hv : ∀ k : Fin v.length, ¬ u <+: binarySpinalAncestor v k) (j : ℕ) :
    let η := binarySpinalExtendOutside u (binarySpinalOutsideField u ω)
    ∀ x, position x η (v.take j) = position x ω (v.take j) := by
  apply (binarySpinal_path_congr_extendOutside u _ ω ?_).2
  intro k
  have hk : k.val < v.length := k.isLt.trans_le (by
    rw [List.length_take]
    exact Nat.min_le_right _ _)
  have hkj : k.val ≤ j := by
    exact k.isLt.le.trans (List.length_take_le j v)
  simpa only [binarySpinalAncestor, List.take_take, Nat.min_eq_left hkj] using hv ⟨k.val, hk⟩

private theorem binarySpinal_firstExit_extendOutside (L x : ℝ) (u : Address) (ω : ReproductionField) :
    binarySpinal_criticalFirstUpperExit L x (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) u ↔
      binarySpinal_criticalFirstUpperExit L x ω u := by
  have hu (k : Fin u.length) : ¬ u <+: binarySpinalAncestor u k :=
    fun h => (not_le_of_gt k.isLt) (by simpa only [binarySpinalAncestor_length] using h.length_le)
  unfold binarySpinal_criticalFirstUpperExit
  rw [(binarySpinal_path_congr_extendOutside u u ω hu).1, (binarySpinal_path_congr_extendOutside u u ω hu).2 x]
  simp_rw [binarySpinal_path_congr_prefix_extendOutside u u ω hu]

private theorem binarySpinal_upperLine_extendOutside (L x : ℝ) (u : Address) (ω : ReproductionField)
    (hu : binarySpinal_criticalFirstUpperExit L x ω u) :
    binarySpinal_criticalUpperLineRestriction L x (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) =
      binarySpinal_criticalUpperLineRestriction L x ω := by
  let η := binarySpinalExtendOutside u (binarySpinalOutsideField u ω)
  have hη := (binarySpinal_firstExit_extendOutside L x u ω).mpr hu
  funext v
  change binarySpinal_criticalUpperLineRestriction L x η v = _
  by_cases hv : u <+: v
  · have htake := List.prefix_iff_eq_take.mp hv
    have hhidden (ζ : ReproductionField) (hζ : L < position x ζ u) :
        ¬ (Present (tree ζ) v ∧ ∀ k ≤ v.length, position x ζ (v.take k) ≤ L) := by
      intro h
      exact (not_le_of_gt hζ) ((congrArg (position x ζ) htake).le.trans
        (h.2 u.length hv.length_le))
    unfold binarySpinal_criticalUpperLineRestriction
    rw [ite_eq_right (hhidden η hη.2.2), ite_eq_right (hhidden ω hu.2.2)]
  · have ha (k : Fin v.length) : ¬ u <+: binarySpinalAncestor v k :=
      fun h => hv (h.trans (List.take_prefix _ _))
    have hp := (binarySpinal_path_congr_extendOutside u v ω ha).1
    have hval : η v = ω v := by simp [η, binarySpinalExtendOutside, binarySpinalOutsideField, hv]
    have hpos (k : ℕ) :
        position x η (v.take k) = position x ω (v.take k) :=
      binarySpinal_path_congr_prefix_extendOutside u v ω ha k x
    have hband : (∀ k ≤ v.length, position x η (v.take k) ≤ L) ↔
        (∀ k ≤ v.length, position x ω (v.take k) ≤ L) :=
      forall_congr' fun k => imp_congr_right fun _ => by rw [hpos]
    unfold binarySpinal_criticalUpperLineRestriction
    exact if_congr (and_congr hp hband) (congrArg (fun r => Sum.inl (restrictActive r)) hval)
      rfl

private theorem binarySpinal_firstExit_measurableSet (L x : ℝ) (u : Address) :
    MeasurableSet {ω | binarySpinal_criticalFirstUpperExit L x ω u} := by
  have hm := measurableSet_binarySpinalObservedFirstUpper L x u
  convert hm.preimage (binarySpinal_measurableUpperLineRestriction L x) using 1
  ext ω
  exact (binarySpinal_firstUpper_iff L x ω u).symm

private theorem binarySpinal_exitEvent_outside {L x : ℝ} (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A) :
    ∃ B : Set (BinarySpinalOutside u → Reproduction), MeasurableSet B ∧
      binarySpinalOutsideField u ⁻¹' B = A ∩ {ω | binarySpinal_criticalFirstUpperExit L x ω u} := by
  obtain ⟨A', hA', rfl⟩ := hA
  let B : Set ReproductionField :=
    binarySpinal_criticalUpperLineRestriction L x ⁻¹' A' ∩
      {ω | binarySpinal_criticalFirstUpperExit L x ω u}
  have hB : MeasurableSet B :=
    (binarySpinal_measurableUpperLineRestriction L x hA').inter (binarySpinal_firstExit_measurableSet L x u)
  refine ⟨binarySpinalExtendOutside u ⁻¹' B, measurable_binarySpinalExtendOutside u hB, ?_⟩
  ext ω
  change (binarySpinal_criticalUpperLineRestriction L x
      (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) ∈ A' ∧
      binarySpinal_criticalFirstUpperExit L x (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) u) ↔
    (binarySpinal_criticalUpperLineRestriction L x ω ∈ A' ∧
      binarySpinal_criticalFirstUpperExit L x ω u)
  rw [binarySpinal_firstExit_extendOutside]
  exact and_congr_left fun hu => by rw [binarySpinal_upperLine_extendOutside L x u ω hu]

private theorem binarySpinal_stop_eq_iff {L x : ℝ} (m : binarySpinal_CriticalMarkedField)
    (hray : ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hcross : ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n)) (u : Address) :
    binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u ↔
      binarySpinalSpineAddress m.2 u.length = u ∧ binarySpinal_criticalFirstUpperExit L x m.1 u := by
  let s : Set ℕ := {n | L < position x m.1 (binarySpinalSpineAddress m.2 n)}
  let t := sInf s
  have heq : binarySpinal_criticalUpperSpineTime L x m = t := by
    simp only [binarySpinal_criticalUpperSpineTime, binarySpinal_criticalMarkedPosition, t, s,
      binarySpinalSpineAddress_eq_criticalSpineAddress]
  rw [heq]
  have ht : t ∈ s := Nat.sInf_mem hcross
  constructor
  · intro h
    have hlen : u.length = t := h ▸ binarySpinal_length_spineAddress m.2 t
    refine ⟨by rw [hlen, h], h ▸ hray t, ?_, ?_⟩
    · intro k hk
      have hkt : k < t := hlen ▸ hk
      rw [← h, binarySpinal_take_spineAddress m.2 hkt.le]
      exact le_of_not_gt (Nat.notMem_of_lt_sInf hkt)
    · have hhit : L < position x m.1 (binarySpinalSpineAddress m.2 t) := ht
      rwa [h] at hhit
  · rintro ⟨hu, he⟩
    have hhit : u.length ∈ s := by
      change L < position x m.1 (binarySpinalSpineAddress m.2 u.length)
      rw [hu]
      exact he.2.2
    have htle : t ≤ u.length := Nat.sInf_le hhit
    have hlt : ¬ t < u.length := by
      intro hlt
      have hb := he.2.1 t hlt
      rw [← hu, binarySpinal_take_spineAddress m.2 htle] at hb
      exact (not_le_of_gt ht) hb
    have hlen := le_antisymm htle (le_of_not_gt hlt)
    rw [hlen, hu]

private theorem binarySpinal_tiltedLaw_stopped_selection (L x : ℝ) (u : Address)
    (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A) :
    binarySpinalTiltedMarkedFieldLaw
        {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, if binarySpinal_criticalFirstUpperExit L x ω u then
        ENNReal.ofReal (Real.exp (binarySpinal_criticalBinaryTilt * (position x ω u - x))) else 0
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  obtain ⟨B, hB, hA'⟩ := binarySpinal_exitEvent_outside u A hA
  have hset : {m | m.1 ∈ A ∧
      binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =ᵐ[
        binarySpinalTiltedMarkedFieldLaw]
      {m | binarySpinalOutsideField u m.1 ∈ B ∧ binarySpinalSpineAddress m.2 u.length = u} := by
    filter_upwards [ae_binarySpinalTiltedMarkedFieldLaw_ray,
      ae_binarySpinalTiltedMarkedFieldLaw_crossing x L] with m hray hcross
    apply propext
    change (_ ∧ _) ↔ (m.1 ∈ binarySpinalOutsideField u ⁻¹' B ∧ _)
    simp only [hA', Set.mem_inter_iff, Set.mem_ofPred_eq, binarySpinal_stop_eq_iff m hray hcross]
    tauto
  rw [measure_congr hset, binarySpinal_tiltedLaw_selection_outside x u B hB, hA']
  rw [Set.inter_comm A, ← Measure.restrict_restrict (binarySpinal_firstExit_measurableSet L x u),
    ← lintegral_indicator
    (binarySpinal_firstExit_measurableSet L x u)]
  apply lintegral_congr
  intro ω
  by_cases h : binarySpinal_criticalFirstUpperExit L x ω u
  · simp [h, binarySpinal_criticalTiltedVertexWeight, h.1]
  · simp [h]

private abbrev BinarySpinalMarkedObservation := (ℕ → BinarySpinalObservation) × (ℕ → ℕ)

private def binarySpinalObservedSpinePositions (x : ℝ) (o : BinarySpinalMarkedObservation) (n : ℕ) : ℝ :=
  binarySpinalObservedPosition x (o.1 n) (binarySpinalSpineAddress o.2 n)

private theorem measurable_binarySpinalObservedSpinePositions (x : ℝ) :
    Measurable (binarySpinalObservedSpinePositions x) := by
  apply Measurable.of_eval
  intro n
  have hp : Measurable (fun p : BinarySpinalObservation × Address =>
      binarySpinalObservedPosition x p.1 p.2) :=
    measurable_from_prod_countable_left fun u =>
      (measurable_binarySpinalObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun o : BinarySpinalMarkedObservation => (o.1 n, binarySpinalSpineAddress o.2 n)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_binarySpinalSpineAddress n).comp measurable_snd)
  exact hp.comp hm

private theorem binarySpinalObservedSpinePositions_eq (x : ℝ) (m : binarySpinal_CriticalMarkedField)
    (hray : ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n)) :
    binarySpinalObservedSpinePositions x (binarySpinalObservationWithSpine m) =
      fun n => position x m.1 (binarySpinalSpineAddress m.2 n) := by
  funext n
  exact binarySpinal_observedPosition_criticalGenerationRestriction n _ (binarySpinal_length_spineAddress m.2 n).le
    x m.1 (hray n)

private theorem binarySpinal_map_positions_of_observation (x : ℝ)
    (Q R : Measure binarySpinal_CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hR : ∀ᵐ m ∂R, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hobs : Q.map binarySpinalObservationWithSpine = R.map binarySpinalObservationWithSpine) :
    Q.map (fun m n => position x m.1 (binarySpinalSpineAddress m.2 n)) =
      R.map (fun m n => position x m.1 (binarySpinalSpineAddress m.2 n)) := by
  have hfac (P : Measure binarySpinal_CriticalMarkedField)
      (hP : ∀ᵐ m ∂P, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n)) :
      P.map (fun m n => position x m.1 (binarySpinalSpineAddress m.2 n)) =
        (P.map binarySpinalObservationWithSpine).map (binarySpinalObservedSpinePositions x) := by
    rw [Measure.map_map (measurable_binarySpinalObservedSpinePositions x) measurable_binarySpinalObservationWithSpine]
    exact Measure.map_congr (hP.mono fun m hm => (binarySpinalObservedSpinePositions_eq x m hm).symm)
  rw [hfac Q hQ, hfac R hR, hobs]

private theorem binarySpinal_tiltedLaw_observation_eq (x : ℝ) (Q : Measure binarySpinal_CriticalMarkedField)
    [IsProbabilityMeasure Q]
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight x n ω u
          ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    Q.map binarySpinalObservationWithSpine = binarySpinalTiltedMarkedFieldLaw.map binarySpinalObservationWithSpine := by
  let _ : IsProbabilityMeasure binarySpinalTiltedMarkedFieldLaw := binarySpinalTiltedMarkedFieldLaw_probability
  exact binarySpinalObservationWithSpine_law_eq_of_spineAddress binarySpinalSpineAddress binarySpinalSpineAddress_eq_criticalSpineAddress
    (binarySpinal_criticalTiltedVertexWeight x) hsel (binarySpinal_tiltedLaw_generation_selection x)

private theorem binarySpinal_tilted_positions_of_selection
    (x : ℝ) (Q : Measure binarySpinal_CriticalMarkedField) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight x n ω u
          ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    Q.map (fun m n => position x m.1 (binarySpinalSpineAddress m.2 n)) =
      (Measure.infinitePi fun _ : ℕ => binarySpinal_criticalBinaryStepLaw).map (walkPositions x) := by
  rw [binarySpinal_map_positions_of_observation x Q binarySpinalTiltedMarkedFieldLaw hQ
    ae_binarySpinalTiltedMarkedFieldLaw_ray (binarySpinal_tiltedLaw_observation_eq x Q hsel)]
  exact binarySpinalTiltedMarkedFieldLaw_map_positions x

private def binarySpinalUpperLineProjection (L x : ℝ) (o : BinarySpinalMarkedObservation) :
    Address → binarySpinal_CriticalObservedReproduction :=
  fun v => if ∀ k ≤ v.length,
    binarySpinalObservedPosition x (o.1 (v.length + 1)) (v.take k) ≤ L then o.1 (v.length + 1) v
  else Sum.inr ()

private theorem measurable_binarySpinalUpperLineProjection (L x : ℝ) :
    Measurable (binarySpinalUpperLineProjection L x) := by
  apply Measurable.of_eval
  intro v
  let g : BinarySpinalMarkedObservation → BinarySpinalObservation := fun o => o.1 (v.length + 1)
  have hg : Measurable g := (measurable_pi_apply _).comp measurable_fst
  have hp (k : ℕ) : Measurable (fun o => binarySpinalObservedPosition x (g o) (v.take k)) :=
    (measurable_binarySpinalObservedPosition (v.take k)).comp (measurable_const.prodMk hg)
  have hset : MeasurableSet {o : BinarySpinalMarkedObservation | ∀ k ≤ v.length,
      binarySpinalObservedPosition x (g o) (v.take k) ≤ L} := by
    rw [show {o : BinarySpinalMarkedObservation | ∀ k ≤ v.length,
      binarySpinalObservedPosition x (g o) (v.take k) ≤ L} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ v.length), {o | binarySpinalObservedPosition x (g o) (v.take k) ≤ L} by
        ext o; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (hp k) measurable_const
  exact Measurable.ite hset ((measurable_pi_apply v).comp hg) measurable_const

private theorem binarySpinalUpperLineProjection_eq (L x : ℝ) (m : binarySpinal_CriticalMarkedField) :
    binarySpinalUpperLineProjection L x (binarySpinalObservationWithSpine m) =
      binarySpinal_criticalUpperLineRestriction L x m.1 := by
  funext v
  let obs := binarySpinal_criticalGenerationRestriction (v.length + 1) m.1
  change (if ∀ k ≤ v.length, binarySpinalObservedPosition x obs (v.take k) ≤ L then obs v
    else Sum.inr ()) = _
  by_cases hv : Present (tree m.1) v
  · have hc (k : ℕ) (hk : k ≤ v.length) :
        binarySpinalObservedPosition x obs (v.take k) = position x m.1 (v.take k) :=
      binarySpinal_observedPosition_criticalGenerationRestriction (v.length + 1) (v.take k)
        (by rw [List.length_take]; omega) x m.1 (binarySpinal_present_take hv k)
    have he : (∀ k ≤ v.length, binarySpinalObservedPosition x obs (v.take k) ≤ L) ↔
        ∀ k ≤ v.length, position x m.1 (v.take k) ≤ L := by
      constructor <;> intro h k hk
      · simpa only [hc k hk] using h k hk
      · simpa only [hc k hk] using h k hk
    simp [he, obs, binarySpinal_criticalGenerationRestriction,
      binarySpinal_criticalUpperLineRestriction, hv]
  · simp [obs, binarySpinal_criticalGenerationRestriction, binarySpinal_criticalUpperLineRestriction, hv]

private theorem measurable_binarySpinalSpineAddress_joint :
    Measurable (fun p : (ℕ → ℕ) × ℕ => binarySpinalSpineAddress p.1 p.2) :=
  measurable_from_prod_countable_left measurable_binarySpinalSpineAddress

private theorem binarySpinal_stopped_address_mass_eq_of_observation (L x : ℝ)
    {Q R : Measure binarySpinal_CriticalMarkedField}
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hR : ∀ᵐ m ∂R, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hcrossQ : ∀ᵐ m ∂Q, ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n))
    (hcrossR : ∀ᵐ m ∂R, ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n))
    (hobs : Q.map binarySpinalObservationWithSpine = R.map binarySpinalObservationWithSpine)
    (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A) :
    Q {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =
    R {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} := by
  obtain ⟨B, hB, rfl⟩ := hA
  let E : Set BinarySpinalMarkedObservation :=
    {o | binarySpinalUpperLineProjection L x o ∈ B ∧ binarySpinalSpineAddress o.2 u.length = u ∧
      binarySpinalObservedFirstUpper L x (binarySpinalUpperLineProjection L x o) u}
  have hE : MeasurableSet E := (measurable_binarySpinalUpperLineProjection L x hB).inter
    ((measurableSet_eq_fun ((measurable_binarySpinalSpineAddress u.length).comp measurable_snd)
      measurable_const).inter ((measurableSet_binarySpinalObservedFirstUpper L x u).preimage
        (measurable_binarySpinalUpperLineProjection L x)))
  have he (P : Measure binarySpinal_CriticalMarkedField)
      (hP : ∀ᵐ m ∂P, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
      (hc : ∀ᵐ m ∂P, ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n)) :
      P {m | m.1 ∈ binarySpinal_criticalUpperLineRestriction L x ⁻¹' B ∧
        binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =
      (P.map binarySpinalObservationWithSpine) E := by
    rw [Measure.map_apply measurable_binarySpinalObservationWithSpine hE]
    apply measure_congr
    filter_upwards [hP, hc] with m hm hcross
    apply propext
    change (_ ∧ _) ↔ (binarySpinalUpperLineProjection L x (binarySpinalObservationWithSpine m) ∈ B ∧
      binarySpinalSpineAddress m.2 u.length = u ∧
      binarySpinalObservedFirstUpper L x (binarySpinalUpperLineProjection L x (binarySpinalObservationWithSpine m)) u)
    have hf : binarySpinalObservedFirstUpper L x (binarySpinal_criticalUpperLineRestriction L x m.1) u ↔
        binarySpinal_criticalFirstUpperExit L x m.1 u := binarySpinal_firstUpper_iff L x m.1 u
    rw [binarySpinalUpperLineProjection_eq, binarySpinal_stop_eq_iff m hm hcross, hf]
    rfl
  rw [he Q hQ hcrossQ, he R hR hcrossR, hobs]

private theorem binarySpinal_tilted_stopped_selection_of_generation (L x : ℝ)
    (Q : Measure binarySpinal_CriticalMarkedField) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n))
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight x n ω u
          ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (u : Address) (E : ReproductionField → Prop) [DecidablePred E]
    (hE : ∀ ω, E ω ↔ binarySpinal_criticalFirstUpperExit L x ω u)
    (θ : ℝ) (hθ : θ = binarySpinal_criticalBinaryTilt)
    (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A) :
    Q {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, if E ω then
        ENNReal.ofReal (Real.exp (θ * (position x ω u - x))) else 0
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  rw [binarySpinal_stopped_address_mass_eq_of_observation L x hQ ae_binarySpinalTiltedMarkedFieldLaw_ray
    hcross (ae_binarySpinalTiltedMarkedFieldLaw_crossing x L)
    (binarySpinal_tiltedLaw_observation_eq x Q hsel) u A hA]
  rw [binarySpinal_tiltedLaw_stopped_selection L x u A hA]
  apply lintegral_congr
  intro ω
  exact if_congr (hE ω).symm (by rw [hθ]) rfl

private theorem binarySpinal_tilted_stopped_density_of_generation (L x : ℝ)
    (Q : Measure binarySpinal_CriticalMarkedField) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n))
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight x n ω u
          ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    let hle : binarySpinal_criticalUpperLineMeasurableSpace L x ≤
        (inferInstance : MeasurableSpace ReproductionField) :=
      (binarySpinal_measurableUpperLineRestriction L x).comap_le
    (Q.map Prod.fst).trim hle = ((fieldLaw sharedShiftCriticalBinaryLaw).trim hle).withDensity
      (binarySpinal_criticalTiltedStoppedDensity L x) := by
  intro hle
  refine @Measure.ext ReproductionField (binarySpinal_criticalUpperLineMeasurableSpace L x) _ _
    (fun A hA => ?_)
  have hA' := hle A hA
  let addr (m : binarySpinal_CriticalMarkedField) :=
    binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m)
  have haddr : Measurable addr := measurable_binarySpinalSpineAddress_joint.comp
    (measurable_snd.prodMk (binarySpinal_measurable_criticalUpperSpineTime L x))
  let E (u : Address) : Set binarySpinal_CriticalMarkedField := {m | m.1 ∈ A ∧ addr m = u}
  have hE (u : Address) : MeasurableSet (E u) :=
    (measurable_fst hA').inter (measurableSet_eq_fun haddr measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have hcover : Prod.fst ⁻¹' A = ⋃ u, E u := by
    ext m
    simp [E]
  let w (u : Address) (ω : ReproductionField) : ℝ≥0∞ :=
    if binarySpinal_criticalFirstUpperExit L x ω u then
      ENNReal.ofReal (Real.exp (binarySpinal_criticalBinaryTilt * (position x ω u - x))) else 0
  have hw (u : Address) : Measurable (w u) := Measurable.ite (binarySpinal_firstExit_measurableSet L x u)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_position x u).sub_const x)))) measurable_const
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (binarySpinal_measurable_criticalTiltedStoppedDensity L x) hA]
  change _ = ∫⁻ ω in A, ∑' u, w u ω ∂fieldLaw sharedShiftCriticalBinaryLaw
  rw [lintegral_tsum (fun u => (hw u).aemeasurable)]
  exact tsum_congr fun u =>
    binarySpinal_tilted_stopped_selection_of_generation L x Q hQ hcross hsel u
      (fun ω => binarySpinal_criticalFirstUpperExit L x ω u) (fun _ => Iff.rfl) _ rfl A hA

end BGW.BranchingRandomWalk
