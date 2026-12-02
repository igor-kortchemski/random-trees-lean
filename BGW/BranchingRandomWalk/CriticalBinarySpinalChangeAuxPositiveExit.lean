/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveExistence
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveWalk
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositivePrefix
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveKernel
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxObservation
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxExitSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped

/-!
# Positive spinal selection at the upper barrier

A first-exit event and its upper-line observation depend only on coordinates outside the
selected subtree.
-/

noncomputable section

open scoped Classical

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalPositiveExitAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalPositiveExitAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem binarySpinal_positive_upperExit_iff {L x : ℝ} (hL : 0 ≤ L)
    (ω : ReproductionField) (u : Address) :
    binarySpinal_criticalUpperExit L x ω u ↔
      binarySpinal_criticalFirstUpperExit L x ω u ∧ SurvivesAt x ω u := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun k hk => (h.2.1 k hk).2, h.2.2⟩, ?_⟩
    intro k
    rcases (Nat.le_of_lt_succ k.isLt).eq_or_lt with he | hk
    · simpa [he] using hL.trans h.2.2.le
    · exact (h.2.1 k hk).1
  · rintro ⟨h, hs⟩
    exact ⟨h.1, fun k hk => ⟨hs ⟨k, Nat.lt_succ_of_lt hk⟩, h.2.1 k hk⟩, h.2.2⟩

private def binarySpinalPositiveExitWeight (L x : ℝ) (u : Address) (ω : ReproductionField) :
    ℝ≥0∞ :=
  (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
    (if binarySpinal_criticalUpperExit L x ω u then
      ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (position x ω u)) else 0)

private theorem binarySpinal_positive_assembled_stopped_selection {L x : ℝ}
    (hx : 0 ≤ x) (hxL : x < L) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A) :
    binarySpinalPositiveAssembledLaw x
        {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, binarySpinalPositiveExitWeight L x u ω ∂
        fieldLaw sharedShiftCriticalBinaryLaw := by
  obtain ⟨B, hB, hA'⟩ := binarySpinal_exitEvent_outside u A hA
  have hset : {m | m.1 ∈ A ∧
      binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =ᵐ[
        binarySpinalPositiveAssembledLaw x]
      {m | binarySpinalOutsideField u m.1 ∈ B ∧ binarySpinalSpineAddress m.2 u.length = u} := by
    filter_upwards [ae_binarySpinalPositiveAssembledLaw_ray hx,
      ae_binarySpinalPositiveAssembledLaw_crossing hx hxL] with m hray hcross
    apply propext
    change (_ ∧ _) ↔ (m.1 ∈ binarySpinalOutsideField u ⁻¹' B ∧ _)
    simp only [hA', Set.mem_inter_iff, Set.mem_ofPred_eq, binarySpinal_stop_eq_iff m hray.1 hcross]
    tauto
  rw [measure_congr hset]
  change (binarySpinalPositiveAssembledLaw x) (binarySpinalOutsideSelectionEvent u B) = _
  rw [binarySpinal_positive_selection_outside hx u B hB, hA']
  rw [Set.inter_comm A, ← Measure.restrict_restrict (binarySpinal_firstExit_measurableSet L x u),
    ← lintegral_indicator (binarySpinal_firstExit_measurableSet L x u)]
  apply lintegral_congr
  intro ω
  by_cases h : binarySpinal_criticalFirstUpperExit L x ω u
  · by_cases hs : SurvivesAt x ω u
    · simp [h, hs, h.1, binarySpinal_criticalPositiveVertexWeight, binarySpinalPositiveExitWeight,
        binarySpinal_positive_upperExit_iff (hx.trans hxL.le)]
    · simp [h, hs, binarySpinal_criticalPositiveVertexWeight, binarySpinalPositiveExitWeight,
        binarySpinal_positive_upperExit_iff (hx.trans hxL.le)]
  · simp [h, binarySpinalPositiveExitWeight, binarySpinal_positive_upperExit_iff (hx.trans hxL.le)]

private theorem binarySpinal_positive_stopped_selection {L x : ℝ}
    (hx : 0 ≤ x) (hxL : x < L) (Q : Measure binarySpinal_CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n))
    (hobs : Q.map binarySpinalObservationWithSpine = (binarySpinalPositiveAssembledLaw x).map binarySpinalObservationWithSpine)
    (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A) :
    Q {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, binarySpinalPositiveExitWeight L x u ω ∂
        fieldLaw sharedShiftCriticalBinaryLaw := by
  rw [binarySpinal_stopped_address_mass_eq_of_observation L x hQ
    ((ae_binarySpinalPositiveAssembledLaw_ray hx).mono fun _ hm => hm.1) hcross
    (ae_binarySpinalPositiveAssembledLaw_crossing hx hxL) hobs u A hA]
  exact binarySpinal_positive_assembled_stopped_selection hx hxL u A hA

private theorem binarySpinal_positive_stopped_density {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (Q : Measure binarySpinal_CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < position x m.1 (binarySpinalSpineAddress m.2 n))
    (hobs : Q.map binarySpinalObservationWithSpine = (binarySpinalPositiveAssembledLaw x).map binarySpinalObservationWithSpine) :
    let hle : binarySpinal_criticalUpperLineMeasurableSpace L x ≤
        (inferInstance : MeasurableSpace ReproductionField) :=
      (binarySpinal_measurableUpperLineRestriction L x).comap_le
    (Q.map Prod.fst).trim hle = ((fieldLaw sharedShiftCriticalBinaryLaw).trim hle).withDensity
      (binarySpinal_criticalPositiveStoppedDensity L x) := by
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
  have hw (u : Address) : Measurable (binarySpinalPositiveExitWeight L x u) := by
    have hguard : MeasurableSet {ω | binarySpinal_criticalUpperExit L x ω u} := by
      simp only [binarySpinal_positive_upperExit_iff (hx.trans hxL.le)]
      exact (binarySpinal_firstExit_measurableSet L x u).inter (measurableSet_survivesAt x u)
    exact measurable_const.mul (Measurable.ite hguard
      (ENNReal.measurable_ofReal.comp
        (binarySpinal_measurable_startWeight.comp (measurable_position x u))) measurable_const)
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (binarySpinal_measurable_criticalPositiveStoppedDensity L x) hA]
  simp_rw [binarySpinal_criticalPositiveStoppedDensity, ← ENNReal.tsum_mul_left]
  change _ = ∫⁻ ω in A, ∑' u, binarySpinalPositiveExitWeight L x u ω
    ∂fieldLaw sharedShiftCriticalBinaryLaw
  rw [lintegral_tsum (fun u => (hw u).aemeasurable)]
  exact tsum_congr fun u => binarySpinal_positive_stopped_selection hx hxL Q hQ hcross hobs u A hA

end BGW.BranchingRandomWalk
