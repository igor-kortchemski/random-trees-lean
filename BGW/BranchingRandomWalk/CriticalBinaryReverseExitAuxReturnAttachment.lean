/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxReturnMass
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness

/-!
# Returning exits in the retained marked window

A union bound over the binary siblings in the stopped window transfers the field estimate to
the positive marked law.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalProgenyMoments (returningExit measurableSet_returningExit measure_returningExit_le
  returningExitBound)

private theorem ae_binary_present_positive {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, ∀ u, Present (tree m.1) u → (m.1 u).1 ≤ 2 := by
  rw [ae_all_iff]
  intro u
  let n := u.length + 1
  let S : Set (Address → CriticalObservedReproduction) :=
    {obs | ¬(observationValue (obs u)).1 ≤ 2}
  let B := criticalGenerationRestriction n ⁻¹' S
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp
      (measurable_observationValue.comp (measurable_pi_apply u))) measurable_const).compl
  have hB : MeasurableSet[criticalGenerationMeasurableSpace n] B := ⟨S, hS, rfl⟩
  have hcoord : MeasurableSet B := criticalGenerationMeasurableSpace_le n _ hB
  have hb : fieldLaw sharedShiftCriticalBinaryLaw B = 0 := by
    suffices h : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ω ∉ B by
      have he : {ω | ¬ω ∉ B} = B := by ext ω; simp
      rw [← he]
      exact ae_iff.mp h
    filter_upwards [CriticalProgenyMoments.ae_binary] with ω hω
    by_cases hp : Present (tree ω) u
    · simp [n, B, S, criticalGenerationRestriction, hp, observationValue, hω,
        restrictActive_count]
    · simp [B, S, criticalGenerationRestriction, hp, observationValue]
  have hb' : criticalPositiveMarkedFieldLaw x (Prod.fst ⁻¹' B) = 0 := by
    rw [← Measure.map_apply measurable_fst hcoord,
      ← trim_measurableSet_eq (criticalGenerationMeasurableSpace_le n) hB,
      ← criticalMarkedGenerationMeasure,
      criticalPositiveMarkedFieldLaw_generation_withDensity hx, withDensity_apply _ hB]
    have hz : criticalOriginalGenerationMeasure n B = 0 := by
      unfold criticalOriginalGenerationMeasure
      rw [trim_measurableSet_eq _ hB, hb]
    rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
  have havoid : ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, m.1 ∉ B := by
    apply ae_iff.mpr
    simp only [not_not]
    exact hb'
  filter_upwards [havoid] with m hgood hu
  simpa [n, B, S, criticalGenerationRestriction, hu, observationValue, restrictActive_count]
    using hgood

private abbrev ReturnAttachment :=
  CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField)

private def retainedReturning (L x : ℝ) (K : ℕ) : Set ReturnAttachment :=
  {p | ∃ kj : ℕ × ℕ, criticalOffSpineSibling p.1 kj ∧ p.1.1 - K < kj.1 + 1 ∧
    returningExit L (criticalStoppedSiblingPosition x p.1 kj) (p.2 kj)}

private theorem measurableSet_retainedReturning (L x : ℝ) (K : ℕ) :
    MeasurableSet (retainedReturning L x K) := by
  rw [show retainedReturning L x K =
      ⋃ kj : ℕ × ℕ, {p | criticalOffSpineSibling p.1 kj} ∩
        {p | p.1.1 - K < kj.1 + 1} ∩
        {p | returningExit L (criticalStoppedSiblingPosition x p.1 kj) (p.2 kj)} by
    ext p
    simp only [retainedReturning, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    tauto]
  exact MeasurableSet.iUnion fun kj =>
    (((binaryReverseExit_measurableSet_offSpineSibling kj).preimage measurable_fst).inter
      (measurableSet_lt ((measurable_fst.comp measurable_fst).sub measurable_const)
        measurable_const)).inter
      ((measurableSet_returningExit L).preimage
        (((measurable_stoppedSiblingPosition x kj).comp measurable_fst).prodMk
          ((measurable_pi_apply kj).comp measurable_snd)))

private theorem measure_retainedReturning_attach_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) (K : ℕ)
    (d : CriticalStoppedSpineData) (hb : ∀ kj, criticalOffSpineSibling d kj → kj.2 ≤ 2) :
    criticalOffSpineAttachLaw d (retainedReturning L x K) ≤
      ((K * 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (returningExitBound L) := by
  have hmk : Measurable (fun fields : (ℕ × ℕ) → ReproductionField => (d, fields)) :=
    measurable_const.prodMk measurable_id
  rw [criticalOffSpineAttachLaw, Measure.map_apply hmk
    (measurableSet_retainedReturning L x K)]
  let index (i : Fin K × Fin 2) : ℕ × ℕ := (d.1 - K + i.1.val, i.2.val + 1)
  let A (i : Fin K × Fin 2) : Set ((ℕ × ℕ) → ReproductionField) :=
    {fields | criticalOffSpineSibling d (index i) ∧ returningExit L
      (criticalStoppedSiblingPosition x d (index i)) (fields (index i))}
  have hcover : Prod.mk d ⁻¹' retainedReturning L x K ⊆ ⋃ i, A i := by
    rintro fields ⟨kj, hkj, hlo, hreturn⟩
    change d.1 - K < kj.1 + 1 at hlo
    have hlt : kj.1 < d.1 := hkj.1
    have hj : 1 ≤ kj.2 := hkj.2.1
    have hj2 := hb kj hkj
    let i : Fin K × Fin 2 := (⟨kj.1 - (d.1 - K), by omega⟩, ⟨kj.2 - 1, by omega⟩)
    have heq : index i = kj := by
      apply Prod.ext <;> dsimp [i, index] <;> omega
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change criticalOffSpineSibling d (index i) ∧ returningExit L
      (criticalStoppedSiblingPosition x d (index i)) (fields (index i))
    rw [heq]
    exact ⟨hkj, hreturn⟩
  have hterm (i : Fin K × Fin 2) :
      criticalOffSpineProductLaw d (A i) ≤ ENNReal.ofReal (returningExitBound L) := by
    let kj := index i
    by_cases hi : criticalOffSpineSibling d kj
    · let B : Set ReproductionField :=
        {ω | returningExit L (criticalStoppedSiblingPosition x d kj) ω}
      have hm : MeasurableSet B :=
        (measurableSet_returningExit L).preimage (measurable_const.prodMk measurable_id)
      change criticalOffSpineProductLaw d
        {fields | criticalOffSpineSibling d kj ∧ fields kj ∈ B} ≤ _
      simp only [hi, true_and]
      change criticalOffSpineProductLaw d ((fun fields => fields kj) ⁻¹' B) ≤ _
      rw [← Measure.map_apply (measurable_pi_apply kj) hm,
        criticalOffSpineProductLaw, Measure.infinitePi_map_eval, ite_eq_left hi]
      exact measure_returningExit_le hL _
    · simp [A, kj, hi]
  refine (measure_mono hcover).trans ((measure_iUnion_le A).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : Fin K × Fin 2, ENNReal.ofReal (returningExitBound L) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [nsmul_eq_mul]

private theorem measure_retainedReturning_le {L x : ℝ} (hL : 0 ≤ L)
    (hx : 0 ≤ x) (hxL : x < L) (K : ℕ) :
    criticalPositiveMarkedFieldLaw x
      {m | ∃ kj, criticalWindowSibling L x K m kj ∧ criticalSiblingHasReturningExit L x m kj} ≤
      ((K * 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (returningExitBound L) := by
  let μ := criticalPositiveMarkedFieldLaw x
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability hx
  let D := criticalStoppedSpineData L x
  let M := fun m : CriticalMarkedField => (D m, criticalOffSpineFields L x m)
  have hm : Measurable M :=
    (measurable_criticalStoppedSpineData L x).prodMk (measurable_criticalOffSpineFields L x)
  have he : {m | ∃ kj, criticalWindowSibling L x K m kj ∧
      criticalSiblingHasReturningExit L x m kj} =ᵐ[μ] M ⁻¹' retainedReturning L x K := by
    filter_upwards [ae_criticalPositiveMarkedRay hx] with m hr
    apply propext
    change (∃ kj, criticalWindowSibling L x K m kj ∧ criticalSiblingHasReturningExit L x m kj) ↔
      ∃ kj, criticalOffSpineSibling (D m) kj ∧ (D m).1 - K < kj.1 + 1 ∧
        returningExit L (criticalStoppedSiblingPosition x (D m) kj)
          (criticalOffSpineFields L x m kj)
    constructor
    · rintro ⟨kj, ⟨ha, hlow, _⟩, hh⟩
      refine ⟨kj, ha, hlow, ?_⟩
      rw [stopped_sibling_position L x m hr.1 kj ha]
      exact hh
    · rintro ⟨kj, ha, hlow, hh⟩
      have ht : kj.1 < criticalUpperSpineTime L x m := ha.1
      refine ⟨kj, ⟨ha, hlow, by omega⟩, ?_⟩
      rw [stopped_sibling_position L x m hr.1 kj ha] at hh
      exact hh
  change μ _ ≤ _
  rw [measure_congr he, ← Measure.map_apply hm (measurableSet_retainedReturning L x K)]
  change (μ.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)))
    (retainedReturning L x K) ≤ _
  rw [criticalPositiveMarkedFieldLaw_offSpine_independence hx hxL,
    Measure.bind_apply (measurableSet_retainedReturning L x K)
      measurable_criticalOffSpineAttachLaw.aemeasurable]
  change (∫⁻ d, criticalOffSpineAttachLaw d (retainedReturning L x K) ∂μ.map D) ≤ _
  have hAttach : Measurable (fun d => criticalOffSpineAttachLaw d (retainedReturning L x K)) :=
    (Measure.measurable_coe (measurableSet_retainedReturning L x K)).comp
      measurable_criticalOffSpineAttachLaw
  rw [lintegral_map hAttach (show Measurable D from measurable_criticalStoppedSpineData L x)]
  refine (lintegral_mono_ae (g := fun _ => ((K * 2 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (returningExitBound L)) ?_).trans (by simp)
  filter_upwards [ae_binary_present_positive hx, ae_criticalPositiveMarkedRay hx] with m hb hr
  apply measure_retainedReturning_attach_le hL
  intro kj hkj
  have ht : kj.1 < criticalUpperSpineTime L x m := hkj.1
  have hj := hkj.2.2.2
  simp only [D, criticalStoppedSpineData, ht, ↓reduceIte, restrictActive_count] at hj
  exact hj.trans (hb _ (hr.1 kj.1))

private theorem tendsto_stoppedHistory_probability {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw x
      {m | K < criticalUpperSpineTime L x m}).toReal) atTop (𝓝 1) := by
  apply (tendsto_markedStrictAboveHistoryMass hx K).congr'
  filter_upwards [eventually_gt_atTop x] with L hxL
  congr 1
  apply measure_congr
  filter_upwards [ae_criticalUpperSpineTime_eq_firstStrictAbove hx hxL] with m hm
  have he : firstStrictAbove L (criticalMarkedPath x m) =
      (criticalUpperSpineTime L x m : ℕ∞) := by
    rw [← hm.2, ENat.natCast_toNat_eq_self.mpr hm.1]
  simp [he]

end BGW.BranchingRandomWalk
