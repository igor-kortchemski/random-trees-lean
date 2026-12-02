/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCemeteryEval
import BGW.Probability.TimeChange.LogJumpGeneratorAuxProcessBase
import BGW.Skorokhod.MeasurableExtrema
import BGW.Skorokhod.MeasurableMaps

/-!
# Real transport of nonexploding [BertoinKortchemski2016] paths

A finite terminal value gives a finite prefix of the jump chain on the entire horizon.
A measurable clipping bound chosen from the cemetery path implements the real transport.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange

open BGW.Skorokhod

private def upperBoundPath {T : ℝ} (k : ℕ) (p : CemeteryPath T) : Prop :=
  ∀ t, p.1 t ≤ ((k : ℝ) : WithTop ℝ)

private theorem measurableSet_upperBoundPath (T : ℝ) (hT : 0 ≤ T) (k : ℕ) :
    MeasurableSet {p : CemeteryPath T | upperBoundPath k p} := by
  let H := cemeteryClippedPath (T := T) ((k : ℝ) + 1)
  let J : Set (Icc (0 : ℝ) T) := univ
  have hj : J.OrdConnected := ordConnected_univ
  have hM : Measurable (fun p : CemeteryPath T => ⨆ t : J, H p t) :=
    (measurable_iSup_eval hj).comp (measurable_cemeteryClippedPath hT _)
  convert hM measurableSet_Iic using 1
  ext p
  let _ : Nonempty J := ⟨⟨⟨0, le_rfl, hT⟩, mem_univ _⟩⟩
  have hbound : BddAbove (range (fun t : J => H p t)) :=
    (isBounded_range (H p)).bddAbove.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t.1, rfl⟩)
  change (∀ t, p.1 t ≤ ((k : ℝ) : WithTop ℝ)) ↔ (⨆ t : J, H p t) ≤ (k : ℝ)
  rw [ciSup_le_iff hbound]
  constructor
  · intro hp t
    exact not_lt.mp (fun h => (not_lt_of_ge (hp t.1))
      ((cemeteryClip_lt_iff (by linarith : (k : ℝ) < k + 1) (p.1 t.1)).mp h))
  · intro hp t
    exact not_lt.mp (fun h =>
      (not_lt_of_ge (hp ⟨t, mem_univ _⟩))
        ((cemeteryClip_lt_iff (by linarith : (k : ℝ) < k + 1) (p.1 t)).mpr h))

private def realTransportBoundPredicate {T : ℝ} (p : CemeteryPath T) (k : ℕ) : Prop :=
  upperBoundPath k p ∨ (k = 0 ∧ ¬ ∃ j, upperBoundPath j p)

private theorem exists_realTransportBound (T : ℝ) (p : CemeteryPath T) :
    ∃ k, realTransportBoundPredicate p k := by
  by_cases h : ∃ k, upperBoundPath k p
  · rcases h with ⟨k, hk⟩
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

private noncomputable def realTransportBound {T : ℝ} (p : CemeteryPath T) : ℕ := by
  classical
  exact Nat.find (exists_realTransportBound T p)

private theorem measurable_realTransportBound {T : ℝ} (hT : 0 ≤ T) :
    Measurable (realTransportBound (T := T)) := by
  classical
  apply measurable_find (exists_realTransportBound T)
  intro k
  have hB := measurableSet_upperBoundPath T hT k
  have hA : MeasurableSet {p : CemeteryPath T | ∃ j, upperBoundPath j p} := by
    rw [show {p : CemeteryPath T | ∃ j, upperBoundPath j p} =
      ⋃ j, {p | upperBoundPath j p} by ext p; simp]
    exact MeasurableSet.iUnion (measurableSet_upperBoundPath T hT)
  exact hB.union ((MeasurableSet.const (k = 0)).inter hA.compl)

private noncomputable def realTransport {T : ℝ} (p : CemeteryPath T) : D T ℝ :=
  cemeteryClippedPath (realTransportBound p : ℝ) p

private theorem measurable_realTransport {T : ℝ} (hT : 0 ≤ T) :
    Measurable (realTransport (T := T)) := by
  intro s hs
  have heq : realTransport ⁻¹' s =
      ⋃ k, realTransportBound ⁻¹' {k} ∩ (cemeteryClippedPath (k : ℝ)) ⁻¹' s := by
    ext p
    simp only [mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨realTransportBound p, rfl, h⟩,
      fun ⟨k, hk, h⟩ => by
        change cemeteryClippedPath (realTransportBound p : ℝ) p ∈ s
        rwa [hk]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k =>
    ((measurable_realTransportBound hT) (measurableSet_singleton k)).inter
      ((measurable_cemeteryClippedPath hT _) hs)

private theorem realTransport_eval {T : ℝ} {p : CemeteryPath T}
    (hp : ∃ B : ℝ, ∀ t, p.1 t ≤ (B : WithTop ℝ)) (t : Icc (0 : ℝ) T) :
    realTransport p t = (p.1 t).recTopCoe 0 id := by
  classical
  obtain ⟨B, hB⟩ := hp
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hbound : ∃ k, upperBoundPath k p :=
    ⟨k, fun s => (hB s).trans (WithTop.coe_le_coe.mpr hk.le)⟩
  have hspec := Nat.find_spec (exists_realTransportBound T p)
  have hle : p.1 t ≤ ((realTransportBound p : ℝ) : WithTop ℝ) :=
    (hspec.resolve_right fun h => h.2 hbound) t
  change (min (p.1 t) (((realTransportBound p : ℝ)) : WithTop ℝ)).untopD 0 = _
  rw [min_eq_left hle]
  cases p.1 t <;> rfl

private theorem ae_upperBound_minimal {data : LogJumpGeneratorData} {n : ℕ} {x : ℝ}
    (Q : MinimalCemeteryProcess data n x) (T : ℝ≥0)
    (hno : ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))), ∀ t, p.1 t ≠ ⊤) :
    ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))),
      ∃ B : ℝ, ∀ t, p.1 t ≤ (B : WithTop ℝ) := by
  classical
  let m := (canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ)).prod
    iidUnitExponentialLaw
  let e : Icc (0 : ℝ) (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
  have hreg :
      ∀ᵐ w ∂m, (Q.path T w).1 e ≠ ⊤ := by
    apply ae_of_ae_map (Q.measurable_path T).aemeasurable (p := fun p => p.1 e ≠ ⊤)
    rw [← Q.law_eq T]
    exact hno.mono fun _ h => h e
  have hgoal :
      ∀ᵐ w ∂m, ∃ k : ℕ, upperBoundPath k (Q.path T w) := by
    filter_upwards [Q.path_eval T, hreg] with w hw he
    have htime : ∃ k, ENNReal.ofReal (T : ℝ) <
        cemeteryJumpTime w.1 (cemeteryRate data n) w.2 (k + 1) := by
      by_contra hn
      apply he
      rw [hw e]
      unfold minimalCemeteryPathValue
      exact dite_eq_right hn
    let j := Nat.find htime
    let values := (Finset.range (j + 1)).image fun i => (w.1 i).untopD 0
    have hv : values.Nonempty := ⟨_, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (values.max' hv)
    refine ⟨k, fun t => ?_⟩
    have hlt : ∃ l, ENNReal.ofReal t.1 <
        cemeteryJumpTime w.1 (cemeteryRate data n) w.2 (l + 1) :=
      ⟨j, (ENNReal.ofReal_le_ofReal t.2.2).trans_lt (Nat.find_spec htime)⟩
    have hle : Nat.find hlt ≤ j :=
      Nat.find_min' hlt ((ENNReal.ofReal_le_ofReal t.2.2).trans_lt (Nat.find_spec htime))
    have hz : (Q.path T w).1 t = w.1 (Nat.find hlt) := by
      rw [hw t]
      unfold minimalCemeteryPathValue
      exact dite_eq_left hlt
    have hne : w.1 (Nat.find hlt) ≠ ⊤ := by
      intro h
      exact he ((Q.path T w).2.2 t e (hz.trans h) t.2.2)
    have hmem : ((w.1 (Nat.find hlt)).untopD 0) ∈ values :=
      Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
    rw [hz]
    have hb : (w.1 (Nat.find hlt)).untopD 0 ≤ (k : ℝ) :=
      (Finset.le_max' _ _ hmem).trans hk.le
    cases hwi : w.1 (Nat.find hlt) with
    | top => exact (hne hwi).elim
    | coe v => exact WithTop.coe_le_coe.mpr (by simpa [hwi] using hb)
  have hm : MeasurableSet {p : CemeteryPath (T : ℝ) | ∃ k, upperBoundPath k p} := by
    rw [show {p : CemeteryPath (T : ℝ) | ∃ k, upperBoundPath k p} =
      ⋃ k, {p | upperBoundPath k p} by ext p; simp]
    exact MeasurableSet.iUnion (measurableSet_upperBoundPath _ T.coe_nonneg)
  have hpush :=
    (ae_map_iff (Q.measurable_path T).aemeasurable
      (p := fun p => ∃ k, upperBoundPath k p) hm).2 hgoal
  rw [← Q.law_eq T] at hpush
  exact hpush.mono fun _ ⟨k, hk⟩ => ⟨k, hk⟩

theorem LogJumpApproximation.realTransportFamily_of_minimal {data : LogJumpGeneratorData} {n : ℕ} {x : ℝ}
    (Q : MinimalCemeteryProcess data n x)
    (hno : ∀ T : ℝ≥0, ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))),
      ∀ t, p.1 t ≠ ⊤) :
    ∃ law : ∀ T : ℝ≥0, ProbabilityMeasure (D (T : ℝ) ℝ),
      (∀ S T : ℝ≥0, ∀ h : (S : ℝ) ≤ (T : ℝ), (law T).map (restrict h) = law S) ∧
        ∀ T : ℝ≥0, ∃ F : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ,
          Measurable F ∧ (law T : Measure _) = (Q.law T : Measure _).map F ∧
          ∀ᵐ p ∂(Q.law T : Measure _), ∀ t, F p t = (p.1 t).recTopCoe 0 id := by
  let m := (canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ)).prod
    iidUnitExponentialLaw
  let law (T : ℝ≥0) : ProbabilityMeasure (D (T : ℝ) ℝ) := (Q.law T).map realTransport
  have hmeasure (T : ℝ≥0) :
      (law T : Measure (D (T : ℝ) ℝ)) = (Q.law T : Measure _).map realTransport :=
    ProbabilityMeasure.toMeasure_map _
  have hae (T : ℝ≥0) :
      ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))), ∀ t,
        realTransport p t = (p.1 t).recTopCoe 0 id :=
    (ae_upperBound_minimal Q T (hno T)).mono fun _ hp => realTransport_eval hp
  refine ⟨law, ?_, fun T => ⟨realTransport, measurable_realTransport T.coe_nonneg,
    hmeasure T, hae T⟩⟩
  intro S T h
  apply ProbabilityMeasure.toMeasure_injective
  have heq (U : ℝ≥0) : (law U : Measure _) =
      m.map (realTransport ∘ Q.path U) := by
    rw [hmeasure, Q.law_eq U, Measure.map_map (measurable_realTransport U.coe_nonneg)
      (Q.measurable_path U)]
  have hmeas (U : ℝ≥0) : Measurable (realTransport ∘ Q.path U) :=
    (measurable_realTransport U.coe_nonneg).comp (Q.measurable_path U)
  have hsource (U : ℝ≥0) : ∀ᵐ w ∂m, ∀ t,
      realTransport (Q.path U w) t = ((Q.path U w).1 t).recTopCoe 0 id := by
    apply ae_of_ae_map (Q.measurable_path U).aemeasurable
      (p := fun p => ∀ t, realTransport p t = (p.1 t).recTopCoe 0 id)
    rw [← Q.law_eq U]
    exact hae U
  change (law T : Measure (D (T : ℝ) ℝ)).map (restrict h) =
    (law S : Measure (D (S : ℝ) ℝ))
  rw [heq T, heq S, Measure.map_map (measurable_restrict h) (hmeas T)]
  apply Measure.map_congr
  filter_upwards [hsource S, hsource T, Q.path_eval S, Q.path_eval T] with w hs ht hS hT
  ext t
  change realTransport (Q.path T w) ⟨t.1, t.2.1, t.2.2.trans h⟩ =
    realTransport (Q.path S w) t
  rw [ht, hs, hT, hS]

end BGW.Probability.TimeChange
