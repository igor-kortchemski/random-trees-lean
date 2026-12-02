/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.ProductMeasure
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs

/-!
# Private stopped many-to-one calculation for critical binary spinal changes

Setwise stopped spine selection determines integration over each selected-address fibre on
upper-line observables. Countable partitioning over the selected address proves stopped
many-to-one for nonnegative path tests.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Function
open scoped Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalManyToOneAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalManyToOneAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private def binarySpinalManyToOneAddressPath (x : ℝ) (ω : ReproductionField) (u : Address) :
    ℕ → ℝ :=
  fun k => if k ≤ u.length then position x ω (u.take k) else 0

private def binarySpinalManyToOneObservedPath (x : ℝ)
    (obs : Address → binarySpinal_CriticalObservedReproduction) (u : Address) : ℕ → ℝ :=
  fun k => if k ≤ u.length then binarySpinalObservedPosition x obs (u.take k) else 0

private theorem binarySpinalManyToOne_measurablePath (x : ℝ) (u : Address) :
    Measurable (fun ω => binarySpinalManyToOneAddressPath x ω u) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ≤ u.length
  · simpa [binarySpinalManyToOneAddressPath, hk] using measurable_position x (u.take k)
  · simp [binarySpinalManyToOneAddressPath, hk]

private theorem binarySpinalManyToOne_measurableObservedPath (x : ℝ) (u : Address) :
    Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
      binarySpinalManyToOneObservedPath x obs u) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ≤ u.length
  · have hp : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
        binarySpinalObservedPosition x obs (u.take k)) :=
      (measurable_binarySpinalObservedPosition (u.take k)).comp
        (measurable_const.prodMk measurable_id)
    simpa [binarySpinalManyToOneObservedPath, hk] using hp
  · simp [binarySpinalManyToOneObservedPath, hk]

private theorem binarySpinalManyToOne_measurableSet_exit (L x : ℝ) (u : Address) :
    MeasurableSet {ω : ReproductionField | binarySpinal_criticalUpperExit L x ω u} := by
  have hp : MeasurableSet {ω : ReproductionField | Present (tree ω) u} :=
    (measurableSet_present u).preimage measurable_tree
  have hb : MeasurableSet {ω : ReproductionField |
      ∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L} := by
    rw [show {ω : ReproductionField | ∀ k < u.length,
      position x ω (u.take k) ∈ Set.Icc 0 L} = ⋂ k : ℕ, ⋂ (_ : k < u.length),
      {ω | position x ω (u.take k) ∈ Set.Icc 0 L} by ext ω; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_Icc.preimage (measurable_position x (u.take k))
  have he : MeasurableSet {ω : ReproductionField | L < position x ω u} :=
    measurableSet_lt measurable_const (measurable_position x u)
  change MeasurableSet ({ω : ReproductionField | Present (tree ω) u} ∩
    ({ω : ReproductionField | ∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L} ∩
      {ω : ReproductionField | L < position x ω u}))
  exact hp.inter (hb.inter he)

private theorem binarySpinalManyToOne_startWeight_pos {z : ℝ} (hz : 0 ≤ z) :
    0 < binarySpinal_criticalHighBarrierStartWeight z := by
  rw [binarySpinal_criticalHighBarrierStartWeight_eq hz]
  have hr : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
  positivity

private theorem binarySpinalManyToOne_measurable_selection_integrand {L x : ℝ}
    (u : Address) :
    Measurable (fun ω => (ENNReal.ofReal
      (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
        (if binarySpinal_criticalUpperExit L x ω u then
          ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x ω u)) else 0)) := by
  apply measurable_const.mul
  apply Measurable.ite (binarySpinalManyToOne_measurableSet_exit L x u) _ measurable_const
  exact ENNReal.measurable_ofReal.comp
    (binarySpinal_measurable_startWeight.comp (measurable_position x u))

private def binarySpinalManyToOneObservedTerm (L x : ℝ) (F : (ℕ → ℝ) → ℝ≥0∞)
    (u : Address) (obs : Address → binarySpinal_CriticalObservedReproduction) : ℝ≥0∞ :=
  if binarySpinalObservedUpperExit L x obs u then
    ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
      (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
        (binarySpinalObservedPosition x obs u)))⁻¹ *
      F (binarySpinalManyToOneObservedPath x obs u)
  else 0

private theorem binarySpinalManyToOne_measurableObservedTerm (L x : ℝ)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) (u : Address) :
    Measurable (binarySpinalManyToOneObservedTerm L x F u) := by
  apply Measurable.ite (measurableSet_binarySpinalObservedUpperExit L x u) _ measurable_const
  have hp : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
      binarySpinalObservedPosition x obs u) :=
    (measurable_binarySpinalObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hw : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
      ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
        (binarySpinalObservedPosition x obs u))) :=
    ENNReal.measurable_ofReal.comp (binarySpinal_measurable_startWeight.comp hp)
  exact (measurable_const.mul hw.inv).mul
    (hF.comp (binarySpinalManyToOne_measurableObservedPath x u))

private theorem binarySpinalManyToOne_measurableTerm (L x : ℝ)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) (u : Address) :
    Measurable[binarySpinal_criticalUpperLineMeasurableSpace L x] (fun ω =>
      if binarySpinal_criticalUpperExit L x ω u then
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x ω u)))⁻¹ * F (binarySpinalManyToOneAddressPath x ω u)
      else 0) := by
  have hm := measurable_binarySpinal_comp_comap (binarySpinal_criticalUpperLineRestriction L x)
    (binarySpinalManyToOneObservedTerm L x F u) (binarySpinalManyToOne_measurableObservedTerm L x F hF u)
  have heq : (fun ω =>
      if binarySpinal_criticalUpperExit L x ω u then
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x ω u)))⁻¹ * F (binarySpinalManyToOneAddressPath x ω u)
      else 0) = fun ω => binarySpinalManyToOneObservedTerm L x F u
        (binarySpinal_criticalUpperLineRestriction L x ω) := by
    funext ω
    by_cases he : binarySpinal_criticalUpperExit L x ω u
    · have ho : binarySpinalObservedUpperExit L x (binarySpinal_criticalUpperLineRestriction L x ω) u :=
        (binarySpinal_upperExit_iff L x ω u).mpr he
      have hpath : binarySpinalManyToOneObservedPath x (binarySpinal_criticalUpperLineRestriction L x ω) u =
          binarySpinalManyToOneAddressPath x ω u := by
        funext k
        by_cases hk : k ≤ u.length
        · simp only [binarySpinalManyToOneObservedPath, binarySpinalManyToOneAddressPath, hk, ite_eq_left]
          exact binarySpinal_position_upper_prefix ho.1.1
            (fun j hj => (he.2.1 j (hj.trans_le hk)).2) hk
        · simp [binarySpinalManyToOneObservedPath, binarySpinalManyToOneAddressPath, hk]
      have hend : binarySpinalObservedPosition x (binarySpinal_criticalUpperLineRestriction L x ω) u =
          position x ω u := by
        have h := congrFun hpath u.length
        simpa [binarySpinalManyToOneObservedPath, binarySpinalManyToOneAddressPath] using h
      unfold binarySpinalManyToOneObservedTerm
      rw [ite_eq_left he, ite_eq_left ho, hpath, hend]
    · have ho : ¬binarySpinalObservedUpperExit L x (binarySpinal_criticalUpperLineRestriction L x ω) u := by
        intro h
        exact he ((binarySpinal_upperExit_iff L x ω u).mp h)
      unfold binarySpinalManyToOneObservedTerm
      rw [ite_eq_right he, ite_eq_right ho]

  rw [heq]
  exact hm

/-- A setwise fibre-selection formula integrates every upper-line observable. -/
private theorem binarySpinalManyToOne_fibre_integral {L x : ℝ}
    (Q : Measure binarySpinal_CriticalMarkedField)
    (a : binarySpinal_CriticalMarkedField → Address) (ha : Measurable a)
    (d : Address → ReproductionField → ℝ≥0∞) (hd : ∀ u, Measurable (d u))
    (hselection : ∀ (B : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] B → ∀ u : Address,
      Q {m | m.1 ∈ B ∧ a m = u} = ∫⁻ ω in B, d u ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A)
    (g : ReproductionField → ℝ≥0∞)
    (hg : Measurable[binarySpinal_criticalUpperLineMeasurableSpace L x] g) (u : Address) :
    (∫⁻ m in {m | m.1 ∈ A ∧ a m = u}, g m.1 ∂Q) =
      ∫⁻ ω in A, d u ω * g ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let S : Set binarySpinal_CriticalMarkedField := {m | m.1 ∈ A ∧ a m = u}
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let hle : binarySpinal_criticalUpperLineMeasurableSpace L x ≤
      (inferInstance : MeasurableSpace ReproductionField) :=
    (binarySpinal_measurableUpperLineRestriction L x).comap_le
  have hA' : MeasurableSet A := hle A hA
  have hS : MeasurableSet S := (hA'.preimage measurable_fst).inter
    ((measurableSet_singleton u).preimage ha)
  let ν : @Measure ReproductionField (binarySpinal_criticalUpperLineMeasurableSpace L x) :=
    ((Q.restrict S).map Prod.fst).trim hle
  let ρ : @Measure ReproductionField (binarySpinal_criticalUpperLineMeasurableSpace L x) :=
    ((μ.restrict A).withDensity (d u)).trim hle
  have hνρ : ν = ρ := by
    dsimp only [ν, ρ]
    refine @Measure.ext _ (binarySpinal_criticalUpperLineMeasurableSpace L x) _ _ ?_
    intro B hB
    have hB' : MeasurableSet B := hle B hB
    change ((Q.restrict S).map Prod.fst).trim hle B =
      ((μ.restrict A).withDensity (d u)).trim hle B
    rw [trim_measurableSet_eq hle hB, trim_measurableSet_eq hle hB,
      Measure.map_apply measurable_fst hB',
      Measure.restrict_apply (hB'.preimage measurable_fst),
      withDensity_apply _ hB', Measure.restrict_restrict hB']
    calc
      Q (Prod.fst ⁻¹' B ∩ S) = Q {m | m.1 ∈ A ∩ B ∧ a m = u} := by
        congr 1
        ext m
        simp only [Set.mem_inter_iff, Set.mem_preimage, S, Set.mem_ofPred_eq]
        tauto
      _ = ∫⁻ ω in A ∩ B, d u ω ∂μ := hselection (A ∩ B) (hA.inter hB) u
      _ = ∫⁻ ω in B ∩ A, d u ω ∂μ := by rw [Set.inter_comm]
  calc
    (∫⁻ m in S, g m.1 ∂Q) = ∫⁻ ω, g ω ∂(Q.restrict S).map Prod.fst :=
      (lintegral_map (hg.mono hle le_rfl) measurable_fst).symm
    _ = ∫⁻ ω, g ω ∂ν := (lintegral_trim hle hg).symm
    _ = ∫⁻ ω, g ω ∂ρ := by rw [hνρ]
    _ = ∫⁻ ω, g ω ∂(μ.restrict A).withDensity (d u) := lintegral_trim hle hg
    _ = ∫⁻ ω in A, d u ω * g ω ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (hd u) (hg.mono hle le_rfl)]
      rfl

private theorem binarySpinalManyToOne_cancel {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (F : ℝ≥0∞) (u : Address) (ω : ReproductionField) :
    (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
        (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
          (position x ω u)))⁻¹ * F) *
      ((ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
        (if binarySpinal_criticalUpperExit L x ω u then
          ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x ω u)) else 0)) =
      if binarySpinal_criticalUpperExit L x ω u then F else 0 := by
  let c := ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x)
  let w := ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (position x ω u))
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (binarySpinalManyToOne_startWeight_pos hx)
  by_cases he : binarySpinal_criticalUpperExit L x ω u
  · have hz : 0 ≤ position x ω u := by linarith [he.2.2]
    have hw : w ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
      (binarySpinalManyToOne_startWeight_pos hz)
    simp only [he, ite_eq_left]
    change (c * w⁻¹ * F) * (c⁻¹ * w) = F
    calc
      (c * w⁻¹ * F) * (c⁻¹ * w) = F * (c * c⁻¹) * (w⁻¹ * w) := by ac_rfl
      _ = F := by
        rw [ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top,
          ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top]
        simp
  · simp [he]

/-- Stopped many-to-one follows from stopped spine selection by the countable address
partition. -/
private theorem binarySpinal_manyToOne {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (Q : Measure binarySpinal_CriticalMarkedField) (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] A)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hstop : ∀ᵐ m ∂Q, binarySpinal_criticalUpperExit L x m.1
      (binarySpinal_criticalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m)))
    (hselection : ∀ (B : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalUpperLineMeasurableSpace L x] B → ∀ u : Address,
      Q {m | m.1 ∈ B ∧ binarySpinal_criticalSpineAddress m.2
        (binarySpinal_criticalUpperSpineTime L x m) = u} =
        ∫⁻ ω in B, (ENNReal.ofReal
          (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
            (if binarySpinal_criticalUpperExit L x ω u then
              ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
                (position x ω u)) else 0)
          ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    (∫⁻ ω in A, ∑' u : Address, if binarySpinal_criticalUpperExit L x ω u then
        F (binarySpinalManyToOneAddressPath x ω u) else 0
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ m in {m | m.1 ∈ A},
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x m.1 (binarySpinal_criticalSpineAddress m.2
              (binarySpinal_criticalUpperSpineTime L x m)))))⁻¹ *
          F (binarySpinalManyToOneAddressPath x m.1
            (binarySpinal_criticalSpineAddress m.2
              (binarySpinal_criticalUpperSpineTime L x m))) ∂Q := by
  let stopAddress : binarySpinal_CriticalMarkedField → Address := fun m =>
    binarySpinal_criticalSpineAddress m.2 (binarySpinal_criticalUpperSpineTime L x m)
  let S : Address → Set binarySpinal_CriticalMarkedField := fun u =>
    {m | m.1 ∈ A ∧ stopAddress m = u}
  have hfibre (u : Address) : MeasurableSet (stopAddress ⁻¹' {u}) := by
    rw [show stopAddress ⁻¹' {u} = ⋃ n : ℕ, {m |
      binarySpinal_criticalUpperSpineTime L x m = n ∧
        binarySpinal_criticalSpineAddress m.2 n = u} by
      ext m
      simp [stopAddress]]
    apply MeasurableSet.iUnion
    intro n
    exact ((measurableSet_singleton n).preimage
      (binarySpinal_measurable_criticalUpperSpineTime L x)).inter
      ((measurableSet_singleton u).preimage
        ((binarySpinal_measurable_criticalSpineAddress n).comp measurable_snd))
  have hstopAddress : Measurable stopAddress := by
    intro s _
    rw [show stopAddress ⁻¹' s = ⋃ u : Address, ⋃ (_ : u ∈ s),
      stopAddress ⁻¹' {u} by ext m; simp]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ => hfibre u
  have hdisjoint : Pairwise (Disjoint on S) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro m hmu hmv
    exact huv (hmu.2.symm.trans hmv.2)
  have hcover : (⋃ u, S u) = {m | m.1 ∈ A} := by
    ext m
    simp [S]
  have hA' : MeasurableSet A :=
    (binarySpinal_measurableUpperLineRestriction L x).comap_le A hA
  have hS (u : Address) : MeasurableSet (S u) := (hA'.preimage measurable_fst).inter
    ((measurableSet_singleton u).preimage hstopAddress)
  have hper (u : Address) :
      (∫⁻ m in S u,
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x m.1 (stopAddress m))))⁻¹ *
          F (binarySpinalManyToOneAddressPath x m.1 (stopAddress m)) ∂Q) =
        ∫⁻ ω in A, if binarySpinal_criticalUpperExit L x ω u then
          F (binarySpinalManyToOneAddressPath x ω u) else 0
          ∂fieldLaw sharedShiftCriticalBinaryLaw := by
    let g : ReproductionField → ℝ≥0∞ := fun ω =>
      if binarySpinal_criticalUpperExit L x ω u then
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x ω u)))⁻¹ * F (binarySpinalManyToOneAddressPath x ω u)
      else 0
    have hg : Measurable[binarySpinal_criticalUpperLineMeasurableSpace L x] g :=
      binarySpinalManyToOne_measurableTerm L x F hF u
    calc
      _ = ∫⁻ m in S u, g m.1 ∂Q := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hstop, ae_restrict_mem (hS u)] with m hmexit hm
        change m.1 ∈ A ∧ stopAddress m = u at hm
        have he : binarySpinal_criticalUpperExit L x m.1 u := by
          rwa [← hm.2]
        simp [g, he, hm.2]
      _ = ∫⁻ ω in A, (ENNReal.ofReal
          (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
            (if binarySpinal_criticalUpperExit L x ω u then
              ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
                (position x ω u)) else 0) * g ω
          ∂fieldLaw sharedShiftCriticalBinaryLaw :=
        binarySpinalManyToOne_fibre_integral Q stopAddress hstopAddress _
          binarySpinalManyToOne_measurable_selection_integrand hselection A hA g hg u
      _ = _ := by
        apply lintegral_congr
        intro ω
        by_cases he : binarySpinal_criticalUpperExit L x ω u
        · simp only [g, he, ite_eq_left]
          rw [mul_comm]
          simpa only [ite_eq_left he] using binarySpinalManyToOne_cancel hx hxL
            (F (binarySpinalManyToOneAddressPath x ω u)) u ω
        · simp [g, he]
  calc
    _ = ∑' u : Address, ∫⁻ m in S u,
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x m.1 (stopAddress m))))⁻¹ *
          F (binarySpinalManyToOneAddressPath x m.1 (stopAddress m)) ∂Q := by
      rw [lintegral_tsum]
      · exact tsum_congr fun u => (hper u).symm
      · intro u
        exact (Measurable.ite (binarySpinalManyToOne_measurableSet_exit L x u)
          (hF.comp (binarySpinalManyToOne_measurablePath x u)) measurable_const).aemeasurable
    _ = ∫⁻ m in ⋃ u, S u,
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) *
          (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
            (position x m.1 (stopAddress m))))⁻¹ *
          F (binarySpinalManyToOneAddressPath x m.1 (stopAddress m)) ∂Q :=
      (lintegral_iUnion hS hdisjoint _).symm
    _ = _ := by rw [hcover]

end BGW.BranchingRandomWalk
