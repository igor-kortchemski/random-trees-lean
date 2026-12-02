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
import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProduct
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxGeneration
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxWalk
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Private proof implementations for critical binary spinal changes

This module contains proof-only implementations and raw-definition counterparts used to keep
the public interface module small. Every declaration is private to the implementation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal
open scoped Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem binarySpinal_measurable_criticalOffSpineFields (L x : ℝ) :
    Measurable (binarySpinal_criticalOffSpineFields L x) := by
  classical
  apply Measurable.of_eval
  rintro ⟨k, j⟩
  apply Measurable.of_eval
  intro u
  have hd := binarySpinal_measurable_criticalStoppedSpineData L x
  have ht : Measurable (fun m => binarySpinal_criticalUpperSpineTime L x m) :=
    binarySpinal_measurable_criticalUpperSpineTime L x
  have hdir : Measurable (fun m => (binarySpinal_criticalStoppedSpineData L x m).2.1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp hd))
  have hobs : Measurable (fun m => (binarySpinal_criticalStoppedSpineData L x m).2.2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp hd))
  have hcount : Measurable (fun m =>
      (binarySpinalObservationValue ((binarySpinal_criticalStoppedSpineData L x m).2.2 k)).1) :=
    measurable_fst.comp (measurable_binarySpinalObservationValue.comp hobs)
  have hact : MeasurableSet {m | binarySpinal_criticalOffSpineSibling
      (binarySpinal_criticalStoppedSpineData L x m) (k, j)} := by
    by_cases hj : 1 ≤ j
    · have heq : {m | binarySpinal_criticalOffSpineSibling
        (binarySpinal_criticalStoppedSpineData L x m) (k, j)} =
          {m | k < binarySpinal_criticalUpperSpineTime L x m ∧
            j ≠ (binarySpinal_criticalStoppedSpineData L x m).2.1 k ∧
            j ≤ (binarySpinalObservationValue ((binarySpinal_criticalStoppedSpineData L x m).2.2
              k)).1} := by
        ext m
        by_cases hk : k < binarySpinal_criticalUpperSpineTime L x m <;>
          simp [binarySpinal_criticalOffSpineSibling, binarySpinal_criticalStoppedSpineData, hk, hj,
            binarySpinalObservationValue, restrictActive_count]
      rw [heq]
      convert ((measurableSet_lt
          (show Measurable (fun _ : binarySpinal_CriticalMarkedField => k) from measurable_const)
            ht).inter
        (measurableSet_eq_fun
          (show Measurable (fun _ : binarySpinal_CriticalMarkedField => j) from measurable_const)
          hdir).compl).inter
        (measurableSet_le
          (show Measurable (fun _ : binarySpinal_CriticalMarkedField => j) from measurable_const)
            hcount) using 1
      ext m
      simp [binarySpinal_criticalStoppedSpineData, and_assoc]
    · have heq : {m | binarySpinal_criticalOffSpineSibling
        (binarySpinal_criticalStoppedSpineData L x m) (k, j)} =
          (∅ : Set binarySpinal_CriticalMarkedField) := by
        ext m
        simp [binarySpinal_criticalOffSpineSibling, hj]
      rw [heq]
      exact MeasurableSet.empty
  have haddr : Measurable (fun m : binarySpinal_CriticalMarkedField =>
      binarySpinal_criticalSpineAddress m.2 k ++ [j]) :=
    (measurable_of_countable (fun p : Address × ℕ => p.1 ++ [p.2])).comp
      (((binarySpinal_measurable_criticalSpineAddress k).comp measurable_snd).prodMk
        measurable_const)
  have heval : Measurable (fun m : binarySpinal_CriticalMarkedField =>
      m.1 ((binarySpinal_criticalSpineAddress m.2 k ++ [j]) ++ u)) :=
    measurable_binarySpinal_reproduction_address.comp (measurable_fst.prodMk
      ((measurable_of_countable (fun p : Address × Address => p.1 ++ p.2)).comp
        (haddr.prodMk measurable_const)))
  unfold binarySpinal_criticalOffSpineFields
  simp only [ite_apply]
  exact Measurable.ite hact
    (by simpa only [binarySpinal_criticalDescendantField_apply, List.append_assoc] using heval)
    measurable_const


private theorem binarySpinal_measurable_criticalOffSpineAttachLaw :
  Measurable binarySpinal_criticalOffSpineAttachLaw := by
  classical
  have hprod : Measurable binarySpinal_criticalOffSpineProductLaw := by
    unfold binarySpinal_criticalOffSpineProductLaw
    apply measurable_binarySpinal_infinitePi
    intro kj
    exact Measurable.ite (binarySpinal_measurableSet_offSpineSibling kj)
      measurable_const measurable_const
  exact measurable_binarySpinal_map_of_joint_kernel _ hprod _ measurable_id


private theorem binarySpinal_measurable_criticalTiltedGenerationDensity (x : ℝ) (n : ℕ) :
    Measurable[binarySpinal_criticalGenerationMeasurableSpace n]
      (binarySpinal_criticalTiltedGenerationDensity x n) := by
  classical
  refine @measurable_binarySpinal_tsum ReproductionField
    (binarySpinal_criticalGenerationMeasurableSpace n)
    (fun u ω => binarySpinal_criticalTiltedVertexWeight x n ω u) (fun u => ?_)
  by_cases hu : u.length = n
  · have hpres : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n]
        {ω | binarySpinalObservedPresent (binarySpinal_criticalGenerationRestriction n ω) u} :=
      measurableSet_binarySpinal_preimage_comap _ _ (measurableSet_binarySpinalObservedPresent u)
    have hv : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
        binarySpinalObservedPosition x obs u) :=
      (measurable_binarySpinalObservedPosition u).comp (measurable_const.prodMk measurable_id)
    have hpos : Measurable[binarySpinal_criticalGenerationMeasurableSpace n]
        (fun ω => binarySpinalObservedPosition x (binarySpinal_criticalGenerationRestriction n ω) u) :=
      measurable_binarySpinal_comp_comap _ _ hv
    have heq : (fun ω => binarySpinal_criticalTiltedVertexWeight x n ω u) = fun ω =>
        if binarySpinalObservedPresent (binarySpinal_criticalGenerationRestriction n ω) u then
          ENNReal.ofReal (Real.exp (binarySpinal_criticalBinaryTilt *
            (binarySpinalObservedPosition x (binarySpinal_criticalGenerationRestriction n ω) u -
              x))) else
              0 := by
      funext ω
      by_cases hp : Present (tree ω) u
      · have hpobs := (binarySpinal_observedPresent_criticalGenerationRestriction n u hu.le ω).mpr hp
        have hposval := binarySpinal_observedPosition_criticalGenerationRestriction n u hu.le x ω hp
        simp [binarySpinal_criticalTiltedVertexWeight, hu, hp, hpobs, hposval]
      · have hpobs := (binarySpinal_observedPresent_criticalGenerationRestriction n u hu.le ω).not.mpr hp
        simp [binarySpinal_criticalTiltedVertexWeight, hu, hp, hpobs]
    rw [heq]
    exact Measurable.ite hpres (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hpos.sub measurable_const)))) measurable_const
  · simp [binarySpinal_criticalTiltedVertexWeight, hu]

private theorem binarySpinal_measurable_criticalPositiveGenerationDensity (x : ℝ) (n : ℕ) :
    Measurable[binarySpinal_criticalGenerationMeasurableSpace n]
      (binarySpinal_criticalPositiveGenerationDensity x n) := by
  classical
  apply measurable_const.mul
  refine @measurable_binarySpinal_tsum ReproductionField
    (binarySpinal_criticalGenerationMeasurableSpace n)
    (fun u ω => if u.length = n then
      ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) else 0) (fun u => ?_)
  by_cases hu : u.length = n
  · have hpres : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n]
        {ω | binarySpinalObservedPresent (binarySpinal_criticalGenerationRestriction n ω) u} :=
      measurableSet_binarySpinal_preimage_comap _ _ (measurableSet_binarySpinalObservedPresent u)
    have hpos : Measurable[binarySpinal_criticalGenerationMeasurableSpace n]
        (fun ω => binarySpinalObservedPosition x (binarySpinal_criticalGenerationRestriction n ω) u)
          := by
      have hv : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
          binarySpinalObservedPosition x obs u) :=
        (measurable_binarySpinalObservedPosition u).comp (measurable_const.prodMk measurable_id)
      exact measurable_binarySpinal_comp_comap _ _ hv
    have hsurv : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] {ω |
        ∀ k : Fin (u.length + 1), 0 ≤ binarySpinalObservedPosition x
          (binarySpinal_criticalGenerationRestriction n ω) (u.take k.val)} := by
      have heq : {ω : ReproductionField | ∀ k : Fin (u.length + 1),
          0 ≤ binarySpinalObservedPosition x (binarySpinal_criticalGenerationRestriction n ω)
            (u.take k.val)} =
          ⋂ k : Fin (u.length + 1), {ω | 0 ≤ binarySpinalObservedPosition x
            (binarySpinal_criticalGenerationRestriction n ω) (u.take k.val)} := by ext ω; simp
      rw [heq]
      apply MeasurableSet.iInter
      intro k
      have hv : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
          binarySpinalObservedPosition x obs (u.take k.val)) :=
        (measurable_binarySpinalObservedPosition (u.take k.val)).comp
          (measurable_const.prodMk measurable_id)
      exact measurableSet_le measurable_const (measurable_binarySpinal_comp_comap _ _ hv)
    have heq : (fun ω => ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u)) =
      fun ω =>
        if binarySpinalObservedPresent (binarySpinal_criticalGenerationRestriction n ω) u ∧
          ∀ k : Fin (u.length + 1), 0 ≤ binarySpinalObservedPosition x
            (binarySpinal_criticalGenerationRestriction n ω) (u.take k.val) then
            ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight
              (binarySpinalObservedPosition x (binarySpinal_criticalGenerationRestriction n ω) u))
                else 0 := by
      funext ω
      by_cases hp : Present (tree ω) u
      · have hpobs := (binarySpinal_observedPresent_criticalGenerationRestriction n u hu.le ω).mpr hp
        have hposval := binarySpinal_observedPosition_criticalGenerationRestriction n u hu.le x ω hp
        have hlen (k : Fin (u.length + 1)) : (u.take k.val).length ≤ n := by
          simp only [List.length_take]
          omega
        have hs : SurvivesAt x ω u ↔ ∀ k : Fin (u.length + 1),
            0 ≤ binarySpinalObservedPosition x (binarySpinal_criticalGenerationRestriction n ω) (u.take
              k.val) := by
          constructor
          · intro h k
            rw [binarySpinal_observedPosition_criticalGenerationRestriction n _ (hlen k) x ω
              (binarySpinal_present_take hp k.val)]
            exact h k
          · intro h k
            have hk := h k
            rw [binarySpinal_observedPosition_criticalGenerationRestriction n _ (hlen k) x ω
              (binarySpinal_present_take hp k.val)] at hk
            exact hk
        simp [binarySpinal_criticalPositiveVertexWeight, hp, hpobs, hposval, hs]
        split_ifs <;> simp
      · have hpobs := (binarySpinal_observedPresent_criticalGenerationRestriction n u hu.le ω).not.mpr hp
        simp [binarySpinal_criticalPositiveVertexWeight, hp, hpobs]
    simp only [hu, ↓reduceIte]
    rw [heq]
    exact Measurable.ite (hpres.inter hsurv)
      (ENNReal.measurable_ofReal.comp (binarySpinal_measurable_startWeight.comp hpos))
        measurable_const
  · simp [hu]

private theorem binarySpinal_measurable_criticalPositiveWalkKernel :
  Measurable binarySpinal_criticalPositiveWalkKernel := by
  classical
  let _ : IsProbabilityMeasure binarySpinal_criticalBinaryStepLaw :=
    binarySpinal_criticalBinaryStepLaw_probability
  unfold binarySpinal_criticalPositiveWalkKernel
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) _ measurable_const
  apply measurable_binarySpinal_withDensity
  have hleft : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hweight := binarySpinal_measurable_walkWeight.comp hleft
  have hfrac : Measurable (fun p : ℝ × ℝ =>
    binarySpinal_criticalPositiveWalkWeight (p.1 + p.2) /
      binarySpinal_criticalPositiveWalkWeight p.1) :=
    hweight.div (binarySpinal_measurable_walkWeight.comp measurable_fst)
  have hm : Measurable (fun p : ℝ × ℝ => if 0 ≤ p.1 + p.2 then
      ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (p.1 + p.2) /
        binarySpinal_criticalPositiveWalkWeight p.1) else 0) :=
    Measurable.ite (measurableSet_le measurable_const hleft)
      (ENNReal.measurable_ofReal.comp hfrac) measurable_const
  simpa only [apply_ite, ENNReal.ofReal_zero] using hm

private theorem binarySpinal_measurable_criticalTiltedStoppedDensity (L x : ℝ) :
    Measurable[binarySpinal_criticalUpperLineMeasurableSpace L x]
      (binarySpinal_criticalTiltedStoppedDensity L x) := by
  classical
  refine @measurable_binarySpinal_tsum ReproductionField
    (binarySpinal_criticalUpperLineMeasurableSpace L x)
    (fun u ω => if binarySpinal_criticalFirstUpperExit L x ω u then
      ENNReal.ofReal (Real.exp (binarySpinal_criticalBinaryTilt * (position x ω u - x))) else 0)
    (fun u => ?_)
  let term : (Address → binarySpinal_CriticalObservedReproduction) → ℝ≥0∞ := fun obs =>
    if binarySpinalObservedFirstUpper L x obs u then ENNReal.ofReal (Real.exp
      (binarySpinal_criticalBinaryTilt * (binarySpinalObservedPosition x obs u - x))) else 0
  have hpos : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
      binarySpinalObservedPosition x obs u) :=
    (measurable_binarySpinalObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hterm : Measurable term := Measurable.ite
    (measurableSet_binarySpinalObservedFirstUpper L x u)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hpos.sub measurable_const)))) measurable_const
  have hm := measurable_binarySpinal_comp_comap (binarySpinal_criticalUpperLineRestriction L x) term hterm
  convert hm using 1
  funext ω
  change (if binarySpinal_criticalFirstUpperExit L x ω u then ENNReal.ofReal (Real.exp
    (binarySpinal_criticalBinaryTilt * (position x ω u - x))) else 0) =
      term (binarySpinalUpperLineRestriction L x ω)
  by_cases hf : binarySpinal_criticalFirstUpperExit L x ω u
  · have ho : binarySpinalObservedFirstUpper L x (binarySpinalUpperLineRestriction L x ω) u :=
      (binarySpinal_firstUpper_iff L x ω u).mpr hf
    have hp := binarySpinal_observedPosition_upper L x ω u hf.2.1 ho.1
    simp only [term, hf, ho, hp]
  · have ho : ¬binarySpinalObservedFirstUpper L x (binarySpinalUpperLineRestriction L x ω) u := by
      intro h
      exact hf ((binarySpinal_firstUpper_iff L x ω u).mp h)
    simp [term, hf, ho]

private theorem binarySpinal_criticalPositiveStoppedDensity_eq_lintegral (L x : ℝ) (ω :
  ReproductionField) :
    binarySpinal_criticalPositiveStoppedDensity L x ω =
      (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
        ∫⁻ z, ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (L + z))
          ∂binarySpinal_highBarrierOvershootMeasure L x ω := by
  classical
  have hpos (u : Address) : L + (position x ω u - L) = position x ω u := by ring
  have hgen (n : ℕ) :
      (∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (L + (position x ω u - L)))) =
      ∑' u : Address, if u.length = n ∧ binarySpinal_criticalUpperExit L x ω u then
        ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (position x ω u)) else 0 := by
    rw [tsum_eq_sum (s := (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u))]
    · apply Finset.sum_congr rfl
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hg := (mem_generation (tree ω) n u).mp hu'.1
      have hc : u.length = n ∧ binarySpinal_criticalUpperExit L x ω u :=
        ⟨hg.2, hg.1, hu'.2⟩
      simp only [hpos, hc, and_self, ite_true]
    · intro u hu
      have hn : ¬(u.length = n ∧ binarySpinal_criticalUpperExit L x ω u) := by
        intro hc
        apply hu
        exact Finset.mem_filter.mpr ⟨(mem_generation (tree ω) n u).mpr
          ⟨hc.2.1, hc.1⟩, hc.2.2⟩
      simp [hn]
  simp_rw [hpos] at hgen
  unfold binarySpinal_criticalPositiveStoppedDensity binarySpinal_highBarrierOvershootMeasure
  congr 1
  rw [lintegral_sum_measure]
  simp only [lintegral_finsetSum_measure, lintegral_dirac, hpos, hgen]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro u
  rw [tsum_eq_single u.length]
  · simp
  · intro n hn
    simp [Ne.symm hn]

private theorem binarySpinal_measurable_criticalPositiveStoppedDensity (L x : ℝ) :
    Measurable[binarySpinal_criticalUpperLineMeasurableSpace L x]
      (binarySpinal_criticalPositiveStoppedDensity L x) := by
  classical
  apply measurable_const.mul
  refine @measurable_binarySpinal_tsum ReproductionField
    (binarySpinal_criticalUpperLineMeasurableSpace L x)
    (fun u ω => if binarySpinal_criticalUpperExit L x ω u then
      ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (position x ω u)) else 0) (fun u
        => ?_)
  let term : (Address → binarySpinal_CriticalObservedReproduction) → ℝ≥0∞ := fun obs =>
    if binarySpinalObservedUpperExit L x obs u then
      ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (binarySpinalObservedPosition x obs u))
        else 0
  have hpos : Measurable (fun obs : Address → binarySpinal_CriticalObservedReproduction =>
      binarySpinalObservedPosition x obs u) :=
    (measurable_binarySpinalObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hterm : Measurable term := Measurable.ite (measurableSet_binarySpinalObservedUpperExit L x u)
    (ENNReal.measurable_ofReal.comp (binarySpinal_measurable_startWeight.comp hpos))
      measurable_const
  have hm := measurable_binarySpinal_comp_comap (binarySpinal_criticalUpperLineRestriction L x) term hterm
  convert hm using 1
  funext ω
  change (if binarySpinal_criticalUpperExit L x ω u then ENNReal.ofReal
    (binarySpinal_criticalHighBarrierStartWeight
    (position x ω u)) else 0) = term (binarySpinalUpperLineRestriction L x ω)
  by_cases hf : binarySpinal_criticalUpperExit L x ω u
  · have ho : binarySpinalObservedUpperExit L x (binarySpinalUpperLineRestriction L x ω) u :=
      (binarySpinal_upperExit_iff L x ω u).mpr hf
    have hp := binarySpinal_observedPosition_upper L x ω u (fun k hk => (hf.2.1 k hk).2) ho.1.1
    simp only [term, hf, ho, hp]
  · have ho : ¬binarySpinalObservedUpperExit L x (binarySpinalUpperLineRestriction L x ω) u := by
      intro h
      exact hf ((binarySpinal_upperExit_iff L x ω u).mp h)
    simp [term, hf, ho]

private theorem binarySpinal_measurable_criticalStoppedOffSpineFields (L x : ℝ) :
    Measurable (binarySpinal_criticalStoppedOffSpineFields L x) := by
  classical
  unfold binarySpinal_criticalStoppedOffSpineFields
  apply Measurable.of_eval
  rintro ⟨k, j⟩
  apply Measurable.of_eval
  intro u
  have hD := binarySpinal_measurable_criticalStoppedSpineData L x
  have hbar : Measurable (fun m : binarySpinal_CriticalMarkedField =>
      L - binarySpinal_criticalStoppedSiblingPosition x (binarySpinal_criticalStoppedSpineData L x m)
        (k, j)) :=
    measurable_const.sub ((binarySpinal_measurable_stoppedSiblingPosition x (k,
      j)).comp hD)
  have hfields : Measurable (fun m : binarySpinal_CriticalMarkedField =>
      binarySpinal_criticalOffSpineFields L x m (k, j)) :=
    (measurable_pi_apply (k, j)).comp (binarySpinal_measurable_criticalOffSpineFields L x)
  have hp : MeasurableSet {m : binarySpinal_CriticalMarkedField |
      Present (tree (binarySpinal_criticalOffSpineFields L x m (k, j))) u} :=
    (measurableSet_present u).preimage (measurable_tree.comp hfields)
  have hle : MeasurableSet {m : binarySpinal_CriticalMarkedField | ∀ q ≤ u.length,
      position 0 (binarySpinal_criticalOffSpineFields L x m (k, j)) (u.take q) ≤
        L - binarySpinal_criticalStoppedSiblingPosition x (binarySpinal_criticalStoppedSpineData L x m)
          (k, j)} := by
    rw [show {m : binarySpinal_CriticalMarkedField | ∀ q ≤ u.length,
        position 0 (binarySpinal_criticalOffSpineFields L x m (k, j)) (u.take q) ≤
          L - binarySpinal_criticalStoppedSiblingPosition x (binarySpinal_criticalStoppedSpineData L x
            m) (k, j)} =
        ⋂ q : ℕ, ⋂ (_ : q ≤ u.length), {m |
          position 0 (binarySpinal_criticalOffSpineFields L x m (k, j)) (u.take q) ≤
            L - binarySpinal_criticalStoppedSiblingPosition x
              (binarySpinal_criticalStoppedSpineData L x
              m) (k, j)} by
      ext m; simp]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_position 0 (u.take q)).comp hfields) hbar
  have hactive : MeasurableSet {m | binarySpinal_criticalOffSpineSibling
      (binarySpinal_criticalStoppedSpineData L x m) (k, j)} :=
    (binarySpinal_measurableSet_offSpineSibling (k, j)).preimage hD
  have hinner : Measurable (fun m : binarySpinal_CriticalMarkedField =>
      binarySpinal_criticalUpperLineRestriction
        (L - binarySpinal_criticalStoppedSiblingPosition x (binarySpinal_criticalStoppedSpineData
          L x m)
          (k, j)) 0
        (binarySpinal_criticalOffSpineFields L x m (k, j)) u) := by
    unfold binarySpinal_criticalUpperLineRestriction
    exact Measurable.ite (hp.inter hle)
      (measurable_inl.comp (measurable_restrictActive.comp
        ((measurable_pi_apply u).comp hfields))) measurable_const
  simpa only [ite_apply] using Measurable.ite hactive hinner
    (measurable_const : Measurable (fun _ : binarySpinal_CriticalMarkedField =>
      (Sum.inr () : binarySpinal_CriticalObservedReproduction)))

private theorem binarySpinal_measurable_criticalStoppedOffSpineAttachLaw (L x : ℝ) :
    Measurable (binarySpinal_criticalStoppedOffSpineAttachLaw L x) := by
  classical
  have hprod : Measurable (binarySpinal_criticalStoppedOffSpineProductLaw L x) := by
    unfold binarySpinal_criticalStoppedOffSpineProductLaw
    apply measurable_binarySpinal_infinitePi
    intro kj
    apply Measurable.ite (binarySpinal_measurableSet_offSpineSibling kj) _ measurable_const
    apply measurable_binarySpinal_map_of_joint
    have hbar : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
        L - binarySpinal_criticalStoppedSiblingPosition x d kj) :=
      measurable_const.sub (binarySpinal_measurable_stoppedSiblingPosition x kj)
    apply Measurable.of_eval
    intro u
    have hp : MeasurableSet {p : binarySpinal_CriticalStoppedSpineData × ReproductionField |
        Present (tree p.2) u} :=
      (measurableSet_present u).preimage (measurable_tree.comp measurable_snd)
    have hle : MeasurableSet {p : binarySpinal_CriticalStoppedSpineData × ReproductionField |
        ∀ q ≤ u.length, position 0 p.2 (u.take q) ≤
          L - binarySpinal_criticalStoppedSiblingPosition x p.1 kj} := by
      rw [show {p : binarySpinal_CriticalStoppedSpineData × ReproductionField | ∀ q ≤
        u.length,
          position 0 p.2 (u.take q) ≤ L - binarySpinal_criticalStoppedSiblingPosition x p.1 kj} =
          ⋂ q : ℕ, ⋂ (_ : q ≤ u.length), {p | position 0 p.2 (u.take q) ≤
            L - binarySpinal_criticalStoppedSiblingPosition x p.1 kj} by ext p; simp]
      exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
        measurableSet_le ((measurable_position 0 (u.take q)).comp measurable_snd)
          ((measurable_const.sub (binarySpinal_measurable_stoppedSiblingPosition x
            kj)).comp
            measurable_fst)
    exact Measurable.ite (hp.inter hle)
      (measurable_inl.comp (measurable_restrictActive.comp
        ((measurable_pi_apply u).comp measurable_snd))) measurable_const
  exact measurable_binarySpinal_map_of_joint_kernel _ hprod _ measurable_id

private theorem binarySpinal_startWeight_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < binarySpinal_criticalHighBarrierStartWeight x := by
  rw [binarySpinal_criticalHighBarrierStartWeight_eq hx]
  have hr : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
  positivity

private theorem binarySpinal_tiltedGenerationDensity_zero (x : ℝ) (ω : ReproductionField) :
    binarySpinal_criticalTiltedGenerationDensity x 0 ω = 1 := by
  classical
  unfold binarySpinal_criticalTiltedGenerationDensity
  rw [tsum_eq_single []]
  · simp [binarySpinal_criticalTiltedVertexWeight]
  · intro u hu
    have hlen : u.length ≠ 0 := by
      cases u with
      | nil => contradiction
      | cons j u => simp
    simp [binarySpinal_criticalTiltedVertexWeight, hlen]

private theorem binarySpinal_positiveGenerationDensity_zero {x : ℝ} (hx : 0 ≤ x)
    (ω : ReproductionField) : binarySpinal_criticalPositiveGenerationDensity x 0 ω = 1 := by
  classical
  have hw : ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (binarySpinal_startWeight_pos hx)
  simp [binarySpinal_criticalPositiveGenerationDensity, binarySpinal_criticalPositiveVertexWeight, hx]
  exact ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top

private theorem binarySpinal_positiveStoppedDensity_of_root_exit {L x : ℝ}
    (hx : 0 ≤ x) (hLx : L < x) (ω : ReproductionField) :
    binarySpinal_criticalPositiveStoppedDensity L x ω = 1 := by
  classical
  have hw : ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (binarySpinal_startWeight_pos hx)
  have hexit (u : Address) : binarySpinal_criticalUpperExit L x ω u ↔ u = [] := by
    cases u with
    | nil => simp [binarySpinal_criticalUpperExit, hLx]
    | cons j u =>
        constructor
        · intro h
          have hr := h.2.1 0 (by simp)
          simp at hr
          linarith [hr.2]
        · intro h
          contradiction
  simp [binarySpinal_criticalPositiveStoppedDensity, hexit, position_nil]
  exact ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top


private local instance binarySpinalStrictBaseRowProbability :
    IsProbabilityMeasure binarySpinalMarkedStepLaw := binarySpinalMarkedStepLaw_probability

private def binarySpinalStrictRatio (y z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < y + z then
    binarySpinal_criticalPositiveWalkWeight (y + z) / binarySpinal_criticalPositiveWalkWeight y else 0)

private theorem measurable_binarySpinalStrictRatio :
    Measurable (fun p : ℝ × ℝ => binarySpinalStrictRatio p.1 p.2) := by
  apply ENNReal.measurable_ofReal.comp
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  exact Measurable.ite (measurableSet_lt measurable_const hadd)
    ((binarySpinal_measurable_walkWeight.comp hadd).div
      (binarySpinal_measurable_walkWeight.comp measurable_fst)) measurable_const

/-- The direct joint litter--child weight with the strict-gap Doob factor. -/
private def binarySpinalStrictGapChildWeight (y : ℝ) (p : BinarySpinalMarkedStep) : ℝ≥0∞ :=
  binarySpinalMarkedStepWeight p * binarySpinalStrictRatio y (-binarySpinalMarkedIncrement p)

/-- The litter marginal obtained by summing the strict-gap weights over the selected child. -/
private def binarySpinalStrictGapLitterWeight (y : ℝ) (r : Reproduction) : ℝ≥0∞ :=
  ∑' j : ℕ, binarySpinalStrictGapChildWeight y (r, j)

/-- The normalized child-selection rule induced by the strict-gap joint weight. -/
private def binarySpinalStrictGapChildSelectionRule (y : ℝ) (r : Reproduction) (j : ℕ) : ℝ≥0∞ :=
  binarySpinalStrictGapChildWeight y (r, j) / binarySpinalStrictGapLitterWeight y r

private theorem binarySpinalStrictGap_litter_marginal (y : ℝ) (r : Reproduction) :
    binarySpinalStrictGapLitterWeight y r = ∑' j : ℕ,
      binarySpinalMarkedStepWeight (r, j) * binarySpinalStrictRatio y (-binarySpinalMarkedIncrement (r, j)) := rfl

private theorem binarySpinalStrictGap_litter_child_factorization (y : ℝ) (r : Reproduction) (j : ℕ)
    (hzero : binarySpinalStrictGapLitterWeight y r ≠ 0)
    (htop : binarySpinalStrictGapLitterWeight y r ≠ ⊤) :
    binarySpinalStrictGapLitterWeight y r * binarySpinalStrictGapChildSelectionRule y r j =
      binarySpinalStrictGapChildWeight y (r, j) := by
  exact ENNReal.mul_div_cancel hzero htop

private def BinarySpinalStrictNormalization : Prop :=
  ∀ {y : ℝ}, 0 < y → ∫⁻ z, binarySpinalStrictRatio y (-z) ∂binarySpinalStepLaw = 1

private def binarySpinalStrictMarkedStepLaw (y : ℝ) : Measure BinarySpinalMarkedStep :=
  if 0 < y then binarySpinalMarkedStepLaw.withDensity (fun p => binarySpinalStrictRatio y
    (-binarySpinalMarkedIncrement p)) else binarySpinalMarkedStepLaw

private theorem measurable_binarySpinalStrictMarkedStepLaw :
    Measurable binarySpinalStrictMarkedStepLaw := by
  let _ := binarySpinalMarkedStepLaw_probability
  unfold binarySpinalStrictMarkedStepLaw
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
  apply measurable_binarySpinal_withDensity
  exact measurable_binarySpinalStrictRatio.comp
    (measurable_fst.prodMk (measurable_binarySpinalMarkedIncrement.comp measurable_snd).neg)

set_option linter.deprecated false in
private theorem binarySpinalStrictMarkedStepLaw_probability
    (hnorm : BinarySpinalStrictNormalization) (y : ℝ) :
    IsProbabilityMeasure (binarySpinalStrictMarkedStepLaw y) := by
  let _ := binarySpinalMarkedStepLaw_probability
  by_cases hy : 0 < y
  · refine ⟨?_⟩
    rw [binarySpinalStrictMarkedStepLaw, if_pos hy, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hw : Measurable (fun z => binarySpinalStrictRatio y (-z)) :=
      measurable_binarySpinalStrictRatio.comp (measurable_const.prodMk measurable_neg)
    rw [← lintegral_map hw measurable_binarySpinalMarkedIncrement,
      binarySpinalMarkedStepLaw_map_increment]
    exact hnorm hy
  · simpa only [binarySpinalStrictMarkedStepLaw, if_neg hy] using binarySpinalMarkedStepLaw_probability

private def binarySpinalStrictHistoryPosition (x : ℝ) {n : ℕ}
    (h : Finset.Iic n → BinarySpinalMarkedStep) : ℝ :=
  x + ∑ i : Finset.Iic n, -binarySpinalMarkedIncrement (h i)

private theorem measurable_binarySpinalStrictHistoryPosition (x : ℝ) (n : ℕ) :
    Measurable (binarySpinalStrictHistoryPosition x (n := n)) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply i)).neg)

private def binarySpinalStrictHistoryKernel (x : ℝ) (n : ℕ) :
    Kernel (Finset.Iic n → BinarySpinalMarkedStep) BinarySpinalMarkedStep :=
  ⟨fun h => binarySpinalStrictMarkedStepLaw (binarySpinalStrictHistoryPosition x h),
    measurable_binarySpinalStrictMarkedStepLaw.comp (measurable_binarySpinalStrictHistoryPosition x n)⟩

private theorem binarySpinalStrictHistoryIsMarkov
    (hnorm : BinarySpinalStrictNormalization) (x : ℝ) (n : ℕ) :
    IsMarkovKernel (binarySpinalStrictHistoryKernel x n) :=
  ⟨fun h => binarySpinalStrictMarkedStepLaw_probability hnorm (binarySpinalStrictHistoryPosition x h)⟩

private def binarySpinalStrictSequenceLaw (hnorm : BinarySpinalStrictNormalization) (x : ℝ) :
    Measure (ℕ → BinarySpinalMarkedStep) :=
  let _ := binarySpinalStrictMarkedStepLaw_probability hnorm x
  let _ : ∀ n, IsMarkovKernel (binarySpinalStrictHistoryKernel x n) :=
    fun n => binarySpinalStrictHistoryIsMarkov hnorm x n
  Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep) (binarySpinalStrictMarkedStepLaw x)
    (binarySpinalStrictHistoryKernel x)

private theorem binarySpinalStrictSequenceLaw_probability
    (hnorm : BinarySpinalStrictNormalization) (x : ℝ) :
    IsProbabilityMeasure (binarySpinalStrictSequenceLaw hnorm x) := by
  let _ := binarySpinalStrictMarkedStepLaw_probability hnorm x
  let _ : ∀ n, IsMarkovKernel (binarySpinalStrictHistoryKernel x n) :=
    fun n => binarySpinalStrictHistoryIsMarkov hnorm x n
  change IsProbabilityMeasure (Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep)
    (binarySpinalStrictMarkedStepLaw x) (binarySpinalStrictHistoryKernel x))
  infer_instance

private def binarySpinalStrictPrefixWeight (x : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ≥0∞ :=
  if ∀ k ≤ n, 0 < walkPositions x w k then
    ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (walkPositions x w n) /
      binarySpinal_criticalPositiveWalkWeight x) else 0

set_option linter.deprecated false in
private theorem binarySpinalStrictPrefixWeight_succ {x : ℝ} (hx : 0 < x) (n : ℕ)
    (w : ℕ → ℝ) :
    binarySpinalStrictPrefixWeight x (n + 1) w =
      binarySpinalStrictPrefixWeight x n w *
        (if 0 < walkPositions x w n then binarySpinalStrictRatio (walkPositions x w n) (w n) else 1) := by
  have hiff : (∀ k ≤ n + 1, 0 < walkPositions x w k) ↔
      (∀ k ≤ n, 0 < walkPositions x w k) ∧ 0 < walkPositions x w (n + 1) := by
    constructor
    · exact fun h => ⟨fun k hk => h k (hk.trans (Nat.le_succ n)), h _ le_rfl⟩
    · intro h k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact h.2
      · exact h.1 k (Nat.le_of_lt_succ hlt)
  by_cases hn : ∀ k ≤ n, 0 < walkPositions x w k
  · have hnow := hn n le_rfl
    by_cases hnext : 0 < walkPositions x w (n + 1)
    · have hbefore : binarySpinalStrictPrefixWeight x n w =
          ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (walkPositions x w n) /
            binarySpinal_criticalPositiveWalkWeight x) := by
        rw [binarySpinalStrictPrefixWeight, if_pos hn]
      have hafter : binarySpinalStrictPrefixWeight x (n + 1) w =
          ENNReal.ofReal (binarySpinal_criticalPositiveWalkWeight (walkPositions x w (n + 1)) /
            binarySpinal_criticalPositiveWalkWeight x) := by
        rw [binarySpinalStrictPrefixWeight, if_pos (hiff.mpr ⟨hn, hnext⟩)]
      rw [hbefore, hafter, if_pos hnow, binarySpinalStrictRatio, ← walkPositions_succ,
        if_pos hnext]
      have hR (a : ℝ) (ha : 0 ≤ a) := binarySpinal_walkWeight_pos ha
      rw [← ENNReal.ofReal_mul (div_nonneg (hR _ hnow.le).le (hR _ hx.le).le)]
      congr 1
      field_simp [(hR _ hnow.le).ne', (hR _ hx.le).ne']
    · simp [binarySpinalStrictPrefixWeight, hiff, hn, hnext, binarySpinalStrictRatio,
        ← walkPositions_succ]
  · simp [binarySpinalStrictPrefixWeight, hiff, hn]

private theorem binarySpinalStrict_map_withDensity_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (P.withDensity (w ∘ f)).map f = (P.map f).withDensity w := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hf hB, withDensity_apply _ (hf hB),
    withDensity_apply _ hB, Measure.restrict_map hf hB]
  exact (lintegral_map hw hf).symm

private theorem binarySpinalStrict_walkPositions_congr {ξ η : ℕ → ℝ} (x : ℝ) (n : ℕ)
    (h : ∀ i < n, ξ i = η i) : walkPositions x ξ n = walkPositions x η n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkPositions_succ, walkPositions_succ, ih (fun i hi => h i (hi.trans n.lt_succ_self)),
      h n n.lt_succ_self]

private abbrev BinarySpinalStrictHistory (n : ℕ) := Finset.Iic n → BinarySpinalMarkedStep

private def binarySpinalStrictHistoryIncrements (n : ℕ) (h : BinarySpinalStrictHistory n) (k : ℕ) : ℝ :=
  if hk : k ∈ Finset.Iic n then -binarySpinalMarkedIncrement (h ⟨k, hk⟩) else 0

private theorem measurable_binarySpinalStrictHistoryIncrements (n : ℕ) :
    Measurable (binarySpinalStrictHistoryIncrements n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [binarySpinalStrictHistoryIncrements, dite_eq_left hk]
    exact (measurable_binarySpinalMarkedIncrement.comp
      (measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n))).neg
  · simp only [binarySpinalStrictHistoryIncrements, dite_eq_right hk]
    exact measurable_const

private theorem binarySpinalStrictHistory_walkPositions (x : ℝ) (n k : ℕ) (hk : k ≤ n + 1)
    (ξ : ℕ → BinarySpinalMarkedStep) :
    walkPositions x (binarySpinalStrictHistoryIncrements n (frestrictLe n ξ)) k =
      walkPositions x (fun j => -binarySpinalMarkedIncrement (ξ j)) k := by
  apply binarySpinalStrict_walkPositions_congr
  intro i hi
  have hm : i ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
  simp only [binarySpinalStrictHistoryIncrements, dite_eq_left hm, frestrictLe_apply]

private def binarySpinalStrictHistoryWeight (x : ℝ) (n : ℕ) (h : BinarySpinalStrictHistory n) : ℝ≥0∞ :=
  binarySpinalStrictPrefixWeight x (n + 1) (binarySpinalStrictHistoryIncrements n h)

private theorem measurable_binarySpinalStrictHistoryWeight (x : ℝ) (n : ℕ) :
    Measurable (binarySpinalStrictHistoryWeight x n) := by
  unfold binarySpinalStrictHistoryWeight binarySpinalStrictPrefixWeight
  have hpos (k : ℕ) : Measurable (fun h : BinarySpinalStrictHistory n =>
      walkPositions x (binarySpinalStrictHistoryIncrements n h) k) :=
    (measurable_walkPositions x k).comp (measurable_binarySpinalStrictHistoryIncrements n)
  have hs : MeasurableSet {h : BinarySpinalStrictHistory n |
      ∀ k ≤ n + 1, 0 < walkPositions x (binarySpinalStrictHistoryIncrements n h) k} := by
    rw [show {h : BinarySpinalStrictHistory n |
        ∀ k ≤ n + 1, 0 < walkPositions x (binarySpinalStrictHistoryIncrements n h) k} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1),
        {h : BinarySpinalStrictHistory n | 0 < walkPositions x (binarySpinalStrictHistoryIncrements n h) k} by
      ext h; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hpos k)
  exact Measurable.ite hs (ENNReal.measurable_ofReal.comp
    ((binarySpinal_measurable_walkWeight.comp (hpos (n + 1))).div measurable_const))
    measurable_const

private theorem binarySpinalStrictHistoryWeight_prefix (x : ℝ) (n : ℕ) (ξ : ℕ → BinarySpinalMarkedStep) :
    binarySpinalStrictHistoryWeight x n (frestrictLe n ξ) =
      binarySpinalStrictPrefixWeight x (n + 1) (fun j => -binarySpinalMarkedIncrement (ξ j)) := by
  unfold binarySpinalStrictHistoryWeight binarySpinalStrictPrefixWeight
  have h (k : ℕ) (hk : k ≤ n + 1) := binarySpinalStrictHistory_walkPositions x n k hk ξ
  have he : (∀ k ≤ n + 1, 0 < walkPositions x
      (binarySpinalStrictHistoryIncrements n (frestrictLe n ξ)) k) ↔
        ∀ k ≤ n + 1, 0 < walkPositions x (fun j => -binarySpinalMarkedIncrement (ξ j)) k := by
    constructor <;> intro hs k hk
    · simpa only [h k hk] using hs k hk
    · rw [h k hk]
      exact hs k hk
  rw [h (n + 1) le_rfl]
  exact if_congr he rfl rfl

private theorem binarySpinalStrictHistoryPosition_prefix (x : ℝ) (n : ℕ)
    (ξ : ℕ → BinarySpinalMarkedStep) :
    binarySpinalStrictHistoryPosition x (frestrictLe n ξ) =
      walkPositions x (fun j => -binarySpinalMarkedIncrement (ξ j)) (n + 1) := by
  rw [binarySpinalStrictHistoryPosition, walkPositions_eq]
  congr 1
  unfold BGW.Probability.RealWalk.partialSum
  rw [Nat.range_succ_eq_Iic]
  exact Finset.sum_coe_sort (Finset.Iic n) (fun i => -binarySpinalMarkedIncrement (ξ i))

private def binarySpinalStrictCompletedRatio (x : ℝ) (n : ℕ)
    (h : BinarySpinalStrictHistory n) (p : BinarySpinalMarkedStep) :
    ℝ≥0∞ :=
  if 0 < binarySpinalStrictHistoryPosition x h then
    binarySpinalStrictRatio (binarySpinalStrictHistoryPosition x h) (-binarySpinalMarkedIncrement p) else 1

private theorem measurable_binarySpinalStrictCompletedRatio (x : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (binarySpinalStrictCompletedRatio x n)) := by
  have hy := (measurable_binarySpinalStrictHistoryPosition x n).comp
    (measurable_fst : Measurable (Prod.fst : BinarySpinalStrictHistory n × BinarySpinalMarkedStep → _))
  exact Measurable.ite (measurableSet_lt measurable_const hy)
    (measurable_binarySpinalStrictRatio.comp (hy.prodMk
      (measurable_binarySpinalMarkedIncrement.comp measurable_snd).neg)) measurable_const

set_option linter.deprecated false in
private theorem binarySpinalStrictHistoryKernel_eq (x : ℝ) (n : ℕ) :
    binarySpinalStrictHistoryKernel x n =
      (Kernel.const _ binarySpinalMarkedStepLaw).withDensity (binarySpinalStrictCompletedRatio x n) := by
  apply Kernel.ext
  intro h
  rw [Kernel.withDensity_apply _ (measurable_binarySpinalStrictCompletedRatio x n), Kernel.const_apply]
  change binarySpinalStrictMarkedStepLaw (binarySpinalStrictHistoryPosition x h) =
    binarySpinalMarkedStepLaw.withDensity (fun p => if 0 < binarySpinalStrictHistoryPosition x h then
      binarySpinalStrictRatio (binarySpinalStrictHistoryPosition x h) (-binarySpinalMarkedIncrement p) else 1)
  by_cases hy : 0 < binarySpinalStrictHistoryPosition x h
  · simp only [binarySpinalStrictMarkedStepLaw, if_pos hy]
  · simp only [binarySpinalStrictMarkedStepLaw, if_neg hy]
    exact (withDensity_one (μ := binarySpinalMarkedStepLaw)).symm

private def binarySpinalStrictHistoryAppend (n : ℕ) :
    BinarySpinalStrictHistory n × BinarySpinalMarkedStep ≃ᵐ BinarySpinalStrictHistory (n + 1) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton (X := fun _ =>
    BinarySpinalMarkedStep) n)).trans (MeasurableEquiv.IicProdIoc
      (X := fun _ : ℕ => BinarySpinalMarkedStep) (Nat.le_succ n))

private theorem binarySpinalStrictHistoryAppend_prefix (n : ℕ) (ξ : ℕ → BinarySpinalMarkedStep) :
    binarySpinalStrictHistoryAppend n (frestrictLe n ξ, ξ (n + 1)) = frestrictLe (n + 1) ξ := by
  funext i
  have hi := Finset.mem_Iic.mp i.property
  by_cases hn : i.val ≤ n
  · simp [binarySpinalStrictHistoryAppend, MeasurableEquiv.IicProdIoc, hn, frestrictLe_apply]
    rfl
  · have hie : i.val = n + 1 := by omega
    simp [binarySpinalStrictHistoryAppend, MeasurableEquiv.IicProdIoc, MeasurableEquiv.piSingleton,
      frestrictLe_apply, hie]
    rfl

private theorem binarySpinalStrictHistoryWeight_append {x : ℝ} (hx : 0 < x) (n : ℕ)
    (c : BinarySpinalStrictHistory n × BinarySpinalMarkedStep) :
    binarySpinalStrictHistoryWeight x (n + 1) (binarySpinalStrictHistoryAppend n c) =
      binarySpinalStrictHistoryWeight x n c.1 * binarySpinalStrictCompletedRatio x n c.1 c.2 := by
  let ξ (k : ℕ) : BinarySpinalMarkedStep := if hk : k ∈ Finset.Iic n then c.1 ⟨k, hk⟩ else c.2
  have hOld : frestrictLe n ξ = c.1 := by
    funext i
    simp only [frestrictLe_apply, ξ, dite_eq_left i.property]
  have hNew : ξ (n + 1) = c.2 := by simp [ξ]
  have hc : (frestrictLe n ξ, ξ (n + 1)) = c := Prod.ext hOld hNew
  rw [← hc]
  rw [binarySpinalStrictHistoryAppend_prefix, binarySpinalStrictHistoryWeight_prefix,
    binarySpinalStrictHistoryWeight_prefix,
    binarySpinalStrictCompletedRatio, binarySpinalStrictHistoryPosition_prefix]
  exact binarySpinalStrictPrefixWeight_succ hx (n + 1) (fun j => -binarySpinalMarkedIncrement (ξ j))

private theorem binarySpinalStrict_traj_prefix_zero (μ : Measure BinarySpinalMarkedStep)
    (κ : (n : ℕ) → Kernel (BinarySpinalStrictHistory n) BinarySpinalMarkedStep)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep) μ κ).map (frestrictLe 0) =
      μ.map (MeasurableEquiv.piUnique _).symm := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  simp

private theorem binarySpinalStrict_iid_trajMeasure :
    Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw) =
      Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep) binarySpinalMarkedStepLaw
        (fun _ => Kernel.const _ binarySpinalMarkedStepLaw) := by
  calc
    _ = Measure.infinitePiNat (fun _ : ℕ => binarySpinalMarkedStepLaw) :=
      (Measure.isProjectiveLimit_infinitePi _).unique (Measure.isProjectiveLimit_infinitePiNat _)
    _ = _ := by
      rw [Measure.infinitePiNat, Kernel.trajMeasure]
      congr 1
      exact (measurePreserving_piUnique (fun _ : Finset.Iic (0 : ℕ) =>
        binarySpinalMarkedStepLaw)).symm.map_eq.symm

set_option linter.deprecated false in
private theorem binarySpinalStrict_prefix_density {x : ℝ} (hx : 0 < x)
    (hnorm : BinarySpinalStrictNormalization) (n : ℕ) :
    (binarySpinalStrictSequenceLaw hnorm x).map (frestrictLe n) =
      ((Measure.infinitePi fun _ : ℕ => binarySpinalMarkedStepLaw).map (frestrictLe n)).withDensity
        (binarySpinalStrictHistoryWeight x n) := by
  let _ := binarySpinalStrictMarkedStepLaw_probability hnorm x
  let _ : ∀ n, IsMarkovKernel (binarySpinalStrictHistoryKernel x n) :=
    fun n => binarySpinalStrictHistoryIsMarkov hnorm x n
  induction n with
  | zero =>
    change (Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep) (binarySpinalStrictMarkedStepLaw x)
      (binarySpinalStrictHistoryKernel x)).map (frestrictLe 0) = _
    rw [binarySpinalStrict_iid_trajMeasure, binarySpinalStrict_traj_prefix_zero, binarySpinalStrict_traj_prefix_zero,
      binarySpinalStrictMarkedStepLaw, if_pos hx]
    rw [← binarySpinalStrict_map_withDensity_comp _ (MeasurableEquiv.piUnique _).symm.measurable
      (measurable_binarySpinalStrictHistoryWeight x 0)]
    have hD (p : BinarySpinalMarkedStep) :
        binarySpinalStrictHistoryWeight x 0 ((MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          BinarySpinalMarkedStep)).symm p) = binarySpinalStrictRatio x (-binarySpinalMarkedIncrement p) := by
      let ξ : ℕ → BinarySpinalMarkedStep := fun _ => p
      have hprefix : (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          BinarySpinalMarkedStep)).symm p = frestrictLe 0 ξ := rfl
      rw [hprefix, binarySpinalStrictHistoryWeight_prefix]
      have hguard : (∀ k ≤ 1, 0 < walkPositions x
          (fun _ => -binarySpinalMarkedIncrement p) k) ↔ 0 < x + -binarySpinalMarkedIncrement p := by
        constructor
        · intro h
          simpa using h 1 le_rfl
        · intro h k hk
          interval_cases k
          · simpa using hx
          · simpa using h
      unfold binarySpinalStrictPrefixWeight binarySpinalStrictRatio
      by_cases hq : 0 < x + -binarySpinalMarkedIncrement p
      · rw [if_pos (hguard.mpr hq), if_pos hq]
        simp [ξ]
      · rw [if_neg (fun h => hq (hguard.mp h)), if_neg hq, ENNReal.ofReal_zero]
    rw [show (binarySpinalStrictHistoryWeight x 0 ∘ (MeasurableEquiv.piUnique _).symm) =
      (fun p => binarySpinalStrictRatio x (-binarySpinalMarkedIncrement p)) from funext hD]
  | succ n ih =>
    let f (ξ : ℕ → BinarySpinalMarkedStep) := (frestrictLe n ξ, ξ (n + 1))
    have hf : Measurable f := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    let e := binarySpinalStrictHistoryAppend n
    have he : (frestrictLe (π := fun _ => BinarySpinalMarkedStep) (n + 1)) = e ∘ f :=
      funext fun ξ => (binarySpinalStrictHistoryAppend_prefix n ξ).symm
    have hP := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => BinarySpinalMarkedStep) (μ₀ := binarySpinalStrictMarkedStepLaw x)
      (κ := binarySpinalStrictHistoryKernel x) (a := n)
    have hI := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => BinarySpinalMarkedStep) (μ₀ := binarySpinalMarkedStepLaw)
      (κ := fun _ => Kernel.const _ binarySpinalMarkedStepLaw) (a := n)
    change (binarySpinalStrictSequenceLaw hnorm x).map (frestrictLe n) ⊗ₘ
      binarySpinalStrictHistoryKernel x n = (binarySpinalStrictSequenceLaw hnorm x).map f at hP
    rw [← binarySpinalStrict_iid_trajMeasure] at hI
    let P := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
    change P.map (frestrictLe n) ⊗ₘ Kernel.const _ binarySpinalMarkedStepLaw = P.map f at hI
    rw [he, ← Measure.map_map e.measurable hf, ← Measure.map_map e.measurable hf,
      ← hP, ← hI, ih, binarySpinalStrictHistoryKernel_eq]
    let _ : IsSFiniteKernel ((Kernel.const (BinarySpinalStrictHistory n) binarySpinalMarkedStepLaw).withDensity
      (binarySpinalStrictCompletedRatio x n)) := by
      rw [← binarySpinalStrictHistoryKernel_eq]
      infer_instance
    rw [Measure.withDensity_compProd_withDensity (measurable_binarySpinalStrictHistoryWeight x n)
      (measurable_binarySpinalStrictCompletedRatio x n), ← binarySpinalStrict_map_withDensity_comp _
      e.measurable (measurable_binarySpinalStrictHistoryWeight x (n + 1))]
    have hW : (fun c => binarySpinalStrictHistoryWeight x n c.1 * binarySpinalStrictCompletedRatio x n c.1 c.2) =
        binarySpinalStrictHistoryWeight x (n + 1) ∘ e :=
      funext fun c => (binarySpinalStrictHistoryWeight_append hx n c).symm
    rw [hW]

end BGW.BranchingRandomWalk
