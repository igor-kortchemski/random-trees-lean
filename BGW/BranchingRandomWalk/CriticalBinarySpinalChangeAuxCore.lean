/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.Probability.ProductMeasure
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProduct
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxGeneration
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxWalk
import all BGW.BranchingRandomWalk.CriticalUndershoot

/-!
# Private marked-litter kernel for critical binary spinal changes

The one-step law is the original litter law biased by the exponential weight of the
selected child, with counting measure on the child index.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalCoreAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalCoreAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address :=
  ⟨fun _ => trivial⟩

open scoped Classical in
private def binarySpinalValidMarkedStep (p : Reproduction × ℕ) : Prop :=
  1 ≤ p.2 ∧ p.2 ≤ p.1.1

private abbrev BinarySpinalMarkedStep := Reproduction × ℕ

open scoped Classical in
private def binarySpinalMarkedStepWeight (p : Reproduction × ℕ) : ℝ≥0∞ :=
  if binarySpinalValidMarkedStep p then
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * (p.1.2 (p.2 - 1)))) else 0

open scoped Classical in
private def binarySpinalMarkedStepLaw : Measure BinarySpinalMarkedStep :=
  (sharedShiftCriticalBinaryLaw.prod Measure.count).withDensity binarySpinalMarkedStepWeight

private theorem measurableSet_binarySpinalValidMarkedStep :
    MeasurableSet {p : Reproduction × ℕ | binarySpinalValidMarkedStep p} := by
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))

private theorem measurable_binarySpinalMarkedStepWeight : Measurable binarySpinalMarkedStepWeight := by
  apply Measurable.ite measurableSet_binarySpinalValidMarkedStep _ measurable_const
  have heval : Measurable (fun p : Reproduction × ℕ => p.1.2 (p.2 - 1)) :=
    measurable_from_prod_countable_left fun j : ℕ =>
      ((measurable_pi_apply (j - 1)).comp measurable_snd :
      Measurable (fun r : Reproduction => r.2 (j - 1)))
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul heval))

private theorem binarySpinal_valid_child_sum_general (r : Reproduction) (g : ℝ → ℝ≥0∞) :
    (∑' j : ℕ, if 1 ≤ j ∧ j ≤ r.1 then g (r.2 (j - 1)) else 0) =
      ∑ i : Fin r.1, g (r.2 i) := by
  let e : Fin r.1 ≃ {j : ℕ // 1 ≤ j ∧ j ≤ r.1} :=
    { toFun := fun i => ⟨i.val + 1, by omega⟩
      invFun := fun j => ⟨j.val - 1, by omega⟩
      left_inv := by intro i; ext; simp
      right_inv := by intro j; ext; simp; omega }
  let w : ℕ → ℝ≥0∞ := fun j => g (r.2 (j - 1))
  calc
    _ = ∑' j : {j : ℕ // 1 ≤ j ∧ j ≤ r.1}, w j := by
      calc
        _ = ∑' j : ℕ, Set.indicator {j : ℕ | 1 ≤ j ∧ j ≤ r.1} w j := by
          apply tsum_congr
          intro j
          by_cases hj : 1 ≤ j ∧ j ≤ r.1 <;> simp [w, hj]
        _ = _ := (tsum_subtype {j : ℕ | 1 ≤ j ∧ j ≤ r.1} w).symm
    _ = ∑' i : Fin r.1, w (e i) := (Equiv.tsum_eq e _).symm
    _ = ∑ i : Fin r.1, g (r.2 i) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      simp [w, e]

private theorem binarySpinal_valid_child_sum (r : Reproduction) :
    (∑' j : ℕ, binarySpinalMarkedStepWeight (r, j)) =
      ∑ i : Fin r.1, ENNReal.ofReal
        (Real.exp (sharedShiftCriticalTilt 2 * r.2 i)) := by
  calc
    _ = ∑' j : ℕ, if 1 ≤ j ∧ j ≤ r.1 then
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * r.2 (j - 1))) else 0 := by
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j ∧ j ≤ r.1 <;>
        simp [binarySpinalMarkedStepWeight, binarySpinalValidMarkedStep, hj]
    _ = _ := binarySpinal_valid_child_sum_general r (fun z =>
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * z)))

private theorem binarySpinalMarkedStepLaw_probability : IsProbabilityMeasure binarySpinalMarkedStepLaw := by
  classical
  refine ⟨?_⟩
  have hmeas : Measurable binarySpinalMarkedStepWeight := measurable_binarySpinalMarkedStepWeight
  have htotal :
      ((sharedShiftCriticalBinaryLaw.prod Measure.count).withDensity
        binarySpinalMarkedStepWeight) Set.univ = 1 := by
    calc
      ((sharedShiftCriticalBinaryLaw.prod Measure.count).withDensity
          binarySpinalMarkedStepWeight) Set.univ =
          ∫⁻ r : Reproduction, ∑' j : ℕ, binarySpinalMarkedStepWeight (r, j)
            ∂sharedShiftCriticalBinaryLaw := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          lintegral_prod _ hmeas.aemeasurable]
        apply lintegral_congr
        intro r
        exact lintegral_count _
      _ = ∫⁻ r : Reproduction, ∑ i : Fin r.1, ENNReal.ofReal
          (Real.exp (sharedShiftCriticalTilt 2 * r.2 i))
            ∂sharedShiftCriticalBinaryLaw := by
        apply lintegral_congr
        intro r
        exact binarySpinal_valid_child_sum r
      _ = exponentialIntensity sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) := by
        rw [exponentialIntensity, lintegral_intensity]
        fun_prop
      _ = 1 := exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal
  rw [binarySpinalMarkedStepLaw, htotal]

private theorem ae_binarySpinalMarkedStepLaw_valid :
    ∀ᵐ p ∂binarySpinalMarkedStepLaw, binarySpinalValidMarkedStep p := by
  rw [binarySpinalMarkedStepLaw]
  rw [ae_withDensity_iff measurable_binarySpinalMarkedStepWeight]
  filter_upwards with p hp
  by_cases h : binarySpinalValidMarkedStep p
  · exact h
  · exfalso
    apply hp
    simp [binarySpinalMarkedStepWeight, h]

private local instance : IsProbabilityMeasure binarySpinalMarkedStepLaw :=
  binarySpinalMarkedStepLaw_probability

private def binarySpinalSpineAddress (spine : ℕ → ℕ) : ℕ → Address
  | 0 => []
  | n + 1 => binarySpinalSpineAddress spine n ++ [spine n]

private theorem binarySpinal_length_spineAddress (spine : ℕ → ℕ) (n : ℕ) :
    (binarySpinalSpineAddress spine n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binarySpinalSpineAddress, ih]

private def binarySpinalField (x : ℕ → BinarySpinalMarkedStep) (f : ReproductionField) :
    ReproductionField :=
  fun u => if u = binarySpinalSpineAddress (fun n => (x n).2) u.length then
    (x u.length).1 else f u

private def binarySpinalAssemble (z : (ℕ → BinarySpinalMarkedStep) × ReproductionField) :
    ReproductionField × (ℕ → ℕ) :=
  (binarySpinalField z.1 z.2, fun n => (z.1 n).2)

private def binarySpinalTiltedMarkedFieldLaw : Measure (ReproductionField × (ℕ → ℕ)) :=
  ((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
    (fieldLaw sharedShiftCriticalBinaryLaw)).map binarySpinalAssemble

private theorem measurable_binarySpinalSpineAddress (n : ℕ) :
    Measurable (fun spine : ℕ → ℕ => binarySpinalSpineAddress spine n) :=
  measurable_binarySpinal_spineAddress binarySpinalSpineAddress (fun _ => rfl) (fun _ _ => rfl) n

private theorem measurable_binarySpinalField : Measurable (fun z :
    (ℕ → BinarySpinalMarkedStep) × ReproductionField => binarySpinalField z.1 z.2) := by
  apply Measurable.of_eval
  intro u
  have haddr : Measurable (fun z : (ℕ → BinarySpinalMarkedStep) × ReproductionField =>
      binarySpinalSpineAddress (fun n => (z.1 n).2) u.length) :=
    (measurable_binarySpinalSpineAddress u.length).comp
      (Measurable.of_eval fun n =>
        measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst))
  apply Measurable.ite (measurableSet_eq_fun measurable_const haddr) _ _
  · exact measurable_fst.comp ((measurable_pi_apply u.length).comp measurable_fst)
  · exact (measurable_pi_apply u).comp measurable_snd

private theorem measurable_binarySpinalAssemble : Measurable binarySpinalAssemble :=
  measurable_binarySpinalField.prodMk
    (Measurable.of_eval fun n =>
      measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst))

private theorem binarySpinalSpineAddress_cons (spine : ℕ → ℕ) (n : ℕ) :
    binarySpinalSpineAddress spine (n + 1) =
      spine 0 :: binarySpinalSpineAddress (fun k => spine (k + 1)) n := by
  induction n generalizing spine with
  | zero => rfl
  | succ n ih =>
      change binarySpinalSpineAddress spine (n + 1) ++ [spine (n + 1)] = _
      rw [ih]
      rfl

private theorem binarySpinal_subfield_spinalField (x : ℕ → BinarySpinalMarkedStep)
    (f : ReproductionField) : subfield (binarySpinalField x f) (x 0).2 =
      binarySpinalField (fun n => x (n + 1)) (subfield f (x 0).2) := by
  funext u
  simp only [binarySpinalField, subfield, List.length_cons]
  have haddr : (x 0).2 :: u = binarySpinalSpineAddress (fun n => (x n).2) (u.length + 1) ↔
      u = binarySpinalSpineAddress (fun n => (x (n + 1)).2) u.length := by
    rw [binarySpinalSpineAddress_cons]
    simp
  by_cases hu : (x 0).2 :: u = binarySpinalSpineAddress (fun n => (x n).2) (u.length + 1)
  · rw [ite_eq_left hu, ite_eq_left (haddr.mp hu)]
  · rw [ite_eq_right hu, ite_eq_right (fun h => hu (haddr.mpr h))]

private theorem binarySpinal_present_spine (x : ℕ → BinarySpinalMarkedStep)
    (hx : ∀ n, binarySpinalValidMarkedStep (x n)) (f : ReproductionField) (n : ℕ) :
    Present (tree (binarySpinalField x f)) (binarySpinalSpineAddress (fun k => (x k).2) n) := by
  induction n generalizing x f with
  | zero => trivial
  | succ n ih =>
      have hj : 1 ≤ (x 0).2 ∧ (x 0).2 ≤ (binarySpinalField x f []).1 := by
        simpa [binarySpinalValidMarkedStep, binarySpinalField, binarySpinalSpineAddress] using hx 0
      rw [binarySpinalSpineAddress_cons, present_cons, child_tree_eq _ hj]
      refine ⟨hj.1, hj.2, ?_⟩
      rw [binarySpinal_subfield_spinalField]
      exact ih (fun k => x (k + 1)) (fun k => hx (k + 1)) (subfield f (x 0).2)

private theorem binarySpinalTiltedMarkedFieldLaw_probability :
    IsProbabilityMeasure binarySpinalTiltedMarkedFieldLaw := by
  unfold binarySpinalTiltedMarkedFieldLaw
  infer_instance

private theorem ae_binarySpinalTiltedMarkedFieldLaw_ray :
    ∀ᵐ m ∂binarySpinalTiltedMarkedFieldLaw, ∀ n : ℕ,
      Present (tree m.1) (binarySpinalSpineAddress m.2 n) := by
  let P := (Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
    (fieldLaw sharedShiftCriticalBinaryLaw)
  have hseq : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw),
      ∀ n, binarySpinalValidMarkedStep (x n) := by
    rw [ae_all_iff]
    intro n
    rw [← ae_map_iff (measurable_pi_apply n).aemeasurable
      measurableSet_binarySpinalValidMarkedStep, Measure.infinitePi_map_eval]
    exact ae_binarySpinalMarkedStepLaw_valid
  have hp : ∀ᵐ z ∂P, ∀ n, binarySpinalValidMarkedStep (z.1 n) :=
    (measurePreserving_fst (μ := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw))
      (ν := fieldLaw sharedShiftCriticalBinaryLaw)).quasiMeasurePreserving.ae hseq
  have hset : MeasurableSet {m : ReproductionField × (ℕ → ℕ) | ∀ n : ℕ,
      Present (tree m.1) (binarySpinalSpineAddress m.2 n)} := by
    rw [show {m : ReproductionField × (ℕ → ℕ) | ∀ n : ℕ,
        Present (tree m.1) (binarySpinalSpineAddress m.2 n)} =
      ⋂ n : ℕ, {m | Present (tree m.1) (binarySpinalSpineAddress m.2 n)} by ext m; simp]
    apply MeasurableSet.iInter
    intro n
    have hp : MeasurableSet {p : ReproductionField × Address | Present (tree p.1) p.2} := by
      rw [show {p : ReproductionField × Address | Present (tree p.1) p.2} =
        ⋃ u : Address, {p | p.2 = u ∧ Present (tree p.1) u} by
        ext p; simp [eq_comm]]
      apply MeasurableSet.iUnion
      intro u
      exact ((measurableSet_singleton u).preimage measurable_snd).inter
        ((measurableSet_present u).preimage (measurable_tree.comp measurable_fst))
    exact hp.preimage (measurable_fst.prodMk
      ((measurable_binarySpinalSpineAddress n).comp measurable_snd))
  rw [binarySpinalTiltedMarkedFieldLaw, ae_map_iff measurable_binarySpinalAssemble.aemeasurable hset]
  exact hp.mono fun z hz n => binarySpinal_present_spine z.1 hz z.2 n

private def binarySpinalMarkedIncrement (p : BinarySpinalMarkedStep) : ℝ := p.1.2 (p.2 - 1)

private theorem measurable_binarySpinalMarkedIncrement : Measurable binarySpinalMarkedIncrement := by
  exact measurable_from_prod_countable_left fun j : ℕ =>
    ((measurable_pi_apply (j - 1)).comp measurable_snd :
      Measurable (fun r : Reproduction => r.2 (j - 1)))

private theorem binarySpinalMarkedStepLaw_map_increment :
    binarySpinalMarkedStepLaw.map binarySpinalMarkedIncrement =
      tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) := by
  classical
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one _
    exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal, weightedIntensity]
  apply Measure.ext
  intro A hA
  rw [binarySpinalMarkedStepLaw, Measure.map_apply measurable_binarySpinalMarkedIncrement hA,
    withDensity_apply _ (measurable_binarySpinalMarkedIncrement hA), withDensity_apply _ hA]
  let g : ℝ → ℝ≥0∞ := fun z => A.indicator
    (fun z => ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * z))) z
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))).indicator hA
  have hpoint (p : Reproduction × ℕ) :
      (binarySpinalMarkedIncrement ⁻¹' A).indicator binarySpinalMarkedStepWeight p =
        if binarySpinalValidMarkedStep p then g (binarySpinalMarkedIncrement p) else 0 := by
    by_cases hp : binarySpinalValidMarkedStep p
    · by_cases hz : binarySpinalMarkedIncrement p ∈ A <;>
        simp [binarySpinalMarkedStepWeight, binarySpinalMarkedIncrement, g, hp, Set.indicator]
    · simp [binarySpinalMarkedStepWeight, hp]
  rw [← lintegral_indicator (measurable_binarySpinalMarkedIncrement hA)]
  simp_rw [hpoint]
  let F : Reproduction × ℕ → ℝ≥0∞ := fun p =>
    if binarySpinalValidMarkedStep p then g (binarySpinalMarkedIncrement p) else 0
  have hF : Measurable F := Measurable.ite measurableSet_binarySpinalValidMarkedStep
    (hg.comp measurable_binarySpinalMarkedIncrement) measurable_const
  change (∫⁻ p, F p ∂sharedShiftCriticalBinaryLaw.prod Measure.count) = _
  rw [lintegral_prod _ hF.aemeasurable]
  simp_rw [F, lintegral_count]
  calc
    (∫⁻ r : Reproduction, ∑' j : ℕ, if binarySpinalValidMarkedStep (r, j) then
      g (binarySpinalMarkedIncrement (r, j)) else 0 ∂sharedShiftCriticalBinaryLaw) =
      ∫⁻ r : Reproduction, ∑ i : Fin r.1, g (r.2 i) ∂sharedShiftCriticalBinaryLaw := by
        apply lintegral_congr
        intro r
        have hchild (j : ℕ) : (if binarySpinalValidMarkedStep (r, j) then
            g (binarySpinalMarkedIncrement (r, j)) else 0) =
            if 1 ≤ j ∧ j ≤ r.1 then g (r.2 (j - 1)) else 0 := by
          by_cases hj : 1 ≤ j ∧ j ≤ r.1 <;>
            simp [binarySpinalValidMarkedStep, binarySpinalMarkedIncrement, hj]
        simp_rw [hchild]
        exact binarySpinal_valid_child_sum_general r g
    _ = ∫⁻ r : Reproduction, ∑ i : Fin r.1, g (r.2 i) ∂sharedShiftCriticalBinaryLaw :=
      rfl
    _ = ∫⁻ y, g y ∂intensity sharedShiftCriticalBinaryLaw :=
      (lintegral_intensity _ hg).symm
    _ = ∫⁻ y in A, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * y))
      ∂intensity sharedShiftCriticalBinaryLaw := by rw [lintegral_indicator hA]

private theorem binarySpinal_infinitePi_increments :
    (Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).map
      (fun x n => binarySpinalMarkedIncrement (x n)) =
      Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)) := by
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => binarySpinalMarkedStepLaw)
    (f := fun _ => binarySpinalMarkedIncrement) (fun _ => measurable_binarySpinalMarkedIncrement)]
  congr 1
  funext n
  exact binarySpinalMarkedStepLaw_map_increment

private theorem binarySpinal_position_append_singleton (x : ℝ) (f : ReproductionField)
    (u : Address) (j : ℕ) :
    position x f (u ++ [j]) = position x f u + (f u).2 (j - 1) := by
  induction u generalizing x f with
  | nil => simp [position_cons]
  | cons i u ih =>
      simp only [List.cons_append, position_cons]
      rw [ih]
      rfl

private theorem binarySpinal_position_spine (x : ℝ) (seq : ℕ → BinarySpinalMarkedStep)
    (f : ReproductionField) (n : ℕ) :
    position x (binarySpinalField seq f) (binarySpinalSpineAddress (fun k => (seq k).2) n) =
      walkPositions x (fun k => binarySpinalMarkedIncrement (seq k)) n := by
  induction n with
  | zero => simp [position_nil, binarySpinalSpineAddress]
  | succ n ih =>
      rw [show binarySpinalSpineAddress (fun k => (seq k).2) (n + 1) =
        binarySpinalSpineAddress (fun k => (seq k).2) n ++ [(seq n).2] from rfl,
        binarySpinal_position_append_singleton, ih, walkPositions_succ]
      simp [binarySpinalField, binarySpinalMarkedIncrement, binarySpinal_length_spineAddress]

private theorem binarySpinalTiltedMarkedFieldLaw_map_positions (x : ℝ) :
    binarySpinalTiltedMarkedFieldLaw.map (fun m n =>
      position x m.1 (binarySpinalSpineAddress m.2 n)) =
      (Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2))).map
          (walkPositions x) := by
  have hpos : Measurable (fun m : ReproductionField × (ℕ → ℕ) =>
      fun n => position x m.1 (binarySpinalSpineAddress m.2 n)) := by
    apply Measurable.of_eval
    intro n
    exact (measurable_binarySpinal_position_address x).comp
      (measurable_fst.prodMk ((measurable_binarySpinalSpineAddress n).comp measurable_snd))
  have hinc : Measurable (fun z : (ℕ → BinarySpinalMarkedStep) × ReproductionField =>
      fun n => binarySpinalMarkedIncrement (z.1 n)) :=
    Measurable.of_eval fun n => measurable_binarySpinalMarkedIncrement.comp
      ((measurable_pi_apply n).comp measurable_fst)
  have hwalk : Measurable (fun ξ : ℕ → ℝ => walkPositions x ξ) :=
    Measurable.of_eval fun n => measurable_walkPositions x n
  have hincseq : Measurable (fun z : ℕ → BinarySpinalMarkedStep =>
      fun n => binarySpinalMarkedIncrement (z n)) :=
    Measurable.of_eval fun n => measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply n)
  have hcomp :
      (((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
        (fieldLaw sharedShiftCriticalBinaryLaw)).map
          (fun z => walkPositions x (fun n => binarySpinalMarkedIncrement (z.1 n)))) =
        ((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).map
          (fun z n => binarySpinalMarkedIncrement (z n))).map (walkPositions x) := by
    calc
      _ = (((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
        (fieldLaw sharedShiftCriticalBinaryLaw)).map
          (fun z n => binarySpinalMarkedIncrement (z.1 n))).map (walkPositions x) :=
        (Measure.map_map hwalk hinc).symm
      _ = _ := by
        have hinner :
            (((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
              (fieldLaw sharedShiftCriticalBinaryLaw)).map
                (fun z n => binarySpinalMarkedIncrement (z.1 n))) =
            (Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).map
              (fun z n => binarySpinalMarkedIncrement (z n)) := by
          calc
            _ = ((((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
              (fieldLaw sharedShiftCriticalBinaryLaw)).map Prod.fst)).map
                (fun z n => binarySpinalMarkedIncrement (z n)) :=
              (Measure.map_map hincseq measurable_fst).symm
            _ = _ := by rw [Measure.map_fst_prod]; simp
        rw [hinner]
  calc
    binarySpinalTiltedMarkedFieldLaw.map (fun m n => position x m.1 (binarySpinalSpineAddress m.2 n)) =
        (((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
          (fieldLaw sharedShiftCriticalBinaryLaw)).map binarySpinalAssemble).map
            (fun m n => position x m.1 (binarySpinalSpineAddress m.2 n)) := rfl
    _ = ((Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)).prod
          (fieldLaw sharedShiftCriticalBinaryLaw)).map
          (fun z => walkPositions x (fun n => binarySpinalMarkedIncrement (z.1 n))) := by
      rw [Measure.map_map hpos measurable_binarySpinalAssemble]
      congr 1
      funext z n
      exact binarySpinal_position_spine x z.1 z.2 n
    _ = _ := hcomp
    _ = (Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2))).map
          (walkPositions x) := by rw [binarySpinal_infinitePi_increments]

private theorem ae_binarySpinalTiltedMarkedFieldLaw_crossing (x L : ℝ) :
    ∀ᵐ m ∂binarySpinalTiltedMarkedFieldLaw, ∃ n : ℕ,
      L < position x m.1 (binarySpinalSpineAddress m.2 n) := by
  let ν := tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one _
    exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [offspringMean]
  obtain ⟨hmem, hmean, hnondeg⟩ := critical_memLp_mean_nondeg (Measure.dirac 2) hm
  have hmem' : MemLp id 2 ν := by
    simpa [ν, sharedShiftCriticalBinaryLaw, offspringMean] using hmem
  have hmean' : (∫ y, y ∂ν) = 0 := by
    simpa [ν, sharedShiftCriticalBinaryLaw, offspringMean] using hmean
  have hnondeg' : variance id ν ≠ 0 := by
    simpa [ν, sharedShiftCriticalBinaryLaw, offspringMean] using hnondeg
  have hrec := BGW.Probability.RealWalk.ae_partialSum_unbounded νp hmem' hmean' hnondeg'
  rw [BGW.Probability.RealWalk.coe_iidLaw] at hrec
  have hpos : Measurable (fun m : ReproductionField × (ℕ → ℕ) =>
      fun n => position x m.1 (binarySpinalSpineAddress m.2 n)) := by
    apply Measurable.of_eval
    intro n
    exact (measurable_binarySpinal_position_address x).comp
      (measurable_fst.prodMk ((measurable_binarySpinalSpineAddress n).comp measurable_snd))
  have hset : MeasurableSet {S : ℕ → ℝ | ∃ n, L < S n} := by
    rw [show {S : ℕ → ℝ | ∃ n, L < S n} = ⋃ n : ℕ, {S | L < S n} by ext S; simp]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_pi_apply n)
  have hwalk : Measurable (fun ξ : ℕ → ℝ => walkPositions x ξ) :=
    Measurable.of_eval fun n => measurable_walkPositions x n
  rw [← ae_map_iff hpos.aemeasurable hset, binarySpinalTiltedMarkedFieldLaw_map_positions,
    ae_map_iff hwalk.aemeasurable hset]
  filter_upwards [hrec] with ξ hξ
  obtain ⟨n, hn⟩ := hξ.2 (L - x)
  refine ⟨n, ?_⟩
  rw [walkPositions_eq]
  change L - x < BGW.Probability.RealWalk.partialSum ξ n at hn
  linarith

private local instance binarySpinalAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalAddressSingleton : MeasurableSingletonClass Address :=
  ⟨fun _ => trivial⟩

private theorem exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal :
    exponentialIntensity sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) = 1 := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [offspringMean]
  simpa [sharedShiftCriticalBinaryLaw, offspringMean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm
private def binarySpinal_criticalBinaryTilt : ℝ := sharedShiftCriticalTilt 2

private def binarySpinal_criticalBinaryStepLaw : Measure ℝ :=
  tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)

private theorem binarySpinal_criticalBinaryStepLaw_probability :
    IsProbabilityMeasure binarySpinal_criticalBinaryStepLaw := by
  apply isProbabilityMeasure_tiltedStepLaw_of_eq_one
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [offspringMean]
  simpa [binarySpinal_criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, offspringMean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm

private def binarySpinal_highBarrierOvershootMeasure (L x : ℝ) (ω : ReproductionField) :
  Measure ℝ :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
      Measure.dirac (position x ω u - L)

private def binarySpinal_criticalHighBarrierStartWeight (x : ℝ) : ℝ :=
  letI : IsProbabilityMeasure (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal
  if 0 ≤ x then
    (stoppedRenewal (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) x).toReal *
        Real.exp (sharedShiftCriticalTilt 2 * x)
  else 0

private theorem binarySpinal_criticalHighBarrierStartWeight_eq {x : ℝ} (hx : 0 ≤ x) :
    binarySpinal_criticalHighBarrierStartWeight x =
      (1 + (1 + sharedShiftCriticalRate 2) * x / 2) *
        Real.exp (sharedShiftCriticalTilt 2 * x) := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [offspringMean]
  have h := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac (2 : ℕ)) hm hx
  let _ : IsProbabilityMeasure (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal
  have h' : stoppedRenewal (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) x =
      ENNReal.ofReal (1 + (1 + sharedShiftCriticalRate 2) * x / 2) := by
    simpa [sharedShiftCriticalBinaryLaw, offspringMean] using h
  have hr : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
  have hnonneg : 0 ≤ 1 + (1 + sharedShiftCriticalRate 2) * x / 2 := by positivity
  simp [binarySpinal_criticalHighBarrierStartWeight, hx, h', hnonneg]

private abbrev binarySpinal_CriticalMarkedField := ReproductionField × (ℕ → ℕ)

open scoped Classical in
private def binarySpinal_criticalSpineAddress (spine : ℕ → ℕ) : ℕ → Address
  | 0 => []
  | n + 1 => binarySpinal_criticalSpineAddress spine n ++ [spine n]

private abbrev binarySpinal_CriticalObservedReproduction := Reproduction ⊕ Unit

private def binarySpinal_criticalMarkedPosition (x : ℝ) (m : binarySpinal_CriticalMarkedField) (n
  : ℕ) :
  ℝ :=
  position x m.1 (binarySpinal_criticalSpineAddress m.2 n)

private def binarySpinal_criticalTiltedVertexWeight (x : ℝ) (n : ℕ) (ω : ReproductionField)
    (u : Address) : ℝ≥0∞ :=
  if u.length = n ∧ Present (tree ω) u then
    ENNReal.ofReal (Real.exp (binarySpinal_criticalBinaryTilt * (position x ω u - x)))
  else 0

private def binarySpinal_criticalPositiveVertexWeight (x : ℝ) (ω : ReproductionField) (u :
  Address)
  : ℝ :=
  if Present (tree ω) u ∧ SurvivesAt x ω u then
    binarySpinal_criticalHighBarrierStartWeight (position x ω u)
  else 0

private def binarySpinal_criticalFirstUpperExit (L x : ℝ) (ω : ReproductionField) (u :
  Address) :
  Prop :=
  Present (tree ω) u ∧
    (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u

private def binarySpinal_criticalUpperExit (L x : ℝ) (ω : ReproductionField) (u : Address) :
  Prop :=
  Present (tree ω) u ∧
    (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u

private def binarySpinal_criticalUpperSpineTime (L x : ℝ) (m : binarySpinal_CriticalMarkedField)
  : ℕ :=
  sInf {n : ℕ | L < binarySpinal_criticalMarkedPosition x m n}

private def binarySpinal_criticalEmptyField : ReproductionField := fun _ => (0, fun _ => 0)

private def binarySpinal_criticalDescendantField (ω : ReproductionField) (v : Address) :
  ReproductionField :=
  v.foldl (fun descendant j => subfield descendant j) ω

private theorem binarySpinal_criticalDescendantField_nil (ω : ReproductionField) :
    binarySpinal_criticalDescendantField ω [] = ω := by rfl

private theorem binarySpinal_criticalDescendantField_cons (ω : ReproductionField) (j : ℕ) (v :
  Address) :
    binarySpinal_criticalDescendantField ω (j :: v) =
      binarySpinal_criticalDescendantField (subfield ω j) v := by rfl

private theorem binarySpinal_criticalDescendantField_apply (ω : ReproductionField) (v u :
  Address) :
    binarySpinal_criticalDescendantField ω v u = ω (v ++ u) := by
  induction v generalizing ω with
  | nil => rfl
  | cons j v ih =>
      simpa [binarySpinal_criticalDescendantField, subfield] using ih (ω := subfield ω j)

private abbrev binarySpinal_CriticalStoppedSpineData :=
  ℕ × (ℕ → ℕ) × (ℕ → binarySpinal_CriticalObservedReproduction)

open scoped Classical in
private def binarySpinal_criticalStoppedSpineData (L x : ℝ) (m : binarySpinal_CriticalMarkedField) :
    binarySpinal_CriticalStoppedSpineData :=
  (binarySpinal_criticalUpperSpineTime L x m,
    fun k => if k < binarySpinal_criticalUpperSpineTime L x m then m.2 k else 0,
    fun k => if k < binarySpinal_criticalUpperSpineTime L x m then
      Sum.inl (restrictActive (m.1 (binarySpinal_criticalSpineAddress m.2 k)))
    else Sum.inr ())

private def binarySpinal_criticalOffSpineSibling (d : binarySpinal_CriticalStoppedSpineData) (kj
  : ℕ ×
  ℕ) : Prop :=
  kj.1 < d.1 ∧ 1 ≤ kj.2 ∧ kj.2 ≠ d.2.1 kj.1 ∧
    match d.2.2 kj.1 with
    | Sum.inl r => kj.2 ≤ r.1
    | Sum.inr () => False

private def binarySpinal_criticalStoppedSpinePosition (x : ℝ) (d :
  binarySpinal_CriticalStoppedSpineData) : ℕ → ℝ
  | 0 => x
  | k + 1 => binarySpinal_criticalStoppedSpinePosition x d k +
      match d.2.2 k with
      | Sum.inl r => r.2 (d.2.1 k - 1)
      | Sum.inr () => 0

private def binarySpinal_criticalStoppedSiblingPosition (x : ℝ) (d :
  binarySpinal_CriticalStoppedSpineData)
    (kj : ℕ × ℕ) : ℝ :=
  binarySpinal_criticalStoppedSpinePosition x d kj.1 +
    match d.2.2 kj.1 with
    | Sum.inl r => r.2 (kj.2 - 1)
    | Sum.inr () => 0

open scoped Classical in
private def binarySpinal_criticalOffSpineFields (L x : ℝ) (m : binarySpinal_CriticalMarkedField) :
    (ℕ × ℕ) → ReproductionField :=
  fun kj => if binarySpinal_criticalOffSpineSibling (binarySpinal_criticalStoppedSpineData L x m)
    kj then
    binarySpinal_criticalDescendantField m.1 (binarySpinal_criticalSpineAddress m.2 kj.1 ++ [kj.2])
  else binarySpinal_criticalEmptyField

private def binarySpinal_criticalOffSpineProductLaw (d : binarySpinal_CriticalStoppedSpineData) :
    Measure ((ℕ × ℕ) → ReproductionField) :=
  Measure.infinitePi fun kj => if binarySpinal_criticalOffSpineSibling d kj then
    fieldLaw sharedShiftCriticalBinaryLaw else Measure.dirac binarySpinal_criticalEmptyField

private def binarySpinal_criticalOffSpineAttachLaw (d : binarySpinal_CriticalStoppedSpineData) :
    Measure (binarySpinal_CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField)) :=
  (binarySpinal_criticalOffSpineProductLaw d).map (fun fields => (d, fields))

private def binarySpinal_criticalGenerationRestriction (n : ℕ) (ω : ReproductionField) :
    Address → binarySpinal_CriticalObservedReproduction :=
  fun u => if Present (tree ω) u ∧ u.length < n then
    Sum.inl (restrictActive (ω u)) else Sum.inr ()

@[instance_reducible]
private def binarySpinal_criticalGenerationMeasurableSpace (n : ℕ) :
  MeasurableSpace ReproductionField :=
  MeasurableSpace.comap (binarySpinal_criticalGenerationRestriction n) inferInstance

private def binarySpinal_criticalTiltedGenerationDensity (x : ℝ) (n : ℕ) (ω :
  ReproductionField) :
  ℝ≥0∞ :=
  ∑' u : Address, binarySpinal_criticalTiltedVertexWeight x n ω u

private def binarySpinal_criticalPositiveGenerationDensity (x : ℝ) (n : ℕ) (ω :
  ReproductionField) :
  ℝ≥0∞ :=
  (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
    ∑' u : Address, if u.length = n then
      ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) else 0

private def binarySpinal_criticalPositiveWalkWeight (y : ℝ) : ℝ :=
  let _ : IsProbabilityMeasure binarySpinal_criticalBinaryStepLaw :=
    binarySpinal_criticalBinaryStepLaw_probability
  (stoppedRenewal binarySpinal_criticalBinaryStepLaw y).toReal

open scoped Classical in
private def binarySpinal_criticalPositiveWalkKernel (y : ℝ) : Measure ℝ :=
  let _ : IsProbabilityMeasure binarySpinal_criticalBinaryStepLaw :=
    binarySpinal_criticalBinaryStepLaw_probability
  if 0 ≤ y then
    binarySpinal_criticalBinaryStepLaw.withDensity fun z => ENNReal.ofReal
      (if 0 ≤ y + z then binarySpinal_criticalPositiveWalkWeight (y + z) /
        binarySpinal_criticalPositiveWalkWeight y else 0)
  else 0

open scoped Classical in
private def binarySpinal_criticalUpperLineRestriction (L x : ℝ) (ω : ReproductionField) :
    Address → binarySpinal_CriticalObservedReproduction :=
  fun u => if Present (tree ω) u ∧
    ∀ k ≤ u.length, position x ω (u.take k) ≤ L then
      Sum.inl (restrictActive (ω u)) else Sum.inr ()

@[instance_reducible]
private def binarySpinal_criticalUpperLineMeasurableSpace (L x : ℝ) :
  MeasurableSpace ReproductionField :=
  MeasurableSpace.comap (binarySpinal_criticalUpperLineRestriction L x) inferInstance

open scoped Classical in
private def binarySpinal_criticalTiltedStoppedDensity (L x : ℝ) (ω : ReproductionField) :
  ℝ≥0∞ :=
  ∑' u : Address, if binarySpinal_criticalFirstUpperExit L x ω u then
    ENNReal.ofReal (Real.exp (binarySpinal_criticalBinaryTilt * (position x ω u - x))) else 0

open scoped Classical in
private def binarySpinal_criticalPositiveStoppedDensity (L x : ℝ) (ω : ReproductionField) :
  ℝ≥0∞ :=
  (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
    ∑' u : Address, if binarySpinal_criticalUpperExit L x ω u then
      ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight (position x ω u)) else 0

open scoped Classical in
private def binarySpinal_criticalStoppedOffSpineFields (L x : ℝ) (m :
  binarySpinal_CriticalMarkedField) :
    (ℕ × ℕ) → Address → binarySpinal_CriticalObservedReproduction :=
  fun kj => if binarySpinal_criticalOffSpineSibling (binarySpinal_criticalStoppedSpineData L x m)
    kj then
    binarySpinal_criticalUpperLineRestriction
      (L - binarySpinal_criticalStoppedSiblingPosition x (binarySpinal_criticalStoppedSpineData L
        x m) kj) 0
      (binarySpinal_criticalOffSpineFields L x m kj)
  else fun _ => Sum.inr ()

open scoped Classical in
private def binarySpinal_criticalStoppedOffSpineProductLaw (L x : ℝ) (d :
  binarySpinal_CriticalStoppedSpineData) :
    Measure ((ℕ × ℕ) → Address → binarySpinal_CriticalObservedReproduction) :=
  Measure.infinitePi fun kj => if binarySpinal_criticalOffSpineSibling d kj then
    (fieldLaw sharedShiftCriticalBinaryLaw).map
      (binarySpinal_criticalUpperLineRestriction (L - binarySpinal_criticalStoppedSiblingPosition
        x d kj) 0)
  else Measure.dirac (fun _ => Sum.inr ())

private def binarySpinal_criticalStoppedOffSpineAttachLaw (L x : ℝ) (d :
  binarySpinal_CriticalStoppedSpineData) :
    Measure (binarySpinal_CriticalStoppedSpineData ×
      ((ℕ × ℕ) → Address → binarySpinal_CriticalObservedReproduction)) :=
  (binarySpinal_criticalStoppedOffSpineProductLaw L x d).map (fun fields => (d, fields))

private theorem binarySpinal_measurable_criticalSpineAddress (n : ℕ) :
    Measurable (fun spine : ℕ → ℕ => binarySpinal_criticalSpineAddress spine n) :=
  measurable_binarySpinal_spineAddress binarySpinal_criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl) n

private theorem binarySpinal_measurable_markedPosition (x : ℝ) (n : ℕ) :
    Measurable (fun m : binarySpinal_CriticalMarkedField =>
      binarySpinal_criticalMarkedPosition x m n) := by
  exact measurable_binarySpinal_position_address x |>.comp
    (measurable_fst.prodMk ((binarySpinal_measurable_criticalSpineAddress n).comp measurable_snd))

private theorem binarySpinal_measurable_restrictActive_spine (k : ℕ) :
    Measurable (fun m : binarySpinal_CriticalMarkedField =>
      restrictActive (m.1 (binarySpinal_criticalSpineAddress m.2 k))) := by
  exact measurable_binarySpinal_restrictActive_address.comp
    (measurable_fst.prodMk ((binarySpinal_measurable_criticalSpineAddress k).comp measurable_snd))

private theorem binarySpinal_measurable_criticalUpperSpineTime (L x : ℝ) :
    Measurable (binarySpinal_criticalUpperSpineTime L x) := by
  exact measurable_binarySpinal_nat_sInf _ fun n =>
    measurableSet_lt measurable_const (binarySpinal_measurable_markedPosition x n)

private theorem binarySpinal_measurable_criticalStoppedSpineData (L x : ℝ) :
    Measurable (binarySpinal_criticalStoppedSpineData L x) := by
  have ht : Measurable (binarySpinal_criticalUpperSpineTime L x) :=
    binarySpinal_measurable_criticalUpperSpineTime L x
  refine ht.prodMk (Measurable.prodMk ?_ ?_)
  · apply Measurable.of_eval
    intro k
    exact Measurable.ite (measurableSet_lt measurable_const ht)
      ((measurable_pi_apply k).comp measurable_snd) measurable_const
  · apply Measurable.of_eval
    intro k
    exact Measurable.ite (measurableSet_lt measurable_const ht)
      (measurable_inl.comp (binarySpinal_measurable_restrictActive_spine k))
        measurable_const

private instance binarySpinal_criticalOffSpineProductLaw_probability (d :
  binarySpinal_CriticalStoppedSpineData) :
    IsProbabilityMeasure (binarySpinal_criticalOffSpineProductLaw d) := by
  classical
  unfold binarySpinal_criticalOffSpineProductLaw
  infer_instance

private theorem binarySpinal_measurableSet_offSpineSibling (kj : ℕ × ℕ) :
    MeasurableSet {d : binarySpinal_CriticalStoppedSpineData | binarySpinal_criticalOffSpineSibling d
      kj} := by
  classical
  rcases kj with ⟨k, j⟩
  by_cases hj : 1 ≤ j
  · have hobs : Measurable (fun d : binarySpinal_CriticalStoppedSpineData => d.2.2 k) :=
      (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    have hdir : Measurable (fun d : binarySpinal_CriticalStoppedSpineData => d.2.1 k) :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    have hcount : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
        (binarySpinalObservationValue (d.2.2 k)).1) :=
      measurable_fst.comp (measurable_binarySpinalObservationValue.comp hobs)
    have heq : {d | binarySpinal_criticalOffSpineSibling d (k, j)} = {d |
        k < d.1 ∧ j ≠ d.2.1 k ∧ j ≤ (binarySpinalObservationValue (d.2.2 k)).1} := by
      have hj0 : j ≠ 0 := by omega
      ext d
      cases h : d.2.2 k <;>
        simp [binarySpinal_criticalOffSpineSibling, hj, hj0, h, binarySpinalObservationValue]
    rw [heq]
    exact (measurableSet_lt
      (show Measurable (fun _ : binarySpinal_CriticalStoppedSpineData => k) from measurable_const)
      measurable_fst).inter (((measurableSet_eq_fun
      (show Measurable (fun _ : binarySpinal_CriticalStoppedSpineData => j) from measurable_const)
      hdir).compl).inter (measurableSet_le
      (show Measurable (fun _ : binarySpinal_CriticalStoppedSpineData => j) from measurable_const)
        hcount))
  · have heq : {d | binarySpinal_criticalOffSpineSibling d (k, j)} = ∅ := by
      ext d
      simp [binarySpinal_criticalOffSpineSibling, hj]
    rw [heq]
    exact MeasurableSet.empty

private theorem binarySpinal_criticalGenerationRestriction_cons (n j : ℕ) (ω :
  ReproductionField)
    (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    (fun v => binarySpinal_criticalGenerationRestriction (n + 1) ω (j :: v)) =
      binarySpinal_criticalGenerationRestriction n (subfield ω j) :=
  by
    unfold binarySpinal_criticalGenerationRestriction
    exact binarySpinal_generationRestriction_cons n j ω hj

private theorem binarySpinal_observedPresent_criticalGenerationRestriction (n : ℕ) (u : Address)
    (hu : u.length ≤ n) (ω : ReproductionField) :
    binarySpinalObservedPresent (binarySpinal_criticalGenerationRestriction n ω) u ↔ Present (tree
      ω) u :=
  by
    unfold binarySpinal_criticalGenerationRestriction
    exact binarySpinal_observedPresent_generation n u hu ω

private theorem binarySpinal_observedPosition_criticalGenerationRestriction (n : ℕ) (u : Address)
    (hu : u.length ≤ n) (x : ℝ) (ω : ReproductionField) (hp : Present (tree ω) u) :
    binarySpinalObservedPosition x (binarySpinal_criticalGenerationRestriction n ω) u =
      position x ω u :=
  by
    unfold binarySpinal_criticalGenerationRestriction
    exact binarySpinal_observedPosition_generation n u hu x ω hp

private theorem binarySpinal_measurable_criticalGenerationRestriction (n : ℕ) :
    Measurable (binarySpinal_criticalGenerationRestriction n) :=
  by
    unfold binarySpinal_criticalGenerationRestriction
    exact measurable_binarySpinalGenerationRestriction n

private theorem binarySpinal_measurable_startWeight :
  Measurable binarySpinal_criticalHighBarrierStartWeight := by
  have heq : binarySpinal_criticalHighBarrierStartWeight = fun x => if 0 ≤ x then
      (1 + (1 + sharedShiftCriticalRate 2) * x / 2) *
        Real.exp (sharedShiftCriticalTilt 2 * x) else 0 := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [hx, binarySpinal_criticalHighBarrierStartWeight_eq hx]
    · simp [binarySpinal_criticalHighBarrierStartWeight, hx]
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const

private theorem binarySpinal_measurable_walkWeight :
  Measurable binarySpinal_criticalPositiveWalkWeight :=
  binarySpinal_measurablePositiveWalkWeight

private theorem binarySpinal_walkWeight_pos {y : ℝ} (hy : 0 ≤ y) :
    0 < binarySpinal_criticalPositiveWalkWeight y := by
  have hr : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
  change 0 < binarySpinalPositiveWalkWeight y
  rw [binarySpinalPositiveWalkWeight_eq hy]
  positivity

private theorem binarySpinal_measurable_stoppedSpinePosition (x : ℝ) (k : ℕ) :
    Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
      binarySpinal_criticalStoppedSpinePosition x d k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have hobs : Measurable (fun d : binarySpinal_CriticalStoppedSpineData => d.2.2 k) :=
        (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
      have hdir : Measurable (fun d : binarySpinal_CriticalStoppedSpineData => d.2.1 k) :=
        (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
      have hseq : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
          (binarySpinalObservationValue (d.2.2 k)).2) :=
        measurable_snd.comp (measurable_binarySpinalObservationValue.comp hobs)
      have heval : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
          (binarySpinalObservationValue (d.2.2 k)).2 (d.2.1 k - 1)) := by
        have hdyn : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
          measurable_from_prod_countable_left fun j : ℕ =>
            (measurable_pi_apply j : Measurable fun f : ℕ → ℝ => f j)
        exact hdyn.comp (hseq.prodMk (hdir.sub measurable_const))
      have hd : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
          match d.2.2 k with
          | Sum.inl r => r.2 (d.2.1 k - 1)
          | Sum.inr () => 0) := by
        have heq : (fun d : binarySpinal_CriticalStoppedSpineData =>
            match d.2.2 k with
            | Sum.inl r => r.2 (d.2.1 k - 1)
            | Sum.inr () => 0) = fun d =>
              (binarySpinalObservationValue (d.2.2 k)).2 (d.2.1 k - 1) := by
          funext d
          cases h : d.2.2 k <;> simp [binarySpinalObservationValue]
        rw [heq]
        exact heval
      exact ih.add hd

private theorem binarySpinal_measurable_stoppedSiblingPosition (x : ℝ) (kj : ℕ × ℕ)
  :
    Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
      binarySpinal_criticalStoppedSiblingPosition x d kj) := by
  rcases kj with ⟨k, j⟩
  have hobs : Measurable (fun d : binarySpinal_CriticalStoppedSpineData => d.2.2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hseq : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
      (binarySpinalObservationValue (d.2.2 k)).2) :=
    measurable_snd.comp (measurable_binarySpinalObservationValue.comp hobs)
  have heval : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
      (binarySpinalObservationValue (d.2.2 k)).2 (j - 1)) := by
    have hdyn : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
      measurable_from_prod_countable_left fun i : ℕ =>
        (measurable_pi_apply i : Measurable fun f : ℕ → ℝ => f i)
    exact hdyn.comp (hseq.prodMk measurable_const)
  have hd : Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
      match d.2.2 k with
      | Sum.inl r => r.2 (j - 1)
      | Sum.inr () => 0) := by
    have heq : (fun d : binarySpinal_CriticalStoppedSpineData =>
        match d.2.2 k with
        | Sum.inl r => r.2 (j - 1)
        | Sum.inr () => 0) = fun d =>
          (binarySpinalObservationValue (d.2.2 k)).2 (j - 1) := by
      funext d
      cases h : d.2.2 k <;> simp [binarySpinalObservationValue]
    rw [heq]
    exact heval
  change Measurable (fun d : binarySpinal_CriticalStoppedSpineData =>
    binarySpinal_criticalStoppedSpinePosition x d k + _)
  exact (binarySpinal_measurable_stoppedSpinePosition x k).add hd

private instance binarySpinal_criticalStoppedOffSpineProductLaw_probability (L x : ℝ)
    (d : binarySpinal_CriticalStoppedSpineData) :
    IsProbabilityMeasure (binarySpinal_criticalStoppedOffSpineProductLaw L x d) := by
  classical
  unfold binarySpinal_criticalStoppedOffSpineProductLaw
  infer_instance

end BGW.BranchingRandomWalk
