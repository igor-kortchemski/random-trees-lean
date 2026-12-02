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
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs

/-!
# Private stopped-projection proofs for critical binary spinal changes

Implementation of the relative-barrier stopped projection and its transport through infinite
product and attach laws. All declarations are private implementation details.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private def binarySpinalStoppedCoordinate (L x : ℝ) (d :
  binarySpinal_CriticalStoppedSpineData)
    (kj : ℕ × ℕ) : ReproductionField → Address → binarySpinal_CriticalObservedReproduction
      :=
  if binarySpinal_criticalOffSpineSibling d kj then
    binarySpinal_criticalUpperLineRestriction (L - binarySpinal_criticalStoppedSiblingPosition x
      d kj) 0
  else fun _ _ => Sum.inr ()

private def binarySpinalStoppedProjection (L x : ℝ) (z :
  binarySpinal_CriticalStoppedSpineData ×
    ((ℕ × ℕ) → ReproductionField)) : binarySpinal_CriticalStoppedSpineData ×
    ((ℕ × ℕ) → Address → binarySpinal_CriticalObservedReproduction) :=
  (z.1, fun kj => binarySpinalStoppedCoordinate L x z.1 kj (z.2 kj))

private theorem binarySpinal_measurable_upperLine_eval {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → ℝ} (hB : Measurable B) {f : Ω → ReproductionField} (hf : Measurable f)
    (u : Address) : Measurable (fun ω =>
      binarySpinal_criticalUpperLineRestriction (B ω) 0 (f ω) u)
      := by
  unfold binarySpinal_criticalUpperLineRestriction
  have hp : MeasurableSet {ω | Present (tree (f ω)) u} :=
    (measurableSet_present u).preimage (measurable_tree.comp hf)
  have hle : MeasurableSet {ω | ∀ k ≤ u.length, position 0 (f ω) (u.take k) ≤ B ω} :=
    by
    rw [show {ω | ∀ k ≤ u.length, position 0 (f ω) (u.take k) ≤ B ω} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ u.length), {ω | position 0 (f ω) (u.take k) ≤ B ω} by
        ext ω; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_position 0 (u.take k)).comp hf) hB
  exact Measurable.ite (hp.inter hle)
    (measurable_inl.comp (measurable_restrictActive.comp
      ((measurable_pi_apply u).comp hf))) measurable_const

private theorem binarySpinal_measurable_stoppedProjection (L x : ℝ) :
    Measurable (binarySpinalStoppedProjection L x) := by
  classical
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro kj
  have hbar : Measurable (fun z : binarySpinal_CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) =>
        L - binarySpinal_criticalStoppedSiblingPosition x z.1 kj) :=
    measurable_const.sub ((binarySpinal_measurable_stoppedSiblingPosition x kj).comp
      measurable_fst)
  have hfields : Measurable (fun z : binarySpinal_CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) => z.2 kj) :=
    (measurable_pi_apply kj).comp measurable_snd
  have hactive : MeasurableSet {z : binarySpinal_CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) | binarySpinal_criticalOffSpineSibling z.1 kj} :=
    (binarySpinal_measurableSet_offSpineSibling kj).preimage measurable_fst
  have hdefault : Measurable (fun _ : binarySpinal_CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) => fun _ : Address =>
      (Sum.inr () : binarySpinal_CriticalObservedReproduction)) :=
    Measurable.of_eval fun _ => measurable_const
  simpa only [binarySpinalStoppedProjection, binarySpinalStoppedCoordinate,
    ite_apply] using
    (Measurable.ite hactive (Measurable.of_eval
      (binarySpinal_measurable_upperLine_eval hbar
      hfields))
      hdefault)

private theorem binarySpinal_stoppedProjection_product_map (L x : ℝ)
    (d : binarySpinal_CriticalStoppedSpineData) :
    (binarySpinal_criticalOffSpineProductLaw d).map (fun fields kj =>
      binarySpinalStoppedCoordinate L x d kj (fields kj)) =
      binarySpinal_criticalStoppedOffSpineProductLaw L x d := by
  classical
  have hcoord (kj : ℕ × ℕ) : Measurable (binarySpinalStoppedCoordinate L x d kj) := by
    by_cases hk : binarySpinal_criticalOffSpineSibling d kj
    · simp only [binarySpinalStoppedCoordinate, hk, ↓reduceIte]
      exact Measurable.of_eval (binarySpinal_measurable_upperLine_eval
        (show Measurable (fun _ : ReproductionField =>
          L - binarySpinal_criticalStoppedSiblingPosition x d kj) from measurable_const)
        (f := fun ω : ReproductionField => ω) measurable_id)
    · simp [binarySpinalStoppedCoordinate, hk]
  unfold binarySpinal_criticalOffSpineProductLaw binarySpinal_criticalStoppedOffSpineProductLaw
  rw [Measure.infinitePi_map_pi (μ := fun kj : (ℕ × ℕ) =>
      if binarySpinal_criticalOffSpineSibling d kj then fieldLaw sharedShiftCriticalBinaryLaw
      else Measure.dirac binarySpinal_criticalEmptyField) hcoord]
  congr 1
  funext kj
  by_cases hk : binarySpinal_criticalOffSpineSibling d kj <;>
    simp [binarySpinalStoppedCoordinate, hk]

private theorem binarySpinal_stoppedProjection_attach_map (L x : ℝ)
    (d : binarySpinal_CriticalStoppedSpineData) :
    (binarySpinal_criticalOffSpineAttachLaw d).map (binarySpinalStoppedProjection L x) =
      binarySpinal_criticalStoppedOffSpineAttachLaw L x d := by
  classical
  have hp : Measurable (fun fields : (ℕ × ℕ) → ReproductionField => (d, fields)) :=
    measurable_prodMk_left
  have hfields : Measurable (fun fields : (ℕ × ℕ) → ReproductionField =>
      fun kj => binarySpinalStoppedCoordinate L x d kj (fields kj)) := by
    apply Measurable.of_eval
    intro kj
    by_cases hk : binarySpinal_criticalOffSpineSibling d kj
    · simp only [binarySpinalStoppedCoordinate, hk, ↓reduceIte]
      exact Measurable.of_eval (binarySpinal_measurable_upperLine_eval
        (show Measurable (fun _ : (ℕ × ℕ) → ReproductionField =>
          L - binarySpinal_criticalStoppedSiblingPosition x d kj) from measurable_const)
        (f := fun fields : (ℕ × ℕ) → ReproductionField => fields kj)
        (measurable_pi_apply kj))
    · simp [binarySpinalStoppedCoordinate, hk]
  have hp' : Measurable (fun fields : (ℕ × ℕ) → Address →
    binarySpinal_CriticalObservedReproduction =>
      (d, fields)) := measurable_prodMk_left
  unfold binarySpinal_criticalOffSpineAttachLaw binarySpinal_criticalStoppedOffSpineAttachLaw
  rw [Measure.map_map (binarySpinal_measurable_stoppedProjection L x) hp,
    ← binarySpinal_stoppedProjection_product_map L x d, Measure.map_map hp' hfields]
  congr 1

private theorem binarySpinal_stoppedProjection_independence_of_offspine {L x : ℝ}
    (Q : Measure binarySpinal_CriticalMarkedField)
    (hoff : Q.map (fun m => (binarySpinal_criticalStoppedSpineData L x m,
      binarySpinal_criticalOffSpineFields L x m)) =
      (Q.map (binarySpinal_criticalStoppedSpineData L x)).bind
        binarySpinal_criticalOffSpineAttachLaw) :
    Q.map (fun m => (binarySpinal_criticalStoppedSpineData L x m,
      binarySpinal_criticalStoppedOffSpineFields L x m)) =
      (Q.map (binarySpinal_criticalStoppedSpineData L x)).bind
        (binarySpinal_criticalStoppedOffSpineAttachLaw L x) := by
  have hpair : Measurable (fun m : binarySpinal_CriticalMarkedField =>
      (binarySpinal_criticalStoppedSpineData L x m, binarySpinal_criticalOffSpineFields L x m)) :=
    (binarySpinal_measurable_criticalStoppedSpineData L x).prodMk
      (binarySpinal_measurable_criticalOffSpineFields L x)
  calc
    Q.map (fun m => (binarySpinal_criticalStoppedSpineData L x m,
      binarySpinal_criticalStoppedOffSpineFields L x m)) =
        (Q.map (fun m => (binarySpinal_criticalStoppedSpineData L x m,
          binarySpinal_criticalOffSpineFields L x m))).map
          (binarySpinalStoppedProjection L x) := by
      rw [Measure.map_map (binarySpinal_measurable_stoppedProjection L x) hpair]
      congr 1
      funext m
      simp only [Function.comp_apply, binarySpinalStoppedProjection]
      congr 1
      funext kj u
      by_cases hk : binarySpinal_criticalOffSpineSibling (binarySpinal_criticalStoppedSpineData L x m)
        kj <;>
        simp [binarySpinalStoppedCoordinate, binarySpinal_criticalStoppedOffSpineFields, hk]
    _ = ((Q.map (binarySpinal_criticalStoppedSpineData L x)).bind
      binarySpinal_criticalOffSpineAttachLaw).map
        (binarySpinalStoppedProjection L x) := by rw [hoff]
    _ = (Q.map (binarySpinal_criticalStoppedSpineData L x)).bind (fun d =>
        (binarySpinal_criticalOffSpineAttachLaw d).map (binarySpinalStoppedProjection L
          x)) := by
      rw [Measure.map_bind binarySpinal_measurable_criticalOffSpineAttachLaw.aemeasurable
        (binarySpinal_measurable_stoppedProjection L x).aemeasurable]
    _ = _ := by
      congr 1
      funext d
      exact binarySpinal_stoppedProjection_attach_map L x d


private theorem binarySpinal_stoppedPosition_eq_of_recursion
    (a : ℝ → binarySpinal_CriticalStoppedSpineData → ℕ → ℝ)
    (hzero : ∀ x d, a x d 0 = x)
    (hsucc : ∀ x d k, a x d (k + 1) = a x d k +
      (match d.2.2 k with
      | Sum.inl r => r.2 (d.2.1 k - 1)
      | Sum.inr () => 0))
    (x : ℝ) (d : binarySpinal_CriticalStoppedSpineData) (k : ℕ) :
    a x d k = binarySpinal_criticalStoppedSpinePosition x d k := by
  induction k with
  | zero => exact hzero x d
  | succ k ih =>
    rw [hsucc, binarySpinal_criticalStoppedSpinePosition, ih]
    rfl

end BGW.BranchingRandomWalk
