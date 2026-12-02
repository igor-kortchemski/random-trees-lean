/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionGH
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Looptree coding measure

This file pushes Lebesgue probability on the unit interval forward to a coded looptree.
It also defines jointly measurable open- and closed-ball masses on every càdlàg path,
using the totalized raw coding distance away from valid excursions.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-- The Borel structure on the fresh coded-looptree carrier only;
applies only at `SeparationQuotient (LoopCodingPoint e)`; no generic `SeparationQuotient`
instance. -/
noncomputable instance CodedLooptree.instMeasurableSpace (e : LoopExcursion) :
    MeasurableSpace (CodedLooptree e) := borel _

/-- Compatibility with the existing quotient metric topology. -/
instance CodedLooptree.instBorelSpace (e : LoopExcursion) :
    BorelSpace (CodedLooptree e) := ⟨rfl⟩

/-- Measurability follows from the established continuous projection. -/
theorem measurable_looptreeProjection (e : LoopExcursion) : Measurable (looptreeProjection e) :=
  (continuous_looptreeProjection e).measurable

/-- Lebesgue probability pushed forward through the actual coding projection. -/
noncomputable def looptreeMass (e : LoopExcursion) : ProbabilityMeasure (CodedLooptree e) :=
  ⟨Measure.map (looptreeProjection e) (volume : Measure unitInterval), inferInstance⟩

/-- The probability-measure coercion is definitionally the pushforward. -/
@[simp] theorem coe_looptreeMass (e : LoopExcursion) :
    (looptreeMass e : Measure (CodedLooptree e)) =
      Measure.map (looptreeProjection e) (volume : Measure unitInterval) := by
  rfl

/-- Evaluation on a measurable set is the volume of its exact time preimage. -/
theorem looptreeMass_apply (e : LoopExcursion) {A : Set (CodedLooptree e)}
    (hA : MeasurableSet A) :
    (looptreeMass e : Measure (CodedLooptree e)) A =
      volume (looptreeProjection e ⁻¹' A) := by
  exact Measure.map_apply (measurable_looptreeProjection e) hA

/-- Exact open-ball preimage, for every real radius including zero. -/
theorem looptreeMass_ball (e : LoopExcursion) (t : unitInterval) (r : ℝ) :
    (looptreeMass e : Measure (CodedLooptree e))
        (Metric.ball (looptreeProjection e t) r) =
      volume {s | excursionLoopDist e.1 s t < r} := by
  rw [looptreeMass_apply e Metric.isOpen_ball.measurableSet]
  congr 1

/-- Exact closed-ball preimage, for every real radius including zero. -/
theorem looptreeMass_closedBall (e : LoopExcursion) (t : unitInterval) (r : ℝ) :
    (looptreeMass e : Measure (CodedLooptree e))
        (Metric.closedBall (looptreeProjection e t) r) =
      volume {s | excursionLoopDist e.1 s t ≤ r} := by
  rw [looptreeMass_apply e Metric.isClosed_closedBall.measurableSet]
  congr 1

/-- Raw open-ball mass. Off valid excursions this is only the totalized raw
value of the coding distance; no geometric interpretation is asserted. For `¬ IsLoopExcursion f`
the integrand is a totalized `tsum` and may be negative or junk. No monotonicity or `r < 0`
vanishing is claimed. Only `looptreeMass_ball_eq_looptreeBallMass` and its closed counterpart, on a
bundled `LoopExcursion`, carry geometric content. -/
noncomputable def looptreeBallMass (f : D 1 ℝ) (t : unitInterval) (r : ℝ) : ℝ≥0∞ :=
  volume {s | excursionLoopDist f s t < r}

/-- Raw closed-ball mass, with the same totalization convention.
For `¬ IsLoopExcursion f` the integrand is a totalized `tsum` and may be negative or junk. No
monotonicity or `r < 0` vanishing is claimed. Only `looptreeMass_ball_eq_looptreeBallMass` and its
closed counterpart, on a bundled `LoopExcursion`, carry geometric content. -/
noncomputable def looptreeClosedBallMass (f : D 1 ℝ) (t : unitInterval) (r : ℝ) : ℝ≥0∞ :=
  volume {s | excursionLoopDist f s t ≤ r}

/-- Joint raw open-ball measurability in path, centre time, and real radius.
Measurability is for the ambient `MeasurableSpace (D 1 ℝ)` instance (the Borel σ-algebra of the
Skorokhod topology, as used throughout `BGW.Skorokhod`), the product σ-algebra on
`D 1 ℝ × (unitInterval × ℝ)`, and the Borel σ-algebra on `ℝ≥0∞`. -/
theorem measurable_looptreeBallMass :
    Measurable (fun p : D 1 ℝ × (unitInterval × ℝ) =>
      looptreeBallMass p.1 p.2.1 p.2.2) := by
  have hdist : Measurable (fun q : (D 1 ℝ × (unitInterval × ℝ)) × unitInterval =>
      excursionLoopDist q.1.1 q.2 q.1.2.1) :=
    measurable_excursionLoopDist_raw.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hset : MeasurableSet {q : (D 1 ℝ × (unitInterval × ℝ)) × unitInterval |
      excursionLoopDist q.1.1 q.2 q.1.2.1 < q.1.2.2} :=
    measurableSet_lt hdist
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  simpa only [looptreeBallMass, Set.preimage_ofPred_eq] using
    (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) hset)

/-- Joint raw closed-ball measurability in path, centre time, and real radius.
Measurability is for the ambient `MeasurableSpace (D 1 ℝ)` instance (the Borel σ-algebra of the
Skorokhod topology, as used throughout `BGW.Skorokhod`), the product σ-algebra on
`D 1 ℝ × (unitInterval × ℝ)`, and the Borel σ-algebra on `ℝ≥0∞`. -/
theorem measurable_looptreeClosedBallMass :
    Measurable (fun p : D 1 ℝ × (unitInterval × ℝ) =>
      looptreeClosedBallMass p.1 p.2.1 p.2.2) := by
  have hdist : Measurable (fun q : (D 1 ℝ × (unitInterval × ℝ)) × unitInterval =>
      excursionLoopDist q.1.1 q.2 q.1.2.1) :=
    measurable_excursionLoopDist_raw.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hset : MeasurableSet {q : (D 1 ℝ × (unitInterval × ℝ)) × unitInterval |
      excursionLoopDist q.1.1 q.2 q.1.2.1 ≤ q.1.2.2} :=
    measurableSet_le hdist
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  simpa only [looptreeClosedBallMass, Set.preimage_ofPred_eq] using
    (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) hset)

/-- Actual open quotient mass equals the raw mass on its valid excursion. -/
theorem looptreeMass_ball_eq_looptreeBallMass (e : LoopExcursion)
    (t : unitInterval) (r : ℝ) :
    (looptreeMass e : Measure (CodedLooptree e))
        (Metric.ball (looptreeProjection e t) r) = looptreeBallMass e.1 t r := by
  exact looptreeMass_ball e t r

/-- Actual closed quotient mass equals the raw mass on its valid excursion. -/
theorem looptreeMass_closedBall_eq_looptreeClosedBallMass (e : LoopExcursion)
    (t : unitInterval) (r : ℝ) :
    (looptreeMass e : Measure (CodedLooptree e))
        (Metric.closedBall (looptreeProjection e t) r) =
      looptreeClosedBallMass e.1 t r := by
  exact looptreeMass_closedBall e t r

/-- Almost-everywhere statements transport from time to the quotient for
measurable predicates. -/
theorem ae_looptreeMass_of_ae_volume (e : LoopExcursion) (P : CodedLooptree e → Prop)
    (hP : MeasurableSet {x | P x}) (h : ∀ᵐ t : unitInterval, P (looptreeProjection e t)) :
    ∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)), P x := by
  exact (ae_map_iff (measurable_looptreeProjection e).aemeasurable hP).2 h

end BGW.Looptrees
