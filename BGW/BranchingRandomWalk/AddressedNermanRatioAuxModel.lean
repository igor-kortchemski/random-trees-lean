/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxData
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxConstruction
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxBounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Addressed sums on the critical ladder model
-/

public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- Critical ladder samples consist of a field and independent address-indexed fillers. -/
abbrev LadderSample := ReproductionField × (Address → ReproductionField)

/-- The critical ladder model expressed using the local auxiliary functions. -/
@[expose] def ladderModel : AddressedReproduction LadderSample where
  law := (fieldLaw sharedShiftCriticalBinaryLaw).prod
    (Measure.infinitePi fun _ : Address => fieldLaw sharedShiftCriticalBinaryLaw)
  reproduction u p := (selectedDatum p u).1
  intensity := BranchingProcess.intensity

/-- Count projection from the local joint datum. -/
@[expose] def countPath : AddressedReproduction.Characteristic LadderSample :=
  fun p u => (selectedDatum p u).2.1

/-- Exponential projection from the local joint datum. -/
@[expose] def exponentialPath : AddressedReproduction.Characteristic LadderSample :=
  fun p u => (selectedDatum p u).2.2.1

/-- Remainder projection from the local joint datum. -/
@[expose] def remainderPath : AddressedReproduction.Characteristic LadderSample :=
  fun p u => (selectedDatum p u).2.2.2

private theorem ladderModel_tree (p : LadderSample) :
    ladderModel.tree p = tree (rawField p.1) := by
  rw [ladderModel.tree_eq]
  symm
  apply tree_eq_of_eq_on_present
  intro u hu
  simp [ladderModel, selectedDatum, hu, rawDatum]

private theorem ladderModel_birth (p : LadderSample) (u : Address)
    (hu : Present (ladderModel.tree p) u) :
    ladderModel.birthTime p u = ladderTime p.1 (rawAddress p.1 u) := by
  rw [ladderModel_tree] at hu
  rw [ladderModel.birthTime_eq]
  calc
    _ = position 0 (rawField p.1) u := by
      symm
      refine position_eq_of_eq_on_present _ _ (fun v hv => ?_) 0 hu
      simp [ladderModel, selectedDatum, hv, rawDatum]
    _ = _ := position_eq_address_value (ladderChildrenList p.1) (ladderTime p.1)
      (by simp only [ladderTime, position_nil, mul_zero, neg_zero]) u hu

/-- Finite ladders identify the present addressed vertices with the original strict records. -/
theorem ladderModel_address_bijOn (p : LadderSample)
    (hloc : ∀ a ∈ rawLadderTree p.1, (ladderChildren p.1 a).Finite) :
    Set.BijOn (rawAddress p.1) {u | Present (ladderModel.tree p) u} (rawLadderTree p.1) := by
  rw [ladderModel_tree]
  exact ladderAddress_bijOn p.1 hloc

private theorem present_data (p : LadderSample) (u : Address)
    (hu : Present (ladderModel.tree p) u) :
    selectedDatum p u = rawDatum p.1 (rawAddress p.1 u) := by
  rw [ladderModel_tree] at hu
  simp [selectedDatum, hu]

open scoped Classical in
/-- The count characteristic regroups over the finite target line. -/
theorem ladderModel_count_regroup (p : LadderSample) (s : ℝ) (hs : 0 ≤ s)
    (hloc : ∀ a ∈ rawLadderTree p.1, (ladderChildren p.1 a).Finite)
    (hline : (criticalStoppedLine (s / criticalBinaryTilt) p.1).Finite) :
    ladderModel.characteristicSum countPath s p =
      (criticalStoppedLineCount (s / criticalBinaryTilt) p.1).toReal := by
  classical
  rw [addressed_regrouping ladderModel countPath p p.1 (rawAddress p.1) s hs hline
    (ladderModel_address_bijOn p hloc) (ladderModel_birth p) (fun _ => 1)
    (fun u hu => congrArg (fun d : LadderDatum => d.2.1) (present_data p u hu))]
  let S := criticalStoppedLine (s / criticalBinaryTilt) p.1
  change (∑' v, S.indicator (fun _ => (1 : ℝ)) v) =
    (∑' v, S.indicator (fun _ => (1 : ℝ≥0∞)) v).toReal
  dsimp only [S]
  rw [← hline.coe_toFinset]
  simp only [← sum_eq_tsum_indicator, Finset.sum_const, nsmul_eq_mul, mul_one,
    ENNReal.toReal_natCast]

open scoped Classical in
/-- The exponential characteristic regroups over the finite target line. -/
theorem ladderModel_exponential_regroup (p : LadderSample) (s : ℝ) (hs : 0 ≤ s)
    (hloc : ∀ a ∈ rawLadderTree p.1, (ladderChildren p.1 a).Finite)
    (hline : (criticalStoppedLine (s / criticalBinaryTilt) p.1).Finite) :
    ladderModel.characteristicSum exponentialPath s p =
      ∑' v : Address, (criticalStoppedLine (s / criticalBinaryTilt) p.1).indicator
        (fun v => Real.exp (criticalBinaryTilt * position 0 p.1 v + s)) v := by
  rw [addressed_regrouping ladderModel exponentialPath p p.1 (rawAddress p.1) s hs hline
    (ladderModel_address_bijOn p hloc) (ladderModel_birth p) Real.exp
    (fun u hu => congrArg (fun d : LadderDatum => d.2.2.1) (present_data p u hu))]
  simp only [ladderTime, sub_neg_eq_add, add_comm s]

open scoped Classical in
/-- The remainder characteristic regroups over the finite target line. -/
theorem ladderModel_remainder_regroup (p : LadderSample) (s : ℝ) (hs : 0 ≤ s)
    (hloc : ∀ a ∈ rawLadderTree p.1, (ladderChildren p.1 a).Finite)
    (hline : (criticalStoppedLine (s / criticalBinaryTilt) p.1).Finite) :
    ladderModel.characteristicSum remainderPath s p =
      ∑' v : Address, (criticalStoppedLine (s / criticalBinaryTilt) p.1).indicator
        (fun v => -(criticalBinaryTilt * position 0 p.1 v + s) *
          Real.exp (criticalBinaryTilt * position 0 p.1 v + s)) v := by
  rw [addressed_regrouping ladderModel remainderPath p p.1 (rawAddress p.1) s hs hline
    (ladderModel_address_bijOn p hloc) (ladderModel_birth p) (fun x => -x * Real.exp x)
    (fun u hu => (congrArg (fun d : LadderDatum => d.2.2.2) (present_data p u hu)).trans
      (rawDatum_remainder _ _))]
  simp only [ladderTime, sub_neg_eq_add, add_comm s]


/-! ## Supplier-local fixtures for the private readdressing data -/

example (p : LadderSample) (hloc : ∀ a ∈ rawLadderTree p.1, (ladderChildren p.1 a).Finite) :
    Set.BijOn (rawAddress p.1) {u | Present (ladderModel.tree p) u} (rawLadderTree p.1) := by
  exact ladderModel_address_bijOn p hloc

example (p : LadderSample) (u : Address) (hu : Present (ladderModel.tree p) u) :
    selectedDatum p u = rawDatum p.1 (rawAddress p.1 u) := by
  exact present_data p u hu

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
