/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseCoordinates

/-!
# Measurability of marked critical-binary spine data

Private measurability of variable spine addresses and marked positions, and the evaluation of the
marked path at the marked spine positions. The measurability of the stopped data and retained
window data is owned by `CriticalBinaryReverseExitFiniteExits`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance daryInverseSpineStoppedDataMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

private theorem measurable_concat (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {α : Type*} [MeasurableSpace α]
    (f : α → Address) (g : α → ℕ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => (f a).concat (g a)) := by
  apply measurable_to_countable'
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    convert MeasurableSet.empty
    ext a
    simp
  | append_singleton v j =>
    have hset : (fun a => (f a).concat (g a)) ⁻¹' {v.concat j} =
        f ⁻¹' {v} ∩ g ⁻¹' {j} := by
      ext a
      simp
    rw [show (fun a => (f a).concat (g a)) ⁻¹' {v ++ [j]} =
        f ⁻¹' {v} ∩ g ⁻¹' {j} by simpa only [List.concat_eq_append] using hset]
    exact (hf (measurableSet_singleton v)).inter (hg (measurableSet_singleton j))

private theorem measurable_spineAddress (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalSpineAddress m.2 n) := by
  induction n with
  | zero => simpa only [criticalSpineAddress] using
      (measurable_const : Measurable (fun _ : CriticalMarkedField => ([] : Address)))
  | succ n ih =>
    have hg : Measurable (fun m : CriticalMarkedField => m.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    simpa [criticalSpineAddress, List.concat_eq_append] using
      measurable_concat _d₀ _hd₀ (fun m : CriticalMarkedField => criticalSpineAddress m.2 n)
        (fun m => m.2 n) ih hg

private theorem measurable_markedPosition (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (x : ℝ) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalMarkedPosition x m n) := by
  have hjoint : Measurable (fun p : Address × CriticalMarkedField =>
      position x p.2.1 p.1) :=
    measurable_from_prod_countable_right fun u =>
      (measurable_position x u).comp measurable_fst
  exact hjoint.comp ((measurable_spineAddress _d₀ _hd₀ n).prodMk measurable_id)

end BGW.BranchingRandomWalk

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

/-- The marked path evaluates to the marked spine positions. -/
theorem criticalMarkedPath_apply (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (x : ℝ) (m : CriticalMarkedField) (n :
  ℕ) :
    criticalMarkedPath x m n = criticalMarkedPosition x m n := by
  rw [← walkPositions_criticalMarkedIncrements]
  induction n with
  | zero => simp [walkPositions_zero, criticalMarkedPosition]
  | succ n ih =>
      rw [walkPositions_succ, ih]
      simp [criticalMarkedIncrements]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
