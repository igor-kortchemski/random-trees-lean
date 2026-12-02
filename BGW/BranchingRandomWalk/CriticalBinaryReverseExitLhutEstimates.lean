/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxPointwise
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxRestart
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxWalk

/-!
# Critical-binary estimates for `Lhut0`

The marked history records increments, active litters and selected directions before the next
litter. The sibling weight combines the sibling exit sum with the frozen sibling sum. The
estimates concern restart, stopped occupation, and conditional sibling moments.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The marked increments and active litter/selected-child pairs before the next litter.

At depth zero this is the pair of empty functions. At positive depth it records exactly the first
k increments, active litters and directions, excluding the depth-k litter; it is definitionally
the map used for the marked-prefix joint law. Absent marked addresses use the project's totalized
coordinates. -/
@[expose] public def criticalMarkedHistory (x : ℝ) (k : ℕ) (m : CriticalMarkedField) :
    (Fin k → ℝ) × (Fin k → Reproduction × ℕ) :=
  ((fun i => criticalMarkedIncrements x m i),
    (fun i => (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))
/-- AHZ's `bₖ₊₁`: exit weight plus the `ρ`-power of the squared frozen sibling sum.

An empty sibling set and a valid one-child litter give zero. An invalid selection excludes no
child and hence includes all active children. The sibling interpretation applies on the almost
surely present marked ray; away from it this is a totalized value. [AidekonHuZindy2013] -/
@[expose] public def criticalMarkedSiblingWeight (m : CriticalMarkedField) (k : ℕ) : ℝ≥0∞ :=
  let u := criticalSpineAddress m.2 k
  let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k)
  (∑ i ∈ s, ENNReal.ofReal (Real.exp (criticalBinaryTilt * active (m.1 u) i))) +
    ((∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) ^
      (2 : ℕ)) ^ criticalBinaryTilt

/-- AHZ `Lhut0` restart bound: the strict gap `τ_{L-r}+K < τ_L` has eventual probability at
most twice the ordinary-walk survival probability at r. The factor 2 controls the positive
finite-prefix density. [AidekonHuZindy2013]

At K=0 this retains the boundary case. Almost-sure upper crossing makes the empty-hit `sInf=0`
convention harmless in the proof. -/
public theorem eventually_measure_criticalUpperSpineTime_gap_le
    {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (K : ℕ) :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    ∀ᶠ L : ℝ in atTop,
      criticalPositiveMarkedFieldLaw x
        {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m} ≤
      2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
        {ξ | ∀ n ≤ K, walkPositions 0 ξ n ≤ r} :=
  LhutRestart.gap_bound hx hr K

/-- The positive marked stopped occupation has an eventually uniform finite bound. -/
public theorem exists_criticalMarkedOccupation_bound {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ L : ℝ in atTop,
      (∫⁻ m, ∑' k : ℕ, if k < criticalUpperSpineTime L x m then
        ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L))) else 0
        ∂criticalPositiveMarkedFieldLaw x) ≤ C :=
  LhutTransform.occupation_bound hx hκ

/-- A common conditional sibling moment, with its two AHZ domination clauses as conjunct four.
The positive marked law is zero for x<0, and `hx` fences the moment to nonnegative starts. The
pointwise bounds separately hold for all L,x,m,k by their universal quantifier.
[AidekonHuZindy2013] -/
public theorem exists_criticalMarkedSiblingWeight_conditional_moment :
    ∃ δ : ℝ, ∃ C : ℝ≥0∞, 0 < δ ∧ C < ∞ ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ k : ℕ,
        ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)), MeasurableSet A →
          (∫⁻ m in criticalMarkedHistory x k ⁻¹' A,
            criticalMarkedSiblingWeight m k ^ δ ∂criticalPositiveMarkedFieldLaw x) ≤
            C * criticalPositiveMarkedFieldLaw x (criticalMarkedHistory x k ⁻¹' A)) ∧
      ∀ (L x : ℝ) (m : CriticalMarkedField) (k : ℕ),
        let u := criticalSpineAddress m.2 k
        let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k)
        (∑ i ∈ s, ENNReal.ofReal (Real.exp (criticalBinaryTilt * active (m.1 u) i))) ≤
          criticalMarkedSiblingWeight m k ∧
        (if (∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) >
            Real.exp (criticalBinaryTilt * (L - criticalMarkedPosition x m k) / 2)
          then 1 else 0) ≤
          ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 * (criticalMarkedPosition x m k - L))) *
            criticalMarkedSiblingWeight m k := by
  obtain ⟨δ, C, hδ, hC, hmoment⟩ := LhutSibling.conditional_moment
    criticalMarkedHistory (fun _ _ => rfl) criticalMarkedSiblingWeight (fun _ _ => rfl)
  exact ⟨δ, C, hδ, hC, hmoment,
    LhutPublic.sibling_dominations criticalMarkedSiblingWeight (fun _ _ => rfl)⟩


end BGW.BranchingRandomWalk
