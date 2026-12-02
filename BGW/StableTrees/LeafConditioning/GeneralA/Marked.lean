/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralA.Defs
public import BGW.StableTrees.LeafConditioning.MarkedForest.Defs
public import BGW.Tree.MarkedCount
import BGW.LocallyFinite.MarkedConditioning.Basic

/-!
# Marked counts in the generalized cycle lemma

Rotation-invariant arbitrary offspring marks in the weighted forest cycle lemma. The counts and
their identities agree with `BGW.Tree.MarkedCount`.

Provenance: donor `invariance-principles-galton-watson-leaves`.
Revision: `0f3642f00d79fe45b87d6dae021868696f9c00f3`.
Sources:
`BGWLeaves/GeneralA/Marked.lean`.
-/

@[expose] public section
namespace BGW.StableTrees.LeafConditioning.GeneralA.Marked

open BGW
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable (A : Set ℕ)

/-- Number of vertices of the plane tree `t` whose number of children lies in `A`. -/
noncomputable def treeACount (t : PlaneTree) : ℕ := PlaneTree.treeACount A t

/-- Number of letters `z` of the word `x` (Łukasiewicz increments) whose offspring count
`z + 1` lies in `A`. -/
noncomputable def wordACount (x : List ℤ) : ℕ := BGW.wordACount A x

/-- Total number of `A`-marked vertices (number of children in `A`) of a plane forest. -/
noncomputable def forestACount (ts : PlaneForest) : ℕ := PlaneForest.forestACount A ts

/-- Total weight (product of `w` over the vertices) of the plane forests with `j` trees,
`p` vertices and `n` marked vertices. -/
noncomputable def forestAWeight (w : ℕ → ℝ≥0∞) (j p n : ℕ) : ℝ≥0∞ :=
  PlaneForest.forestAWeight A w j p n

/-- Offspring vectors of length `p` with `∑ ω i + j = p` and exactly `n` coordinates in `A`:
the marked version of the forest bridge set. -/
noncomputable def markedForestBridges (j p n : ℕ) : Set (Fin p → ℕ) :=
  PlaneForest.markedForestBridges A j p n

/-- The number of marked letters is invariant under cyclic rotation. -/
theorem wordACount_rotate (x : List ℤ) (i : ℕ) :
    wordACount A (x.rotate i) = wordACount A x := by
  exact BGW.wordACount_rotate A x i

/-- The number of marked increments of a tree equals its number of marked vertices. -/
theorem wordACount_increments (t : PlaneTree) :
    wordACount A t.increments = treeACount A t := by
  exact BGW.PlaneTree.wordACount_increments A t

/-- The marked count of a step word is the number of marked offspring values. -/
theorem wordACount_stepWord {p : ℕ} (ω : Fin p → ℕ) :
    wordACount A (stepWord ω) = (List.ofFn ω).countP (fun k => decide (k ∈ A)) := by
  exact BGW.wordACount_stepWord A ω

/-- The marked-forest Kemperman identity relates size times forest weight to the marked bridge
weight series. -/
theorem natCast_mul_forestAWeight (w : ℕ → ℝ≥0∞) {j : ℕ} (hj : 1 ≤ j) (p n : ℕ) :
    (p : ℝ≥0∞) * forestAWeight A w j p n =
      (j : ℝ≥0∞) * ∑' ω : Fin p → ℕ,
        (markedForestBridges A j p n).indicator (fun ω => ∏ i, w (ω i)) ω := by
  exact BGW.PlaneForest.natCast_mul_forestAWeight A w hj p n


end

end BGW.StableTrees.LeafConditioning.GeneralA.Marked
