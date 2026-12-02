/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferWeightAux

/-!
# First white-first dominant graft

Deleting a graft gives a white-first lexicographic remainder. `Fin.find` selects the first
minimizer, independently of the shapes and names of tied grafts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Remove one indexed graft while preserving the order of all other grafts. -/
def RootGraftData.eraseGraft (d : RootGraftData) (i : Fin d.grafts.length) :
    List TwoTypeTree :=
  d.grafts.take i.1 ++ d.grafts.drop (i.1 + 1)

/-- Aggregate `(black,white)` counts `(V,U)` of the graft forest with `i` removed. -/
def nonDominantCountsAt_BW (d : RootGraftData) (i : Fin d.grafts.length) : ℕ × ℕ :=
  (((d.eraseGraft i).map fun t => count t .even).sum,
    ((d.eraseGraft i).map fun t => count t .odd).sum)

open scoped Classical in
/-- The first graft in source order attaining the minimum white-first key. `Fin.find` chooses the
least index satisfying the equality, so ties cannot depend on graft shape or identifiers. -/
noncomputable def dominantGraft (d : RootGraftData) : Option (Fin d.grafts.length) :=
  if h : d.grafts.length = 0 then none
  else
    let i0 : Fin d.grafts.length := ⟨0, Nat.pos_of_ne_zero h⟩
    let lexKey := fun i =>
      (toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) : ℕ ×ₗ ℕ)
    let hex := Finset.exists_min_image Finset.univ lexKey
      ⟨i0, Finset.mem_univ i0⟩
    let i := Classical.choose hex
    some (Fin.find (fun j => lexKey j = lexKey i) ⟨i, rfl⟩)

/-- Empty-forest characterization of dominant selection. -/
@[simp]
theorem dominantGraft_eq_none_iff (d : RootGraftData) :
    dominantGraft d = none ↔ d.grafts = [] := by
  classical
  by_cases h : d.grafts.length = 0
  · constructor
    · intro hdom
      exact List.eq_nil_of_length_eq_zero h
    · intro hg
      simp [dominantGraft, h]
  · constructor
    · intro hdom
      simp [dominantGraft, h] at hdom
    · intro hg
      exact (h (by simp [hg])).elim

/-- A selected graft is minimal for the actual white-first lexicographic order. -/
theorem dominantGraft_minimizer (d : RootGraftData) {j : Fin d.grafts.length}
    (hj : dominantGraft d = some j) :
    ∀ i,
      (toLex ((nonDominantCountsAt_BW d j).2, (nonDominantCountsAt_BW d j).1) : ℕ ×ₗ ℕ) ≤
        toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) := by
  classical
  unfold dominantGraft at hj
  split at hj
  · simp at hj
  next h =>
    dsimp only at hj
    obtain rfl := Option.some.inj hj
    intro k
    let i0 : Fin d.grafts.length := ⟨0, Nat.pos_of_ne_zero h⟩
    let lexKey := fun i =>
      (toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) : ℕ ×ₗ ℕ)
    let hex := Finset.exists_min_image Finset.univ lexKey
      ⟨i0, Finset.mem_univ i0⟩
    let i := Classical.choose hex
    have hmin := (Classical.choose_spec hex).2 k (Finset.mem_univ k)
    have hspec := Fin.find_spec (p := fun j => lexKey j = lexKey i) ⟨i, rfl⟩
    exact hspec.le.trans hmin

/-- The selected graft is the first minimizer: every earlier index has a different remainder. -/
theorem dominantGraft_first_minimizer (d : RootGraftData) {j : Fin d.grafts.length}
    (hj : dominantGraft d = some j) :
    ∀ i, i < j →
      (toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) : ℕ ×ₗ ℕ) ≠
        toLex ((nonDominantCountsAt_BW d j).2, (nonDominantCountsAt_BW d j).1) := by
  classical
  unfold dominantGraft at hj
  split at hj
  · simp at hj
  next h =>
    dsimp only at hj
    obtain rfl := Option.some.inj hj
    intro k hki hkey
    let i0 : Fin d.grafts.length := ⟨0, Nat.pos_of_ne_zero h⟩
    let lexKey := fun i =>
      (toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) : ℕ ×ₗ ℕ)
    let hex := Finset.exists_min_image Finset.univ lexKey
      ⟨i0, Finset.mem_univ i0⟩
    let i := Classical.choose hex
    apply Fin.find_min (p := fun j => lexKey j = lexKey i) ⟨i, rfl⟩ hki
    exact hkey.trans (Fin.find_spec (p := fun j => lexKey j = lexKey i) ⟨i, rfl⟩)

end BGW.Multitype.TwoType
