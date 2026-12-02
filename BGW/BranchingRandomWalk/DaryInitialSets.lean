/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscape

/-!
# Deterministic d-ary initial sets and their external boundary

Addresses, connected finite initial sets, and external boundaries for the deterministic d-ary tree,
with their binary specializations.
-/

@[expose] public section

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- An address in the infinite deterministic d-ary tree, using one-based child labels. -/
def IsDaryAddress (d : ℕ) (u : Address) : Prop :=
  ∀ j ∈ u, 1 ≤ j ∧ j ≤ d

/-- Binary addresses in the general d-ary encoding are exactly the binary addresses.
-/
theorem isDaryAddress_two (u : Address) :
    IsDaryAddress 2 u ↔ IsBinaryAddress u := by
  simp only [IsDaryAddress, IsBinaryAddress]
  constructor <;> intro h j hj <;> have hj' := h j hj <;> omega

/-- A finite connected initial set containing the root, encoded by root membership, d-ary
addresses, and closure under the parent operation `List.dropLast`. -/
def IsCriticalDaryInitialSet (d : ℕ) (A : Finset Address) : Prop :=
  [] ∈ A ∧ (∀ u ∈ A, IsDaryAddress d u) ∧ ∀ u ∈ A, u.dropLast ∈ A

-- The binder `hd` only fixes the source domain and stays unused; the core and
-- `unusedArguments` linters are silenced for this declaration alone.
set_option linter.unusedVariables false in
/-- The root-only set is a nonempty connected initial set for every intended litter size.
The hypothesis `hd` is kept unused to preserve the source domain. -/
@[nolint unusedArguments]
theorem isCriticalDaryInitialSet_singleton_root (d : ℕ) (hd : 2 ≤ d) :
    IsCriticalDaryInitialSet d {[]} := by
  refine ⟨by simp, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_singleton] at hu
    subst u
    simp [IsDaryAddress]
  · intro u hu
    simp only [Finset.mem_singleton] at hu
    subst u
    simp

/-- At `d = 2`, the d-ary connected-initial-set predicate agrees with the binary
connected-initial-set predicate. -/
theorem isCriticalDaryInitialSet_two (A : Finset Address) :
    IsCriticalDaryInitialSet 2 A ↔ IsChaseEscapeInitialSet A := by
  constructor
  · rintro ⟨hroot, haddr, hparent⟩
    exact ⟨hroot, fun u hu => (isDaryAddress_two u).mp (haddr u hu), hparent⟩
  · rintro ⟨hroot, haddr, hparent⟩
    exact ⟨hroot, fun u hu => (isDaryAddress_two u).mpr (haddr u hu), hparent⟩

/-- The external d-ary boundary: children of vertices of `A` which do not lie in `A`. -/
def criticalDaryBoundary (d : ℕ) (A : Finset Address) : Finset Address :=
  (A.biUnion fun u => (Finset.Icc 1 d).image (fun j => u ++ [j])) \ A

/-- The binary external boundary agrees with `chaseEscapeBoundary`. -/
theorem criticalDaryBoundary_two (A : Finset Address) :
    criticalDaryBoundary 2 A = chaseEscapeBoundary A := by
  unfold criticalDaryBoundary chaseEscapeBoundary
  apply congrArg (· \ A)
  apply Finset.biUnion_congr rfl
  intro u hu
  ext v
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, ⟨hj₁, hj₂⟩, rfl⟩
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩

end BGW.BranchingRandomWalk
