/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxEuler
public import BGW.RandomMaps.ScoopAuxSplit
public import BGW.RandomMaps.ScoopAuxGlue
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# Scoop decomposition

Euler's inequality for connected rotation systems, the scoop split of a boundary map, and the
inverse gluing of tree-indexed fillings.
-/

public section

noncomputable section

namespace BGW.RandomMaps

private theorem orbit_eq_mk_proof {D : Type*} (f : Equiv.Perm D) (d : D) :
    orbit f d = Quotient.mk _ d := rfl

/-- The orbit constructor is quotienting by the permutation's same-cycle relation. -/
theorem orbit_eq_mk {D : Type*} (f : Equiv.Perm D) (d : D) :
    orbit f d = Quotient.mk _ d := orbit_eq_mk_proof f d

private theorem rotationConnected_iff_proof {D : Type*} (α σ : Equiv.Perm D) :
    RotationConnected α σ ↔ ∀ d e : D, ∃ gs : List (Equiv.Perm D),
      (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
        gs.foldl (fun x g => g x) d = e := Iff.rfl

/-- Reachability by words in two permutations and their inverses characterizes rotational
connectivity. -/
theorem rotationConnected_iff {D : Type*} (α σ : Equiv.Perm D) :
    RotationConnected α σ ↔ ∀ d e : D, ∃ gs : List (Equiv.Perm D),
      (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
        gs.foldl (fun x g => g x) d = e := rotationConnected_iff_proof α σ

end BGW.RandomMaps

end
