/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.LocallyFinite
public import BGW.LocallyFinite.Atoms
public import BGW.LocallyFinite.Topology

/-!
# Decoding finite locally finite trees

The finite tree equivalence decodes every finite locally finite tree to a plane tree. Non-finite
inputs use the plane-tree leaf as a junk value; this does not assert that the input was finite.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace BGW.Looptrees

open BGW.PlaneTree

/-- Concrete decoder via the existing finite equivalence, leaf elsewhere.
The tree carrier of [CurienKortchemski2014], l. 970–992, and `thm:continuity`, l. 993–1000. -/
def finiteTreeOrLeaf (τ : BGW.LocallyFinite.Tree) : PlaneTree :=
  if h : BGW.LocallyFinite.FiniteVertices τ then PlaneTree.equivFiniteVertices.symm ⟨τ, h⟩
  else PlaneTree.leaf

end BGW.Looptrees

/-- Local discrete tree sigma-algebra. No global core instance. -/
local instance planeTreeMeasurableSpace : MeasurableSpace BGW.PlaneTree := ⊤

namespace BGW.Looptrees
open BGW.PlaneTree

/-- Measurable decoding into the LOCAL discrete tree space;
[CurienKortchemski2014], `thm:continuity`, l. 993–1000, and `cor:discretencstable`, l. 1156–1163. -/
theorem measurable_finiteTreeOrLeaf : Measurable finiteTreeOrLeaf := by
  apply (measurable_const (a := PlaneTree.leaf)).measurable_of_countable_ne
  apply (Set.countable_range PlaneTree.toLocallyFinite).mono
  intro τ hτ
  by_contra hτfin
  have hi : ¬ LocallyFinite.FiniteVertices τ := by
    simpa only [LocallyFinite.range_toLocallyFinite, mem_ofPred_eq] using hτfin
  exact hτ (by simp [finiteTreeOrLeaf, hi])

/-- Decoder is inverse on finite embedded trees, not a path decoder;
[CurienKortchemski2014], l. 970–992 and 1033–1044. -/
theorem finiteTreeOrLeaf_toLocallyFinite (τ : PlaneTree) :
    finiteTreeOrLeaf τ.toLocallyFinite = τ := by
  simp only [finiteTreeOrLeaf, dite_eq_left τ.finiteVertices_toLocallyFinite]
  change PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices τ) = τ
  rw [Equiv.symm_apply_apply]

end BGW.Looptrees
