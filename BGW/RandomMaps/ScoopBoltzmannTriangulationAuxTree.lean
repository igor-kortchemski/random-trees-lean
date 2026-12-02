/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.Scoop
import all BGW.RandomMaps.ScoopAuxSplitTreeFacts

/-! # Parity counting helpers for exposure-Boltzmann triangulations -/

@[expose] public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees
open scoped BigOperators

namespace BGW.RandomMaps.ScoopBoltzmannTriangulationAux

/-- Black degrees sum to tree size minus one. -/
theorem finsum_one_add_childCount_blackVertex (t : PlaneTree) :
    ∑ᶠ b : BlackVertex t, (childCount t b.1.1 + 1) = t.size - 1 :=
  finsum_one_add_childCount_blackVertex_aux t

/-- White degrees sum to the number of black vertices. -/
theorem finsum_childCount_whiteVertex (t : PlaneTree) :
    ∑ᶠ w : WhiteVertex t, childCount t w.1.1 = Nat.card (BlackVertex t) :=
  finsum_childCount_whiteVertex_aux t

/-- White also includes the root, so white and black vertices add to the tree size. -/
theorem natCard_white_add_black (t : PlaneTree) :
    Nat.card (WhiteVertex t) + Nat.card (BlackVertex t) = t.size := by
  let _ : Finite (WhiteVertex t) :=
    Finite.of_injective (fun w : WhiteVertex t => w.1) Subtype.val_injective
  let _ : Finite (BlackVertex t) :=
    Finite.of_injective (fun b : BlackVertex t => b.1) Subtype.val_injective
  have hc := Nat.card_congr (whiteBlackEquiv t)
  rw [Nat.card_sum] at hc
  have hcard : Nat.card t.Vertex = t.size := by
    rw [Nat.card_eq_fintype_card]
    exact BGW.ContinuumTrees.FiniteTree.card_vertex t
  exact hc.trans hcard

end BGW.RandomMaps.ScoopBoltzmannTriangulationAux

end
