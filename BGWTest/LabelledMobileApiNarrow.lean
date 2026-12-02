/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.LabelledMobile

/-!
# Ordinary-import checks for the labelled-mobile quotient API

The concrete carrier is a raw representative of the BDG image of the one-edge tree.
-/

namespace BGWTest.LabelledMobileApiNarrow

open BGW BGW.PlaneTree
open BGW.RandomMaps

noncomputable section

private def zeroLabelled (t : PlaneTree) : WellLabelledPlaneTree where
  tree := t
  label := fun _ => 0
  label_root := rfl
  label_first := fun _ _ => by decide
  label_step := fun _ _ _ => by decide
  label_last := fun _ _ => rfl

private def oneEdge : LabelledMobileCell 2 1 :=
  ⟨zeroLabelled (PlaneTree.node [PlaneTree.leaf]), by decide, by decide⟩

private noncomputable def rawOneEdge : RawOrientedPointedMap 1 :=
  Classical.choose (OrientedRootedPointedBipartiteMap.ofRaw_surjective
    (bdgjsMap (n := 2) (K := 1) (by decide) oneEdge true).1)

private noncomputable def rootedOneEdge : RawRootedPointedMap 1 := rawOneEdge.forget

private noncomputable def unpointedOneEdge : RawOrientedRootedMap 1 := rawOneEdge.forgetPoint

example : OrientedRootedPointedBipartiteMap.ofRaw rawOneEdge =
    OrientedRootedPointedBipartiteMap.ofRaw rawOneEdge := by
  apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
  apply OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff.mpr
  refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl, ?_⟩
  intro d hd
  simpa using hd

example : RootedPointedBipartiteMap.ofRaw rootedOneEdge =
    RootedPointedBipartiteMap.ofRaw rootedOneEdge := by
  apply RootedPointedBipartiteMap.ofRaw_eq_iff.mpr
  apply RootedPointedBipartiteMap.rawRootedMapIso_iff.mpr
  refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro d hd
    simpa using hd
  · intro d hd
    simpa using hd

example : OrientedRootedBipartiteMap.ofRaw unpointedOneEdge =
    OrientedRootedBipartiteMap.ofRaw unpointedOneEdge := by
  apply OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr
  apply OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff.mpr
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩

example : OrientedRootedPointedBipartiteMap.elim (fun _ => (1 : ℕ)) (fun _ _ _ => rfl)
    (OrientedRootedPointedBipartiteMap.ofRaw rawOneEdge) = 1 := by
  simp

example : RootedPointedBipartiteMap.elim (fun _ => (1 : ℕ)) (fun _ _ _ => rfl)
    (RootedPointedBipartiteMap.ofRaw rootedOneEdge) = 1 := by
  simp

example : OrientedRootedBipartiteMap.elim (fun _ => (1 : ℕ)) (fun _ _ _ => rfl)
    (OrientedRootedBipartiteMap.ofRaw unpointedOneEdge) = 1 := by
  simp

end

end BGWTest.LabelledMobileApiNarrow
