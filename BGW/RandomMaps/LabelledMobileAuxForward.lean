/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxBlackVisits
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Forward map insertion

The inserted rotations give a rooted pointed map. Its labels give the graph distance
and determine the orientation of the root dart.
-/

open BGW.PlaneTree
noncomputable section
namespace BGW.RandomMaps

/-- Actual expanded-contour corner insertion gives the rotation system directly. -/
private noncomputable def bdgjsRawRotation {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) : BDGJSRotationSystem (n - 1) where
  edge := pairedDartPerm (n - 1)
  vertex := insertedCornerPermutation hn T
  edge_involutive := bdgjsRawRotation_edge_involutive (n - 1)
  edge_fixedPointFree := bdgjsRawRotation_edge_fixedPointFree (n - 1)
  bipartite := bdgjsRawRotation_bipartite hn T
  connected := bdgjsRawRotation_connected hn T
  genus_zero := bdgjsRawRotation_genus_zero hn T

/-- The raw rooted pointed map obtained by expanded-contour insertion. -/
private noncomputable def bdgjsRawMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) : RawOrientedPointedMap (n - 1) where
  rotation := bdgjsRawRotation hn T
  rootDart := if ε then sourceDart ⟨0, by omega⟩ else targetDart ⟨0, by omega⟩
  point := orbit (bdgjsRawRotation hn T).vertex
    (targetDart
      (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1)
        (minimumSource T.1 (by have hs := T.2.1; omega))))

private theorem bdgjsRawMap_vertexCount {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    rawVertexCount (bdgjsRawMap hn T ε).rotation = K + 1 := by
  change Nat.card (OrbitClass (insertedCornerPermutation hn T)) = K + 1
  rw [Nat.card_congr (insertedOrbitEquiv hn T), Finite.card_option, natCard_leaves, T.2.2]

private theorem rawForwardPoint_none {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    insertedOrbitEquiv hn T (bdgjsRawMap hn T ε).point = none := by
  let hsize : 1 < T.1.tree.size := by have hs := T.2.1; omega
  let m := minimumSource T.1 hsize
  let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) m
  have hi : cellSource T i = m := Fin.ext rfl
  have hm := bdgjsSuccessor_none_iff T.1 m |>.mpr (minimumSource_minimal T.1 hsize)
  change cellDartVertex T (targetDart i) = none
  rw [cellDartVertex, cellCorner_target, cellSuccessor, hi, hm]
  rfl

private theorem rawDistance_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (d : Fin (2 * (n - 1))) :
    rawDistance (bdgjsRawMap hn T ε) d =
      endpointLabel T.1 (cellDartVertex T d) - (minLabel T.1 - 1) := by
  let R := bdgjsRawMap hn T ε
  let E : OrbitClass R.rotation.vertex ≃ Option (LeafVertex T.1.tree) := insertedOrbitEquiv hn T
  let z (v : OrbitClass R.rotation.vertex) := endpointLabel T.1 (E v) - (minLabel T.1 - 1)
  have hE (d : Fin (2 * (n - 1))) : E (orbit R.rotation.vertex d) = cellDartVertex T d := rfl
  have hp : E R.point = none := rawForwardPoint_none hn T ε
  have hpz : z R.point = 0 := by unfold z; rw [hp]; exact sub_self _
  have hnonneg (v) : 0 ≤ z v := by
    unfold z
    cases E v with
    | none => exact le_of_eq (sub_self _).symm
    | some u =>
      have h : minLabel T.1 ≤ T.1.label u.1 := Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩)
      change 0 ≤ T.1.label u.1 - (minLabel T.1 - 1)
      omega
  have hstep (i : Fin (n - 1)) :
      z (orbit R.rotation.vertex (sourceDart i)) =
        z (orbit R.rotation.vertex (targetDart i)) + 1 := by
    unfold z
    rw [hE, hE]
    have h := endpointLabel_dartStep hn T i
    omega
  apply mapDistance_eq_potential (mapSimpleGraph_connected R.rotation) z R.point hpz hnonneg
  · rintro _ _ ⟨a, rfl, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := source_or_target a
    · rw [show R.rotation.edge (sourceDart i) = targetDart i from paired_source i]
      exact (hstep i).le
    · rw [show R.rotation.edge (targetDart i) = sourceDart i from paired_target i, hstep]
      omega
  · intro v hv
    cases he : E v with
    | none => exact (hv (E.injective (he.trans hp.symm))).elim
    | some u =>
      obtain ⟨i, hi⟩ := endpoint_has_source hn T u
      have hv' : orbit R.rotation.vertex (sourceDart i) = v := E.injective (hi.trans he.symm)
      refine ⟨orbit R.rotation.vertex (targetDart i), ⟨sourceDart i, hv', ?_⟩, ?_⟩
      · exact congrArg (orbit R.rotation.vertex) (paired_source i)
      · rw [← hv', hstep]

private theorem rawRootSign_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    rawRootSign (bdgjsRawMap hn T ε) = ε := by
  let i : Fin (n - 1) := ⟨0, by omega⟩
  let R := bdgjsRawMap hn T ε
  have hs : rawDistance R (sourceDart i) = rawDistance R (targetDart i) + 1 := by
    rw [rawDistance_forward, rawDistance_forward]
    have h := endpointLabel_dartStep hn T i
    omega
  unfold rawRootSign isDescent
  cases ε with
  | false =>
    change decide (rawDistance R (targetDart i) =
      rawDistance R (pairedDartPerm (n - 1) (targetDart i)) + 1) = false
    rw [paired_target]
    exact decide_eq_false (by omega)
  | true =>
    change decide (rawDistance R (sourceDart i) =
      rawDistance R (pairedDartPerm (n - 1) (sourceDart i)) + 1) = true
    rw [paired_source]
    exact decide_eq_true hs

private noncomputable def bdgjsMapFunction {n K : ℕ} (hn : 2 ≤ n) :
    OrientedLabelledMobileCell n K → OrientedPointedMapCell n K :=
  fun x => ⟨OrientedRootedPointedBipartiteMap.ofRaw (bdgjsRawMap hn x.1 x.2),
    bdgjsRawMap_vertexCount hn x.1 x.2⟩

end BGW.RandomMaps
