/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxGeometry
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Geometry of the canonical dart numbering

The paired darts give the edge equivalence, and the inserted vertex orbits give the
leaf equivalence. The face data then determine incidence at the prescribed corners.
-/

open BGW.PlaneTree
noncomputable section
namespace BGW.RandomMaps

private theorem pairedOrbit_edge {m : ℕ} (d : Fin (2 * m)) :
    orbit (pairedDartPerm m) (pairedDartPerm m d) = orbit (pairedDartPerm m) d := by
  exact Quotient.sound ((Equiv.Perm.SameCycle.refl (pairedDartPerm m) d).pow_left (n := 1))

private def pairedEdgeEquiv (m : ℕ) : Fin m ≃ OrbitClass (pairedDartPerm m) :=
  Equiv.ofBijective (fun i => orbit (pairedDartPerm m) (sourceDart i)) (by
    constructor
    · intro i j h
      obtain ⟨k, hk⟩ := (Quotient.eq.mp h).exists_nat_pow_eq
      have hd (d : Fin (2 * m)) : ((pairedDartPerm m) d).1 / 2 = d.1 / 2 := by
        obtain ⟨a, rfl | rfl⟩ := source_or_target d
        · rw [paired_source]
          change (2 * a.1 + 1) / 2 = (2 * a.1) / 2
          omega
        · rw [paired_target]
          change (2 * a.1) / 2 = (2 * a.1 + 1) / 2
          omega
      have he (k : ℕ) : (((pairedDartPerm m) ^ k) (sourceDart i)).1 / 2 = i.1 := by
        induction k with
        | zero => simp [sourceDart]
        | succ _ ih => rw [pow_succ', Equiv.Perm.mul_apply, hd, ih]
      have hi := he k
      rw [hk] at hi
      exact Fin.ext (by simpa [sourceDart] using hi.symm)
    · intro x
      obtain ⟨d, rfl⟩ := Quotient.exists_rep x
      obtain ⟨i, rfl | rfl⟩ := source_or_target d
      · exact ⟨i, rfl⟩
      · refine ⟨i, ?_⟩
        change orbit (pairedDartPerm m) (sourceDart i) = orbit (pairedDartPerm m) (targetDart i)
        rw [← paired_source i, pairedOrbit_edge])

private theorem rawMobileGeometry_forward_of_faces {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool)
    (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm (bdgjsRawMap hn T ε).rotation))
    (hf : ∀ u, let j := T.1.tree.dfsEquiv.symm u.1
      let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
      f u = orbit (facePerm (bdgjsRawMap hn T ε).rotation) (targetDart i))
    (hdeg : ∀ u, Nat.card {d // orbit (facePerm (bdgjsRawMap hn T ε).rotation) d = f u} =
      2 * outdegree u.1) :
    rawMobileGeometry hn T ε (bdgjsRawMap hn T ε) sourceDart := by
  classical
  let R := bdgjsRawMap hn T ε
  let E : OrbitClass R.rotation.vertex ≃ Option (LeafVertex T.1.tree) := insertedOrbitEquiv hn T
  have hnone : E.symm none = R.point := E.symm_apply_eq.mpr (rawForwardPoint_none hn T ε).symm
  let v := (Equiv.optionSubtype R.point) ⟨E.symm, hnone⟩
  let e : Fin (n - 1) ≃ OrbitClass R.rotation.edge := pairedEdgeEquiv (n - 1)
  have hv (u : LeafVertex T.1.tree) : (v u).1 = E.symm (some u) := rfl
  have hEs (d : Fin (2 * (n - 1))) : E (orbit R.rotation.vertex d) = cellDartVertex T d := rfl
  have hsource (i : Fin (n - 1)) : orbit R.rotation.vertex (sourceDart i) =
      (v (rightmostLeafProjection T.1 ⟨i.1, by have := T.2.1; omega⟩)).1 := by
    apply E.injective
    rw [hv, E.apply_symm_apply, hEs, cellDartVertex, cellCorner_source, Option.map_some]
    exact congrArg some (bdgjs_whiteContour_projection T.1 (sourceCorner T.1 (cellSource T i)))
  refine ⟨e, f, v, ?_, hdeg, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only
    rw [show R.rotation.edge (sourceDart _) = targetDart _ from paired_source _]
    exact hf u
  · intro u
    obtain ⟨d, hd⟩ := Quotient.exists_rep (v u).1
    change orbit R.rotation.vertex d = (v u).1 at hd
    have hL : cellDartVertex T d = some u := by rw [← hEs, hd, hv, E.apply_symm_apply]
    rw [← hd]
    change shiftedLabel T.1 u.1 = rawDistance R d
    rw [rawDistance_forward, hL]
    unfold shiftedLabel endpointLabel
    dsimp only
    omega
  · intro i
    refine ⟨rfl, hsource i, ?_⟩
    let a : Fin (T.1.tree.size - 1) := ⟨i.1, by have := T.2.1; omega⟩
    have ha : cellSource T i = a := Fin.ext rfl
    rw [show R.rotation.edge (sourceDart i) = targetDart i from paired_source i]
    apply E.injective
    rw [hEs]
    unfold cellDartVertex
    rw [cellCorner_target, cellSuccessor, ha]
    cases hs : bdgjsSuccessor T.1 a with
    | none =>
      change none = E R.point
      exact (rawForwardPoint_none hn T ε).symm
    | some j =>
      let k := Fin.cast (congrArg (fun d : ℕ => d - 1) T.2.1) j
      have hk : cellSource T k = j := Fin.ext rfl
      change some (whiteContourLeaf T.1 (cellSource T k)) =
        E (v (rightmostLeafProjection T.1 ⟨j.1, by omega⟩)).1
      rw [hv, E.apply_symm_apply, hk]
      exact congrArg some (bdgjs_whiteContour_projection T.1 (sourceCorner T.1 j))
  · intro u
    let j := T.1.tree.dfsEquiv.symm u.1
    let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
    have hj := internalSource_bound T.1 u
    have hi : i.1 = j.1 := by
      change j.1 % (n - 1) = j.1
      apply Nat.mod_eq_of_lt
      have hs := T.2.1
      omega
    let q := facePerm R.rotation
    let d := sourceDart i
    have he : q (targetDart i) = R.rotation.vertex d := by
      change R.rotation.vertex (pairedDartPerm (n - 1) (targetDart i)) = _
      rw [paired_target]
    refine ⟨R.rotation.vertex d, ?_, ?_⟩
    · rw [← he, hf u]
      exact Quotient.sound ((Equiv.Perm.SameCycle.refl q (targetDart i)).pow_left (n := 1))
    · have hV : orbit R.rotation.vertex (R.rotation.vertex d) = orbit R.rotation.vertex d :=
        Quotient.sound ((Equiv.Perm.SameCycle.refl R.rotation.vertex d).pow_left (n := 1))
      rw [hV]
      exact (hsource i).trans (congrArg (fun k => (v (rightmostLeafProjection T.1 k)).1)
        (Fin.ext hi))
  · intro h
    let i : Fin (n - 1) := ⟨0, h⟩
    change R.rootDart = (if ε then sourceDart i else R.rotation.edge (sourceDart i)) ∧ _
    cases ε
    · refine ⟨(paired_source i).symm, ?_⟩
      change orbit (pairedDartPerm (n - 1)) (targetDart i) = _
      exact (congrArg (orbit _) (paired_source i).symm).trans (pairedOrbit_edge _)
    · exact ⟨rfl, rfl⟩

end BGW.RandomMaps
