/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Geometry under relabelling of darts

The edge, face, and non-point vertex equivalences and their incidences transport
along a rooted pointed dart isomorphism.
-/

open BGW.PlaneTree
noncomputable section
namespace BGW.RandomMaps

private def rawMobileGeometry {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1)) (src : Fin (n - 1) → Fin (2 * (n - 1))) : Prop :=
    ∃ (e : Fin (n - 1) ≃ OrbitClass R.rotation.edge)
      (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation))
      (v : LeafVertex T.1.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point}),
      (∀ u,
        let j := T.1.tree.dfsEquiv.symm u.1
        let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
        f u = orbit (facePerm R.rotation) (R.rotation.edge (src i))) ∧
      (∀ u, Nat.card {d // orbit (facePerm R.rotation) d = f u} = 2 * outdegree u.1) ∧
      (∀ u, shiftedLabel T.1 u.1 =
        ((mapSimpleGraph R.rotation).dist (v u).1 R.point : ℤ)) ∧
      (∀ i : Fin (n - 1),
        let d := src i
        let a : Fin (T.1.tree.size - 1) := ⟨i.1, by have h := T.2.1; omega⟩
        let source := (v (rightmostLeafProjection T.1 ⟨a.1, by omega⟩)).1
        let target := match bdgjsSuccessor T.1 a with
          | some j => (v (rightmostLeafProjection T.1 ⟨j.1, by omega⟩)).1
          | none => R.point
        e i = orbit R.rotation.edge d ∧
          orbit R.rotation.vertex d = source ∧
          orbit R.rotation.vertex (R.rotation.edge d) = target) ∧
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        ∃ d, orbit (facePerm R.rotation) d = f u ∧
          orbit R.rotation.vertex d = (v (rightmostLeafProjection T.1 j)).1) ∧
      (∀ h : 0 < n - 1,
        let i : Fin (n - 1) := ⟨0, h⟩
        let d := src i
        R.rootDart = (if ε then d else R.rotation.edge d) ∧
          orbit R.rotation.edge R.rootDart = e i)

private theorem rawMobileGeometry_iso {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    {R S : RawOrientedPointedMap (n - 1)}
    (p : Equiv.Perm (Fin (2 * (n - 1)))) (hα : ∀ d, p (R.rotation.edge d) = S.rotation.edge (p d))
    (hσ : ∀ d, p (R.rotation.vertex d) = S.rotation.vertex (p d))
    (hr : p R.rootDart = S.rootDart) (hp : orbitMap p hσ R.point = S.point)
    (a b : Fin (n - 1) → Fin (2 * (n - 1))) (hs : ∀ i, p (a i) = b i)
    (h : rawMobileGeometry hn T ε R a) : rawMobileGeometry hn T ε S b := by
  let E := orbitEquiv p hα
  let F := orbitEquiv p (facePerm_congr p hα hσ)
  let V := orbitEquiv p hσ
  let W : {w : OrbitClass R.rotation.vertex // w ≠ R.point} ≃
      {w : OrbitClass S.rotation.vertex // w ≠ S.point} := V.subtypeEquiv (fun x => by
        have he : V R.point = S.point := hp
        rw [← he]
        exact V.injective.ne_iff.symm)
  obtain ⟨e, f, v, hface, hdeg, hdist, hedge, hcorner, hroot⟩ := h
  refine ⟨e.trans E, f.trans F, v.trans W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only
    rw [Equiv.trans_apply, hface]
    change orbit (facePerm S.rotation) (p (R.rotation.edge (a _))) = _
    rw [hα, hs]
  · intro u
    have eF : {d // orbit (facePerm R.rotation) d = f u} ≃
        {d // orbit (facePerm S.rotation) d = F (f u)} :=
      p.subtypeEquiv (fun d => F.injective.eq_iff.symm)
    change Nat.card {d // orbit (facePerm S.rotation) d = F (f u)} = 2 * outdegree u.1
    exact (Nat.card_congr eF).symm.trans (hdeg u)
  · intro u
    rw [hdist]
    have he := graphIso_dist (vertexRotationIso p hα hσ) (mapSimpleGraph_connected _)
      (mapSimpleGraph_connected _) (v u).1 R.point
    change (mapSimpleGraph S.rotation).dist (V (v u).1) (V R.point) = _ at he
    rw [show V R.point = S.point from hp] at he
    exact (congrArg Int.ofNat he).symm
  · intro i
    obtain ⟨he, hv, ht⟩ := hedge i
    refine ⟨?_, ?_, ?_⟩
    · rw [Equiv.trans_apply, he]
      change orbit S.rotation.edge (p (a i)) = _
      rw [hs]
    · dsimp only at hv ⊢
      rw [← hs i]
      exact congrArg V hv
    · rw [← hs i, ← hα]
      let j : Fin (T.1.tree.size - 1) := ⟨i.1, by have := T.2.1; omega⟩
      change orbit R.rotation.vertex (R.rotation.edge (a i)) =
        (match bdgjsSuccessor T.1 j with
        | some k => (v (rightmostLeafProjection T.1 ⟨k.1, by omega⟩)).1
        | none => R.point) at ht
      change orbit S.rotation.vertex (p (R.rotation.edge (a i))) =
        (match bdgjsSuccessor T.1 j with
        | some k => (W (v (rightmostLeafProjection T.1 ⟨k.1, by omega⟩))).1
        | none => S.point)
      cases hj : bdgjsSuccessor T.1 j with
      | none =>
        rw [hj] at ht
        exact (congrArg V ht).trans hp
      | some _ =>
        rw [hj] at ht
        exact congrArg V ht
  · intro u
    obtain ⟨d, hf, hv⟩ := hcorner u
    exact ⟨p d, congrArg F hf, congrArg V hv⟩
  · intro hi
    let i : Fin (n - 1) := ⟨0, hi⟩
    obtain ⟨he, ho⟩ := hroot hi
    constructor
    · change S.rootDart = (if ε then b i else S.rotation.edge (b i))
      change R.rootDart = (if ε then a i else R.rotation.edge (a i)) at he
      cases ε
      · change R.rootDart = R.rotation.edge (a i) at he
        change S.rootDart = S.rotation.edge (b i)
        rw [← hr, he, hα, hs]
      · change R.rootDart = a i at he
        change S.rootDart = b i
        rw [← hr, he, hs]
    · rw [← hr]
      exact congrArg E ho

private theorem rawRootSource_iso {m : ℕ} {R S : RawOrientedPointedMap m}
    (p : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, p (R.rotation.edge d) = S.rotation.edge (p d))
    (hσ : ∀ d, p (R.rotation.vertex d) = S.rotation.vertex (p d))
    (hr : p R.rootDart = S.rootDart) (hp : orbitMap p hσ R.point = S.point) :
    p (rawRootSource R) = rawRootSource S := by
  have hs : rawRootSign R = rawRootSign S := by
    unfold rawRootSign
    rw [isDescent_congr p hα hσ hp, hr]
  unfold rawRootSource
  rw [← hs]
  cases rawRootSign R <;> simp [hα, hr]

end BGW.RandomMaps
