/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# Comparison of planar rotation encodings

Scoop's `PlanarRotationSystem` and the BDG/JS rotation structure share their edge and vertex
permutations. A Boolean colouring complemented along edges and constant around vertices defines
bipartiteness on either carrier and gives an equivalence between the two encodings. Both face
permutations use `edge.trans vertex`, and the face on the right of a root dart is the face orbit
of `edge rootDart`. The raw `toBoundary` adapter therefore reflects rooted isomorphism, and its
quotient map is injective.
-/

public section

noncomputable section

namespace BGW.RandomMaps

namespace PlanarRotationSystem

/-- A planar rotation system is bipartite when a Boolean dart colouring is complemented along
edges and constant around each vertex. This is exactly `BDGJSRotationSystem.bipartite`, detached
from that structure and applied to Scoop's `PlanarRotationSystem` carrier. -/
@[expose]
def IsBipartite {m : ℕ} (R : PlanarRotationSystem m) : Prop :=
  ∃ c : Fin (2 * m) → Bool,
    (∀ d, c (R.edge d) = !c d) ∧ ∀ d, c (R.vertex d) = c d

end PlanarRotationSystem

/-- The equivalence between Scoop's bipartite planar rotation systems and BDG/JS rotation
systems. It copies the two permutations and the four geometric proof fields, moving only the
bipartiteness witness between a subtype proof and a structure field. Its inverse uses the
adapter `BDGJSRotationSystem.toPlanar`. -/
def bipartitePlanarRotationEquiv (m : ℕ) :
    {R : PlanarRotationSystem m // R.IsBipartite} ≃ BDGJSRotationSystem m where
  toFun R :=
    { edge := R.1.edge
      vertex := R.1.vertex
      edge_involutive := R.1.edge_involutive
      edge_fixedPointFree := R.1.edge_fixedPointFree
      bipartite := R.2
      connected := R.1.connected
      genus_zero := R.1.genus_zero }
  invFun S := ⟨S.toPlanar, S.bipartite⟩
  left_inv R := by
    rcases R with ⟨R, hR⟩
    apply Subtype.ext
    cases R
    unfold BDGJSRotationSystem.toPlanar
    rfl
  right_inv R := by
    cases R
    rfl

/-- The forward equivalence preserves the edge permutation. -/
@[simp] theorem bipartitePlanarRotationEquiv_apply_edge {m : ℕ}
    (R : {R : PlanarRotationSystem m // R.IsBipartite}) :
    (bipartitePlanarRotationEquiv m R).edge = R.1.edge := by
  rfl

/-- The forward equivalence preserves the vertex permutation. -/
@[simp] theorem bipartitePlanarRotationEquiv_apply_vertex {m : ℕ}
    (R : {R : PlanarRotationSystem m // R.IsBipartite}) :
    (bipartitePlanarRotationEquiv m R).vertex = R.1.vertex := by
  rfl

/-- The underlying planar rotation system of the inverse equivalence is given by
`BDGJSRotationSystem.toPlanar`. -/
@[simp] theorem bipartitePlanarRotationEquiv_symm_apply_val {m : ℕ}
    (S : BDGJSRotationSystem m) :
    ((bipartitePlanarRotationEquiv m).symm S).1 = S.toPlanar := by
  rfl

/-- Forgetting the BDG/JS Boolean colouring with `BDGJSRotationSystem.toPlanar` leaves a planar
rotation system satisfying `PlanarRotationSystem.IsBipartite`, witnessed by the original field. -/
@[simp] theorem BDGJSRotationSystem.isBipartite_toPlanar {m : ℕ}
    (S : BDGJSRotationSystem m) : S.toPlanar.IsBipartite := by
  exact S.bipartite

/-- The bipartite subtype equivalence preserves the face permutation, using the common
`edge.trans vertex` convention behind `PlanarRotationSystem.facePerm` and BDG/JS `facePerm`. -/
@[simp] theorem bipartitePlanarRotationEquiv_facePerm {m : ℕ}
    (R : {R : PlanarRotationSystem m // R.IsBipartite}) :
    facePerm (bipartitePlanarRotationEquiv m R) = R.1.facePerm := by
  rfl

/-- Rooted isomorphism is reflected, not merely preserved, by the raw `toBoundary` adapter:
`RawBoundaryMapIso` and `RawOrientedRootedMapIso` both ask for one dart equivalence commuting
with `edge` and `vertex` and fixing the root. -/
theorem rawBoundaryMapIso_toBoundary_iff {m : ℕ} {R S : RawOrientedRootedMap m} :
    RawBoundaryMapIso R.toBoundary S.toBoundary ↔ RawOrientedRootedMapIso R S := by
  rfl

/-- On a raw representative, `RawBoundaryMap.IsExternal` after `toBoundary` is the right-root
face of the original BDG/JS map. This pins the common face convention and root, with no face
reversal. -/
@[simp] theorem RawOrientedRootedMap.toBoundary_isExternal_iff {m : ℕ}
    (R : RawOrientedRootedMap m) (d : Fin (2 * m)) :
    R.toBoundary.IsExternal d ↔
      (facePerm R.rotation).SameCycle (R.rotation.edge R.rootDart) d := by
  rfl

/-- `OrientedRootedBipartiteMap.toBoundaryMap` is injective on each rooted isomorphism quotient.
This is the quotient form of reflection through `toBoundary`, using the respective `ofRaw`
representatives and quotient equality characterisations. -/
theorem OrientedRootedBipartiteMap.toBoundaryMap_injective {m : ℕ} :
    Function.Injective (@OrientedRootedBipartiteMap.toBoundaryMap m) := by
  intro M N hMN
  induction M using Quotient.inductionOn with
  | _ R =>
    induction N using Quotient.inductionOn with
    | _ S =>
      apply OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr
      apply rawBoundaryMapIso_toBoundary_iff.mp
      apply BoundaryMap.ofRaw_eq_iff.mp
      change BoundaryMap.ofRaw R.toBoundary = BoundaryMap.ofRaw S.toBoundary at hMN
      exact hMN

end BGW.RandomMaps

end
