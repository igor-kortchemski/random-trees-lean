/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.LabelledMobileAuxBase
public import BGW.Tree.ContourVertices
import BGW.Tree.Decode
import BGW.RandomMaps.ScoopAuxEuler
import all BGW.RandomMaps.ScoopAuxSplitOrbits

/-!
# Scooping out a planar map with a boundary

A boundary map is a rooted connected genus-zero rotation system, with no bipartiteness
requirement. Its external face is the face on the right of the root dart. Cutting the vertex
rotation at every external corner splits the map into components with simple boundary, glued at
pinch points. Recording exterior vertices and components gives a plane tree whose contour follows
the external face. The simplified boundary graph is the cactus graph of this tree.
-/

public section

noncomputable section

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsCollapseEven)

namespace BGW.RandomMaps

/-! ### The carrier -/

/-- A connected genus-zero rotation system on `2m` darts: `BDGJSRotationSystem` without
the bipartiteness field. `edge` is a fixed-point-free involution, `vertex` rotates the darts
around their origin, and faces are the orbits of `edge.trans vertex`. -/
structure PlanarRotationSystem (m : ℕ) where
  /-- Pairs each dart with its opposite dart along the same edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- Rotates darts around their common origin vertex. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2

namespace PlanarRotationSystem

variable {m : ℕ}

/-- The face permutation `d ↦ vertex (edge d)`. The face orbit of `d` lies on the left of `d`;
the face on the right of `d` is the orbit of `edge d`. -/
@[expose]
def facePerm (R : PlanarRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex

/-- The degree of a face, counted with corner multiplicity. -/
@[expose]
def faceDegree (R : PlanarRotationSystem m) (f : OrbitClass R.facePerm) : ℕ :=
  Nat.card {d // orbit R.facePerm d = f}

end PlanarRotationSystem

/-- Forget the bipartiteness field of a `BDGJSRotationSystem`. -/
def BDGJSRotationSystem.toPlanar {m : ℕ} (R : BDGJSRotationSystem m) :
    PlanarRotationSystem m where
  edge := R.edge
  vertex := R.vertex
  edge_involutive := R.edge_involutive
  edge_fixedPointFree := R.edge_fixedPointFree
  connected := R.connected
  genus_zero := R.genus_zero

/-- The adapter preserves the face permutation and hence the right-face convention. -/
@[simp] theorem BDGJSRotationSystem.toPlanar_facePerm {m : ℕ} (R : BDGJSRotationSystem m) :
    R.toPlanar.facePerm = facePerm R := by
  rfl

/-- A raw rooted planar map with a boundary: the external face is the face on the right of the
root dart. Index zero has no rooted map because `Fin (2 * 0)` is empty. -/
structure RawBoundaryMap (m : ℕ) where
  /-- The underlying planar rotation system. -/
  rotation : PlanarRotationSystem m
  /-- The oriented root dart, with the external face on its right. -/
  rootDart : Fin (2 * m)

/-- The raw oriented rooted map viewed as a boundary map. -/
def RawOrientedRootedMap.toBoundary {m : ℕ} (R : RawOrientedRootedMap m) : RawBoundaryMap m :=
  ⟨R.rotation.toPlanar, R.rootDart⟩

/-- Dart renamings preserving both rotations and the root dart. -/
def RawBoundaryMapIso {m : ℕ} (R S : RawBoundaryMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart

/-- Rooted isomorphism is preservation of both rotations and the root by a dart equivalence. -/
theorem rawBoundaryMapIso_iff {m : ℕ} {R S : RawBoundaryMap m} :
    RawBoundaryMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e R.rootDart = S.rootDart := by
  constructor
  · rintro ⟨e, hα, hσ, hr⟩
    exact ⟨e, hα, hσ, hr⟩
  · rintro ⟨e, hα, hσ, hr⟩
    exact ⟨e, hα, hσ, hr⟩

private theorem rawBoundaryMapIso_equivalence (m : ℕ) :
    Equivalence (@RawBoundaryMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  · rintro R S ⟨e, hα, hσ, hr⟩
    have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hσ (e.symm d)).symm
    exact ⟨e.symm, hα', hσ', by apply e.injective; simpa using hr.symm⟩
  · rintro R S T ⟨e, hα, hσ, hr⟩ ⟨e', hα', hσ', hr'⟩
    refine ⟨e.trans e', ?_, ?_, ?_⟩
    · intro d
      simp only [Equiv.trans_apply, hα, hα']
    · intro d
      simp only [Equiv.trans_apply, hσ, hσ']
    · simp only [Equiv.trans_apply, hr, hr']

private def boundaryMapSetoid (m : ℕ) : Setoid (RawBoundaryMap m) where
  r := RawBoundaryMapIso
  iseqv := rawBoundaryMapIso_equivalence m

/-- Rooted planar maps with a boundary and `m` edges, up to root-preserving isomorphism. -/
def BoundaryMap (m : ℕ) := Quotient (boundaryMapSetoid m)

namespace BoundaryMap

/-- Include a raw boundary map in its isomorphism quotient. -/
def ofRaw {m : ℕ} (R : RawBoundaryMap m) : BoundaryMap m := Quotient.mk _ R

/-- Equality of quotient images is exactly rooted isomorphism. -/
theorem ofRaw_eq_iff {m : ℕ} {R S : RawBoundaryMap m} :
    ofRaw R = ofRaw S ↔ RawBoundaryMapIso R S := by
  exact Quotient.eq

/-- Every boundary map has a raw representative. -/
theorem ofRaw_surjective {m : ℕ} : Function.Surjective (@ofRaw m) := by
  intro M
  exact Quotient.inductionOn M fun R => ⟨R, rfl⟩

/-- Eliminate a boundary map using invariance under rooted isomorphism. -/
protected def elim {m : ℕ} {α : Sort*} (f : RawBoundaryMap m → α)
    (h : ∀ R S, RawBoundaryMapIso R S → f R = f S) : BoundaryMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

/-- Elimination on a raw representative. -/
@[simp] theorem elim_ofRaw {m : ℕ} {α : Sort*} (f : RawBoundaryMap m → α)
    (h : ∀ R S, RawBoundaryMapIso R S → f R = f S) (R : RawBoundaryMap m) :
    BoundaryMap.elim f h (ofRaw R) = f R := by
  rfl

end BoundaryMap

private theorem rawBoundaryMapIso_toBoundary {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : RawBoundaryMapIso R.toBoundary S.toBoundary := by
  exact h

/-- View an oriented rooted bipartite map as a boundary map by forgetting bipartiteness. -/
def OrientedRootedBipartiteMap.toBoundaryMap {m : ℕ} :
    OrientedRootedBipartiteMap m → BoundaryMap m :=
  OrientedRootedBipartiteMap.elim (fun R => BoundaryMap.ofRaw R.toBoundary)
    (fun _ _ h => BoundaryMap.ofRaw_eq_iff.2 (rawBoundaryMapIso_toBoundary h))

/-- The adapter on raw representatives. -/
@[simp] theorem OrientedRootedBipartiteMap.toBoundaryMap_ofRaw {m : ℕ}
    (R : RawOrientedRootedMap m) :
    (OrientedRootedBipartiteMap.ofRaw R).toBoundaryMap = BoundaryMap.ofRaw R.toBoundary := by
  rfl

/-! ### Boundary data -/

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- A dart is external when it lies in the face on the right of the root dart, the face orbit
of `edge rootDart`. -/
@[expose]
def IsExternal (d : Fin (2 * m)) : Prop :=
  R.rotation.facePerm.SameCycle (R.rotation.edge R.rootDart) d

/-- The external face, on the right of the root dart. -/
@[expose]
def externalFace : OrbitClass R.rotation.facePerm :=
  orbit R.rotation.facePerm (R.rotation.edge R.rootDart)

/-- External darts are exactly the darts of the external face. -/
theorem orbit_eq_externalFace_iff (d : Fin (2 * m)) :
    orbit R.rotation.facePerm d = R.externalFace ↔ R.IsExternal d := by
  change Quotient.mk _ d = Quotient.mk _ _ ↔ _
  rw [Quotient.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- The darts of the external face. -/
abbrev ExternalDart := {d : Fin (2 * m) // R.IsExternal d}

/-- The perimeter: the degree of the external face. An isthmus counts twice. -/
@[expose]
def perimeter : ℕ := Nat.card R.ExternalDart

/-- The perimeter is the cardinality of the external face orbit. -/
theorem perimeter_eq_faceDegree :
    R.perimeter = R.rotation.faceDegree R.externalFace := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun d => (R.orbit_eq_externalFace_iff d).symm

/-- The perimeter of a raw boundary map is positive. -/
theorem perimeter_pos : 0 < R.perimeter := by
  let _ : Nonempty R.ExternalDart :=
    ⟨⟨R.rotation.edge R.rootDart, Equiv.Perm.SameCycle.refl _ _⟩⟩
  exact Nat.card_pos

/-- Exterior vertices: vertex orbits containing an external dart. -/
abbrev ExteriorVertex : Type :=
  {v : OrbitClass R.rotation.vertex // ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v}

/-- The number of inner vertices: vertex orbits containing no external dart. -/
@[expose]
def innerVertexCount : ℕ :=
  Nat.card {v : OrbitClass R.rotation.vertex //
    ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d}

/-- The boundary is simple when it has as many exterior vertices as its perimeter. -/
@[expose]
def IsSimpleBoundary : Prop := Nat.card R.ExteriorVertex = R.perimeter

/-- A triangulation with boundary holds when the external face is the only face or every other
face has degree three. -/
@[expose]
def IsTriangulation : Prop :=
  ∀ f, f ≠ R.externalFace → R.rotation.faceDegree f = 3

/-! ### Splitting at pinch points -/

private theorem isExternal_externalWalk (i : ℕ) :
    R.IsExternal ((R.rotation.facePerm ^ i) (R.rotation.edge R.rootDart)) := by
  exact (Equiv.Perm.SameCycle.refl R.rotation.facePerm _).pow_right

/-- The `i`th dart of the walk around the external face, starting with `edge rootDart`, whose
origin is the target of the root dart. -/
def externalWalk (i : ℕ) : R.ExternalDart :=
  ⟨(R.rotation.facePerm ^ i) (R.rotation.edge R.rootDart), R.isExternal_externalWalk i⟩

/-- The underlying dart of the external walk. -/
theorem externalWalk_apply (i : ℕ) :
    (R.externalWalk i).1 =
      (R.rotation.facePerm ^ i) (R.rotation.edge R.rootDart) := by
  rfl

open scoped Classical in
/-- The first external dart met by turning `x` by `σ⁻¹`, at least once. The `getD x` fallback
is unreachable when the vertex orbit of `x` meets the external face, since the bounded search
covers a full vertex cycle. -/
private def prevExternal (x : Fin (2 * m)) : Fin (2 * m) :=
  (((List.range (2 * m)).map fun j => (R.rotation.vertex.symm ^ (j + 1)) x).find?
    fun y => decide (R.IsExternal y)).getD x

open scoped Classical in
/-- The first external dart met by turning `x` by `σ`, at least once. The `getD x` fallback is
unreachable when the vertex orbit of `x` meets the external face, since the bounded search
covers a full vertex cycle. -/
private def nextExternal (x : Fin (2 * m)) : Fin (2 * m) :=
  (((List.range (2 * m)).map fun j => (R.rotation.vertex ^ (j + 1)) x).find?
    fun y => decide (R.IsExternal y)).getD x

private theorem isExternal_facePerm_iff (d : Fin (2 * m)) :
    R.IsExternal (R.rotation.facePerm d) ↔ R.IsExternal d := by
  have hback : R.rotation.facePerm.SameCycle (R.rotation.facePerm d) d :=
    Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  exact ⟨fun h => h.trans hback, fun h => h.trans hback.symm⟩

private theorem prevExternal_data (x : Fin (2 * m))
    (hex : ∃ k, R.IsExternal ((R.rotation.vertex.symm ^ k) x)) :
    ∃ k : ℕ, 0 < k ∧ R.IsExternal ((R.rotation.vertex.symm ^ k) x) ∧
      R.prevExternal x = (R.rotation.vertex.symm ^ k) x ∧
      ∀ i, 0 < i → i < k → ¬ R.IsExternal ((R.rotation.vertex.symm ^ i) x) := by
  obtain ⟨k, hk, _, hPk, he, hmin⟩ :=
    firstIteratedData R.rotation.vertex.symm x R.IsExternal hex
  exact ⟨k, hk, hPk, he, hmin⟩

private theorem nextExternal_data (x : Fin (2 * m))
    (hex : ∃ k, R.IsExternal ((R.rotation.vertex ^ k) x)) :
    ∃ k : ℕ, 0 < k ∧ R.IsExternal ((R.rotation.vertex ^ k) x) ∧
      R.nextExternal x = (R.rotation.vertex ^ k) x ∧
      ∀ i, 0 < i → i < k → ¬ R.IsExternal ((R.rotation.vertex ^ i) x) := by
  obtain ⟨k, hk, _, hPk, he, hmin⟩ :=
    firstIteratedData R.rotation.vertex x R.IsExternal hex
  exact ⟨k, hk, hPk, he, hmin⟩

open scoped Classical in
private def scoopFaceFun (d : Fin (2 * m)) : Fin (2 * m) :=
  if R.IsExternal d then R.prevExternal (R.rotation.facePerm d) else R.rotation.facePerm d

open scoped Classical in
private def scoopFaceInvFun (d : Fin (2 * m)) : Fin (2 * m) :=
  if R.IsExternal d then R.rotation.facePerm.symm (R.nextExternal d)
  else R.rotation.facePerm.symm d

private theorem scoopFace_leftInverse : Function.LeftInverse R.scoopFaceInvFun R.scoopFaceFun := by
  intro d
  by_cases hd : R.IsExternal d
  · obtain ⟨k, hk, hPk, he, hmin⟩ := R.prevExternal_data (R.rotation.facePerm d)
      ⟨0, (R.isExternal_facePerm_iff d).2 hd⟩
    have hforward : (R.rotation.vertex ^ k) (R.prevExternal (R.rotation.facePerm d)) =
        R.rotation.facePerm d := by
      rw [he, pow_apply_pow_symm_sub R.rotation.vertex (le_refl k),
        Nat.sub_self, pow_zero, Equiv.Perm.one_apply]
    have hhit : R.IsExternal ((R.rotation.vertex ^ k)
        (R.prevExternal (R.rotation.facePerm d))) := by
      rw [hforward]
      exact (R.isExternal_facePerm_iff d).2 hd
    obtain ⟨l, hl, hPl, hnext, hnextMin⟩ :=
      R.nextExternal_data (R.prevExternal (R.rotation.facePerm d)) ⟨k, hhit⟩
    have hlk : l = k := by
      have hle : l ≤ k := by
        by_contra! h
        exact hnextMin k hk h hhit
      have hge : k ≤ l := by
        by_contra! h
        have hback : R.IsExternal ((R.rotation.vertex.symm ^ (k - l))
            (R.rotation.facePerm d)) := by
          rw [← pow_apply_pow_symm_sub R.rotation.vertex (Nat.le_of_lt h),
            ← he]
          exact hPl
        exact hmin (k - l) (by omega) (by omega) hback
      omega
    have hext : R.IsExternal (R.prevExternal (R.rotation.facePerm d)) := by
      rw [he]
      exact hPk
    simp only [scoopFaceFun, scoopFaceInvFun, hd, hext, ite_true]
    rw [hnext, hlk, hforward]
    exact R.rotation.facePerm.symm_apply_apply d
  · have hφ : ¬ R.IsExternal (R.rotation.facePerm d) :=
      fun h => hd ((R.isExternal_facePerm_iff d).1 h)
    simp [scoopFaceFun, scoopFaceInvFun, hd, hφ]

private theorem scoopFace_rightInverse :
    Function.RightInverse R.scoopFaceInvFun R.scoopFaceFun := by
  exact R.scoopFace_leftInverse.rightInverse_of_card_le (le_refl _)

/-- The split face permutation `φ'`. It agrees with `facePerm` on internal darts. On an external
dart `d` it is the first external dart met by turning `facePerm d` by `σ⁻¹` around the target of
`d`, the next external dart of the same simple component. -/
def scoopFacePerm : Equiv.Perm (Fin (2 * m)) where
  toFun := R.scoopFaceFun
  invFun := R.scoopFaceInvFun
  left_inv := R.scoopFace_leftInverse
  right_inv := R.scoopFace_rightInverse

/-- `φ'` is `facePerm` away from the external face. -/
theorem scoopFacePerm_apply_of_not_isExternal {d : Fin (2 * m)} (hd : ¬ R.IsExternal d) :
    R.scoopFacePerm d = R.rotation.facePerm d := by
  simp [scoopFacePerm, scoopFaceFun, hd]

/-- `φ'` preserves the external face. -/
theorem isExternal_scoopFacePerm_iff (d : Fin (2 * m)) :
    R.IsExternal (R.scoopFacePerm d) ↔ R.IsExternal d := by
  by_cases hd : R.IsExternal d
  · obtain ⟨k, hk, hPk, he, hmin⟩ := R.prevExternal_data (R.rotation.facePerm d)
      ⟨0, (R.isExternal_facePerm_iff d).2 hd⟩
    simp only [scoopFacePerm, Equiv.coe_fn_mk, scoopFaceFun, hd, he, ite_true]
    exact iff_of_true hPk True.intro
  · have hφ : ¬ R.IsExternal (R.rotation.facePerm d) :=
      fun h => hd ((R.isExternal_facePerm_iff d).1 h)
    simp only [scoopFacePerm, Equiv.coe_fn_mk, scoopFaceFun, hd, ite_false]
    exact iff_of_false hφ (by simp)

/-- On an external dart, `φ'` leaves from the target of the dart. -/
theorem orbit_vertex_scoopFacePerm {d : Fin (2 * m)} (hd : R.IsExternal d) :
    orbit R.rotation.vertex (R.scoopFacePerm d) = orbit R.rotation.vertex (R.rotation.edge d) := by
  obtain ⟨k, hk, hPk, he, hmin⟩ := R.prevExternal_data (R.rotation.facePerm d)
    ⟨0, (R.isExternal_facePerm_iff d).2 hd⟩
  simp only [scoopFacePerm, Equiv.coe_fn_mk, scoopFaceFun, hd, he, ite_true]
  apply Quotient.sound
  have hiter : R.rotation.vertex.SameCycle ((R.rotation.vertex.symm ^ k)
      (R.rotation.facePerm d)) (R.rotation.facePerm d) := by
    apply Equiv.Perm.SameCycle.of_inv
    exact (Equiv.Perm.SameCycle.refl R.rotation.vertex.symm _).pow_right.symm
  have hface : R.rotation.vertex.SameCycle (R.rotation.facePerm d)
      (R.rotation.edge d) := Equiv.Perm.sameCycle_apply_left.mpr
    (Equiv.Perm.SameCycle.refl _ _)
  exact hiter.trans hface

/-- Doubled isthmus: if both darts of an edge are external, `φ'` exchanges them. -/
theorem scoopFacePerm_of_isExternal_edge {d : Fin (2 * m)} (hd : R.IsExternal d)
    (hα : R.IsExternal (R.rotation.edge d)) : R.scoopFacePerm d = R.rotation.edge d := by
  obtain ⟨k, hk, hPk, he, hmin⟩ := R.prevExternal_data (R.rotation.facePerm d)
    ⟨0, (R.isExternal_facePerm_iff d).2 hd⟩
  have hone : (R.rotation.vertex.symm ^ 1) (R.rotation.facePerm d) =
      R.rotation.edge d := by
    simp [PlanarRotationSystem.facePerm]
  have hk1 : k = 1 := by
    have hle : k ≤ 1 := by
      by_contra! h
      exact hmin 1 Nat.zero_lt_one h (hone ▸ hα)
    omega
  simp only [scoopFacePerm, Equiv.coe_fn_mk, scoopFaceFun, hd, he, ite_true,
    hk1, hone]

/-- On an external dart, `φ'` is the least positive inverse-vertex iterate reaching an
external dart. -/
theorem scoopFacePerm_apply_of_isExternal {d : Fin (2 * m)}
    (hd : R.IsExternal d) :
    ∃ k : ℕ, 0 < k ∧
      R.IsExternal ((R.rotation.vertex.symm ^ k) (R.rotation.facePerm d)) ∧
      R.scoopFacePerm d =
        (R.rotation.vertex.symm ^ k) (R.rotation.facePerm d) ∧
      ∀ i, 0 < i → i < k →
        ¬ R.IsExternal ((R.rotation.vertex.symm ^ i) (R.rotation.facePerm d)) := by
  obtain ⟨k, hk, hPk, he, hmin⟩ := R.prevExternal_data (R.rotation.facePerm d)
    ⟨0, (R.isExternal_facePerm_iff d).2 hd⟩
  refine ⟨k, hk, hPk, ?_, hmin⟩
  simp only [scoopFacePerm, Equiv.coe_fn_mk, scoopFaceFun, hd, he, ite_true]

/-- The split vertex rotation `σ' = φ' ∘ α`, which cuts `σ` at every external corner. -/
def scoopVertexPerm : Equiv.Perm (Fin (2 * m)) := R.rotation.edge.trans R.scoopFacePerm

/-- The split vertex permutation is `φ'` after `α`. -/
theorem scoopVertexPerm_apply (d : Fin (2 * m)) :
    R.scoopVertexPerm d = R.scoopFacePerm (R.rotation.edge d) := by
  rfl

/-- `φ'` restricted to the external face: its cycles are the boundaries of the simple
components. -/
def scoopPerm : Equiv.Perm R.ExternalDart :=
  R.scoopFacePerm.subtypePerm R.isExternal_scoopFacePerm_iff

/-- The underlying action of the restricted split face permutation. -/
theorem scoopPerm_apply (d : R.ExternalDart) :
    (R.scoopPerm d).1 = R.scoopFacePerm d.1 := by
  rfl

/-- The simple components (pinch-point blocks), as cycles of `scoopPerm`. -/
abbrev Component := OrbitClass R.scoopPerm

/-- The component traversed by the `i`th dart of the external walk. -/
@[expose]
def walkComponent (i : ℕ) : R.Component := orbit R.scoopPerm (R.externalWalk i)

/-- The component of `edge rootDart`. -/
@[expose]
def rootComponent : R.Component := R.walkComponent 0

/-- The component of an external-walk dart is its `scoopPerm` orbit. -/
theorem walkComponent_eq (i : ℕ) :
    R.walkComponent i = orbit R.scoopPerm (R.externalWalk i) := by
  rfl

open scoped Classical in
/-- The first dart of a component in the external walk, i.e. its traversal dart leaving the
parent corner. The `getD 0` fallback is unreachable: `firstDart_eq_externalWalk` finds a match
below `perimeter`, hence within the bounded search. -/
def firstDart (c : R.Component) : R.ExternalDart :=
  R.externalWalk
    (((List.range (2 * m)).find? fun i => decide (R.walkComponent i = c)).getD 0)

private theorem externalWalk_finData :
    ∃ E : Fin R.perimeter ≃ R.ExternalDart, ∀ i, E i = R.externalWalk i := by
  obtain ⟨r, hr, hret, hmin, E, hE⟩ :=
    orbitCycleData R.rotation.facePerm (R.rotation.edge R.rootDart)
  have hcard : r = R.perimeter := by
    have hc := Nat.card_congr E
    change r = Nat.card {e // R.rotation.facePerm.SameCycle (R.rotation.edge R.rootDart) e}
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hc
  refine ⟨(finCongr hcard.symm).trans E, ?_⟩
  intro i
  apply Subtype.ext
  change (E (finCongr hcard.symm i)).1 = (R.externalWalk i).1
  rw [hE]
  rfl

private theorem exists_walkComponent (c : R.Component) :
    ∃ i < R.perimeter, R.walkComponent i = c := by
  obtain ⟨E, hE⟩ := R.externalWalk_finData
  refine Quotient.inductionOn c ?_
  intro e
  obtain ⟨i, hi⟩ := E.surjective e
  refine ⟨i, i.isLt, ?_⟩
  rw [walkComponent, ← hE i, hi]
  rfl

private theorem firstDart_spec (c : R.Component) :
    ∃ i < R.perimeter,
      R.walkComponent i = c ∧
      R.firstDart c = R.externalWalk i ∧
      ∀ j < i, R.walkComponent j ≠ c := by
  classical
  obtain ⟨k, hk, hc⟩ := R.exists_walkComponent c
  have hp : R.perimeter ≤ 2 * m := by
    change Nat.card R.ExternalDart ≤ 2 * m
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Fintype.card_subtype_le R.IsExternal
  obtain ⟨i, hik, hci, hfind, hmin⟩ :=
    firstRangeData R.walkComponent (fun d => d = c) (hk.trans_le hp) hc
  refine ⟨i, hik.trans_lt hk, hci, ?_, hmin⟩
  exact congrArg R.externalWalk hfind

/-- The first dart lies in its component. -/
theorem orbit_firstDart (c : R.Component) : orbit R.scoopPerm (R.firstDart c) = c := by
  obtain ⟨i, hi, hci, hfirst, hmin⟩ := R.firstDart_spec c
  rw [hfirst]
  exact hci

/-- The first dart is the external-walk dart at the least visit to its component. -/
theorem firstDart_eq_externalWalk (c : R.Component) :
    ∃ i < R.perimeter,
      R.walkComponent i = c ∧
      R.firstDart c = R.externalWalk i ∧
      ∀ j < i, R.walkComponent j ≠ c := by
  exact R.firstDart_spec c

end RawBoundaryMap

end BGW.RandomMaps

end
