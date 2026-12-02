/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitTree
import BGW.RandomMaps.ScoopAuxEuler
import all BGW.RandomMaps.ScoopAuxSplitFillFacts
import all BGW.RandomMaps.ScoopAuxSplitIsoMore

/-!
# Fillings and quotient observables

Components are filled by their reachable dart sets. The resulting observables descend to
rooted isomorphism classes.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees
open BGW.Multitype.TwoType (jsCollapseEven)

namespace BGW.RandomMaps



namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- A dart belongs to the filling of a component when it is reachable from one of its external
darts by `α` and the split rotation `σ'`. -/
def InFilling (c : R.Component) (d : Fin (2 * m)) : Prop :=
  ∃ e : R.ExternalDart, orbit R.scoopPerm e = c ∧
    ∃ g ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))), g e.1 = d

/-- The darts of the filling of a component. -/
abbrev FillingDart (c : R.Component) := {d : Fin (2 * m) // R.InFilling c d}

/-- The number of edges of the filling of a component. -/
def fillingEdges (c : R.Component) : ℕ := Nat.card (R.FillingDart c) / 2

private theorem inFilling_edge_iff (c : R.Component) (d : Fin (2 * m)) :
    R.InFilling c (R.rotation.edge d) ↔ R.InFilling c d := by
  have hforward (x : Fin (2 * m)) (hx : R.InFilling c x) :
      R.InFilling c (R.rotation.edge x) := by
    obtain ⟨e, he, g, hg, rfl⟩ := hx
    refine ⟨e, he, R.rotation.edge * g, Subgroup.mul_mem _ ?_ hg, rfl⟩
    exact Subgroup.subset_closure (by simp)
  constructor
  · intro h
    have hx := hforward (R.rotation.edge d) h
    rwa [R.rotation.edge_involutive d] at hx
  · exact hforward d

private theorem inFilling_scoopVertexPerm_iff (c : R.Component) (d : Fin (2 * m)) :
    R.InFilling c (R.scoopVertexPerm d) ↔ R.InFilling c d := by
  have hforward (x : Fin (2 * m)) (hx : R.InFilling c x) :
      R.InFilling c (R.scoopVertexPerm x) := by
    obtain ⟨e, he, g, hg, rfl⟩ := hx
    refine ⟨e, he, R.scoopVertexPerm * g, Subgroup.mul_mem _ ?_ hg, rfl⟩
    exact Subgroup.subset_closure (by simp)
  constructor
  · intro h
    obtain ⟨e, he, g, hg, hgd⟩ := h
    refine ⟨e, he, R.scoopVertexPerm.symm * g, Subgroup.mul_mem _ ?_ hg, ?_⟩
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    · change R.scoopVertexPerm.symm (g e.1) = d
      rw [hgd]
      exact R.scoopVertexPerm.symm_apply_apply d
  · exact hforward d

private theorem natCard_fillingDart (c : R.Component) :
    Nat.card (R.FillingDart c) = 2 * R.fillingEdges c := by
  let α := R.rotation.edge.subtypePerm (R.inFilling_edge_iff c)
  have hα : ∀ d, α (α d) = d := by
    intro d
    apply Subtype.ext
    exact R.rotation.edge_involutive _
  have hfix : ∀ d, α d ≠ d := by
    intro d h
    exact R.rotation.edge_fixedPointFree _ (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := natCard_eq_two_mul_of_involutive α hα hfix
  rw [fillingEdges, hk]
  omega

private def fillingEquiv (c : R.Component) : R.FillingDart c ≃ Fin (2 * R.fillingEdges c) :=
  (Finite.equivFin _).trans (finCongr (R.natCard_fillingDart c))

private def fillingEdgePerm (c : R.Component) : Equiv.Perm (Fin (2 * R.fillingEdges c)) :=
  (R.fillingEquiv c).permCongr (R.rotation.edge.subtypePerm (R.inFilling_edge_iff c))

private def fillingVertexPerm (c : R.Component) : Equiv.Perm (Fin (2 * R.fillingEdges c)) :=
  (R.fillingEquiv c).permCongr (R.scoopVertexPerm.subtypePerm (R.inFilling_scoopVertexPerm_iff c))

private theorem fillingEdgePerm_involutive (c : R.Component) (d) :
    R.fillingEdgePerm c (R.fillingEdgePerm c d) = d := by
  apply (R.fillingEquiv c).symm.injective
  apply Subtype.ext
  simp only [fillingEdgePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact R.rotation.edge_involutive _

private theorem fillingEdgePerm_fixedPointFree (c : R.Component) (d) :
    R.fillingEdgePerm c d ≠ d := by
  intro h
  have hx := congrArg (fun x => ((R.fillingEquiv c).symm x).1) h
  simp only [fillingEdgePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hx
  exact R.rotation.edge_fixedPointFree _ hx

private theorem scoopPerm_zpow_apply (d : R.ExternalDart) (z : ℤ) :
    ((R.scoopPerm ^ z) d).1 = (R.scoopFacePerm ^ z) d.1 := by
  induction z using Int.induction_on generalizing d with
  | zero => rfl
  | succ z ih =>
    simpa only [zpow_add_one, Equiv.Perm.mul_apply, R.scoopPerm_apply] using
      ih (R.scoopPerm d)
  | pred z ih =>
    have hsymm (e : R.ExternalDart) :
        (R.scoopPerm.symm e).1 = R.scoopFacePerm.symm e.1 := by
      apply R.scoopFacePerm.injective
      rw [← R.scoopPerm_apply]
      simp
    simpa only [zpow_sub_one, Equiv.Perm.mul_apply, R.scoopPerm_apply, hsymm,
      Equiv.Perm.inv_def] using ih (R.scoopPerm.symm d)

private theorem inFilling_firstDart (c : R.Component) : R.InFilling c (R.firstDart c).1 := by
  refine ⟨R.firstDart c, R.orbit_firstDart c, 1, Subgroup.one_mem _, rfl⟩

private theorem scoopFacePerm_mem_closure :
    R.scoopFacePerm ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))) := by
  have hα := Subgroup.subset_closure (show R.rotation.edge ∈
    ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))) by simp)
  have hσ := Subgroup.subset_closure (show R.scoopVertexPerm ∈
    ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))) by simp)
  have hm := Subgroup.mul_mem (Subgroup.closure
    ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m))))) hσ hα
  convert hm using 1
  ext d
  simp [Equiv.Perm.mul_apply, R.scoopVertexPerm_apply, R.rotation.edge_involutive]

private theorem fillingClosure_zpow (z : ℤ) :
    R.scoopFacePerm ^ z ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))) := by
  exact Subgroup.zpow_mem _ (R.scoopFacePerm_mem_closure) z

private theorem filling_group_trans (c : R.Component) (d e : R.FillingDart c) :
    ∃ g ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))), g d.1 = e.1 := by
  have toDart (x : R.FillingDart c) :
      ∃ g ∈ Subgroup.closure
        ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))),
        g (R.firstDart c).1 = x.1 := by
    obtain ⟨a, ha, g, hg, hga⟩ := x.2
    have hc : orbit R.scoopPerm (R.firstDart c) = orbit R.scoopPerm a :=
      (R.orbit_firstDart c).trans ha.symm
    obtain ⟨z, hz⟩ := Quotient.exact hc
    have hz' : (R.scoopFacePerm ^ z) (R.firstDart c).1 = a.1 := by
      rw [← R.scoopPerm_zpow_apply]
      exact congrArg Subtype.val hz
    refine ⟨g * R.scoopFacePerm ^ z, Subgroup.mul_mem _ hg (R.fillingClosure_zpow z), ?_⟩
    change g ((R.scoopFacePerm ^ z) (R.firstDart c).1) = x.1
    rw [hz', hga]
  obtain ⟨gd, hgd, hde⟩ := toDart d
  obtain ⟨ge, hge, hee⟩ := toDart e
  refine ⟨ge * gd⁻¹, Subgroup.mul_mem _ hge (Subgroup.inv_mem _ hgd), ?_⟩
  change ge (gd⁻¹ d.1) = e.1
  have hd' : gd⁻¹ d.1 = (R.firstDart c).1 := by
    apply gd.injective
    simp [hde]
  rw [hd', hee]

private theorem fillingRotation_connected (c : R.Component) :
    RotationConnected (R.fillingEdgePerm c) (R.fillingVertexPerm c) := by
  let α := R.rotation.edge.subtypePerm (R.inFilling_edge_iff c)
  let σ := R.scoopVertexPerm.subtypePerm (R.inFilling_scoopVertexPerm_iff c)
  have transport : ∀ (gs : List (Equiv.Perm (Fin (2 * m)))),
      (∀ g ∈ gs, g = R.rotation.edge ∨ g = R.rotation.edge.symm ∨
        g = R.scoopVertexPerm ∨ g = R.scoopVertexPerm.symm) →
      ∀ d : R.FillingDart c,
      ∃ ts : List (Equiv.Perm (R.FillingDart c)),
        (∀ g ∈ ts, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
        (ts.foldl (fun x g => g x) d).1 = gs.foldl (fun x g => g x) d.1 := by
    intro gs hgs
    induction gs with
    | nil => intro d; exact ⟨[], by simp, rfl⟩
    | cons g gs ih =>
      intro d
      have hg := hgs g (by simp)
      have hgs' : ∀ x ∈ gs, x = R.rotation.edge ∨ x = R.rotation.edge.symm ∨
          x = R.scoopVertexPerm ∨ x = R.scoopVertexPerm.symm := by
        intro x hx
        exact hgs x (by simp [hx])
      let τ : Equiv.Perm (R.FillingDart c) :=
        if g = R.rotation.edge then α else if g = R.rotation.edge.symm then α.symm else
          if g = R.scoopVertexPerm then σ else σ.symm
      have hτ : (τ d).1 = g d.1 := by
        dsimp [τ]
        split_ifs with h1 h2 h3
        · change R.rotation.edge d.1 = g d.1
          rw [h1]
        · change R.rotation.edge.symm d.1 = g d.1
          rw [h2]
        · change R.scoopVertexPerm d.1 = g d.1
          rw [h3]
        · have h4 : g = R.scoopVertexPerm.symm :=
            ((hg.resolve_left h1).resolve_left h2).resolve_left h3
          change R.scoopVertexPerm.symm d.1 = g d.1
          rw [h4]
      obtain ⟨ts, hts, hfold⟩ := ih hgs' (τ d)
      refine ⟨τ :: ts, ?_, ?_⟩
      · intro x hx
        obtain rfl | hx := List.mem_cons.mp hx
        · dsimp [τ]
          split_ifs <;> simp
        · exact hts x hx
      · change (ts.foldl (fun x g => g x) (τ d)).1 =
          gs.foldl (fun x g => g x) (g d.1)
        rw [← hτ]
        exact hfold
  let S : RotationConnected α σ := by
    intro d e
    obtain ⟨g, hg, hgd⟩ := R.filling_group_trans c d e
    obtain ⟨gs, hgs, hprod⟩ := exists_list_of_mem_subgroupClosure hg
    obtain ⟨ts, hts, hfold⟩ := transport gs.reverse (fun x hx => hgs x
      (List.mem_reverse.mp hx)) d
    refine ⟨ts, hts, Subtype.ext ?_⟩
    rw [hfold, foldl_eq_prod_reverse, hprod, hgd]
  exact permCongr_rotationConnected (R.fillingEquiv c) α σ S

private theorem fillingRotation_genus_zero (c : R.Component) :
    Nat.card (OrbitClass (R.fillingVertexPerm c)) +
      Nat.card (OrbitClass ((R.fillingEdgePerm c).trans (R.fillingVertexPerm c))) =
        R.fillingEdges c + 2 := by
  have hφ (x : R.Component) (d : Fin (2 * m)) :
      R.InFilling x (R.scoopFacePerm d) ↔ R.InFilling x d := by
    rw [show R.scoopFacePerm d = R.scoopVertexPerm (R.rotation.edge d) by
      rw [R.scoopVertexPerm_apply, R.rotation.edge_involutive],
      R.inFilling_scoopVertexPerm_iff, R.inFilling_edge_iff]
  let σ (x : R.Component) := R.scoopVertexPerm.subtypePerm (R.inFilling_scoopVertexPerm_iff x)
  let φ (x : R.Component) := R.scoopFacePerm.subtypePerm (hφ x)
  have hV (x : R.Component) :
      Nat.card (OrbitClass (σ x)) = Nat.card (OrbitClass (R.fillingVertexPerm x)) := by
    apply Nat.card_congr (orbitEquivOf (R.fillingEquiv x) ?_)
    intro d
    simp [σ, fillingVertexPerm, Equiv.permCongr_apply]
  have hF (x : R.Component) : Nat.card (OrbitClass (φ x)) =
      Nat.card (OrbitClass ((R.fillingEdgePerm x).trans (R.fillingVertexPerm x))) := by
    apply Nat.card_congr (orbitEquivOf (R.fillingEquiv x) ?_)
    intro d
    simp only [fillingEdgePerm, fillingVertexPerm, Equiv.trans_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    apply congrArg (R.fillingEquiv x)
    apply Subtype.ext
    change R.scoopFacePerm d.1 = R.scoopVertexPerm (R.rotation.edge d.1)
    rw [R.scoopVertexPerm_apply, R.rotation.edge_involutive]
  have hle (x : R.Component) :
      Nat.card (OrbitClass (σ x)) + Nat.card (OrbitClass (φ x)) ≤ R.fillingEdges x + 2 := by
    rw [hV, hF]
    exact card_orbitClass_add_card_orbitClass_le_fin _ _ (R.fillingEdgePerm_involutive x)
      (R.fillingEdgePerm_fixedPointFree x) (R.fillingRotation_connected x)
  rw [← hV, ← hF]
  exact R.split_genus_zero_of_local_euler R.fillingEdges R.natCard_fillingDart
    R.inFilling_scoopVertexPerm_iff hφ hle c

private theorem inFilling_edge_firstDart (c : R.Component) :
    R.InFilling c (R.rotation.edge (R.firstDart c).1) := by
  refine ⟨R.firstDart c, R.orbit_firstDart c, R.rotation.edge, ?_, rfl⟩
  exact Subgroup.subset_closure (by simp)

private def rawFilling (c : R.Component) : RawBoundaryMap (R.fillingEdges c) where
  rotation :=
    { edge := R.fillingEdgePerm c
      vertex := R.fillingVertexPerm c
      edge_involutive := R.fillingEdgePerm_involutive c
      edge_fixedPointFree := R.fillingEdgePerm_fixedPointFree c
      connected := R.fillingRotation_connected c
      genus_zero := R.fillingRotation_genus_zero c }
  rootDart := R.fillingEquiv c ⟨R.rotation.edge (R.firstDart c).1, R.inFilling_edge_firstDart c⟩

/-- The filling of a component: the darts reachable by `α` and `σ'`, with rotation `σ'`, rooted
at the reversal of the component's first traversal dart (also for a monogon). -/
def filling (c : R.Component) : BoundaryMap (R.fillingEdges c) :=
  BoundaryMap.ofRaw (R.rawFilling c)

/-- A filling representative has the transported rotations and the reversed first-dart root. -/
theorem filling_spec (c : R.Component) :
    ∃ (S : RawBoundaryMap (R.fillingEdges c))
      (e : Fin (2 * R.fillingEdges c) ≃ R.FillingDart c),
      BoundaryMap.ofRaw S = R.filling c ∧
      (∀ d, (e (S.rotation.edge d)).1 = R.rotation.edge (e d).1) ∧
      (∀ d, (e (S.rotation.vertex d)).1 = R.scoopVertexPerm (e d).1) ∧
      (e S.rootDart).1 = R.rotation.edge (R.firstDart c).1 := by
  refine ⟨R.rawFilling c, (R.fillingEquiv c).symm, rfl, ?_, ?_, ?_⟩
  · intro d
    simp [rawFilling, fillingEdgePerm]
  · intro d
    simp [rawFilling, fillingVertexPerm]
  · change (((R.fillingEquiv c).symm (R.fillingEquiv c
      ⟨R.rotation.edge (R.firstDart c).1, R.inFilling_edge_firstDart c⟩)).1) = _
    simp

/-- Every filling has at least one edge. -/
theorem fillingEdges_pos (c : R.Component) : 0 < R.fillingEdges c := by
  let _ : Nonempty (R.FillingDart c) :=
    ⟨⟨R.rotation.edge (R.firstDart c).1, R.inFilling_edge_firstDart c⟩⟩
  have hpos : 0 < Nat.card (R.FillingDart c) := Nat.card_pos
  have hk := R.natCard_fillingDart c
  unfold fillingEdges
  omega

/-- The fillings partition the edges. -/
theorem finsum_fillingEdges : ∑ᶠ c : R.Component, R.fillingEdges c = m := by
  exact R.split_filling_card_sum R.fillingEdges R.natCard_fillingDart

end RawBoundaryMap

/-! ### Observables on the quotient -/

namespace BoundaryMap

variable {m : ℕ}

private theorem perimeter_iso {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.perimeter = S.perimeter := by
  exact perimeter_iso_aux h

private theorem isSimpleBoundary_iso {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsSimpleBoundary = S.IsSimpleBoundary := by
  exact isSimpleBoundary_iso_aux h

private theorem innerVertexCount_iso {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.innerVertexCount = S.innerVertexCount := by
  exact innerVertexCount_iso_aux h

private theorem isTriangulation_iso {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.IsTriangulation = S.IsTriangulation := by
  exact isTriangulation_iso_aux h

/-- The perimeter of a boundary map. -/
def perimeter : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.perimeter fun _ _ => perimeter_iso

/-- Simplicity of the boundary of a boundary map. -/
def IsSimpleBoundary : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsSimpleBoundary fun _ _ => isSimpleBoundary_iso

/-- The number of inner vertices of a boundary map. -/
def innerVertexCount : BoundaryMap m → ℕ :=
  BoundaryMap.elim RawBoundaryMap.innerVertexCount fun _ _ => innerVertexCount_iso

/-- A boundary map is a triangulation with boundary. -/
def IsTriangulation : BoundaryMap m → Prop :=
  BoundaryMap.elim RawBoundaryMap.IsTriangulation fun _ _ => isTriangulation_iso

/-- The tree of components of a boundary map. -/
def scoopTree : BoundaryMap m → PlaneTree :=
  BoundaryMap.elim RawBoundaryMap.scoopTree fun R _ h => R.scoopTree_eq_of_iso h

/-- Perimeter on representatives. -/
@[simp] theorem perimeter_ofRaw (R : RawBoundaryMap m) : (ofRaw R).perimeter = R.perimeter := by
  rfl

/-- Simplicity on representatives. -/
@[simp] theorem isSimpleBoundary_ofRaw (R : RawBoundaryMap m) :
    (ofRaw R).IsSimpleBoundary ↔ R.IsSimpleBoundary := by
  rfl

/-- Inner vertices on representatives. -/
@[simp] theorem innerVertexCount_ofRaw (R : RawBoundaryMap m) :
    (ofRaw R).innerVertexCount = R.innerVertexCount := by
  rfl

/-- Triangulations on representatives. -/
@[simp] theorem isTriangulation_ofRaw (R : RawBoundaryMap m) :
    (ofRaw R).IsTriangulation ↔ R.IsTriangulation := by
  rfl

/-- The tree of components on representatives. -/
@[simp] theorem scoopTree_ofRaw (R : RawBoundaryMap m) : (ofRaw R).scoopTree = R.scoopTree := by
  rfl

end BoundaryMap

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem fillingFace_apply (c : R.Component) (d : Fin (2 * R.fillingEdges c)) :
    (((R.fillingEquiv c).symm ((R.rawFilling c).rotation.facePerm d)).1) =
      R.scoopFacePerm (((R.fillingEquiv c).symm d).1) := by
  simp [PlanarRotationSystem.facePerm, rawFilling, fillingEdgePerm, fillingVertexPerm,
    Equiv.permCongr_apply, R.scoopVertexPerm_apply, R.rotation.edge_involutive]

private theorem fillingFace_zpow (c : R.Component) (z : ℤ)
    (d : Fin (2 * R.fillingEdges c)) :
    (((R.fillingEquiv c).symm (((R.rawFilling c).rotation.facePerm ^ z) d)).1) =
      (R.scoopFacePerm ^ z) (((R.fillingEquiv c).symm d).1) := by
  have hsymm (x : Fin (2 * R.fillingEdges c)) :
      (((R.fillingEquiv c).symm ((R.rawFilling c).rotation.facePerm.symm x)).1) =
        R.scoopFacePerm.symm (((R.fillingEquiv c).symm x).1) := by
    apply R.scoopFacePerm.injective
    rw [← R.fillingFace_apply]
    simp only [Equiv.apply_symm_apply]
  induction z using Int.induction_on generalizing d with
  | zero => rfl
  | succ z ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      R.fillingFace_apply]
  | pred z ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    simp only [Equiv.Perm.inv_def]
    exact congrArg (fun x => (R.scoopFacePerm ^ (-z : ℤ)) x) (hsymm d)

private theorem isExternal_scoopFacePerm_zpow (z : ℤ) {d : Fin (2 * m)}
    (hd : R.IsExternal d) : R.IsExternal ((R.scoopFacePerm ^ z) d) := by
  induction z using Int.induction_on generalizing d with
  | zero => exact hd
  | succ z ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    exact ih ((R.isExternal_scoopFacePerm_iff d).2 hd)
  | pred z ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    apply ih
    apply (R.isExternal_scoopFacePerm_iff (R.scoopFacePerm.symm d)).1
    simpa using hd

private theorem filling_edge_root (c : R.Component) :
    (R.fillingEquiv c).symm ((R.rawFilling c).rotation.edge (R.rawFilling c).rootDart) =
      ⟨R.firstDart c, R.inFilling_firstDart c⟩ := by
  apply Subtype.ext
  simp [rawFilling, fillingEdgePerm, Equiv.permCongr_apply, R.rotation.edge_involutive]

private def externalFillingDart {e : R.ExternalDart} {c : R.Component}
    (he : orbit R.scoopPerm e = c) : R.FillingDart c :=
  ⟨e.1, ⟨e, he, 1, Subgroup.one_mem _, rfl⟩⟩

private theorem filling_isExternal_forward (c : R.Component)
    {d : Fin (2 * R.fillingEdges c)} (hd : (R.rawFilling c).IsExternal d) :
    ∃ h : R.IsExternal (((R.fillingEquiv c).symm d).1),
      orbit R.scoopPerm ⟨((R.fillingEquiv c).symm d).1, h⟩ = c := by
  let S := R.rawFilling c
  let E := (R.fillingEquiv c).symm
  have hroot : E (S.rotation.edge S.rootDart) =
      ⟨R.firstDart c, R.inFilling_firstDart c⟩ := R.filling_edge_root c
  obtain ⟨z, hz⟩ := hd
  have hz' : (R.scoopFacePerm ^ z) (R.firstDart c).1 = (E d).1 := by
    have h := congrArg (fun x => ((E x).1)) hz
    change (E ((S.rotation.facePerm ^ z) (S.rotation.edge S.rootDart))).1 = (E d).1 at h
    rw [R.fillingFace_zpow, hroot] at h
    exact h
  have hext : R.IsExternal (E d).1 := by
    rw [← hz']
    exact R.isExternal_scoopFacePerm_zpow z (R.firstDart c).2
  refine ⟨hext, ?_⟩
  have hs : R.scoopPerm.SameCycle (R.firstDart c) ⟨(E d).1, hext⟩ := by
    refine ⟨z, ?_⟩
    apply Subtype.ext
    exact (R.scoopPerm_zpow_apply (R.firstDart c) z).trans hz'
  calc
    orbit R.scoopPerm ⟨(E d).1, hext⟩ = orbit R.scoopPerm (R.firstDart c) :=
      Quotient.sound hs.symm
    _ = c := R.orbit_firstDart c

private theorem filling_isExternal_backward (c : R.Component)
    {d : Fin (2 * R.fillingEdges c)}
    (hd : ∃ h : R.IsExternal (((R.fillingEquiv c).symm d).1),
      orbit R.scoopPerm ⟨((R.fillingEquiv c).symm d).1, h⟩ = c) :
    (R.rawFilling c).IsExternal d := by
  let S := R.rawFilling c
  let E := (R.fillingEquiv c).symm
  obtain ⟨hext, horbit⟩ := hd
  have hroot : E (S.rotation.edge S.rootDart) =
      ⟨R.firstDart c, R.inFilling_firstDart c⟩ := R.filling_edge_root c
  have hs : R.scoopPerm.SameCycle (R.firstDart c) ⟨(E d).1, hext⟩ := by
    have heq : orbit R.scoopPerm (R.firstDart c) =
        orbit R.scoopPerm ⟨(E d).1, hext⟩ := (R.orbit_firstDart c).trans horbit.symm
    exact Quotient.exact heq
  obtain ⟨z, hz⟩ := hs
  refine ⟨z, ?_⟩
  apply E.injective
  apply Subtype.ext
  change (E ((S.rotation.facePerm ^ z) (S.rotation.edge S.rootDart))).1 = (E d).1
  rw [R.fillingFace_zpow, hroot, ← R.scoopPerm_zpow_apply]
  exact congrArg Subtype.val hz

private def fillingExternalEquiv (c : R.Component) :
    (R.rawFilling c).ExternalDart ≃
      {e : R.ExternalDart // orbit R.scoopPerm e = c} where
  toFun d :=
    let h := R.filling_isExternal_forward c d.2
    ⟨⟨((R.fillingEquiv c).symm d.1).1, h.choose⟩, h.choose_spec⟩
  invFun e :=
    ⟨(R.fillingEquiv c) (R.externalFillingDart e.2),
      R.filling_isExternal_backward c (by
        simp only [Equiv.symm_apply_apply]
        exact ⟨e.1.2, by simpa [externalFillingDart] using e.2⟩)⟩
  left_inv d := by
    apply Subtype.ext
    exact (R.fillingEquiv c).apply_symm_apply d.1
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change (((R.fillingEquiv c).symm ((R.fillingEquiv c)
      (R.externalFillingDart e.2))).1) = e.1.1
    rw [Equiv.symm_apply_apply]
    rfl


private theorem perimeter_filling_aux (c : R.Component) :
    (R.filling c).perimeter = Nat.card {e : R.ExternalDart // orbit R.scoopPerm e = c} := by
  rw [filling, BoundaryMap.perimeter_ofRaw]
  exact Nat.card_congr (R.fillingExternalEquiv c)

private theorem nodup_blackCycle (t : PlaneTree) (b : BlackVertex t) :
    (blackCycle t b).Nodup := by
  rw [blackCycle, List.nodup_cons]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    have hlen := congrArg (fun w : WhiteVertex t => w.1.1.length) hi
    simp [blackParent, blackWhiteChild, List.length_dropLast] at hlen
    omega
  · apply List.nodup_ofFn.mpr
    intro i j h
    apply Fin.ext
    have haddr := congrArg (fun w : WhiteVertex t => w.1.1) h
    change b.1.1 ++ [(i : ℕ)] = b.1.1 ++ [(j : ℕ)] at haddr
    simpa using haddr

private theorem childCount_add_one_le_perimeter (b : BlackVertex R.scoopTree) :
    childCount R.scoopTree b.1.1 + 1 ≤ (R.filling (R.componentEquiv b)).perimeter := by
  let _ : Finite (BlackVertex R.scoopTree) :=
    Finite.of_injective (fun b : BlackVertex R.scoopTree => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex R.scoopTree)
  let c := R.componentEquiv b
  let F : Fin (childCount R.scoopTree b.1.1 + 1) →
      {e : R.ExternalDart // orbit R.scoopPerm e = c} := fun j =>
    ⟨((R.scoopPerm ^ (j : ℕ)) (R.firstDart c)), by
      have hs : R.scoopPerm.SameCycle (R.firstDart c)
          ((R.scoopPerm ^ (j : ℕ)) (R.firstDart c)) :=
        Equiv.Perm.SameCycle.pow_right (Equiv.Perm.SameCycle.refl _ _)
      exact (Quotient.sound hs.symm).trans (R.orbit_firstDart c)⟩
  have hF : Function.Injective F := by
    intro i j h
    have hd : (R.scoopPerm ^ (i : ℕ)) (R.firstDart c) =
        (R.scoopPerm ^ (j : ℕ)) (R.firstDart c) := congrArg (fun x => x.1) h
    have hc : (blackCycle R.scoopTree b)[(i : ℕ)]'(by
        rw [length_blackCycle]; exact i.isLt) =
        (blackCycle R.scoopTree b)[(j : ℕ)]'(by
        rw [length_blackCycle]; exact j.isLt) := by
      apply R.exteriorEquiv.injective
      apply Subtype.ext
      calc
        _ = orbit R.rotation.vertex ((R.scoopPerm ^ (i : ℕ)) (R.firstDart c)).1 :=
          R.exteriorEquiv_blackCycle b i
        _ = orbit R.rotation.vertex ((R.scoopPerm ^ (j : ℕ)) (R.firstDart c)).1 := by rw [hd]
        _ = _ := (R.exteriorEquiv_blackCycle b j).symm
    have hij := (nodup_blackCycle R.scoopTree b).getElem_inj_iff.mp hc
    exact Fin.ext hij
  let _ := Fintype.ofFinite {e : R.ExternalDart // orbit R.scoopPerm e = c}
  have hcard := Fintype.card_le_of_injective F hF
  rw [R.perimeter_filling_aux]
  simpa only [Fintype.card_fin, Nat.card_eq_fintype_card] using hcard

private theorem perimeter_filling_componentEquiv_aux (b : BlackVertex R.scoopTree) :
    (R.filling (R.componentEquiv b)).perimeter = childCount R.scoopTree b.1.1 + 1 := by
  classical
  let _ : Finite (BlackVertex R.scoopTree) :=
    Finite.of_injective (fun b : BlackVertex R.scoopTree => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex R.scoopTree)
  have hsum : (∑ b : BlackVertex R.scoopTree, (R.filling (R.componentEquiv b)).perimeter) =
      ∑ b : BlackVertex R.scoopTree, (childCount R.scoopTree b.1.1 + 1) := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
    have htree := R.finsum_childCount_add_one_blackVertex
    have hcomp : (∑ᶠ b : BlackVertex R.scoopTree,
        (R.filling (R.componentEquiv b)).perimeter) =
        ∑ᶠ c : R.Component, Nat.card {e : R.ExternalDart // orbit R.scoopPerm e = c} := by
      simp_rw [R.perimeter_filling_aux]
      exact finsum_comp_equiv R.componentEquiv
        (f := fun c : R.Component => Nat.card {e : R.ExternalDart // orbit R.scoopPerm e = c})
    rw [hcomp] at *
    have hpartition : (∑ᶠ c : R.Component,
        Nat.card {e : R.ExternalDart // orbit R.scoopPerm e = c}) = R.perimeter := by
      unfold RawBoundaryMap.perimeter
      let _ := Fintype.ofFinite R.Component
      calc
        _ = Nat.card (Σ c : R.Component,
            {e : R.ExternalDart // orbit R.scoopPerm e = c}) := by
          rw [finsum_eq_sum_of_fintype]
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
        _ = _ := Nat.card_congr (Equiv.sigmaFiberEquiv (fun e : R.ExternalDart =>
          orbit R.scoopPerm e))
    rw [hpartition]
    exact htree.symm
  exact (((Finset.sum_eq_sum_iff_of_le fun b _ =>
    R.childCount_add_one_le_perimeter b).mp hsum.symm) b (Finset.mem_univ b)).symm

private theorem orbit_vertex_scoopVertexPerm (d : Fin (2 * m)) :
    orbit R.rotation.vertex (R.scoopVertexPerm d) = orbit R.rotation.vertex d := by
  rw [R.scoopVertexPerm_apply]
  by_cases hd : R.IsExternal (R.rotation.edge d)
  · rw [R.orbit_vertex_scoopFacePerm hd, R.rotation.edge_involutive]
  · rw [R.scoopFacePerm_apply_of_not_isExternal hd]
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, R.rotation.edge_involutive]
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
      (Equiv.Perm.SameCycle.refl _ _))

private theorem orbit_vertex_scoopVertexPerm_zpow (z : ℤ) (d : Fin (2 * m)) :
    orbit R.rotation.vertex ((R.scoopVertexPerm ^ z) d) = orbit R.rotation.vertex d := by
  induction z using Int.induction_on generalizing d with
  | zero => rfl
  | succ z ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih,
      R.orbit_vertex_scoopVertexPerm]
  | pred z ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have hs : orbit R.rotation.vertex (R.scoopVertexPerm.symm d) =
        orbit R.rotation.vertex d := by
      rw [← R.orbit_vertex_scoopVertexPerm (R.scoopVertexPerm.symm d)]
      simp
    exact hs

private theorem fillingVertex_zpow (c : R.Component) (z : ℤ)
    (d : Fin (2 * R.fillingEdges c)) :
    (((R.fillingEquiv c).symm (((R.rawFilling c).rotation.vertex ^ z) d)).1) =
      (R.scoopVertexPerm ^ z) (((R.fillingEquiv c).symm d).1) := by
  have hstep (x : Fin (2 * R.fillingEdges c)) :
      (((R.fillingEquiv c).symm ((R.rawFilling c).rotation.vertex x)).1) =
        R.scoopVertexPerm (((R.fillingEquiv c).symm x).1) := by
    simp [rawFilling, fillingVertexPerm, Equiv.permCongr_apply]
  have hsymm (x : Fin (2 * R.fillingEdges c)) :
      (((R.fillingEquiv c).symm ((R.rawFilling c).rotation.vertex.symm x)).1) =
        R.scoopVertexPerm.symm (((R.fillingEquiv c).symm x).1) := by
    apply R.scoopVertexPerm.injective
    rw [← hstep]
    simp only [Equiv.apply_symm_apply]
  induction z using Int.induction_on generalizing d with
  | zero => rfl
  | succ z ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hstep]
  | pred z ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    simp only [Equiv.Perm.inv_def]
    exact congrArg (fun x => (R.scoopVertexPerm ^ (-z : ℤ)) x) (hsymm d)

private theorem componentCycleDataSimple (b : BlackVertex R.scoopTree) :
    ∃ E : Fin (childCount R.scoopTree b.1.1 + 1) ≃
        {e : R.ExternalDart // orbit R.scoopPerm e = R.componentEquiv b},
      ∀ j : Fin (childCount R.scoopTree b.1.1 + 1),
        (E j).1 = (R.scoopPerm ^ (j : ℕ)) (R.firstDart (R.componentEquiv b)) := by
  obtain ⟨r, hr, hret, hmin, E, hE⟩ :=
    orbitCycleDataOfFinite R.scoopPerm (R.firstDart (R.componentEquiv b))
  let E' : Fin r ≃ {e : R.ExternalDart // orbit R.scoopPerm e = R.componentEquiv b} :=
    E.trans (Equiv.subtypeEquivRight fun e => by
      constructor
      · intro h
        exact (Quotient.sound h.symm).trans (R.orbit_firstDart _)
      · intro h
        exact Quotient.exact ((R.orbit_firstDart _).trans h.symm))
  have hcard : Nat.card {e : R.ExternalDart // orbit R.scoopPerm e = R.componentEquiv b} =
      childCount R.scoopTree b.1.1 + 1 := by
    rw [← R.perimeter_filling_aux, R.perimeter_filling_componentEquiv_aux]
  have hr' : r = childCount R.scoopTree b.1.1 + 1 := by
    have hc := Nat.card_congr E'
    rw [hcard] at hc
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hc
  subst r
  exact ⟨E', fun j => hE j⟩

private theorem external_eq_of_same_component_of_orbit_vertex
    {d e : R.ExternalDart} {c : R.Component} (hd : orbit R.scoopPerm d = c)
    (he : orbit R.scoopPerm e = c)
    (h : orbit R.rotation.vertex d.1 = orbit R.rotation.vertex e.1) : d = e := by
  let b := R.componentEquiv.symm c
  have hbc : R.componentEquiv b = c := R.componentEquiv.apply_symm_apply c
  obtain ⟨E, hE⟩ := R.componentCycleDataSimple b
  obtain ⟨j, hj⟩ := E.surjective ⟨d, hbc ▸ hd⟩
  obtain ⟨l, hl⟩ := E.surjective ⟨e, hbc ▸ he⟩
  have hjd : (E j).1 = (R.scoopPerm ^ (j : ℕ)) (R.firstDart c) := by
    rw [hE, hbc]
  have hle : (E l).1 = (R.scoopPerm ^ (l : ℕ)) (R.firstDart c) := by
    rw [hE, hbc]
  have hd' : d = (R.scoopPerm ^ (j : ℕ)) (R.firstDart c) := by
    rw [← hjd]
    exact (congrArg Subtype.val hj).symm
  have he' : e = (R.scoopPerm ^ (l : ℕ)) (R.firstDart c) := by
    rw [← hle]
    exact (congrArg Subtype.val hl).symm
  have hc : (blackCycle R.scoopTree b)[(j : ℕ)]'(by
      rw [length_blackCycle]; exact j.isLt) =
      (blackCycle R.scoopTree b)[(l : ℕ)]'(by
      rw [length_blackCycle]; exact l.isLt) := by
    apply R.exteriorEquiv.injective
    apply Subtype.ext
    calc
      _ = orbit R.rotation.vertex
          ((R.scoopPerm ^ (j : ℕ)) (R.firstDart (R.componentEquiv b))).1 :=
        R.exteriorEquiv_blackCycle b j
      _ = orbit R.rotation.vertex ((R.scoopPerm ^ (j : ℕ)) (R.firstDart c)).1 := by
        rw [hbc]
      _ = orbit R.rotation.vertex d.1 := by rw [← hd']
      _ = orbit R.rotation.vertex e.1 := h
      _ = orbit R.rotation.vertex ((R.scoopPerm ^ (l : ℕ)) (R.firstDart c)).1 := by rw [he']
      _ = orbit R.rotation.vertex
          ((R.scoopPerm ^ (l : ℕ)) (R.firstDart (R.componentEquiv b))).1 := by rw [hbc]
      _ = _ := (R.exteriorEquiv_blackCycle b l).symm
  have hjl : j = l := Fin.ext ((nodup_blackCycle R.scoopTree b).getElem_inj_iff.mp hc)
  rw [hd', he', hjl]

private def fillingExteriorOf (c : R.Component) (d : (R.rawFilling c).ExternalDart) :
    (R.rawFilling c).ExteriorVertex :=
  ⟨orbit (R.rawFilling c).rotation.vertex d.1, ⟨d.1, d.2, rfl⟩⟩

private theorem filling_external_ext (c : R.Component) {d e : (R.rawFilling c).ExternalDart}
    (h : orbit (R.rawFilling c).rotation.vertex d.1 =
      orbit (R.rawFilling c).rotation.vertex e.1) : d = e := by
  let S := R.rawFilling c
  let E := (R.fillingEquiv c).symm
  let D := R.fillingExternalEquiv c d
  let F := R.fillingExternalEquiv c e
  obtain ⟨z, hz⟩ := Quotient.exact h
  have hz' : (R.scoopVertexPerm ^ z) D.1.1 = F.1.1 := by
    have hh := congrArg (fun x => ((E x).1)) hz
    change (E ((S.rotation.vertex ^ z) d.1)).1 = (E e.1).1 at hh
    rw [R.fillingVertex_zpow] at hh
    exact hh
  have hv : orbit R.rotation.vertex D.1.1 = orbit R.rotation.vertex F.1.1 := by
    rw [← hz', R.orbit_vertex_scoopVertexPerm_zpow]
  have hDF : D = F := by
    apply Subtype.ext
    exact R.external_eq_of_same_component_of_orbit_vertex D.2 F.2 hv
  apply (R.fillingExternalEquiv c).injective
  exact hDF

private def fillingExternalExteriorEquiv (c : R.Component) :
    (R.rawFilling c).ExternalDart ≃ (R.rawFilling c).ExteriorVertex where
  toFun := R.fillingExteriorOf c
  invFun v := ⟨v.2.choose, v.2.choose_spec.1⟩
  left_inv d := by
    apply R.filling_external_ext c
    exact (R.fillingExteriorOf c d).2.choose_spec.2
  right_inv v := by
    apply Subtype.ext
    exact v.2.choose_spec.2


/-- Every filling has a simple boundary. -/
theorem isSimpleBoundary_filling (c : R.Component) : (R.filling c).IsSimpleBoundary := by
  rw [filling, BoundaryMap.isSimpleBoundary_ofRaw]
  change Nat.card (R.rawFilling c).ExteriorVertex =
    Nat.card (R.rawFilling c).ExternalDart
  exact Nat.card_congr (R.fillingExternalExteriorEquiv c).symm


/-- The perimeter of a filling is the length of its `scoopPerm` cycle. -/
theorem perimeter_filling (c : R.Component) :
    (R.filling c).perimeter = Nat.card {e : R.ExternalDart // orbit R.scoopPerm e = c} := by
  exact R.perimeter_filling_aux c

/-- The filling of a black vertex has perimeter equal to its degree `k_u + 1`. -/
theorem perimeter_filling_componentEquiv (b : BlackVertex R.scoopTree) :
    (R.filling (R.componentEquiv b)).perimeter = childCount R.scoopTree b.1.1 + 1 := by
  exact R.perimeter_filling_componentEquiv_aux b

end RawBoundaryMap

/-! ### The decomposition -/

/-- Boundary maps with simple boundary and perimeter `p`, with any number of edges. -/
abbrev SimpleFilling (p : ℕ) : Type :=
  {M : Σ k, BoundaryMap k // M.2.IsSimpleBoundary ∧ M.2.perimeter = p}

/-- [CurienKortchemski2015]'s decomposition data: a plane tree with at least two vertices and,
for each black
vertex `u`, a simple-boundary map of perimeter `deg u = k_u + 1`. -/
abbrev ScoopData : Type :=
  Σ t : {t : PlaneTree // 2 ≤ t.size},
    ∀ b : BlackVertex t.1, SimpleFilling (childCount t.1 b.1.1 + 1)

/-- The scoop decomposition of a raw boundary map. -/
def RawBoundaryMap.scoopSplit {m : ℕ} (R : RawBoundaryMap m) : ScoopData :=
  ⟨⟨R.scoopTree, R.two_le_size_scoopTree⟩, fun b =>
    ⟨⟨_, R.filling (R.componentEquiv b)⟩, R.isSimpleBoundary_filling _,
      R.perimeter_filling_componentEquiv b⟩⟩

private theorem inFilling_iso_forward {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (c : R.Component) (d : Fin (2 * m)) :
    R.InFilling c d → S.InFilling (R.componentEquivOfIso h c) (h.choose d) := by
  refine Quotient.inductionOn c ?_
  intro a hd
  obtain ⟨e, he, g, hg, hgd⟩ := hd
  refine ⟨externalDartEquivOf h e, ?_, h.choose.permCongr g,
    permCongr_mem_closure h hg, ?_⟩
  · change orbit S.scoopPerm (externalDartEquivOf h e) =
      orbit S.scoopPerm (externalDartEquivOf h a)
    apply Quotient.sound
    exact orbitMap_sameCycle (externalDartEquivOf h) (R.scoopPerm_iso h)
      (Quotient.exact he)
  · change h.choose (g (h.choose.symm (h.choose e.1))) = h.choose d
    rw [h.choose.symm_apply_apply, hgd]

private theorem inFilling_iso_backward {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (c : R.Component) (d : Fin (2 * m)) :
    S.InFilling (R.componentEquivOfIso h c) (h.choose d) → R.InFilling c d := by
  refine Quotient.inductionOn c ?_
  intro a hd
  obtain ⟨e, he, g, hg, hgd⟩ := hd
  let E := externalDartEquivOf h
  refine ⟨E.symm e, ?_, h.choose.symm.permCongr g,
    permCongr_symm_mem_closure h hg, ?_⟩
  · apply (R.componentEquivOfIso h).injective
    change orbit S.scoopPerm (E (E.symm e)) = orbit S.scoopPerm (E a)
    exact (congrArg (orbit S.scoopPerm) (E.apply_symm_apply e)).trans he
  · change h.choose.symm (g (h.choose (h.choose.symm e.1))) = d
    rw [h.choose.apply_symm_apply, hgd, h.choose.symm_apply_apply]

private theorem inFilling_iso_iff {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (c : R.Component) (d : Fin (2 * m)) :
    R.InFilling c d ↔ S.InFilling (R.componentEquivOfIso h c) (h.choose d) :=
  ⟨inFilling_iso_forward h c d, inFilling_iso_backward h c d⟩

private def fillingDartEquivOfIso {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (c : R.Component) :
    R.FillingDart c ≃ S.FillingDart (R.componentEquivOfIso h c) :=
  Equiv.subtypeEquiv h.choose (inFilling_iso_iff h c)

private theorem fillingEdges_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (c : R.Component) :
    R.fillingEdges c = S.fillingEdges (R.componentEquivOfIso h c) := by
  have hc := Nat.card_congr (fillingDartEquivOfIso h c)
  rw [R.natCard_fillingDart, S.natCard_fillingDart] at hc
  omega

private theorem filling_heq_of_eq {m : ℕ} {R : RawBoundaryMap m}
    {c₁ c₂ : R.Component} (hc : c₁ = c₂) : R.filling c₁ ≍ R.filling c₂ := by
  cases hc
  rfl

private theorem filling_iso_aux {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (c : R.Component) :
    R.filling c ≍ S.filling (R.componentEquivOfIso h c) := by
  let e : Fin (2 * R.fillingEdges c) ≃
      Fin (2 * S.fillingEdges (R.componentEquivOfIso h c)) :=
    (R.fillingEquiv c).symm.trans ((fillingDartEquivOfIso h c).trans
      (S.fillingEquiv (R.componentEquivOfIso h c)))
  apply ofRaw_heq_of_isoData (R.rawFilling c)
    (S.rawFilling (R.componentEquivOfIso h c)) e
  · intro d
    dsimp [e, RawBoundaryMap.rawFilling, RawBoundaryMap.fillingEdgePerm]
    apply congrArg (S.fillingEquiv (R.componentEquivOfIso h c))
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
    exact h.choose_spec.1 _
  · intro d
    dsimp [e, RawBoundaryMap.rawFilling, RawBoundaryMap.fillingVertexPerm]
    apply congrArg (S.fillingEquiv (R.componentEquivOfIso h c))
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
    exact scoopVertexPerm_iso_aux h _
  · dsimp [e, RawBoundaryMap.rawFilling]
    apply congrArg (S.fillingEquiv (R.componentEquivOfIso h c))
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
    have hfirst := congrArg Subtype.val (firstDart_iso_aux h c)
    change h.choose (R.firstDart c).1 =
      (S.firstDart (R.componentEquivOfIso h c)).1 at hfirst
    exact (h.choose_spec.1 (R.firstDart c).1).trans (congrArg S.rotation.edge hfirst)

private theorem simpleFilling_heq_aux {p q : ℕ} (hp : p = q)
    {x : SimpleFilling p} {y : SimpleFilling q} (hxy : x.1 ≍ y.1) : x ≍ y := by
  cases hp
  exact heq_of_eq (Subtype.ext (eq_of_heq hxy))

private theorem scoopSplit_iso {m : ℕ} {R S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.scoopSplit = S.scoopSplit := by
  have ht : R.scoopTree = S.scoopTree := R.scoopTree_eq_of_iso h
  unfold RawBoundaryMap.scoopSplit
  apply Sigma.ext (Subtype.ext ht)
  apply Function.hfunext (congrArg
    (fun t : {t : PlaneTree // 2 ≤ t.size} => BlackVertex t.1) (Subtype.ext ht))
  intro b b' hb
  dsimp only
  have hbaddr : b.1.1 = b'.1.1 := blackVertex_addr_eq_of_heq ht hb
  have hcc : childCount R.scoopTree b.1.1 = childCount S.scoopTree b'.1.1 := by
    calc
      _ = childCount S.scoopTree b.1.1 :=
        congrArg (fun t => childCount t b.1.1) ht
      _ = _ := congrArg (fun u => childCount S.scoopTree u) hbaddr
  have hp : childCount R.scoopTree b.1.1 + 1 = childCount S.scoopTree b'.1.1 + 1 :=
    congrArg (· + 1) hcc
  apply simpleFilling_heq_aux hp
  have hc := componentEquiv_iso_aux h b b' hbaddr
  apply heq_of_eq
  apply Sigma.ext ((fillingEdges_iso_aux h (R.componentEquiv b)).trans
    (congrArg S.fillingEdges hc))
  change R.filling (R.componentEquiv b) ≍ S.filling (S.componentEquiv b')
  exact (filling_iso_aux h (R.componentEquiv b)).trans
    (filling_heq_of_eq hc)

/-- The scoop decomposition of a boundary map. -/
def BoundaryMap.scoopSplit {m : ℕ} : BoundaryMap m → ScoopData :=
  BoundaryMap.elim RawBoundaryMap.scoopSplit fun _ _ => scoopSplit_iso

/-- The decomposition on representatives. -/
@[simp] theorem BoundaryMap.scoopSplit_ofRaw {m : ℕ} (R : RawBoundaryMap m) :
    (BoundaryMap.ofRaw R).scoopSplit = R.scoopSplit := by
  rfl

/-- The tree stored in the decomposition is the quotient-level scoop tree. -/
theorem BoundaryMap.scoopSplit_fst_fst {m : ℕ} (M : BoundaryMap m) :
    M.scoopSplit.1.1 = M.scoopTree := by
  obtain ⟨R, rfl⟩ := ofRaw_surjective M
  rfl

/-- The quotient-level scoop tree has size perimeter plus one. -/
theorem BoundaryMap.perimeter_add_one {m : ℕ} (M : BoundaryMap m) :
    M.perimeter + 1 = M.scoopTree.size := by
  obtain ⟨R, rfl⟩ := ofRaw_surjective M
  exact R.size_scoopTree.symm

end BGW.RandomMaps

end
