/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxGlueBase
public import BGW.RandomMaps.ScoopAuxGlueSingle
import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueSplitStats
import all BGW.RandomMaps.ScoopAuxGlueContour
import all BGW.RandomMaps.ScoopAuxGlueRotation
import all BGW.RandomMaps.ScoopAuxGlueRecoverTree
import all BGW.RandomMaps.ScoopAuxSplitIsoMore
import all BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.ScoopAuxSplitEulerSplit

/-!
# Global gluing proofs

The public API constructs the glued boundary map, proves the scoop/glue equivalence and both
round trips, and relates triangulations and inner-vertex counts to the fillings.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps

namespace ScoopData

variable (D : ScoopData)

/-- **Gluing.** Glue the fillings of `D` along the contour of its tree: the `j`th traversal dart
of the filling at a black vertex is used at its `j`th contour visit, and the root is the root of
the filling at the first child of the root. -/
def glue : Σ m, BoundaryMap m := ⟨D.glueEdges, BoundaryMap.ofRaw D.rawGlue⟩

/-- A candidate raw boundary map is the glued map when an explicit dart equivalence preserves
all filling edges, internal and contour-external face successors, and the first-child root. -/
theorem glue_eq_ofRaw_of_dartEquiv {m : ℕ} (R : RawBoundaryMap m)
    (S : ∀ b, RawBoundaryMap (D.2 b).1.1)
    (hS : ∀ b, BoundaryMap.ofRaw (S b) = (D.2 b).1.2)
    (e : (Σ b, Fin (2 * (D.2 b).1.1)) ≃ Fin (2 * m))
    (hedge : ∀ b d, e ⟨b, (S b).rotation.edge d⟩ =
      R.rotation.edge (e ⟨b, d⟩))
    (hfaceInternal : ∀ b d, ¬ (S b).IsExternal d →
      e ⟨b, (S b).rotation.facePerm d⟩ =
        R.rotation.facePerm (e ⟨b, d⟩))
    (hfaceExternal : ∀ (b b' : BlackVertex D.1.1) (j j' i : ℕ),
      i < D.1.1.size - 1 →
      (PlaneTree.vertexContour D.1.1).getD (2 * i + 1) [] = b.1.1 →
      ((PlaneTree.vertexContour D.1.1).take (2 * i + 1)).count
        ((PlaneTree.vertexContour D.1.1).getD (2 * i + 1) []) = j →
      (PlaneTree.vertexContour D.1.1).getD
        (2 * ((i + 1) % (D.1.1.size - 1)) + 1) [] = b'.1.1 →
      ((PlaneTree.vertexContour D.1.1).take
        (2 * ((i + 1) % (D.1.1.size - 1)) + 1)).count
        ((PlaneTree.vertexContour D.1.1).getD
          (2 * ((i + 1) % (D.1.1.size - 1)) + 1) []) = j' →
      e ⟨b', ((S b').externalWalk j').1⟩ =
        R.rotation.facePerm (e ⟨b, ((S b).externalWalk j).1⟩))
    (b₀ : BlackVertex D.1.1) (hb₀ : b₀.1.1 = [0])
    (hroot : e ⟨b₀, (S b₀).rootDart⟩ = R.rootDart) :
    D.glue = ⟨m, BoundaryMap.ofRaw R⟩ := by
  have hm : D.glueEdges = m := by
    have hc : 2 * D.glueEdges = 2 * m := by
      calc
        _ = Nat.card D.GlueDart := D.natCard_glueDart.symm
        _ = Nat.card (Fin (2 * m)) := Nat.card_congr e
        _ = _ := by simp
    omega
  subst m
  change (⟨D.glueEdges, BoundaryMap.ofRaw D.rawGlue⟩ : Σ k, BoundaryMap k) =
    ⟨D.glueEdges, BoundaryMap.ofRaw R⟩
  apply congrArg (fun M : BoundaryMap D.glueEdges => (⟨D.glueEdges, M⟩ : Σ k, BoundaryMap k))
  apply BoundaryMap.ofRaw_eq_iff.mpr
  let hlocal (b : BlackVertex D.1.1) : RawBoundaryMapIso (D.fillingRep b) (S b) :=
    BoundaryMap.ofRaw_eq_iff.mp
      ((Function.surjInv_eq BoundaryMap.ofRaw_surjective (D.2 b).1.2).trans (hS b).symm)
  let q : (Σ b, Fin (2 * (D.2 b).1.1)) ≃ (Σ b, Fin (2 * (D.2 b).1.1)) :=
    Equiv.sigmaCongrRight fun b => (hlocal b).choose
  have hfaceIso (b : BlackVertex D.1.1) (d : Fin (2 * (D.2 b).1.1)) :
      (hlocal b).choose ((D.fillingRep b).rotation.facePerm d) =
        (S b).rotation.facePerm ((hlocal b).choose d) := by
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply,
      (hlocal b).choose_spec.1, (hlocal b).choose_spec.2.1]
  have hext (b : BlackVertex D.1.1) (d : Fin (2 * (D.2 b).1.1)) :
      (D.fillingRep b).IsExternal d ↔ (S b).IsExternal ((hlocal b).choose d) :=
    isExternal_of_data (hlocal b).choose_spec.1 (hlocal b).choose_spec.2.1
      (hlocal b).choose_spec.2.2 d
  have hwalk (b : BlackVertex D.1.1) (i : ℕ) :
      (hlocal b).choose ((D.fillingRep b).externalWalk i).1 = ((S b).externalWalk i).1 := by
    have hstart : (hlocal b).choose ((D.fillingRep b).rotation.edge
        (D.fillingRep b).rootDart) = (S b).rotation.edge (S b).rootDart := by
      rw [(hlocal b).choose_spec.1, (hlocal b).choose_spec.2.2]
    have hpow (n : ℕ) : (hlocal b).choose
        (((D.fillingRep b).rotation.facePerm ^ n)
          ((D.fillingRep b).rotation.edge (D.fillingRep b).rootDart)) =
        ((S b).rotation.facePerm ^ n) ((S b).rotation.edge (S b).rootDart) := by
      induction n with
      | zero => exact hstart
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hfaceIso, ih, pow_succ', Equiv.Perm.mul_apply]
    exact hpow i
  have hper (b : BlackVertex D.1.1) : (S b).perimeter = childCount D.1.1 b.1.1 + 1 := by
    calc
      _ = (BoundaryMap.ofRaw (S b)).perimeter := (BoundaryMap.perimeter_ofRaw _).symm
      _ = (D.2 b).1.2.perimeter := congrArg BoundaryMap.perimeter (hS b)
      _ = _ := (D.2 b).2.2
  have hedgeBase (x : D.GlueDart) :
      e (q (D.glueEdgePerm x)) = R.rotation.edge (e (q x)) := by
    obtain ⟨b, d⟩ := x
    change e (q ⟨b, (D.fillingRep b).rotation.edge d⟩) = R.rotation.edge (e (q ⟨b, d⟩))
    change e ⟨b, (hlocal b).choose ((D.fillingRep b).rotation.edge d)⟩ = _
    rw [(hlocal b).choose_spec.1]
    exact hedge b ((hlocal b).choose d)
  have hfaceBase (x : D.GlueDart) :
      e (q (D.glueFacePerm x)) = R.rotation.facePerm (e (q x)) := by
    rw [show D.glueFacePerm = D.glueFaceFun from rfl]
    obtain ⟨b, d⟩ := x
    by_cases hd : (D.fillingRep b).IsExternal d
    · let j := walkIndex (D.fillingRep b) d
      have hj : j < (D.fillingRep b).perimeter := (walkIndex_spec (D.fillingRep b) d hd).1
      have hdj : ((D.fillingRep b).externalWalk j).1 = d :=
        (walkIndex_spec (D.fillingRep b) d hd).2
      have hjt : j < childCount D.1.1 b.1.1 + 1 := by
        rw [← D.fillingRep_perimeter]
        exact hj
      obtain ⟨hi, hbi, hjv⟩ := D.visitStep_valid b j hjt
      let i' := (D.visitStep b j + 1) % (D.1.1.size - 1)
      let b' := D.stepBlack i'
      let j' := D.stepVisit i'
      have hi' : i' < D.1.1.size - 1 := Nat.mod_lt _ (by have h := D.1.2; omega)
      have hb' : i' < D.1.1.size - 1 := hi'
      have hb'i : D.stepAddress i' = b'.1.1 :=
        congrArg (fun v : BlackVertex D.1.1 => v.1.1)
          (D.stepBlack_eq_stepAddress i' hi').symm
      have hdjx : e (q ⟨b, d⟩) = e ⟨b, ((S b).externalWalk j).1⟩ := by
        rw [show (⟨b, d⟩ : D.GlueDart) = ⟨b, ((D.fillingRep b).externalWalk j).1⟩ by
          exact congrArg (fun z => (⟨b, z⟩ : D.GlueDart)) hdj.symm]
        change e ⟨b, (hlocal b).choose ((D.fillingRep b).externalWalk j).1⟩ = _
        rw [hwalk]
      rw [hdjx]
      have hforward : D.glueFaceFun ⟨b, d⟩ =
          ⟨b', ((D.fillingRep b').externalWalk j').1⟩ := by
        rw [show (⟨b, d⟩ : D.GlueDart) = ⟨b, ((D.fillingRep b).externalWalk j).1⟩ by
          exact congrArg (fun z => (⟨b, z⟩ : D.GlueDart)) hdj.symm]
        exact D.glueFaceAux_externalWalk _ _ b j hjt
      change e (q (D.glueFaceFun ⟨b, d⟩)) = _
      rw [hforward]
      change e ⟨b', (hlocal b').choose ((D.fillingRep b').externalWalk j').1⟩ = _
      rw [hwalk]
      exact hfaceExternal b b' j j' (D.visitStep b j) hi hbi hjv hb'i rfl
    · have hSd : ¬ (S b).IsExternal ((hlocal b).choose d) := (hext b d).not.mp hd
      change e (q (D.glueFaceFun ⟨b, d⟩)) = _
      rw [glueFaceFun, glueFaceAux, ite_eq_right hd]
      change e ⟨b, (hlocal b).choose ((D.fillingRep b).rotation.facePerm d)⟩ = _
      rw [hfaceIso]
      exact hfaceInternal b ((hlocal b).choose d) hSd
  refine ⟨D.glueEquiv.symm.trans (q.trans e), ?_, ?_, ?_⟩
  · intro d
    simp only [rawGlue, glueEdge, Equiv.trans_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    exact hedgeBase (D.glueEquiv.symm d)
  · intro d
    simp only [rawGlue, glueVertex, Equiv.trans_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    change e (q (D.glueFacePerm (D.glueEdgePerm (D.glueEquiv.symm d)))) =
      R.rotation.vertex (e (q (D.glueEquiv.symm d)))
    calc
      _ = R.rotation.facePerm (e (q (D.glueEdgePerm (D.glueEquiv.symm d)))) :=
        hfaceBase (D.glueEdgePerm (D.glueEquiv.symm d))
      _ = R.rotation.facePerm (R.rotation.edge (e (q (D.glueEquiv.symm d)))) :=
        congrArg R.rotation.facePerm (hedgeBase _)
      _ = R.rotation.vertex (e (q (D.glueEquiv.symm d))) := by
        simp [PlanarRotationSystem.facePerm, R.rotation.edge_involutive]
  · simp only [rawGlue, Equiv.trans_apply, Equiv.symm_apply_apply]
    change e (q ⟨D.firstBlack, (D.fillingRep D.firstBlack).rootDart⟩) = R.rootDart
    have hb : D.firstBlack = b₀ := by
      apply Subtype.ext
      apply Subtype.ext
      exact hb₀.symm
    subst b₀
    change e ⟨D.firstBlack,
      (hlocal D.firstBlack).choose (D.fillingRep D.firstBlack).rootDart⟩ = _
    rw [(hlocal D.firstBlack).choose_spec.2.2]
    exact hroot

/-- The glued map has `Σ k_b` edges. -/
@[simp] theorem glue_fst : D.glue.1 = D.glueEdges := by
  with_unfolding_all rfl

/-- **Round trip 1.** Splitting a glued map returns the tree and the fillings. -/
theorem scoopSplit_glue : D.glue.2.scoopSplit = D := by
  change (BoundaryMap.ofRaw D.rawGlue).scoopSplit = D
  rw [BoundaryMap.scoopSplit_ofRaw]
  have ht := D.rawGlue_scoopTree
  have htree : D.rawGlue.scoopSplit.1 = D.1 := Subtype.ext ht
  apply Sigma.ext htree
  apply Function.hfunext (congrArg
    (fun t : {t : PlaneTree // 2 ≤ t.size} => BlackVertex t.1) htree)
  intro b b' hb
  have hbaddr : b.1.1 = b'.1.1 := blackVertex_addr_eq_of_heq ht hb
  have hp : childCount D.rawGlue.scoopTree b.1.1 + 1 = childCount D.1.1 b'.1.1 + 1 := by
    rw [ht, hbaddr]
  apply simpleFilling_heq_aux hp
  apply heq_of_eq
  have hbb : cast (congrArg (fun t => BlackVertex t) ht) b = b' :=
    eq_of_heq ((cast_heq (congrArg (fun t => BlackVertex t) ht) b).trans hb)
  exact (D.rawGlue_scoopSplit_filling ht b).trans (congrArg (fun a => (D.2 a).1) hbb)

/-- The perimeter of the glued map is `|t| - 1` (`eq:bn`). -/
theorem perimeter_glue : D.glue.2.perimeter + 1 = D.1.1.size := by
  calc
    _ = D.glue.2.scoopTree.size := D.glue.2.perimeter_add_one
    _ = D.glue.2.scoopSplit.1.1.size := by rw [BoundaryMap.scoopSplit_fst_fst]
    _ = _ := congrArg (fun E : ScoopData => E.1.1.size) D.scoopSplit_glue

end ScoopData

/-- **Round trip 2.** Gluing the decomposition of a map returns the map. -/
theorem glue_scoopSplit (M : Σ m, BoundaryMap m) : M.2.scoopSplit.glue = M := by
  obtain ⟨m, M⟩ := M
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  simp only [BoundaryMap.scoopSplit_ofRaw]
  obtain ⟨label, hl⟩ := R.exists_split_label_eq_reachable
  let D := R.scoopSplit
  let S (b : BlackVertex R.scoopTree) := R.rawFilling (R.componentEquiv b)
  let b₀ : BlackVertex R.scoopTree := ⟨⟨[0], R.isVertex_zero_scoopTree⟩, ⟨0, rfl⟩⟩
  let e : (Σ b : BlackVertex R.scoopTree, Fin (2 * (D.2 b).1.1)) ≃ Fin (2 * m) :=
    ((Equiv.sigmaCongrRight fun b => (R.fillingEquiv (R.componentEquiv b)).symm).trans
      (Equiv.sigmaCongrLeft (β := fun c => R.FillingDart c) R.componentEquiv)).trans
      ((Equiv.sigmaCongrRight fun c =>
        Equiv.subtypeEquivRight fun d => (hl c d).symm).trans (Equiv.sigmaFiberEquiv label))
  refine D.glue_eq_ofRaw_of_dartEquiv R S (fun _ => rfl) e ?_ ?_ ?_ b₀ rfl ?_
  · intro b d
    let c := R.componentEquiv b
    let a := R.rotation.edge.subtypePerm (R.inFilling_edge_iff c)
    let x := a ((R.fillingEquiv c).symm d)
    change ((R.fillingEquiv c).symm ((R.fillingEquiv c) x)).1 = x.1
    exact congrArg Subtype.val ((R.fillingEquiv c).symm_apply_apply x)
  · intro b d hd
    let c := R.componentEquiv b
    change ((R.fillingEquiv c).symm ((R.rawFilling c).rotation.facePerm d)).1 =
      R.rotation.facePerm ((R.fillingEquiv c).symm d).1
    exact (R.fillingFace_apply c d).trans
      (R.scoopFacePerm_apply_of_not_isExternal (mt (R.filling_external_iff label hl c d).mpr hd))
  · intro b b' j j' i hi hb hj hb' hj'
    have hi' : i < R.perimeter := by
      change i < R.scoopTree.size - 1 at hi
      rw [R.size_scoopTree] at hi
      omega
    let k := (i + 1) % (R.scoopTree.size - 1)
    have hk : k < R.scoopTree.size - 1 := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
    change ((R.fillingEquiv (R.componentEquiv b')).symm ((S b').externalWalk j').1).1 =
      R.rotation.facePerm
        ((R.fillingEquiv (R.componentEquiv b)).symm ((S b).externalWalk j).1).1
    rw [R.split_walk_at_visit b i j hi hb hj, R.split_walk_at_visit b' k j' hk hb' hj']
    change (R.externalWalk ((i + 1) % (R.scoopTree.size - 1))).1 = _
    simpa [R.size_scoopTree] using R.split_walk_mod_succ i hi'
  · change ((R.fillingEquiv (R.componentEquiv b₀)).symm ((S b₀).rootDart)).1 = R.rootDart
    simp only [S, RawBoundaryMap.rawFilling, Equiv.symm_apply_apply]
    rw [show R.componentEquiv b₀ = R.rootComponent from R.componentEquiv_firstChild,
      R.firstDart_rootComponent, R.rotation.edge_involutive]

/-- The general rooted-boundary-map equivalence given by scooping and gluing. Its restriction via
`isTriangulation_iff_forall_filling` is the triangulation bijection of
[CurienKortchemski2015, §2.3]. -/
def scoopEquiv : (Σ m, BoundaryMap m) ≃ ScoopData where
  toFun M := M.2.scoopSplit
  invFun D := D.glue
  left_inv := glue_scoopSplit
  right_inv := ScoopData.scoopSplit_glue

/-- Applying the scoop equivalence to a boundary map returns its tree together with its
simple-boundary fillings. -/
@[simp] theorem scoopEquiv_apply (M : Σ m, BoundaryMap m) :
    scoopEquiv M = M.2.scoopSplit := by
  with_unfolding_all rfl

/-- The inverse scoop equivalence glues a tree and its simple-boundary fillings along the tree
contour. -/
@[simp] theorem scoopEquiv_symm_apply (D : ScoopData) : scoopEquiv.symm D = D.glue := by
  with_unfolding_all rfl

/-- **Triangulation restriction.** A map is a triangulation with boundary exactly when all its
fillings are. -/
theorem isTriangulation_iff_forall_filling {m : ℕ} (M : BoundaryMap m) :
    M.IsTriangulation ↔ ∀ b, (M.scoopSplit.2 b).1.2.IsTriangulation := by
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [BoundaryMap.isTriangulation_ofRaw, BoundaryMap.scoopSplit_ofRaw]
  exact R.split_isTriangulation.trans R.componentEquiv.forall_congr_right.symm

/-- **Inner-vertex additivity** (`eq:avant`): inner vertices of a map are those of its
fillings. -/
theorem innerVertexCount_eq_finsum_filling {m : ℕ} (M : BoundaryMap m) :
    M.innerVertexCount = ∑ᶠ b, (M.scoopSplit.2 b).1.2.innerVertexCount := by
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [BoundaryMap.innerVertexCount_ofRaw, BoundaryMap.scoopSplit_ofRaw]
  exact R.split_innerVertexCount.trans (finsum_comp_equiv R.componentEquiv
    (f := fun c => (R.filling c).innerVertexCount)).symm

namespace ScoopData

/-- The map glued from `D` is a triangulation exactly when every filling of `D` is. -/
theorem isTriangulation_glue_iff (D : ScoopData) :
    D.glue.2.IsTriangulation ↔ ∀ b, (D.2 b).1.2.IsTriangulation := by
  rw [isTriangulation_iff_forall_filling, D.scoopSplit_glue]

/-- Inner-vertex additivity for the actual tree-and-fillings datum `D`. -/
theorem innerVertexCount_glue (D : ScoopData) :
    D.glue.2.innerVertexCount = ∑ᶠ b, (D.2 b).1.2.innerVertexCount := by
  have h := innerVertexCount_eq_finsum_filling D.glue.2
  rw [D.scoopSplit_glue] at h
  exact h

end ScoopData

end BGW.RandomMaps

end
