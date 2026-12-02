/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxGlueBase
import BGW.RandomMaps.ScoopAuxEuler
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueCounting
import all BGW.RandomMaps.ScoopAuxGlueCut
import all BGW.RandomMaps.ScoopAuxGlueEuler
import all BGW.RandomMaps.ScoopAuxGlueOrbitCounting
import all BGW.RandomMaps.ScoopAuxGlueVertex
import all BGW.RandomMaps.ScoopAuxSplitEulerSplit
import all BGW.RandomMaps.ScoopAuxSplitIso
import all BGW.RandomMaps.ScoopAuxSplitTreeFacts
import all BGW.RandomMaps.ScoopAuxSplitWalk

/-!
# Rotation system of the glued map

The glued permutations form a connected planar rotation system with the expected Euler
characteristic.
-/

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps.ScoopData

variable (D : ScoopData)

private def glueEdgePerm : Equiv.Perm D.GlueDart :=
  Equiv.sigmaCongrRight fun b => (D.fillingRep b).rotation.edge

private theorem finite_glueDart : Finite D.GlueDart := by
  let _ : Finite (BlackVertex D.1.1) :=
    Finite.of_injective (fun b : BlackVertex D.1.1 => b.1) Subtype.val_injective
  infer_instance

private theorem natCard_glueDart : Nat.card D.GlueDart = 2 * D.glueEdges := by
  let _ : Finite (BlackVertex D.1.1) :=
    Finite.of_injective (fun b : BlackVertex D.1.1 => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex D.1.1)
  rw [Nat.card_sigma, glueEdges, finsum_eq_sum_of_fintype]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Finset.mul_sum]

private def glueEquiv : D.GlueDart ≃ Fin (2 * D.glueEdges) :=
  haveI := D.finite_glueDart
  (Finite.equivFin _).trans (finCongr D.natCard_glueDart)

private def glueEdge : Equiv.Perm (Fin (2 * D.glueEdges)) := D.glueEquiv.permCongr D.glueEdgePerm

private def glueVertex : Equiv.Perm (Fin (2 * D.glueEdges)) :=
  D.glueEquiv.permCongr (D.glueEdgePerm.trans D.glueFacePerm)

private theorem glueEdge_involutive (d) : D.glueEdge (D.glueEdge d) = d := by
  apply D.glueEquiv.symm.injective
  simp only [glueEdge, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  obtain ⟨b, x⟩ := D.glueEquiv.symm d
  change (⟨b, (D.fillingRep b).rotation.edge
    ((D.fillingRep b).rotation.edge x)⟩ : D.GlueDart) = ⟨b, x⟩
  rw [(D.fillingRep b).rotation.edge_involutive x]

private theorem glueEdge_fixedPointFree (d) : D.glueEdge d ≠ d := by
  intro h
  have hs := congrArg D.glueEquiv.symm h
  simp only [glueEdge, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hs
  simp only [glueEdgePerm, Equiv.sigmaCongrRight_apply] at hs
  have hx : (D.fillingRep (D.glueEquiv.symm d).1).rotation.edge
      (D.glueEquiv.symm d).2 = (D.glueEquiv.symm d).2 :=
    eq_of_heq (Sigma.ext_iff.mp hs).2
  exact (D.fillingRep (D.glueEquiv.symm d).1).rotation.edge_fixedPointFree _ hx

private inductive EdgeFaceGenerator where
  | edge | edgeSymm | face | faceSymm

private def localGenerator {m : ℕ} (S : RawBoundaryMap m) (w : EdgeFaceGenerator) :
    Equiv.Perm (Fin (2 * m)) :=
  match w with
  | .edge => S.rotation.edge
  | .edgeSymm => S.rotation.edge.symm
  | .face => S.rotation.facePerm
  | .faceSymm => S.rotation.facePerm.symm

private def globalGenerator (w : EdgeFaceGenerator) : Equiv.Perm D.GlueDart :=
  match w with
  | .edge => D.glueEdgePerm
  | .edgeSymm => D.glueEdgePerm.symm
  | .face => D.glueFacePerm
  | .faceSymm => D.glueFacePerm.symm

private def inverseGenerator : EdgeFaceGenerator → EdgeFaceGenerator
  | .edge => .edgeSymm
  | .edgeSymm => .edge
  | .face => .faceSymm
  | .faceSymm => .face

private theorem glueEdgePerm_symm : D.glueEdgePerm.symm = D.glueEdgePerm := by
  have hinv (x : D.GlueDart) : D.glueEdgePerm (D.glueEdgePerm x) = x := by
    obtain ⟨b, d⟩ := x
    change (⟨b, (D.fillingRep b).rotation.edge
      ((D.fillingRep b).rotation.edge d)⟩ : D.GlueDart) = ⟨b, d⟩
    rw [(D.fillingRep b).rotation.edge_involutive d]
  apply Equiv.ext
  intro x
  rw [Equiv.symm_apply_eq]
  exact (hinv x).symm

private def expandLocalWord {m : ℕ} (S : RawBoundaryMap m)
    (g : Equiv.Perm (Fin (2 * m))) : List EdgeFaceGenerator :=
  if g = S.rotation.edge then [.edge]
  else if g = S.rotation.edge.symm then [.edgeSymm]
  else if g = S.rotation.vertex then [.edge, .face]
  else [.faceSymm, .edgeSymm]

/-- Expand a filling word into edge and face generators. The hypothesis `_hg` restricts the
input to allowed generators, for which `foldl_expandFillingWord` proves correctness. -/
@[nolint unusedArguments]
private def expandFillingWord {m : ℕ} (S : RawBoundaryMap m)
    (gs : List (Equiv.Perm (Fin (2 * m))))
    (_hg : ∀ g ∈ gs, g = S.rotation.edge ∨ g = S.rotation.edge.symm ∨
      g = S.rotation.vertex ∨ g = S.rotation.vertex.symm) : List EdgeFaceGenerator :=
  (gs.map (expandLocalWord S)).flatten

private theorem filling_vertex_eq_edge_face {m : ℕ} (S : RawBoundaryMap m) :
    S.rotation.vertex = S.rotation.edge.trans S.rotation.facePerm := by
  ext d
  simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, S.rotation.edge_involutive]

private theorem expandLocalWord_head {m : ℕ} (S : RawBoundaryMap m)
    (g : Equiv.Perm (Fin (2 * m)))
    (hg : g = S.rotation.edge ∨ g = S.rotation.edge.symm ∨
      g = S.rotation.vertex ∨ g = S.rotation.vertex.symm) (d : Fin (2 * m)) :
    (expandLocalWord S g).foldl (fun x q => localGenerator S q x) d = g d := by
  obtain rfl | rfl | rfl | rfl := hg
  · simp [expandLocalWord, localGenerator]
  · by_cases h : S.rotation.edge.symm = S.rotation.edge <;>
      simp [expandLocalWord, h, localGenerator]
  · by_cases he : S.rotation.vertex = S.rotation.edge
    · simp [expandLocalWord, he, localGenerator]
    · by_cases hev : S.rotation.vertex = S.rotation.edge.symm
      · by_cases hs : S.rotation.edge.symm = S.rotation.edge <;>
          simp [expandLocalWord, hev, hs, localGenerator]
      · simp only [expandLocalWord, he, hev, ↓reduceIte, List.foldl_cons,
          List.foldl_nil, localGenerator]
        exact congrArg (fun p : Equiv.Perm (Fin (2 * m)) => p d)
          (filling_vertex_eq_edge_face S) |>.symm
  · by_cases he : S.rotation.vertex.symm = S.rotation.edge
    · simp [expandLocalWord, he, localGenerator]
    · by_cases hev : S.rotation.vertex.symm = S.rotation.edge.symm
      · by_cases hs : S.rotation.edge.symm = S.rotation.edge <;>
          simp [expandLocalWord, hev, hs, localGenerator]
      · by_cases hv : S.rotation.vertex.symm = S.rotation.vertex
        · have hw : expandLocalWord S S.rotation.vertex.symm = [.edge, .face] := by
            simp only [expandLocalWord, ite_eq_right he, ite_eq_right hev, ite_eq_left hv]
          rw [hw]
          simp only [List.foldl_cons, List.foldl_nil, localGenerator]
          calc
            S.rotation.facePerm (S.rotation.edge d) = S.rotation.vertex d :=
              congrArg (fun p : Equiv.Perm (Fin (2 * m)) => p d)
                (filling_vertex_eq_edge_face S) |>.symm
            _ = S.rotation.vertex.symm d :=
              congrArg (fun p : Equiv.Perm (Fin (2 * m)) => p d) hv.symm
        · have hw : expandLocalWord S S.rotation.vertex.symm =
              [.faceSymm, .edgeSymm] := by
            simp only [expandLocalWord, ite_eq_right he, ite_eq_right hev, ite_eq_right hv]
          rw [hw]
          simp only [List.foldl_cons, List.foldl_nil, localGenerator]
          have h : S.rotation.vertex.symm =
              S.rotation.facePerm.symm.trans S.rotation.edge.symm := by
            rw [filling_vertex_eq_edge_face, Equiv.symm_trans]
          exact congrArg (fun p : Equiv.Perm (Fin (2 * m)) => p d) h |>.symm


private theorem foldl_expandFillingWord {m : ℕ} (S : RawBoundaryMap m)
    (gs : List (Equiv.Perm (Fin (2 * m))))
    (hg : ∀ g ∈ gs, g = S.rotation.edge ∨ g = S.rotation.edge.symm ∨
      g = S.rotation.vertex ∨ g = S.rotation.vertex.symm) (d : Fin (2 * m)) :
    (expandFillingWord S gs hg).foldl (fun x g => localGenerator S g x) d =
      gs.foldl (fun x g => g x) d := by
  induction gs generalizing d with
  | nil => simp [expandFillingWord]
  | cons g gs ih =>
    simp only [expandFillingWord, List.map_cons, List.flatten_cons, List.foldl_append,
      List.foldl_cons]
    rw [← ih (fun x hx => hg x (List.mem_cons_of_mem g hx)),
      expandLocalWord_head S g (hg g (List.mem_cons_self ..)) d]
    rfl

private theorem edge_symm_of_involutive {X : Type*} (p : Equiv.Perm X)
    (hi : ∀ x, p (p x) = x) : p.symm = p := by
  apply Equiv.ext
  intro x
  rw [Equiv.symm_apply_eq]
  exact (hi x).symm

private theorem globalGenerator_apply (w : EdgeFaceGenerator) (b : BlackVertex D.1.1)
    (d : Fin (2 * (D.2 b).1.1)) (hd : ¬ (D.fillingRep b).IsExternal d) :
    D.globalGenerator w ⟨b, d⟩ = ⟨b, localGenerator (D.fillingRep b) w d⟩ := by
  cases w
  · simp [globalGenerator, localGenerator, glueEdgePerm]
  · change D.glueEdgePerm.symm ⟨b, d⟩ = _
    rw [D.glueEdgePerm_symm]
    simp only [localGenerator, glueEdgePerm, Equiv.sigmaCongrRight_apply]
    congr 1
    exact congrArg (fun p : Equiv.Perm (Fin (2 * (D.2 b).1.1)) => p d)
      (edge_symm_of_involutive (D.fillingRep b).rotation.edge
        (D.fillingRep b).rotation.edge_involutive).symm
  · change D.glueFacePerm ⟨b, d⟩ = _
    change D.glueFaceFun ⟨b, d⟩ = _
    rw [glueFaceFun, glueFaceAux, ite_eq_right hd]
    rfl
  · simp only [localGenerator]
    have hd' : ¬ (D.fillingRep b).IsExternal
        ((D.fillingRep b).rotation.facePerm.symm d) := by
      rw [← (D.fillingRep b).isExternal_facePerm_iff]
      simpa only [Equiv.apply_symm_apply] using hd
    change D.glueFacePerm.symm ⟨b, d⟩ = _
    rw [Equiv.symm_apply_eq]
    change (⟨b, d⟩ : D.GlueDart) = D.glueFacePerm
      ⟨b, (D.fillingRep b).rotation.facePerm.symm d⟩
    rw [show D.glueFacePerm ⟨b, (D.fillingRep b).rotation.facePerm.symm d⟩ =
      D.glueFaceFun ⟨b, (D.fillingRep b).rotation.facePerm.symm d⟩ from rfl]
    rw [glueFaceFun, glueFaceAux, ite_eq_right hd', Equiv.apply_symm_apply]

/-- Follow a local edge/face path only as far as its first external dart. -/
private theorem exists_lifted_path_to_external (b : BlackVertex D.1.1)
    (gs : List EdgeFaceGenerator) (d : Fin (2 * (D.2 b).1.1))
    (he : (D.fillingRep b).IsExternal
      (gs.foldl (fun x g => localGenerator (D.fillingRep b) g x) d)) :
    ∃ ws : List EdgeFaceGenerator, ∃ x, (D.fillingRep b).IsExternal x ∧
      ws.foldl (fun z w => D.globalGenerator w z) ⟨b, d⟩ = ⟨b, x⟩ := by
  induction gs generalizing d with
  | nil => exact ⟨[], d, he, rfl⟩
  | cons g gs ih =>
    by_cases hd : (D.fillingRep b).IsExternal d
    · exact ⟨[], d, hd, rfl⟩
    · by_cases hgdext : (D.fillingRep b).IsExternal (localGenerator (D.fillingRep b) g d)
      · exact ⟨[g], _, hgdext, D.globalGenerator_apply g b d hd⟩
      · obtain ⟨ws, x, hx, hfold⟩ := ih (localGenerator (D.fillingRep b) g d) he
        refine ⟨g :: ws, x, hx, ?_⟩
        rw [List.foldl_cons, D.globalGenerator_apply g b d hd]
        exact hfold

/-- The representative of contour visit `i` in the glued external face. -/
private def contourDart (i : ℕ) : D.GlueDart :=
  ⟨D.stepBlack i, ((D.fillingRep (D.stepBlack i)).externalWalk (D.stepVisit i)).1⟩

private theorem glueFacePerm_contourDart (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.glueFacePerm (D.contourDart i) = D.contourDart ((i + 1) % (D.1.1.size - 1)) := by
  have hj : D.stepVisit i < childCount D.1.1 (D.stepBlack i).1.1 + 1 := by
    rw [← D.fillingRep_perimeter]
    exact D.stepVisit_lt_perimeter i hi
  have hb : D.stepAddress i = (D.stepBlack i).1.1 :=
    (congrArg (fun v : BlackVertex D.1.1 => v.1.1)
      (D.stepBlack_eq_stepAddress i hi)).symm
  have hv : D.visitStep (D.stepBlack i) (D.stepVisit i) = i :=
    D.visitStep_eq_of_valid _ _ i hi hb rfl
  unfold contourDart
  rw [show D.glueFacePerm ⟨D.stepBlack i,
      ((D.fillingRep (D.stepBlack i)).externalWalk (D.stepVisit i)).1⟩ =
      D.glueFaceFun _ from rfl]
  rw [glueFaceFun, D.glueFaceAux_externalWalk _ _ _ _ hj, hv]

private theorem glueFacePerm_pow_contourDart (i : ℕ) (hi : i < D.1.1.size - 1) :
    (D.glueFacePerm ^ i) (D.contourDart 0) = D.contourDart i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < D.1.1.size - 1 := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih hi', D.glueFacePerm_contourDart i hi',
      Nat.mod_eq_of_lt hi]

/-- Paths using exactly the generators of the glued edge and face permutations. -/
private def GluePath (d e : D.GlueDart) : Prop :=
  ∃ ws : List EdgeFaceGenerator, ws.foldl (fun x w => D.globalGenerator w x) d = e

private theorem gluePath_refl (d : D.GlueDart) : GluePath D d d := ⟨[], rfl⟩

private theorem gluePath_trans {d e f : D.GlueDart} (hd : GluePath D d e)
    (he : GluePath D e f) : GluePath D d f := by
  obtain ⟨ws, hw⟩ := hd
  obtain ⟨vs, hv⟩ := he
  exact ⟨ws ++ vs, by rw [List.foldl_append, hw]; exact hv⟩

private theorem gluePath_symm {d e : D.GlueDart} (h : GluePath D d e) : GluePath D e d := by
  obtain ⟨ws, hw⟩ := h
  refine ⟨ws.reverse.map inverseGenerator, ?_⟩
  have hinv (x : D.GlueDart) : D.glueEdgePerm (D.glueEdgePerm x) = x := by
    obtain ⟨b, d⟩ := x
    change (⟨b, (D.fillingRep b).rotation.edge
      ((D.fillingRep b).rotation.edge d)⟩ : D.GlueDart) = ⟨b, d⟩
    rw [(D.fillingRep b).rotation.edge_involutive d]
  induction ws generalizing d with
  | nil => cases hw; rfl
  | cons w ws ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (d := D.globalGenerator w d) hw]
    cases w <;>
      simp only [inverseGenerator, globalGenerator]
    · exact Equiv.symm_apply_apply _ _
    · rw [D.glueEdgePerm_symm]
      exact hinv d
    · exact Equiv.symm_apply_apply _ _
    · exact Equiv.apply_symm_apply _ _

private theorem gluePath_to_external (d : D.GlueDart) :
    ∃ x, (D.fillingRep d.1).IsExternal x ∧ GluePath D d ⟨d.1, x⟩ := by
  let S := D.fillingRep d.1
  obtain ⟨gs, hgs, hfold⟩ := S.rotation.connected d.2 (S.rotation.edge S.rootDart)
  have he : S.IsExternal
      ((expandFillingWord S gs hgs).foldl (fun x g => localGenerator S g x) d.2) := by
    rw [foldl_expandFillingWord S gs hgs, hfold]
    exact Equiv.Perm.SameCycle.refl _ _
  obtain ⟨ws, x, hx, hfold⟩ := D.exists_lifted_path_to_external d.1 _ d.2 he
  exact ⟨x, hx, ⟨ws, hfold⟩⟩

private theorem foldl_replicate_perm {X : Type*} (p : Equiv.Perm X) (n : ℕ) (x : X) :
    (List.replicate n p).foldl (fun z q => q z) x = (p ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, pow_succ, Equiv.Perm.mul_apply]

private theorem gluePath_contourDart_to_zero (i : ℕ) (hi : i < D.1.1.size - 1) :
    GluePath D (D.contourDart i) (D.contourDart 0) := by
  have hrep (x : D.GlueDart) (n : ℕ) :
      (List.replicate n .face).foldl (fun z w => D.globalGenerator w z) x =
        (D.glueFacePerm ^ n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      change (D.glueFacePerm ^ n) (D.glueFacePerm x) = (D.glueFacePerm ^ (n + 1)) x
      rw [pow_succ, Equiv.Perm.mul_apply]
  have hzero : GluePath D (D.contourDart 0) (D.contourDart i) :=
    ⟨List.replicate i .face, (hrep _ i).trans (D.glueFacePerm_pow_contourDart i hi)⟩
  exact gluePath_symm D hzero

private theorem gluePath_to_contourZero (d : D.GlueDart) : GluePath D d (D.contourDart 0) := by
  rcases d with ⟨b, d⟩
  obtain ⟨x, hx, hd⟩ := D.gluePath_to_external ⟨b, d⟩
  have hj := walkIndex_spec (D.fillingRep b) x hx
  have hp : walkIndex (D.fillingRep b) x < childCount D.1.1 b.1.1 + 1 :=
    lt_of_lt_of_eq hj.1 (D.fillingRep_perimeter b)
  obtain ⟨hi, hb, hv⟩ := D.visitStep_valid b _ hp
  have hbi : D.stepBlack (D.visitStep b (walkIndex (D.fillingRep b) x)) = b := by
    rw [D.stepBlack_eq_stepAddress _ hi]
    apply Subtype.ext
    apply Subtype.ext
    exact hb
  have heq : D.contourDart (D.visitStep b (walkIndex (D.fillingRep b) x)) = ⟨b, x⟩ := by
    apply Sigma.ext hbi
    unfold contourDart
    rw [hbi, hv, hj.2]
  rw [← heq] at hd
  exact gluePath_trans D hd (D.gluePath_contourDart_to_zero _ hi)

private def rotationWord : EdgeFaceGenerator → List EdgeFaceGenerator
  | .edge => [.edge]
  | .edgeSymm => [.edge]
  | .face => [.edgeSymm, .face]
  | .faceSymm => [.faceSymm, .edge]

private def rotationGenerator (w : EdgeFaceGenerator) : Equiv.Perm D.GlueDart :=
  match w with
  | .edge => D.glueEdgePerm
  | .edgeSymm => D.glueEdgePerm.symm
  | .face => D.glueEdgePerm.trans D.glueFacePerm
  | .faceSymm => (D.glueEdgePerm.trans D.glueFacePerm).symm

private theorem glueFace_eq_edgeSymm_vertex :
    D.glueFacePerm = D.glueEdgePerm.symm.trans
      (D.glueEdgePerm.trans D.glueFacePerm) := by
  apply Equiv.ext
  intro d
  simp only [Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]

private theorem glueFaceSymm_eq_vertexSymm_edge :
    D.glueFacePerm.symm = (D.glueEdgePerm.trans D.glueFacePerm).symm.trans
      D.glueEdgePerm := by
  calc
    D.glueFacePerm.symm = (D.glueEdgePerm.symm.trans
        (D.glueEdgePerm.trans D.glueFacePerm)).symm :=
      congrArg Equiv.symm D.glueFace_eq_edgeSymm_vertex
    _ = (D.glueEdgePerm.trans D.glueFacePerm).symm.trans D.glueEdgePerm := by
      rw [Equiv.symm_trans, Equiv.symm_symm]

private theorem rotationWord_head (w : EdgeFaceGenerator) (d : D.GlueDart) :
    (rotationWord w).foldl (fun x q => D.rotationGenerator q x) d =
      D.globalGenerator w d := by
  cases w <;>
    simp only [rotationWord, List.foldl_cons, List.foldl_nil, rotationGenerator, globalGenerator]
  · rw [D.glueEdgePerm_symm]
  · exact congrArg (fun p : Equiv.Perm D.GlueDart => p d)
      D.glueFace_eq_edgeSymm_vertex |>.symm
  · exact congrArg (fun p : Equiv.Perm D.GlueDart => p d)
      D.glueFaceSymm_eq_vertexSymm_edge |>.symm

private theorem foldl_rotationWord (ws : List EdgeFaceGenerator) (d : D.GlueDart) :
    (ws.flatMap rotationWord).foldl (fun x w => D.rotationGenerator w x) d =
      ws.foldl (fun x w => D.globalGenerator w x) d := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    rw [← ih, D.rotationWord_head w d]

private theorem rotationGenerator_mem (w : EdgeFaceGenerator) :
    D.rotationGenerator w = D.glueEdgePerm ∨ D.rotationGenerator w = D.glueEdgePerm.symm ∨
      D.rotationGenerator w = D.glueEdgePerm.trans D.glueFacePerm ∨
      D.rotationGenerator w = (D.glueEdgePerm.trans D.glueFacePerm).symm := by
  cases w <;> simp [rotationGenerator]

private theorem foldl_map_apply {X Y : Type*} (f : X → Equiv.Perm Y)
    (ws : List X) (y : Y) :
    (ws.map f).foldl (fun z q => q z) y = ws.foldl (fun z q => f q z) y := by
  induction ws generalizing y with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (f w y)

private theorem rotationConnected_edgeVertex :
    RotationConnected D.glueEdgePerm (D.glueEdgePerm.trans D.glueFacePerm) := by
  intro d e
  obtain ⟨ws, h⟩ := gluePath_trans D (D.gluePath_to_contourZero d)
    (gluePath_symm D (D.gluePath_to_contourZero e))
  refine ⟨ws.flatMap (fun w => (rotationWord w).map D.rotationGenerator), ?_, ?_⟩
  · intro q hq
    obtain ⟨w, hw, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
    exact rotationGenerator_mem D g
  · rw [← List.map_flatMap]
    exact (foldl_map_apply D.rotationGenerator _ _).trans ((D.foldl_rotationWord ws d).trans h)

private theorem rotationConnected_permCongr {X Y : Type*} (e : X ≃ Y)
    (a v : Equiv.Perm X) (h : RotationConnected a v) :
    RotationConnected (e.permCongr a) (e.permCongr v) := by
  intro x y
  obtain ⟨gs, hgs, hfold⟩ := h (e.symm x) (e.symm y)
  refine ⟨gs.map e.permCongr, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain rfl | rfl | rfl | rfl := hgs g' hg'
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ?_)
      ext z
      apply (e.permCongr a).injective
      simp [Equiv.permCongr_apply]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr ?_))
      ext z
      apply (e.permCongr v).injective
      simp [Equiv.permCongr_apply]
  · induction gs generalizing x with
    | nil => simpa using hfold
    | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, Equiv.permCongr_apply]
      rw [List.foldl_cons] at hfold
      apply ih (e (g (e.symm x))) (fun z hz => hgs z (List.mem_cons_of_mem g hz))
      simpa only [Equiv.symm_apply_apply] using hfold

private theorem glue_connected_proof : RotationConnected D.glueEdge D.glueVertex := by
  simpa only [glueEdge, glueVertex] using
    rotationConnected_permCongr D.glueEquiv D.glueEdgePerm
      (D.glueEdgePerm.trans D.glueFacePerm) D.rotationConnected_edgeVertex

private theorem glue_connected : RotationConnected D.glueEdge D.glueVertex := by
  exact D.glue_connected_proof

private theorem glue_genus_and_vertex_count :
    (Nat.card (OrbitClass D.glueVertex) +
      Nat.card (OrbitClass (D.glueEdge.trans D.glueVertex)) = D.glueEdges + 2) ∧
    Nat.card (OrbitClass D.glueVertex) =
      (∑ᶠ b, (D.fillingRep b).innerVertexCount) + Nat.card (WhiteVertex D.1.1) := by
  classical
  have hupper := card_orbitClass_add_card_orbitClass_le_fin D.glueEdge D.glueVertex
    D.glueEdge_involutive D.glueEdge_fixedPointFree D.glue_connected
  let _ : Finite D.GlueDart := D.finite_glueDart
  let _ : Finite (BlackVertex D.1.1) :=
    Finite.of_injective (fun b : BlackVertex D.1.1 => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex D.1.1)
  have hfaceLocal := D.glueFace_card_of_external_transitive
      ⟨D.contourDart 0, ((D.fillingRep _).externalWalk _).2⟩ (by
    rintro ⟨⟨b, x⟩, hx⟩
    have hj := walkIndex_spec (D.fillingRep b) x hx
    have hp := hj.1
    rw [D.fillingRep_perimeter] at hp
    obtain ⟨hi, hb, hv⟩ := D.visitStep_valid b _ hp
    have hbi : D.stepBlack (D.visitStep b (walkIndex (D.fillingRep b) x)) = b := by
      rw [D.stepBlack_eq_stepAddress _ hi]
      apply Subtype.ext
      apply Subtype.ext
      exact hb
    have heq : D.contourDart (D.visitStep b (walkIndex (D.fillingRep b) x)) = ⟨b, x⟩ := by
      apply Sigma.ext hbi
      unfold contourDart
      rw [hbi, hv, hj.2]
    exact ⟨_, by rw [zpow_natCast, D.glueFacePerm_pow_contourDart _ hi, heq]⟩)
  have hconj : ∀ d, D.glueEquiv (D.glueFacePerm d) =
      (D.glueEdge.trans D.glueVertex) (D.glueEquiv d) := by
    intro d
    simp only [glueEdge, glueVertex, Equiv.trans_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    have he := congrArg (fun e : Equiv.Perm D.GlueDart => e (D.glueEdgePerm d))
      D.glueEdgePerm_symm
    rw [← he, Equiv.symm_apply_apply]
  rw [Nat.card_congr (orbitEquivOf D.glueEquiv hconj)] at hfaceLocal
  let I (b : BlackVertex D.1.1) := (D.fillingRep b).innerVertexCount
  let F (b : BlackVertex D.1.1) := Nat.card (OrbitClass (D.fillingRep b).rotation.facePerm)
  let P (b : BlackVertex D.1.1) := childCount D.1.1 b.1.1 + 1
  have hlocal (b : BlackVertex D.1.1) : I b + P b + F b = (D.2 b).1.1 + 2 := by
    have h := (D.fillingRep b).rotation.genus_zero
    change Nat.card (OrbitClass (D.fillingRep b).rotation.vertex) + F b = _ at h
    rw [(D.fillingRep b).natCard_vertex_eq_inner_add_exterior] at h
    have hs := D.fillingRep_simple b
    change Nat.card (D.fillingRep b).ExteriorVertex = (D.fillingRep b).perimeter at hs
    rw [hs, D.fillingRep_perimeter] at h
    exact h
  have hsum : (∑ b : BlackVertex D.1.1, (I b + P b + F b)) =
      ∑ b : BlackVertex D.1.1, ((D.2 b).1.1 + 2) :=
    Finset.sum_congr rfl (fun b _ => hlocal b)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← finsum_eq_sum_of_fintype, ← Nat.card_eq_fintype_card] at hsum
  change (∑ᶠ b, I b) + (∑ᶠ b, P b) + (∑ᶠ b, F b) =
    D.glueEdges + Nat.card (BlackVertex D.1.1) * 2 at hsum
  have hper : (∑ᶠ b, P b) = D.1.1.size - 1 :=
    finsum_one_add_childCount_blackVertex_aux _
  let _ : Finite (WhiteVertex D.1.1) :=
    Finite.of_injective (fun w : WhiteVertex D.1.1 => w.1) Subtype.val_injective
  have hwhite := Nat.card_congr (whiteBlackEquiv D.1.1)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := D.1.1.Vertex),
    BGW.ContinuumTrees.FiniteTree.card_vertex] at hwhite
  have hsize := D.1.2
  suffices hv : (∑ᶠ b, I b) + Nat.card (WhiteVertex D.1.1) ≤
      Nat.card (OrbitClass D.glueVertex) by
    change Nat.card (OrbitClass (D.glueEdge.trans D.glueVertex)) +
      Nat.card (BlackVertex D.1.1) = (∑ᶠ b, F b) + 1 at hfaceLocal
    constructor
    · omega
    · change Nat.card (OrbitClass D.glueVertex) = (∑ᶠ b, I b) + _
      omega
  have hconj : ∀ d, D.glueEquiv ((D.glueEdgePerm.trans D.glueFacePerm) d) =
      D.glueVertex (D.glueEquiv d) := by
    intro d
    simp [glueVertex, Equiv.permCongr_apply]
  rw [← Nat.card_congr (orbitEquivOf D.glueEquiv hconj)]
  exact D.joinedVertex_card_lower

private theorem glue_genus_zero :
    Nat.card (OrbitClass D.glueVertex) +
      Nat.card (OrbitClass (D.glueEdge.trans D.glueVertex)) = D.glueEdges + 2 := by
  exact D.glue_genus_and_vertex_count.1

/-- The raw glued map, rooted at the root of the filling at the first child of the root. -/
private def rawGlue : RawBoundaryMap D.glueEdges where
  rotation :=
    { edge := D.glueEdge
      vertex := D.glueVertex
      edge_involutive := D.glueEdge_involutive
      edge_fixedPointFree := D.glueEdge_fixedPointFree
      connected := D.glue_connected
      genus_zero := D.glue_genus_zero }
  rootDart := D.glueEquiv ⟨D.firstBlack, (D.fillingRep D.firstBlack).rootDart⟩

private theorem rawGlue_edge (x : D.GlueDart) :
    D.rawGlue.rotation.edge (D.glueEquiv x) =
      D.glueEquiv ⟨x.1, (D.fillingRep x.1).rotation.edge x.2⟩ := by
  simp [rawGlue, glueEdge, Equiv.permCongr_apply, glueEdgePerm]

private theorem rawGlue_face (x : D.GlueDart) :
    D.rawGlue.rotation.facePerm (D.glueEquiv x) = D.glueEquiv (D.glueFacePerm x) := by
  change (D.glueEdge.trans D.glueVertex) (D.glueEquiv x) = _
  simp only [glueEdge, glueVertex, Equiv.trans_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  have he := congrArg (fun e : Equiv.Perm D.GlueDart => e (D.glueEdgePerm x))
    D.glueEdgePerm_symm
  rw [← he, Equiv.symm_apply_apply]

private theorem stepAddress_zero : D.stepAddress 0 = [0] := by
  obtain ⟨s, hs⟩ := D.isVertex_zero
  cases ht : D.1.1 with
  | node ts =>
    cases ts with
    | nil => simp [ht] at hs
    | cons a ts =>
      have hh := head?_vertexContour a
      obtain ⟨tail, ht'⟩ := List.head?_eq_some_iff.mp hh
      rw [stepAddress, ht, RawBoundaryMap.prependChild_contour, ht']
      rfl

private theorem contourDart_zero :
    D.contourDart 0 =
      ⟨D.firstBlack, (D.fillingRep D.firstBlack).rotation.edge
        (D.fillingRep D.firstBlack).rootDart⟩ := by
  have hi : 0 < D.1.1.size - 1 := by have := D.1.2; omega
  have hb : D.stepBlack 0 = D.firstBlack := by
    apply Subtype.ext
    apply Subtype.ext
    rw [D.stepBlack_eq_stepAddress 0 hi]
    exact D.stepAddress_zero
  have hv : D.stepVisit 0 = 0 := by
    have hh := head?_vertexContour D.1.1
    obtain ⟨tail, ht⟩ := List.head?_eq_some_iff.mp hh
    simp [stepVisit, D.stepAddress_zero, ht]
  rw [contourDart, hb, hv, RawBoundaryMap.externalWalk_apply, pow_zero,
    Equiv.Perm.one_apply]

private theorem rawGlue_externalWalk (i : ℕ) (hi : i < D.1.1.size - 1) :
    (D.rawGlue.externalWalk i).1 = D.glueEquiv (D.contourDart i) := by
  rw [RawBoundaryMap.externalWalk_apply]
  change (D.rawGlue.rotation.facePerm ^ i)
    (D.rawGlue.rotation.edge (D.glueEquiv ⟨D.firstBlack,
      (D.fillingRep D.firstBlack).rootDart⟩)) = _
  rw [D.rawGlue_edge, ← D.contourDart_zero]
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < D.1.1.size - 1 := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih hi', D.rawGlue_face,
      D.glueFacePerm_contourDart i hi', Nat.mod_eq_of_lt hi]

private theorem sameCycle_glueEquiv_symm {p : Equiv.Perm D.GlueDart}
    {q : Equiv.Perm (Fin (2 * D.glueEdges))}
    (h : ∀ x, q (D.glueEquiv x) = D.glueEquiv (p x)) {x y : D.GlueDart}
    (hxy : q.SameCycle (D.glueEquiv x) (D.glueEquiv y)) : p.SameCycle x y := by
  have hback (z) : D.glueEquiv.symm (q z) = p (D.glueEquiv.symm z) := by
    apply D.glueEquiv.injective
    simpa only [Equiv.apply_symm_apply] using h (D.glueEquiv.symm z)
  simpa only [Equiv.symm_apply_apply] using orbitMap_sameCycle D.glueEquiv.symm hback hxy

private theorem rawGlue_isExternal_glueEquiv (x : D.GlueDart) :
    D.rawGlue.IsExternal (D.glueEquiv x) ↔ D.IsGlueExternal x := by
  let _ : Finite D.GlueDart := D.finite_glueDart
  have hroot : D.rawGlue.rotation.edge D.rawGlue.rootDart = D.glueEquiv (D.contourDart 0) := by
    rw [rawGlue, D.contourDart_zero]
    exact D.rawGlue_edge _
  constructor
  · intro h
    have he : D.rawGlue.rotation.facePerm.SameCycle (D.glueEquiv (D.contourDart 0))
        (D.glueEquiv x) := by
      rw [← hroot]
      exact h
    have ho : orbit D.glueFacePerm (D.contourDart 0) = orbit D.glueFacePerm x :=
      Quotient.sound (D.sameCycle_glueEquiv_symm D.rawGlue_face he)
    exact (orbit_predicate_iff _ D.glueFace_preserves_external ho).mp
      ((D.fillingRep _).externalWalk _).2
  · rintro hx
    obtain ⟨b, x⟩ := x
    have hj := walkIndex_spec (D.fillingRep b) x hx
    have hp := hj.1
    rw [D.fillingRep_perimeter] at hp
    obtain ⟨hi, hb, hv⟩ := D.visitStep_valid b _ hp
    let i := D.visitStep b (walkIndex (D.fillingRep b) x)
    have hbi : D.stepBlack i = b := by
      apply Subtype.ext
      apply Subtype.ext
      rw [D.stepBlack_eq_stepAddress i hi]
      exact hb
    have heq : D.contourDart i = ⟨b, x⟩ := by
      unfold contourDart
      rw [hbi, hv, hj.2]
    rw [← heq, ← D.rawGlue_externalWalk i hi]
    exact (D.rawGlue.externalWalk i).2

private theorem rawGlue_scoopVertex_glueEquiv (x : D.GlueDart) :
    D.rawGlue.scoopVertexPerm (D.glueEquiv x) =
      D.glueEquiv ⟨x.1, (D.fillingRep x.1).rotation.vertex x.2⟩ := by
  let p₀ : Equiv.Perm D.GlueDart := Equiv.sigmaCongrRight fun b =>
    (D.fillingRep b).rotation.vertex
  let p := D.glueEquiv.permCongr p₀
  have hp (d : D.GlueDart) : p (D.glueEquiv d) = D.glueEquiv (p₀ d) := by
    simp [p, Equiv.permCongr_apply]
  have hσ (d : D.GlueDart) :
      D.rawGlue.rotation.vertex (D.glueEquiv d) =
        D.glueEquiv (D.glueFacePerm (D.glueEdgePerm d)) := by
    simp [rawGlue, glueVertex, Equiv.permCongr_apply]
  have hs : D.rawGlue.scoopVertexPerm = p := by
    apply D.rawGlue.scoopVertexPerm_eq_of_single_external
    · intro z
      obtain ⟨⟨b, y⟩, rfl⟩ := D.glueEquiv.surjective z
      rw [hp, hσ, D.rawGlue_isExternal_glueEquiv, D.rawGlue_isExternal_glueEquiv,
        D.glueFace_preserves_external]
      change (D.fillingRep b).IsExternal ((D.fillingRep b).rotation.vertex y) ↔
        (D.fillingRep b).IsExternal ((D.fillingRep b).rotation.edge y)
      simpa [PlanarRotationSystem.facePerm,
        (D.fillingRep b).rotation.edge_involutive] using
        (D.fillingRep b).isExternal_facePerm_iff ((D.fillingRep b).rotation.edge y)
    · intro z
      obtain ⟨⟨b, y⟩, rfl⟩ := D.glueEquiv.surjective z
      rw [hp, hσ, D.rawGlue_isExternal_glueEquiv]
      intro hy
      apply congrArg D.glueEquiv
      have hlocal : ¬ (D.fillingRep b).IsExternal ((D.fillingRep b).rotation.edge y) :=
        mt ((D.fillingRep b).isExternal_facePerm_iff _).mpr (by
          simpa [p₀, PlanarRotationSystem.facePerm, (D.fillingRep b).rotation.edge_involutive]
            using hy)
      change D.glueFaceFun ⟨b, (D.fillingRep b).rotation.edge y⟩ = _
      rw [glueFaceFun, glueFaceAux, ite_eq_right hlocal]
      simp [p₀, PlanarRotationSystem.facePerm, (D.fillingRep b).rotation.edge_involutive]
    · intro z w hz hw hzw
      obtain ⟨⟨b, y⟩, rfl⟩ := D.glueEquiv.surjective z
      obtain ⟨⟨b', y'⟩, rfl⟩ := D.glueEquiv.surjective w
      have ho : orbit p₀ ⟨b, y⟩ = orbit p₀ ⟨b', y'⟩ :=
        Quotient.sound (D.sameCycle_glueEquiv_symm hp hzw)
      let _ : Finite (BlackVertex D.1.1) :=
        Finite.of_injective (fun b : BlackVertex D.1.1 => b.1) Subtype.val_injective
      let _ : Fintype (BlackVertex D.1.1) := Fintype.ofFinite _
      have hbb' := congrArg (fun a => ((orbitClass_sigmaCongrRight
        (fun b => (D.fillingRep b).rotation.vertex)) a).1) ho
      change b = b' at hbb'
      subst b'
      apply congrArg D.glueEquiv
      have hy := (D.rawGlue_isExternal_glueEquiv _).mp hz
      have hy' := (D.rawGlue_isExternal_glueEquiv _).mp hw
      have hc := (sameCycle_sigmaCongrRight_same_index
        (fun b => (D.fillingRep b).rotation.vertex) b y y').mp (Quotient.exact ho)
      exact congrArg (fun a => (⟨b, a⟩ : D.GlueDart))
        (D.fillingRep_external_unique b hy hy' (Quotient.sound hc))
  rw [hs, hp]
  rfl

end BGW.RandomMaps.ScoopData

end
