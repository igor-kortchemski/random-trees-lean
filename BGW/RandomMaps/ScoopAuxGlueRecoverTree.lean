/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueRecover
import all BGW.RandomMaps.ScoopAuxGlueRotation
import all BGW.RandomMaps.ScoopAuxGlueTreeCode
import all BGW.RandomMaps.ScoopAuxGlueVertex
import all BGW.RandomMaps.ScoopAuxSplitIso
import all BGW.RandomMaps.ScoopAuxSplitIsoMore
import all BGW.RandomMaps.ScoopAuxSplitTree

/-!
# The recovered tree and the transported fillings

The recovered tree is the original plane tree, and its transported fillings agree with the
original filling data.
-/

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps.ScoopData

variable (D : ScoopData)

private def gluedVertexOrbitEquiv : OrbitClass (D.glueEdgePerm.trans D.glueFacePerm) ≃
    OrbitClass D.rawGlue.rotation.vertex :=
  orbitEquivOf D.glueEquiv (fun d => by
    change D.glueEquiv ((D.glueEdgePerm.trans D.glueFacePerm) d) = D.glueVertex (D.glueEquiv d)
    simp [glueVertex, Equiv.permCongr_apply])

private def rawGlue_vertexLabel : OrbitClass D.rawGlue.rotation.vertex → D.VertexLabel :=
  haveI := D.finite_glueDart
  D.joinedVertexLabel ∘ D.gluedVertexOrbitEquiv.symm

private theorem rawGlue_vertexLabel_injective : Function.Injective D.rawGlue_vertexLabel := by
  let _ : Finite D.GlueDart := D.finite_glueDart
  let _ : Finite (BlackVertex D.1.1) :=
    Finite.of_injective (fun b : BlackVertex D.1.1 => b.1) Subtype.val_injective
  let _ : Fintype (BlackVertex D.1.1) := Fintype.ofFinite _
  let _ : Finite (WhiteVertex D.1.1) :=
    Finite.of_injective (fun w : WhiteVertex D.1.1 => w.1) Subtype.val_injective
  have hs : Function.Surjective D.rawGlue_vertexLabel := by
    intro l
    obtain ⟨x, hx⟩ := D.dartVertexLabel_surjective l
    refine ⟨D.gluedVertexOrbitEquiv (orbit _ x), ?_⟩
    change D.joinedVertexLabel (D.gluedVertexOrbitEquiv.symm (D.gluedVertexOrbitEquiv
      (orbit _ x))) = l
    rw [Equiv.symm_apply_apply]
    exact hx
  have hc : Nat.card D.VertexLabel = Nat.card (OrbitClass D.rawGlue.rotation.vertex) := by
    change Nat.card ((Σ b, D.InnerOrbits b) ⊕ WhiteVertex D.1.1) = _
    rw [Nat.card_sum, Nat.card_sigma, ← finsum_eq_sum_of_fintype]
    exact D.glue_genus_and_vertex_count.2.symm
  exact (Nat.bijective_iff_surjective_and_card _).mpr ⟨hs, hc.symm⟩ |>.1

private theorem rawGlue_vertexLabel_externalWalk (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.rawGlue_vertexLabel (orbit D.rawGlue.rotation.vertex (D.rawGlue.externalWalk i).1) =
      Sum.inr (D.evenCorner i hi) := by
  let _ : Finite D.GlueDart := D.finite_glueDart
  rw [D.rawGlue_externalWalk i hi]
  have he : D.gluedVertexOrbitEquiv (orbit _ (D.contourDart i)) =
      orbit D.rawGlue.rotation.vertex (D.glueEquiv (D.contourDart i)) := rfl
  rw [← he]
  change D.joinedVertexLabel (D.gluedVertexOrbitEquiv.symm (D.gluedVertexOrbitEquiv
    (orbit _ (D.contourDart i)))) = _
  rw [Equiv.symm_apply_apply]
  exact D.dartVertexLabel_contour i hi

open scoped Classical in
private def encodeAddress (u : List ℕ) : D.VertexLabel ⊕ BlackVertex D.1.1 :=
  if h : D.1.1.IsVertex u then
    if he : Even u.length then
      Sum.inl (Sum.inr ⟨⟨u, h⟩, he⟩)
    else Sum.inr ⟨⟨u, h⟩, Nat.not_even_iff_odd.mp he⟩
  else Sum.inr D.firstBlack

private theorem encodeAddress_white (w : WhiteVertex D.1.1) :
    D.encodeAddress w.1.1 = Sum.inl (Sum.inr w) := by
  unfold encodeAddress
  rw [dite_eq_left w.1.2, dite_eq_left w.2]
  exact congrArg (fun a : WhiteVertex D.1.1 => Sum.inl (Sum.inr a))
    (Subtype.ext (Subtype.ext rfl))

private theorem encodeAddress_black (b : BlackVertex D.1.1) :
    D.encodeAddress b.1.1 = Sum.inr b := by
  unfold encodeAddress
  rw [dite_eq_left b.1.2, dite_eq_right (Nat.not_even_iff_odd.mpr b.2)]
  exact congrArg (fun a : BlackVertex D.1.1 => Sum.inr a) (Subtype.ext (Subtype.ext rfl))

private theorem encodeAddress_injOn {u v : List ℕ} (hu : D.1.1.IsVertex u)
    (hv : D.1.1.IsVertex v) (h : D.encodeAddress u = D.encodeAddress v) : u = v := by
  let address : D.VertexLabel ⊕ BlackVertex D.1.1 → List ℕ
    | .inl (.inr w) => w.1.1
    | .inl (.inl _) => []
    | .inr b => b.1.1
  have ha (a : List ℕ) (ha : D.1.1.IsVertex a) : address (D.encodeAddress a) = a := by
    unfold encodeAddress
    rw [dite_eq_left ha]
    split <;> rfl
  exact (ha u hu).symm.trans ((congrArg address h).trans (ha v hv))

private theorem rawGlue_scoopTree (D : ScoopData) : D.rawGlue.scoopTree = D.1.1 := by
  let R := D.rawGlue
  let t := D.1.1
  let f := Sum.map D.rawGlue_vertexLabel D.componentBlack
  have hf : Function.Injective f :=
    Sum.map_injective.mpr ⟨D.rawGlue_vertexLabel_injective,
      Function.LeftInverse.injective D.componentAtBlack_componentBlack⟩
  have hper : R.perimeter = t.size - 1 := D.rawGlue_perimeter
  have hmap : R.scoopContour.map f = t.vertexContour.dropLast.map D.encodeAddress := by
    apply List.ext_getElem
    · simp [RawBoundaryMap.scoopContour, hper]
    · intro n hn hn'
      have hlt : n < 2 * (t.size - 1) := by
        simpa [RawBoundaryMap.scoopContour, hper] using hn
      have hnc : n < t.vertexContour.length := by
        rw [length_vertexContour]
        omega
      let i := n / 2
      have hi : i < t.size - 1 := by dsimp [i]; omega
      simp only [RawBoundaryMap.scoopContour, List.getElem_map, List.getElem_range,
        List.getElem_dropLast, RawBoundaryMap.contourLabel]
      by_cases he : n % 2 = 0
      · have hn2 : n = 2 * i := by dsimp [i]; omega
        rw [ite_eq_left he]
        change Sum.inl (D.rawGlue_vertexLabel (orbit R.rotation.vertex (R.externalWalk i).1)) = _
        rw [D.rawGlue_vertexLabel_externalWalk i hi]
        have heq : t.vertexContour[n]'hnc = (D.evenCorner i hi).1.1 := by
          rw [D.evenCorner_address i hi, ← hn2, List.getD_eq_getElem]
        rw [heq, D.encodeAddress_white]
      · have hn2 : n = 2 * i + 1 := by dsimp [i]; omega
        rw [ite_eq_right he]
        change Sum.inr (D.componentBlack (R.walkComponent i)) = _
        rw [D.rawGlue_walkComponent i hi, D.componentBlack_atBlack]
        have heq : t.vertexContour[n]'hnc = (D.stepBlack i).1.1 := by
          rw [D.stepBlack_eq_stepAddress i hi]
          change t.vertexContour[n]'hnc = t.vertexContour.getD (2 * i + 1) []
          rw [← hn2, List.getD_eq_getElem]
        rw [heq, D.encodeAddress_black]
  have hmem (u : List ℕ) (hu : u ∈ t.vertexContour.dropLast) : t.IsVertex u :=
    (mem_vertexContour_iff t u).mp ((List.dropLast_sublist _).subset hu)
  have hcode := congrArg RawBoundaryMap.contourDegrees hmap
  rw [RawBoundaryMap.contourDegrees_map_injective f hf,
    contourDegrees_map_of_injOn _ _ (fun a ha b hb =>
      D.encodeAddress_injOn (hmem a ha) (hmem b hb)),
    contourDegrees_vertexContour_dropLast t D.1.2] at hcode
  change (PlaneTree.ofDegrees? (RawBoundaryMap.contourDegrees R.scoopContour)).getD leaf = t
  rw [hcode, ofDegrees?_degrees]
  rfl

private theorem rawGlue_scoopSplit_filling (h : D.rawGlue.scoopTree = D.1.1)
    (b : BlackVertex D.rawGlue.scoopTree) :
    (D.rawGlue.scoopSplit.2 b).1 =
      (D.2 (cast (congrArg (fun t => BlackVertex t) h) b)).1 := by
  let b' := cast (congrArg (fun t => BlackVertex t) h) b
  have hb' : b.1.1 = b'.1.1 :=
    blackVertex_addr_eq_of_heq h (cast_heq (congrArg (fun t => BlackVertex t) h) b).symm
  let i := D.visitStep b' 0
  obtain ⟨hi, haddress, _⟩ := D.visitStep_valid b' 0 (by omega)
  have hilt : i < D.rawGlue.perimeter := D.rawGlue_perimeter.symm ▸ hi
  obtain ⟨a, ha, hc⟩ := D.rawGlue.scoopTree_contour_odd ⟨i, hilt⟩
  have hab : a = b := by
    apply Subtype.ext
    apply Subtype.ext
    have hn : 2 * i + 1 < D.1.1.vertexContour.length := by simp; omega
    have hg : D.1.1.vertexContour[2 * i + 1]? = some b'.1.1 := by
      rw [List.getElem?_eq_getElem hn, ← List.getD_eq_getElem _ _ hn]
      exact congrArg some haddress
    have ha' : D.1.1.vertexContour[2 * i + 1]? = some a.1.1 := by
      exact (congrArg (fun t : PlaneTree => t.vertexContour[2 * i + 1]?) h) ▸ ha
    exact (Option.some.inj (ha'.symm.trans hg)).trans hb'.symm
  subst a
  have hcomp : D.rawGlue.componentEquiv b = D.componentAtBlack b' := by
    rw [hc, D.rawGlue_walkComponent i hi]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    rw [D.stepBlack_eq_stepAddress i hi]
    exact haddress
  change (⟨D.rawGlue.fillingEdges (D.rawGlue.componentEquiv b),
    D.rawGlue.filling (D.rawGlue.componentEquiv b)⟩ : Σ k, BoundaryMap k) = (D.2 b').1
  rw [hcomp]
  exact D.filling_atBlack b'

end BGW.RandomMaps.ScoopData

end
