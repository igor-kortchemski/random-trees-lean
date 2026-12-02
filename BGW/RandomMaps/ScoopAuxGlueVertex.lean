/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxGlueContour
import all BGW.RandomMaps.ScoopAuxGlueCorners

/-!
# Vertex labels for glued rotations

The vertex-orbit count is the sum of the filling inner-vertex counts and the size of the tree.
-/

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps.ScoopData

variable (D : ScoopData)

private theorem fillingRep_simple (b : BlackVertex D.1.1) :
    (D.fillingRep b).IsSimpleBoundary := by
  rw [← BoundaryMap.isSimpleBoundary_ofRaw, fillingRep,
    Function.rightInverse_surjInv BoundaryMap.ofRaw_surjective]
  exact (D.2 b).2.1

private theorem fillingRep_external_unique (b : BlackVertex D.1.1)
    {x y : Fin (2 * (D.2 b).1.1)} (hx : (D.fillingRep b).IsExternal x)
    (hy : (D.fillingRep b).IsExternal y)
    (h : orbit (D.fillingRep b).rotation.vertex x = orbit (D.fillingRep b).rotation.vertex y) :
    x = y := by
  let S := D.fillingRep b
  let f : S.ExternalDart → S.ExteriorVertex := fun d => ⟨orbit S.rotation.vertex d.1,
    ⟨d.1, d.2, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨v, d, hd, hv⟩
    exact ⟨⟨d, hd⟩, Subtype.ext hv⟩
  have hc := D.fillingRep_simple b
  change Nat.card S.ExteriorVertex = Nat.card S.ExternalDart at hc
  exact congrArg Subtype.val
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hc.symm⟩ |>.1
      (show f ⟨x, hx⟩ = f ⟨y, hy⟩ from Subtype.ext h))

private def evenCorner (i : ℕ) (hi : i < D.1.1.size - 1) : WhiteVertex D.1.1 := by
  have hlt : 2 * i < D.1.1.vertexContour.length := by simp; omega
  refine ⟨⟨D.1.1.vertexContour[2 * i], (mem_vertexContour_iff _ _).mp
    (List.getElem_mem hlt)⟩, ?_⟩
  change Even (D.1.1.vertexContour[2 * i].length)
  obtain ⟨k, hk⟩ := even_length_add_vertexContour_index D.1.1 (2 * i) hlt
  exact ⟨k - i, by omega⟩

private theorem evenCorner_address (i : ℕ) (hi : i < D.1.1.size - 1) :
    (D.evenCorner i hi).1.1 = D.1.1.vertexContour.getD (2 * i) [] :=
  (List.getD_eq_getElem _ _ _).symm

private theorem evenCorner_surjective (w : WhiteVertex D.1.1) :
    ∃ (i : ℕ) (hi : i < D.1.1.size - 1), D.evenCorner i hi = w := by
  obtain ⟨k, hlt, hk⟩ := List.mem_iff_getElem.mp ((mem_vertexContour_iff _ _).mpr w.1.2)
  have hpar := even_length_add_vertexContour_index D.1.1 k hlt
  rw [hk] at hpar
  obtain ⟨p, hp⟩ := hpar
  obtain ⟨q, hq⟩ := w.2
  have he : 2 * (p - q) = k := by omega
  have hl := length_vertexContour D.1.1
  by_cases hi : p - q < D.1.1.size - 1
  · refine ⟨p - q, hi, Subtype.ext (Subtype.ext ?_)⟩
    rw [D.evenCorner_address _ hi, he, List.getD_eq_getElem _ _ hlt]
    exact hk
  · have he' : k = 2 * (D.1.1.size - 1) := by omega
    have hw : w.1.1 = [] := by
      have hs := getLast?_vertexContour D.1.1
      rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel, ← he',
        List.getElem?_eq_getElem hlt, hk] at hs
      exact Option.some.inj hs
    have hs : 0 < D.1.1.size - 1 := by have := D.1.2; omega
    refine ⟨0, hs, Subtype.ext (Subtype.ext ?_)⟩
    rw [D.evenCorner_address 0 hs, hw, Nat.mul_zero, List.getD_eq_getElem?_getD]
    have hh := head?_vertexContour D.1.1
    rw [List.head?_eq_getElem?] at hh
    rw [hh]
    rfl

private abbrev InnerOrbits (b : BlackVertex D.1.1) :=
  {v : OrbitClass (D.fillingRep b).rotation.vertex //
    ∀ x, orbit (D.fillingRep b).rotation.vertex x = v → ¬ (D.fillingRep b).IsExternal x}

private abbrev VertexLabel := (Σ b, D.InnerOrbits b) ⊕ WhiteVertex D.1.1

private def exteriorCorner (b : BlackVertex D.1.1) (x : (D.fillingRep b).ExternalDart) :
    WhiteVertex D.1.1 :=
  let j := walkIndex (D.fillingRep b) x.1
  let hj : j < childCount D.1.1 b.1.1 + 1 :=
    (D.fillingRep_perimeter b) ▸ (walkIndex_spec _ _ x.2).1
  D.evenCorner (D.visitStep b j) (D.visitStep_valid b j hj).1

open scoped Classical in
private def localOrbitLabel (b : BlackVertex D.1.1)
    (v : OrbitClass (D.fillingRep b).rotation.vertex) : D.VertexLabel :=
  if h : ∃ x : (D.fillingRep b).ExternalDart, orbit (D.fillingRep b).rotation.vertex x.1 = v
  then Sum.inr (D.exteriorCorner b h.choose)
  else Sum.inl ⟨b, v, fun x hx he => h ⟨⟨x, he⟩, hx⟩⟩

private def dartVertexLabel (x : D.GlueDart) : D.VertexLabel :=
  D.localOrbitLabel x.1 (orbit (D.fillingRep x.1).rotation.vertex x.2)

private theorem dartVertexLabel_external (b : BlackVertex D.1.1)
    (x : (D.fillingRep b).ExternalDart) :
    D.dartVertexLabel ⟨b, x.1⟩ = Sum.inr (D.exteriorCorner b x) := by
  have h : ∃ e : (D.fillingRep b).ExternalDart,
      orbit (D.fillingRep b).rotation.vertex e.1 = orbit (D.fillingRep b).rotation.vertex x.1 :=
    ⟨x, rfl⟩
  unfold dartVertexLabel localOrbitLabel
  rw [dite_eq_left h]
  exact congrArg (fun a => Sum.inr (D.exteriorCorner b a))
    (Subtype.ext (D.fillingRep_external_unique b h.choose.2 x.2 h.choose_spec))

private theorem exteriorCorner_externalWalk (b : BlackVertex D.1.1) (j : ℕ)
    (hj : j < childCount D.1.1 b.1.1 + 1) :
    D.exteriorCorner b ((D.fillingRep b).externalWalk j) =
      D.evenCorner (D.visitStep b j) (D.visitStep_valid b j hj).1 := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [exteriorCorner, evenCorner_address]
  rw [walkIndex_eq_of_valid _ _ j ((D.fillingRep_perimeter b).symm ▸ hj) rfl]

private theorem dartVertexLabel_contour (i : ℕ) (hi : i < D.1.1.size - 1) :
    D.dartVertexLabel ⟨D.stepBlack i,
      ((D.fillingRep (D.stepBlack i)).externalWalk (D.stepVisit i)).1⟩ =
        Sum.inr (D.evenCorner i hi) := by
  have hj := D.stepVisit_lt_perimeter i hi
  rw [D.fillingRep_perimeter] at hj
  have hb : D.stepAddress i = (D.stepBlack i).1.1 := by
    rw [D.stepBlack_eq_stepAddress i hi]
  have hv := D.visitStep_eq_of_valid _ _ _ hi hb rfl
  rw [D.dartVertexLabel_external _ ((D.fillingRep _).externalWalk _),
    D.exteriorCorner_externalWalk _ _ hj]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  simp only [evenCorner_address, hv]

private theorem dartVertexLabel_surjective : Function.Surjective D.dartVertexLabel := by
  rintro (⟨b, v, hv⟩ | w)
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep v
    refine ⟨⟨b, x⟩, ?_⟩
    have hn : ¬ ∃ d : (D.fillingRep b).ExternalDart,
        orbit (D.fillingRep b).rotation.vertex d.1 =
          orbit (D.fillingRep b).rotation.vertex x := fun ⟨d, hd⟩ => hv d.1 hd d.2
    unfold dartVertexLabel localOrbitLabel
    rw [dite_eq_right hn]
    rfl
  · obtain ⟨i, hi, rfl⟩ := D.evenCorner_surjective w
    exact ⟨_, D.dartVertexLabel_contour i hi⟩

private theorem dartVertexLabel_joinedVertex (x : D.GlueDart) :
    D.dartVertexLabel (D.glueFacePerm
      ⟨x.1, (D.fillingRep x.1).rotation.edge x.2⟩) = D.dartVertexLabel x := by
  obtain ⟨b, x⟩ := x
  let S := D.fillingRep b
  let d := S.rotation.edge x
  have hlocal : D.dartVertexLabel ⟨b, S.rotation.facePerm d⟩ = D.dartVertexLabel ⟨b, x⟩ := by
    have hd : S.rotation.facePerm d = S.rotation.vertex x := by
      simp [d, PlanarRotationSystem.facePerm, S.rotation.edge_involutive]
    unfold dartVertexLabel
    change D.localOrbitLabel b (orbit S.rotation.vertex (S.rotation.facePerm d)) =
      D.localOrbitLabel b (orbit S.rotation.vertex x)
    rw [hd]
    exact congrArg (D.localOrbitLabel b) (Quotient.sound
      ((Equiv.Perm.SameCycle.refl S.rotation.vertex x).pow_right (n := 1))).symm
  change D.dartVertexLabel (D.glueFaceFun ⟨b, d⟩) = D.dartVertexLabel ⟨b, x⟩
  by_cases he : S.IsExternal d
  · let j := walkIndex S d
    have hj := (walkIndex_spec S d he).1
    have hj' := hj
    rw [show S.perimeter = childCount D.1.1 b.1.1 + 1 from D.fillingRep_perimeter b] at hj'
    obtain ⟨hi, hb, hv⟩ := D.visitStep_valid b j hj'
    let i := D.visitStep b j
    have hbi : D.stepBlack i = b := by
      apply Subtype.ext
      apply Subtype.ext
      rw [D.stepBlack_eq_stepAddress i hi]
      exact hb
    have hjd := (walkIndex_spec S d he).2
    change (S.externalWalk j).1 = d at hjd
    have hglue := D.glueFaceAux_externalWalk
      (fun i => (i + 1) % (D.1.1.size - 1)) (fun b => (D.fillingRep b).rotation.facePerm) b j hj'
    rw [← hjd, ← S.split_walk_mod_succ j hj] at hlocal
    rw [← hjd, glueFaceFun, hglue, ← hlocal]
    let i' := (i + 1) % (D.1.1.size - 1)
    have hi' : i' < D.1.1.size - 1 := Nat.mod_lt _ (by omega)
    change D.dartVertexLabel ⟨D.stepBlack i',
      ((D.fillingRep (D.stepBlack i')).externalWalk (D.stepVisit i')).1⟩ = _
    rw [D.dartVertexLabel_contour i' hi',
      D.dartVertexLabel_external b (S.externalWalk ((j + 1) % S.perimeter))]
    have hmod : (j + 1) % S.perimeter = (j + 1) % (childCount D.1.1 b.1.1 + 1) := by
      rw [show S.perimeter = _ from D.fillingRep_perimeter b]
    let j' := (j + 1) % (childCount D.1.1 b.1.1 + 1)
    have hj'lt : j' < childCount D.1.1 b.1.1 + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    change (Sum.inr (D.evenCorner i' hi') : D.VertexLabel) =
      Sum.inr (D.exteriorCorner b (S.externalWalk ((j + 1) % S.perimeter)))
    rw [hmod, D.exteriorCorner_externalWalk b j' hj'lt]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    simp only [evenCorner_address]
    have hc := D.contour_next_white_corner i hi
    dsimp only at hc
    rw [hbi, hv] at hc
    exact hc.symm
  · rw [glueFaceFun, glueFaceAux, ite_eq_right he]
    exact hlocal

private def joinedVertexLabel [Finite D.GlueDart] : OrbitClass
    ((Equiv.sigmaCongrRight fun b => (D.fillingRep b).rotation.edge).trans D.glueFacePerm) →
      D.VertexLabel :=
  Quotient.lift D.dartVertexLabel (fun a b hab => by
    let p : Equiv.Perm D.GlueDart :=
      (Equiv.sigmaCongrRight fun b => (D.fillingRep b).rotation.edge).trans D.glueFacePerm
    change p.SameCycle a b at hab
    obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
    rw [← hn]
    have hpow (k : ℕ) : D.dartVertexLabel ((p ^ k) a) = D.dartVertexLabel a := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (D.dartVertexLabel_joinedVertex _).trans ih
    exact (hpow n).symm)

private theorem joinedVertex_card_lower [Fintype (BlackVertex D.1.1)] [Finite D.GlueDart] :
    (∑ᶠ b, (D.fillingRep b).innerVertexCount) + Nat.card (WhiteVertex D.1.1) ≤
      Nat.card (OrbitClass
        ((Equiv.sigmaCongrRight fun b => (D.fillingRep b).rotation.edge).trans
          D.glueFacePerm)) := by
  have hsurj : Function.Surjective D.joinedVertexLabel := by
    intro l
    obtain ⟨x, hx⟩ := D.dartVertexLabel_surjective l
    exact ⟨orbit _ x, hx⟩
  have hc := Nat.card_le_card_of_surjective _ hsurj
  change Nat.card ((Σ b, D.InnerOrbits b) ⊕ WhiteVertex D.1.1) ≤ _ at hc
  let _ : Finite (WhiteVertex D.1.1) :=
    Finite.of_injective (fun w : WhiteVertex D.1.1 => w.1) Subtype.val_injective
  rw [Nat.card_sum, Nat.card_sigma, ← finsum_eq_sum_of_fintype] at hc
  exact hc

end BGW.RandomMaps.ScoopData

end
