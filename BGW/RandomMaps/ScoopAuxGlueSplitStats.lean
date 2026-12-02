/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueCounting
import all BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.ScoopAuxSplitEulerSplit
import all BGW.RandomMaps.ScoopAuxSplitIso

/-!
# Face degrees and inner vertices under splitting

Internal face cycles are carried unchanged to their fillings. The inner-vertex count follows
from the Euler identities and the perimeter partition.
-/

noncomputable section

namespace BGW.RandomMaps.RawBoundaryMap

open BGW.Looptrees

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem filling_external_iff (label : Fin (2 * m) → R.Component)
    (hl : ∀ c d, label d = c ↔ R.InFilling c d) (c : R.Component)
    (d : Fin (2 * R.fillingEdges c)) :
    (R.rawFilling c).IsExternal d ↔ R.IsExternal ((R.fillingEquiv c).symm d).1 := by
  constructor
  · exact fun h => (R.filling_isExternal_forward c h).choose
  · intro h
    apply R.filling_isExternal_backward c
    refine ⟨h, ?_⟩
    let x := (R.fillingEquiv c).symm d
    have hx : R.InFilling (orbit R.scoopPerm ⟨x.1, h⟩) x.1 :=
      ⟨⟨x.1, h⟩, rfl, 1, Subgroup.one_mem _, rfl⟩
    exact ((hl _ _).mpr hx).symm.trans ((hl _ _).mpr x.2)

private theorem filling_face_pow_internal (c : R.Component) (d : Fin (2 * R.fillingEdges c))
    (hd : ¬ (R.rawFilling c).IsExternal d) (n : ℕ) :
    ((R.fillingEquiv c).symm (((R.rawFilling c).rotation.facePerm ^ n) d)).1 =
      (R.rotation.facePerm ^ n) ((R.fillingEquiv c).symm d).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hint : ¬ R.IsExternal ((R.fillingEquiv c).symm
        (((R.rawFilling c).rotation.facePerm ^ n) d)).1 := by
      intro h
      obtain ⟨label, hl⟩ := R.exists_split_label_eq_reachable
      have he := (R.filling_external_iff label hl c _).mpr h
      apply hd
      exact (orbit_predicate_iff _ (R.rawFilling c).isExternal_facePerm_iff
        (Quotient.sound (Equiv.Perm.SameCycle.pow_right (.refl _ _)))).mpr he
    rw [pow_succ', Equiv.Perm.mul_apply, R.fillingFace_apply,
      R.scoopFacePerm_apply_of_not_isExternal hint, ih, pow_succ', Equiv.Perm.mul_apply]

private theorem filling_faceDegree_internal (c : R.Component) (d : Fin (2 * R.fillingEdges c))
    (hd : ¬ (R.rawFilling c).IsExternal d) :
    (R.rawFilling c).rotation.faceDegree (orbit (R.rawFilling c).rotation.facePerm d) =
      R.rotation.faceDegree
        (orbit R.rotation.facePerm ((R.fillingEquiv c).symm d).1) := by
  let S := R.rawFilling c
  let e := (R.fillingEquiv c).symm
  let f : {x // orbit S.rotation.facePerm x = orbit S.rotation.facePerm d} →
      {x // orbit R.rotation.facePerm x = orbit R.rotation.facePerm (e d).1} := fun x =>
    ⟨(e x.1).1, by
      have h : S.rotation.facePerm.SameCycle d x.1 := Quotient.exact x.2.symm
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      have hs : R.rotation.facePerm.SameCycle (e d).1 (e x.1).1 := ⟨n, by
        rw [zpow_natCast, ← R.filling_face_pow_internal c d hd n, hn]⟩
      exact Quotient.sound hs.symm⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y h
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    have hval : (f x).1 = (f y).1 := congrArg (fun z => z.1) h
    exact hval
  · intro y
    have h : R.rotation.facePerm.SameCycle (e d).1 y.1 := Quotient.exact y.2.symm
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨⟨(S.rotation.facePerm ^ n) d, Quotient.sound
      (Equiv.Perm.SameCycle.pow_right (.refl _ _)).symm⟩, Subtype.ext ?_⟩
    exact (R.filling_face_pow_internal c d hd n).trans hn

private theorem split_isTriangulation :
    R.IsTriangulation ↔ ∀ c : R.Component, (R.filling c).IsTriangulation := by
  obtain ⟨label, hl⟩ := R.exists_split_label_eq_reachable
  constructor
  · intro h c
    rw [filling, BoundaryMap.isTriangulation_ofRaw]
    intro o
    induction o using Quotient.inductionOn with
    | _ d =>
      intro hn
      have hd := mt ((R.rawFilling c).orbit_eq_externalFace_iff d).mpr hn
      change (R.rawFilling c).rotation.faceDegree
        (orbit (R.rawFilling c).rotation.facePerm d) = 3
      rw [R.filling_faceDegree_internal c d hd]
      exact h _ (mt (R.orbit_eq_externalFace_iff _).mp
        (mt (R.filling_external_iff label hl c d).mpr hd))
  · intro h o
    induction o using Quotient.inductionOn with
    | _ d =>
      intro hn
      let c := label d
      let x : R.FillingDart c := ⟨d, (hl c d).mp rfl⟩
      let a := R.fillingEquiv c x
      have ha : ((R.fillingEquiv c).symm a).1 = d :=
        congrArg Subtype.val ((R.fillingEquiv c).symm_apply_apply x)
      have hi : ¬ (R.rawFilling c).IsExternal a := by
        intro he
        apply hn
        apply (R.orbit_eq_externalFace_iff d).mpr
        simpa only [ha] using (R.filling_external_iff label hl c a).mp he
      have ht := h c
      rw [filling, BoundaryMap.isTriangulation_ofRaw] at ht
      have hdeg := ht (orbit (R.rawFilling c).rotation.facePerm a)
        (mt ((R.rawFilling c).orbit_eq_externalFace_iff a).mp hi)
      rwa [R.filling_faceDegree_internal c a hi, ha] at hdeg

private theorem split_innerVertexCount :
    R.innerVertexCount = ∑ᶠ c : R.Component, (R.filling c).innerVertexCount := by
  classical
  let _ := Fintype.ofFinite R.Component
  let V (c : R.Component) := Nat.card (OrbitClass (R.rawFilling c).rotation.vertex)
  let I (c : R.Component) := (R.filling c).innerVertexCount
  let P (c : R.Component) := (R.filling c).perimeter
  have hlocal (c : R.Component) : V c = I c + P c := by
    have h := (R.rawFilling c).natCard_vertex_eq_inner_add_exterior
    have hs := R.isSimpleBoundary_filling c
    rw [filling, BoundaryMap.isSimpleBoundary_ofRaw] at hs
    change Nat.card (R.rawFilling c).ExteriorVertex = (R.rawFilling c).perimeter at hs
    rw [hs] at h
    exact h
  have hv : Nat.card (OrbitClass R.scoopVertexPerm) = ∑ c, V c := by
    rw [R.card_orbits_sum_of_split R.scoopVertexPerm R.inFilling_scoopVertexPerm_iff]
    apply Finset.sum_congr rfl
    intro c _
    apply Nat.card_congr (orbitEquivOf (R.fillingEquiv c) ?_)
    intro d
    simp [rawFilling, fillingVertexPerm, Equiv.permCongr_apply]
    rfl
  have hp : ∑ c, P c = R.perimeter := by
    simp only [P, R.perimeter_filling_aux]
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun e : R.ExternalDart => orbit R.scoopPerm e))
  have hsplit := R.split_euler_equality
  have hf := R.split_face_card
  have htree := R.natCard_component_add_natCard_exteriorVertex
  have horig := R.rotation.genus_zero
  change Nat.card (OrbitClass R.rotation.vertex) +
    Nat.card (OrbitClass R.rotation.facePerm) = m + 2 at horig
  have hi := R.natCard_vertex_eq_inner_add_exterior
  rw [hv] at hsplit
  simp_rw [hlocal] at hsplit
  rw [Finset.sum_add_distrib, hp] at hsplit
  rw [finsum_eq_sum_of_fintype]
  change R.innerVertexCount = ∑ c, I c
  omega

end BGW.RandomMaps.RawBoundaryMap

end
