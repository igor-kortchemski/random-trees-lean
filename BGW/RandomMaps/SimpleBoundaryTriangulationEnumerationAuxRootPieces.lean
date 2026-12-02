/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootSplit

/-!
# The two parts at a pinch vertex

Both parts of a split simple-boundary triangulation are simple-boundary triangulations, and
gluing them back gives the original map. This is case (B) of [Krikun2007, §2.1].
-/

noncomputable section

namespace BGW.RandomMaps.RootDecomposition

open Equiv Equiv.Perm

section Pieces

variable {D : Type} [DecidableEq D] [Fintype D] {M : AMap D} {g : D}

private theorem split_vertex_imp (h : SplitHyp M g) {x y : D}
    (hxy : (splitV M g).SameCycle x y) : M.vertex.SameCycle x y :=
  split_imp h.sc hxy

private theorem split_face_outside (h : SplitHyp M g) {x : D} (hx : ¬ M.IsExt x) (z : D) :
    (splitM M g).face.SameCycle x z ↔ M.face.SameCycle x z := by
  rw [splitM_face]
  apply split_outside
  rintro (h' | h')
  · exact hx h'
  · exact hx ((h.ext : M.face.SameCycle M.t2 g).trans h')

private theorem sT₁_simple (h : SplitHyp M g) : (sT₁ M g).Simple := by
  rw [AMap.simple_iff]
  intro d d' hd hd' hdd
  apply Subtype.ext
  rw [sT₁_isExt h] at hd hd'
  have hxe : M.IsExt d.1 := (split_isExt h _).mpr (Or.inl hd)
  have hye : M.IsExt d'.1 := (split_isExt h _).mpr (Or.inl hd')
  have hs : M.vertex.SameCycle d.1 d'.1 :=
    split_vertex_imp h ((Perm.sameCycle_subtypePerm (h := sP_vertex M g)).mp hdd)
  have key : ∀ x : D, sP M g x → M.IsExt x → x ≠ M.t2 → ¬ M.vertex.SameCycle M.t2 x := by
    intro x hx hxe' hx2 hs'
    have := h.inj g x h.ext hxe' h.ne hx2 (h.sc.symm.trans hs')
    exact split_not_g h (this ▸ hx)
  by_cases h1 : d.1 = M.t2
  · by_cases h2 : d'.1 = M.t2
    · rw [h1, h2]
    · rw [h1] at hs
      exact absurd hs (key d'.1 d'.2 hye h2)
  · by_cases h2 : d'.1 = M.t2
    · rw [h2] at hs
      exact absurd hs.symm (key d.1 d.2 hxe h1)
    · exact h.inj _ _ hxe hye h1 h2 hs

private theorem sT₂_simple (h : SplitHyp M g) : (sT₂ h).Simple := by
  rw [AMap.simple_iff]
  intro d d' hd hd' hdd
  apply Subtype.ext
  rw [sT₂_isExt h] at hd hd'
  have hxe : M.IsExt d.1 := (split_isExt h _).mpr (Or.inr hd)
  have hye : M.IsExt d'.1 := (split_isExt h _).mpr (Or.inr hd')
  have hs : M.vertex.SameCycle d.1 d'.1 :=
    split_vertex_imp h
      ((Perm.sameCycle_subtypePerm (h := fun x => (sP_vertex M g x).not)).mp hdd)
  have ht2 : ∀ x : {d // ¬ sP M g d}, x.1 ≠ M.t2 := fun x hx => x.2 (hx ▸ cls_self _ _ _)
  exact h.inj _ _ hxe hye (ht2 d) (ht2 d') hs

private theorem sT₁_tri (h : SplitHyp M g) : (sT₁ M g).Tri := by
  have hT := h.tri
  rw [AMap.tri_iff] at hT ⊢
  intro d hd
  have hx : ¬ M.IsExt d.1 := by
    intro hx
    rcases (split_isExt h _).mp hx with h' | h'
    · exact hd ((sT₁_isExt h d).mpr h')
    · exact split_not_t1 h (sP_sameCycle M g d.2 h'.symm)
  rw [← hT d.1 hx]
  have h1 : Nat.card {d' : {d // sP M g d} // (sT₁ M g).face.SameCycle d d'} =
      Nat.card {d' : {d // sP M g d} // (splitM M g).face.SameCycle d.1 d'.1} := by
    rw [sT₁_face]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Perm.sameCycle_subtypePerm)
  rw [h1, card_subtype_sub (sP M g) (fun z => (splitM M g).face.SameCycle d.1 z)
    (fun _ hz => sP_sameCycle M g d.2 hz)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (split_face_outside h hx))

private theorem sT₂_tri (h : SplitHyp M g) : (sT₂ h).Tri := by
  have hT := h.tri
  rw [AMap.tri_iff] at hT ⊢
  intro d hd
  have hx : ¬ M.IsExt d.1 := by
    intro hx
    rcases (split_isExt h _).mp hx with h' | h'
    · exact d.2 (sP_sameCycle M g (cls_self _ _ _) h')
    · exact hd ((sT₂_isExt h d).mpr h')
  rw [← hT d.1 hx]
  have h1 : Nat.card {d' : {d // ¬ sP M g d} // (sT₂ h).face.SameCycle d d'} =
      Nat.card {d' : {d // ¬ sP M g d} // (splitM M g).face.SameCycle d.1 d'.1} := by
    rw [sT₂_face]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Perm.sameCycle_subtypePerm)
  rw [h1, card_subtype_sub (fun z => ¬ sP M g z) (fun z => (splitM M g).face.SameCycle d.1 z)
    (fun _ hz hP => d.2 (sP_sameCycle M g hP hz.symm))]
  exact Nat.card_congr (Equiv.subtypeEquivRight (split_face_outside h hx))

private theorem split_glue_aiso (h : SplitHyp M g) : AIso (glue (sT₁ M g) (sT₂ h)) M := by
  classical
  let E := Equiv.sumCompl (sP M g)
  have hG1 : E (Sum.inl (sT₁ M g).t2) = M.t2 := h.valid.1 M.t2
  have hG2 : E (glueG2 (D₁ := {d // sP M g d}) (sT₂ h)) = g := by
    rw [glueG2_def]
    change (splitM M g).face (M.edge (M.edge M.t1)) = g
    rw [h.valid.1, split_face_t1]
  have hσ : ∀ y, E (Perm.sumCongr (sT₁ M g).vertex (sT₂ h).vertex y) = splitV M g (E y) := by
    rintro (x | x) <;> rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · intro y
    simp only [glue, Perm.mul_apply]
    rw [equiv_swap, hG1, hG2, hσ]
    simp only [splitV, Perm.mul_apply, Equiv.swap_apply_self]
  · exact h.valid.1 M.root

end Pieces

/-! ### Case (B): the third vertex is on the boundary -/

private theorem decomp_B {D : Type} [Fintype D] [DecidableEq D] {M : AMap D} (hM : M.Valid)
    (hS : M.Simple) (hT : M.Tri) (hr : ¬ M.IsExt M.root) (hV : ¬ M.VInner) :
    ∃ (D₁ D₂ : Type) (_ : Fintype D₁) (_ : DecidableEq D₁) (_ : Fintype D₂)
      (_ : DecidableEq D₂) (T₁ : AMap D₁) (T₂ : AMap D₂), T₁.Valid ∧ T₂.Valid ∧
      T₁.Simple ∧ T₂.Simple ∧ T₁.Tri ∧ T₂.Tri ∧ T₁.perim + T₂.perim = M.perim + 1 ∧
      T₁.inner + T₂.inner = M.inner ∧ AIso (ins (glue T₁ T₂)) M := by
  classical
  have h := DelHyp.of hM hT hr
  have hv := (del_vInner_iff h).not.mp hV
  push Not at hv
  obtain ⟨g, hg, hg2, hgs⟩ := hv
  have hsplit : SplitHyp (del h) g :=
    ⟨del_valid h hM, del_tri h hT, del_t12 h, del_inj h hS, hg, hg2, hgs⟩
  obtain ⟨hv₁, hv₂⟩ := sT₁_valid hsplit
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, sT₁ (del h) g,
    sT₂ hsplit, hv₁, hv₂, sT₁_simple hsplit, sT₂_simple hsplit, sT₁_tri hsplit,
    sT₂_tri hsplit, ?_, ?_, ?_⟩
  · rw [split_perim hsplit, del_perim h]
  · have h1 := (sT₁ (del h) g).card_vertex_eq (sT₁_simple hsplit)
    have h2 := (sT₂ hsplit).card_vertex_eq (sT₂_simple hsplit)
    have h3 := card_orbit_split (splitV (del h) g) (sP (del h) g) (sP_vertex (del h) g)
    have h4 := split_card_vertex hsplit
    have h5 := del_card_vertex h
    have h6 := M.card_vertex_eq hS
    have h7 := split_perim hsplit
    have h8 := del_perim h
    change _ = Nat.card (OrbitClass (sT₁ (del h) g).vertex) +
      Nat.card (OrbitClass (sT₂ hsplit).vertex) at h3
    omega
  · exact (ins_aiso (split_glue_aiso hsplit)).trans (ins_del_aiso h)

end BGW.RandomMaps.RootDecomposition
