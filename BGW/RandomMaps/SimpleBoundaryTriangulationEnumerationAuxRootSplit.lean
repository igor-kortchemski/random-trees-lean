/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootIso

/-!
# Deleting the root edge

Every simple-boundary triangulation other than the single edge is an insertion. Deleting its
root edge gives a triangulation of perimeter one larger. When the third vertex of the root
triangle lies on the boundary, the result splits at that vertex into two simple-boundary
triangulations [Krikun2007, §2.1, cases (A)-(B)].
-/

noncomputable section

namespace BGW.RandomMaps.RootDecomposition

open Equiv Equiv.Perm

/-! ### Generic facts -/

private theorem deg_three {α : Type} [Finite α] (f : Perm α) (x : α)
    (h : Nat.card {y // f.SameCycle x y} = 3) :
    f (f (f x)) = x ∧ f x ≠ x ∧ f (f x) ≠ x ∧ f (f x) ≠ f x := by
  let S : Set α := {y | f.SameCycle x y}
  have hS : S.ncard = 3 := h
  have hclosed : ∀ y, f.SameCycle x y → f.SameCycle x (f y) :=
    fun y hy => hy.trans (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))
  have h1 : f x ≠ x := by
    intro hx
    have hsub : S ⊆ {x} := fun y hy => (hy.eq_of_left hx).symm
    have := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at this
    omega
  have h2 : f (f x) ≠ x := by
    intro hx
    have hsub : S ⊆ {x, f x} := by
      intro y hy
      apply closed_sameCycle (C := fun z => z = x ∨ z = f x) _ (Or.inl rfl) hy
      rintro z (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl hx
    have := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_singleton] at this
    omega
  have h3 : f (f x) ≠ f x := fun h => h1 (f.injective h)
  refine ⟨?_, h1, h2, h3⟩
  by_contra h4
  have h5 : f (f (f x)) ≠ f x := fun h => h2 (f.injective h)
  have h6 : f (f (f x)) ≠ f (f x) := fun h => h3 (f.injective h)
  have hsub : ({x, f x, f (f x), f (f (f x))} : Set α) ⊆ S := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact hclosed _ (SameCycle.refl _ _)
    · exact hclosed _ (hclosed _ (SameCycle.refl _ _))
    · exact hclosed _ (hclosed _ (hclosed _ (SameCycle.refl _ _)))
  have hcard : ({x, f x, f (f x), f (f (f x))} : Set α).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair h6.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h3.symm, h5.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h1.symm, h2.symm, fun h => h4 h.symm⟩
  have := Set.ncard_le_ncard hsub
  omega

private theorem card_split_pred {D : Type} [Finite D] (Q P : D → Prop) [DecidablePred P] :
    Nat.card {d // Q d} = Nat.card {d // Q d ∧ P d} + Nat.card {d // Q d ∧ ¬ P d} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Q P),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun d => ¬ P d)),
    ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun x : {d // Q d} => P x.1)).symm

private theorem card_subtype_sub {D : Type} (P Q : D → Prop) (h : ∀ d, Q d → P d) :
    Nat.card {d : {d // P d} // Q d.1} = Nat.card {d // Q d} := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun d => ⟨fun h' => h'.2, fun h' => ⟨h d h', h'⟩⟩)

/-- A closed class is connected for the restricted permutations. -/
private theorem rc_subtype_cls {D : Type} [Finite D] {f g : Perm D} {Q : D → Prop} {x : D}
    (hQ : ∀ d, Q d ↔ Cls f g x d) (hf : ∀ d, Q (f d) ↔ Q d) (hg : ∀ d, Q (g d) ↔ Q d) :
    RotationConnected (f.subtypePerm hf) (g.subtypePerm hg) := by
  rw [rc_iff]
  intro C hC c₀ hc₀ y
  let C' : D → Prop := fun d => ∃ h : Q d, C ⟨d, h⟩
  have hC' : Closed f g C' := by
    rintro d ⟨hd, hCd⟩
    exact ⟨⟨(hf d).mpr hd, (hC _ hCd).1⟩, ⟨(hg d).mpr hd, (hC _ hCd).2⟩⟩
  have hx : C' x := cls_sub hC' ⟨c₀.2, hc₀⟩ (cls_symm ((hQ c₀.1).mp c₀.2))
  obtain ⟨_, hy⟩ := cls_sub hC' hx ((hQ y.1).mp y.2)
  exact hy

private theorem closed_iff {D : Type} [Finite D] {f g : Perm D} {C : D → Prop}
    (hC : Closed f g C) : (∀ d, C (f d) ↔ C d) ∧ (∀ d, C (g d) ↔ C d) := by
  constructor
  · intro d
    exact ⟨fun h => by simpa using closed_symm (fun y hy => (hC y hy).1) _ h,
      fun h => (hC d h).1⟩
  · intro d
    exact ⟨fun h => by simpa using closed_symm (fun y hy => (hC y hy).2) _ h,
      fun h => (hC d h).2⟩

namespace AMap

variable {D : Type} (M : AMap D)

private theorem card_vertex_eq [Finite D] (hS : M.Simple) :
    Nat.card (OrbitClass M.vertex) = M.inner + M.perim := by
  rw [M.natCard_vertex, hS]

private theorem t12_of_perim (h : 2 ≤ M.perim) : M.t1 ≠ M.t2 := by
  intro h12
  have hfix : M.face M.t2 = M.t2 := by
    have := M.face_t1
    rwa [h12] at this
  have hone : M.perim = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨M.t2, M.isExt_t2⟩⟩⟩
    have ha : M.t2 = a.1 := a.2.eq_of_left hfix
    have hb : M.t2 = b.1 := b.2.eq_of_left hfix
    rw [← ha, ← hb]
  omega

/-- A simple boundary through an external root edge is the single edge. -/
private theorem card_eq_two_of_isExt_root [Finite D] (hM : M.Valid) (hS : M.Simple)
    (h : M.IsExt M.root) : Nat.card D = 2 := by
  obtain ⟨hi, hf, hc, _⟩ := hM
  rw [simple_iff] at hS
  have hA : M.IsExt (M.edge M.root) := M.isExt_edge_root
  have hσR : M.vertex M.root = M.root := by
    have hext : M.IsExt (M.vertex M.root) := by
      have := (M.isExt_face_iff (M.edge M.root)).mpr hA
      rwa [face_apply, hi] at this
    exact (hS _ _ h hext (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))).symm
  have hσA : M.vertex (M.edge M.root) = M.edge M.root := by
    have hext : M.IsExt (M.vertex (M.edge M.root)) := (M.isExt_face_iff M.root).mpr h
    exact (hS _ _ hA hext (Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _))).symm
  rw [rc_iff] at hc
  have hall := hc (fun d => d = M.root ∨ d = M.edge M.root) (by
    rintro d (rfl | rfl)
    · exact ⟨Or.inr rfl, Or.inl hσR⟩
    · exact ⟨Or.inl (hi _), Or.inr hσA⟩) M.root (Or.inl rfl)
  apply Nat.card_eq_two_iff.mpr
  refine ⟨M.root, M.edge M.root, (hf M.root).symm, ?_⟩
  ext d
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact hall d

end AMap

/-- The rotation-system connectivity of a map follows from that of its insertion. -/
private theorem ins_rc {D : Type} [Fintype D] [DecidableEq D] {M : AMap D}
    (h : RotationConnected (ins M).edge (ins M).vertex) : RotationConnected M.edge M.vertex := by
  let K := Cls M.edge M.vertex M.t1
  have hK := cls_closed M.edge M.vertex M.t1
  have hKv : ∀ a b, K a → M.vertex.SameCycle a b → K b :=
    fun a b ha hab => closed_sameCycle (fun z hz => (hK z hz).2) ha hab
  have hKface : ∀ a, K a → K (M.face a) := fun a ha => (hK _ (hK a ha).1).2
  have hKt1 : K M.t1 := cls_self _ _ _
  have hKt2 : K M.t2 := by
    have := hKface _ hKt1
    rwa [M.face_t1] at this
  let C : D ⊕ Bool → Prop := fun y => Sum.elim K (fun _ => True) y
  have hC : Closed (ins M).edge (ins M).vertex C := by
    intro y hy
    constructor
    · rcases y with x | b
      · exact (hK x hy).1
      · trivial
    · rcases y with x | b
      · rcases hz : (ins M).vertex (Sum.inl x) with w | b
        · have hs : (ins M).vertex.SameCycle (Sum.inl x) (Sum.inl w) := by
            rw [← hz]
            exact Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _)
          exact hKv _ _ hy ((ins_vertex_inl x w).mp hs)
        · trivial
      · cases b
        · have hv : (ins M).vertex (Sum.inr false) = Sum.inl M.t1 := by
            change Equiv.swap (Sum.inr true) (insX M) (ins0 M (Sum.inr false)) = _
            rw [show ins0 M (Sum.inr false) = Sum.inl M.t1 by
              exact Equiv.swap_apply_left (Sum.inr false) (Sum.inl M.t1)]
            exact Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t1 M).symm
          change C ((ins M).vertex (Sum.inr false))
          rw [hv]
          exact hKt1
        · have hv : (ins M).vertex (Sum.inr true) = insX M := by
            change Equiv.swap (Sum.inr true) (insX M) (ins0 M (Sum.inr true)) = _
            rw [ins0_fix_rI, Equiv.swap_apply_left]
          change C ((ins M).vertex (Sum.inr true))
          rw [hv, insX_eq]
          by_cases h1 : M.face M.t2 = M.t1
          · rw [h1, Equiv.swap_apply_right]
            trivial
          · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h1)]
            exact hKface _ hKt2
  rw [rc_iff] at h ⊢
  have hall : ∀ x, K x := fun x => h C hC (Sum.inr true) trivial (Sum.inl x)
  intro C' hC' c₀ hc₀ y
  exact cls_sub hC' (cls_sub hC' hc₀ (cls_symm (hall c₀))) (hall y)

namespace AIso

private theorem card_vertex {D E : Type} {M : AMap D} {N : AMap E} (h : AIso M N) :
    Nat.card (OrbitClass M.vertex) = Nat.card (OrbitClass N.vertex) := by
  obtain ⟨e, _, hv, _⟩ := h
  exact card_orbit_conj e hv

private theorem card_face {D E : Type} {M : AMap D} {N : AMap E} (h : AIso M N) :
    Nat.card (OrbitClass M.face) = Nat.card (OrbitClass N.face) := by
  obtain ⟨e, he, hv, _⟩ := h
  exact card_orbit_conj e (iso_face he hv)

end AIso

/-! ### Deleting the root edge -/

section Del

variable {D : Type} (M : AMap D)

/-- The darts other than those of the root edge. -/
private def dP (d : D) : Prop := d ≠ M.root ∧ d ≠ M.edge M.root

/-- The vertex rotation with both root darts removed. -/
private def delV [DecidableEq D] : Perm D :=
  Equiv.swap (M.edge M.root) (M.face M.root) * (Equiv.swap M.root (M.vertex M.root) * M.vertex)

/-- Hypotheses under which the root edge can be deleted. -/
private structure DelHyp : Prop where
  inv : ∀ d, M.edge (M.edge d) = d
  fpf : ∀ d, M.edge d ≠ d
  notExt : ¬ M.IsExt M.root
  face3 : M.face (M.face (M.face M.root)) = M.root
  ne1 : M.face M.root ≠ M.root
  ne2 : M.face (M.face M.root) ≠ M.root
  ne12 : M.face (M.face M.root) ≠ M.face M.root

variable {M}

private theorem DelHyp.of [Finite D] (hM : M.Valid) (hT : M.Tri) (hr : ¬ M.IsExt M.root) :
    DelHyp M := by
  have h3 := (M.tri_iff.mp hT) M.root hr
  obtain ⟨h1, h2, h4, h5⟩ := deg_three M.face M.root h3
  exact ⟨hM.1, hM.2.1, hr, h1, h2, h4, h5⟩

private theorem dh_ne {a b : D} (ha : M.IsExt a) (hb : ¬ M.IsExt b) : b ≠ a :=
  fun hab => hb (hab ▸ ha)

private theorem dh_notExt_t1 (h : DelHyp M) : ¬ M.IsExt (M.face M.root) :=
  fun hx => h.notExt ((M.isExt_face_iff _).mp hx)

private theorem dh_notExt_t2 (h : DelHyp M) : ¬ M.IsExt (M.face (M.face M.root)) :=
  fun hx => dh_notExt_t1 h ((M.isExt_face_iff _).mp hx)

private theorem dh_isExt_X (h : DelHyp M) : M.IsExt (M.vertex M.root) := by
  have := (M.isExt_face_iff (M.edge M.root)).mpr M.isExt_edge_root
  rwa [AMap.face_apply, h.inv] at this

private theorem delV_R [DecidableEq D] (h : DelHyp M) : delV M M.root = M.root := by
  simp only [delV, Perm.mul_apply, Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne (fun h' => h.fpf _ h'.symm) h.ne1.symm

private theorem delV_A [DecidableEq D] (h : DelHyp M) :
    delV M (M.edge M.root) = M.edge M.root := by
  simp only [delV, Perm.mul_apply]
  change Equiv.swap _ _ (Equiv.swap _ _ (M.face M.root)) = _
  rw [Equiv.swap_apply_of_ne_of_ne h.ne1 (dh_ne (dh_isExt_X h) (dh_notExt_t1 h)),
    Equiv.swap_apply_right]

private theorem dP_delV [DecidableEq D] (h : DelHyp M) (d : D) :
    dP M (delV M d) ↔ dP M d := by
  unfold dP
  have hR := delV_R h
  have hA := delV_A h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h' => h1 (by rw [h', hR]), fun h' => h2 (by rw [h', hA])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h' => h1 ((delV M).injective (h'.trans hR.symm)),
      fun h' => h2 ((delV M).injective (h'.trans hA.symm))⟩

private theorem dP_edge (h : DelHyp M) (d : D) : dP M (M.edge d) ↔ dP M d := by
  unfold dP
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h' => h2 (by rw [h']), fun h' => h1 (by rw [h', h.inv])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h' => h2 (by rw [← h', h.inv]), fun h' => h1 (M.edge.injective h')⟩

private theorem dP_root' (h : DelHyp M) : dP M (M.edge (M.face (M.face M.root))) := by
  constructor
  · intro h'
    have h2 : M.face (M.face M.root) = M.edge M.root := by
      rw [← h.inv (M.face (M.face M.root)), h']
    exact dh_ne M.isExt_edge_root (dh_notExt_t2 h) h2
  · intro h'
    exact h.ne2 (M.edge.injective h')

private instance [DecidableEq D] : DecidablePred (dP M) :=
  fun d => inferInstanceAs (Decidable (d ≠ M.root ∧ d ≠ M.edge M.root))

/-- The map with its root edge deleted, rooted at the reverse of the third root-face dart. -/
private def del [DecidableEq D] (h : DelHyp M) : AMap {d // dP M d} where
  edge := M.edge.subtypePerm (dP_edge h)
  vertex := (delV M).subtypePerm (dP_delV h)
  root := ⟨M.edge (M.face (M.face M.root)), dP_root' h⟩

private theorem dP_t1 (h : DelHyp M) : dP M (M.face M.root) :=
  ⟨h.ne1, dh_ne M.isExt_edge_root (dh_notExt_t1 h)⟩

private theorem dP_t2 (h : DelHyp M) : dP M (M.face (M.face M.root)) :=
  ⟨h.ne2, dh_ne M.isExt_edge_root (dh_notExt_t2 h)⟩

section DelFacts

variable [DecidableEq D]

private theorem del_t2 (h : DelHyp M) : (del h).t2 = ⟨M.face (M.face M.root), dP_t2 h⟩ :=
  Subtype.ext (h.inv _)

omit [DecidableEq D] in
private theorem del_face_val [DecidableEq D] (h : DelHyp M) (d : {d // dP M d}) :
    ((del h).face d).1 = delV M (M.edge d.1) := rfl

private theorem del_face_t1 (h : DelHyp M) : (del h).face ⟨M.face M.root, dP_t1 h⟩ =
    ⟨M.face (M.face M.root), dP_t2 h⟩ := by
  apply Subtype.ext
  rw [del_face_val]
  simp only [delV, Perm.mul_apply]
  change Equiv.swap _ _ (Equiv.swap _ _ (M.face (M.face M.root))) = _
  rw [Equiv.swap_apply_of_ne_of_ne h.ne2 (dh_ne (dh_isExt_X h) (dh_notExt_t2 h)),
    Equiv.swap_apply_of_ne_of_ne (dh_ne M.isExt_edge_root (dh_notExt_t2 h)) h.ne12]

private theorem del_t1 (h : DelHyp M) : (del h).t1 = ⟨M.face M.root, dP_t1 h⟩ := by
  show (del h).face.symm (del h).t2 = _
  rw [Equiv.symm_apply_eq, del_t2, del_face_t1]

private theorem del_t12 (h : DelHyp M) : (del h).t1 ≠ (del h).t2 := by
  rw [del_t1, del_t2]
  intro h'
  exact h.ne12 (congrArg Subtype.val h').symm

private theorem del_face_t2_val (h : DelHyp M) : ((del h).face (del h).t2).1 =
    Equiv.swap (M.edge M.root) (M.face M.root) (M.vertex M.root) := by
  rw [del_face_val, del_t2]
  simp only [delV, Perm.mul_apply]
  change Equiv.swap _ _ (Equiv.swap _ _ (M.face (M.face (M.face M.root)))) = _
  rw [h.face3, Equiv.swap_apply_left]

/-- Darts of the insertion of the deleted map. -/
private def delE (h : DelHyp M) : {d // dP M d} ⊕ Bool ≃ D where
  toFun := Sum.elim Subtype.val (fun b => if b then M.root else M.edge M.root)
  invFun d := if h1 : d = M.root then Sum.inr true else
    if h2 : d = M.edge M.root then Sum.inr false else Sum.inl ⟨d, h1, h2⟩
  left_inv y := by
    rcases y with ⟨d, h1, h2⟩ | b
    · simp [h1, h2]
    · cases b
      · simp [(h.fpf M.root)]
      · simp
  right_inv d := by
    by_cases h1 : d = M.root
    · subst h1
      simp
    by_cases h2 : d = M.edge M.root
    · subst h2
      simp [h1]
    · simp [h1, h2]

private theorem ins_del_aiso (h : DelHyp M) : AIso (ins (del h)) M := by
  have hE : ∀ y, delE h (Perm.sumCongr (del h).vertex 1 y) = delV M (delE h y) := by
    rintro (d | b)
    · rfl
    · cases b
      · exact (delV_A h).symm
      · exact (delV_R h).symm
  have hR : delE h (Sum.inr true) = M.root := rfl
  have hA : delE h (Sum.inr false) = M.edge M.root := rfl
  have hT1 : delE h (Sum.inl (del h).t1) = M.face M.root := by rw [del_t1]; rfl
  have hX : delE h (insX (del h)) = M.vertex M.root := by
    rw [insX_eq, equiv_swap, hA, hT1]
    change Equiv.swap _ _ ((del h).face (del h).t2).1 = _
    rw [del_face_t2_val, Equiv.swap_apply_self]
  refine ⟨delE h, ?_, ?_, rfl⟩
  · rintro (d | b)
    · rfl
    · cases b
      · exact (h.inv M.root).symm
      · rfl
  · intro y
    simp only [ins, ins0, Perm.mul_apply]
    rw [equiv_swap, equiv_swap, hE, hR, hX, hA, hT1]
    simp only [delV, Perm.mul_apply, Equiv.swap_apply_self]

variable [Fintype D]

private theorem del_valid (h : DelHyp M) (hM : M.Valid) : (del h).Valid := by
  have hiso := ins_del_aiso h
  have hins : (ins (del h)).Valid := hiso.symm.valid hM
  refine ⟨fun d => Subtype.ext (h.inv d.1), fun d hd => h.fpf d.1 (congrArg Subtype.val hd),
    ins_rc hins.2.2.1, ?_⟩
  have hg := hM.2.2.2
  have hc := hiso.card_eq
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc
  rw [← hiso.card_vertex, ← hiso.card_face, ins_card_vertex, ins_card_face (del_t12 h)] at hg
  omega

private theorem del_perim (h : DelHyp M) : (del h).perim = M.perim + 1 := by
  have := ins_perim (del_t12 h)
  rw [(ins_del_aiso h).perim_eq] at this
  omega

private theorem del_tri (h : DelHyp M) (hT : M.Tri) : (del h).Tri :=
  (ins_tri_iff (del_t12 h)).mp ((ins_del_aiso h).tri_iff.mpr hT)

private theorem del_inj (h : DelHyp M) (hS : M.Simple) : ∀ x y, (del h).IsExt x →
    (del h).IsExt y → x ≠ (del h).t2 → y ≠ (del h).t2 → (del h).vertex.SameCycle x y →
      x = y :=
  (ins_simple_iff (del_t12 h)).mp ((ins_del_aiso h).simple_iff.mpr hS)

private theorem del_vInner_iff (h : DelHyp M) : M.VInner ↔ ∀ x, (del h).IsExt x →
    x ≠ (del h).t2 → ¬ (del h).vertex.SameCycle (del h).t2 x := by
  rw [← (ins_del_aiso h).vInner_iff, ins_vInner_iff (del_t12 h)]

private theorem del_card_vertex (h : DelHyp M) :
    Nat.card (OrbitClass (del h).vertex) = Nat.card (OrbitClass M.vertex) := by
  rw [← ins_card_vertex, (ins_del_aiso h).card_vertex]

end DelFacts

end Del

/-! ### Case (A): the third vertex is inner -/

private theorem decomp_A {D : Type} [Fintype D] [DecidableEq D] {M : AMap D} (hM : M.Valid)
    (hS : M.Simple) (hT : M.Tri) (hr : ¬ M.IsExt M.root) (hV : M.VInner) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : AMap D'), M'.Valid ∧
      M'.Simple ∧ M'.Tri ∧ M'.perim = M.perim + 1 ∧ M'.inner + 1 = M.inner ∧
      AIso (ins M') M := by
  classical
  have h := DelHyp.of hM hT hr
  refine ⟨_, inferInstance, inferInstance, del h, del_valid h hM, ?_, del_tri h hT,
    del_perim h, ?_, ins_del_aiso h⟩
  · rw [AMap.simple_iff]
    intro x y hx hy hxy
    have hinj := del_inj h hS
    have hv := (del_vInner_iff h).mp hV
    by_cases hx2 : x = (del h).t2
    · by_cases hy2 : y = (del h).t2
      · rw [hx2, hy2]
      · subst hx2
        exact absurd hxy (hv y hy hy2)
    · by_cases hy2 : y = (del h).t2
      · subst hy2
        exact absurd hxy.symm (hv x hx hx2)
      · exact hinj x y hx hy hx2 hy2 hxy
  · have hS' : (del h).Simple := by
      rw [AMap.simple_iff]
      intro x y hx hy hxy
      have hinj := del_inj h hS
      have hv := (del_vInner_iff h).mp hV
      by_cases hx2 : x = (del h).t2
      · by_cases hy2 : y = (del h).t2
        · rw [hx2, hy2]
        · subst hx2
          exact absurd hxy (hv y hy hy2)
      · by_cases hy2 : y = (del h).t2
        · subst hy2
          exact absurd hxy.symm (hv x hx hx2)
        · exact hinj x y hx hy hx2 hy2 hxy
    have h1 := M.card_vertex_eq hS
    have h2 := (del h).card_vertex_eq hS'
    rw [del_card_vertex, del_perim] at h2
    omega

/-! ### Splitting at a pinch vertex -/

section Split

variable {D : Type} [DecidableEq D] {M : AMap D} {g : D}

/-- The unglued vertex rotation. -/
private def splitV (M : AMap D) (g : D) : Perm D := Equiv.swap M.t2 g * M.vertex

/-- The unglued map. -/
private def splitM (M : AMap D) (g : D) : AMap D := ⟨M.edge, splitV M g, M.root⟩

private theorem splitM_face (M : AMap D) (g : D) :
    (splitM M g).face = Equiv.swap M.t2 g * M.face := by
  ext d
  rfl

/-- The predicate of the part containing `t2`. -/
private def sP (M : AMap D) (g : D) : D → Prop := Cls M.edge (splitV M g) M.t2

private theorem sP_closed (M : AMap D) (g : D) : Closed M.edge (splitV M g) (sP M g) :=
  cls_closed _ _ _

section Finite

variable [Finite D]

private theorem sP_edge (M : AMap D) (g : D) (d : D) : sP M g (M.edge d) ↔ sP M g d :=
  (closed_iff (sP_closed M g)).1 d

private theorem sP_vertex (M : AMap D) (g : D) (d : D) :
    sP M g (splitV M g d) ↔ sP M g d :=
  (closed_iff (sP_closed M g)).2 d

private theorem sP_face (M : AMap D) (g : D) (d : D) :
    sP M g ((splitM M g).face d) ↔ sP M g d := by
  change sP M g (splitV M g (M.edge d)) ↔ _
  rw [sP_vertex, sP_edge]

private theorem sP_sameCycle (M : AMap D) (g : D) {a b : D} (ha : sP M g a)
    (hab : (splitM M g).face.SameCycle a b) : sP M g b :=
  closed_sameCycle (fun z hz => (sP_face M g z).mpr hz) ha hab

end Finite

/-- Data of a split at the pinch vertex. -/
private structure SplitHyp (M : AMap D) (g : D) : Prop where
  valid : M.Valid
  tri : M.Tri
  t12 : M.t1 ≠ M.t2
  inj : ∀ x y, M.IsExt x → M.IsExt y → x ≠ M.t2 → y ≠ M.t2 → M.vertex.SameCycle x y → x = y
  ext : M.IsExt g
  ne : g ≠ M.t2
  sc : M.vertex.SameCycle M.t2 g

private theorem split_face_t1 (M : AMap D) (g : D) : (splitM M g).face M.t1 = g := by
  rw [splitM_face, Perm.mul_apply, M.face_t1, Equiv.swap_apply_left]

section Fintype

variable [Fintype D]

private theorem split_cover (h : SplitHyp M g) (d : D) :
    sP M g d ∨ Cls M.edge (splitV M g) g d := by
  have hc := h.valid.2.2.1
  rw [rc_iff] at hc
  have hcl : Closed M.edge (splitV M g) (fun d => sP M g d ∨ Cls M.edge (splitV M g) g d) := by
    intro y hy
    rcases hy with hy | hy
    · exact ⟨Or.inl (sP_closed M g y hy).1, Or.inl (sP_closed M g y hy).2⟩
    · exact ⟨Or.inr (cls_closed _ _ _ y hy).1, Or.inr (cls_closed _ _ _ y hy).2⟩
  apply hc (fun d => sP M g d ∨ Cls M.edge (splitV M g) g d) _ M.t2 (Or.inl (cls_self _ _ _))
  intro x hx
  refine ⟨(hcl x hx).1, ?_⟩
  have hv : M.vertex x = Equiv.swap M.t2 g (splitV M g x) := by
    simp only [splitV, Perm.mul_apply, Equiv.swap_apply_self]
  rw [hv]
  have hs := (hcl x hx).2
  by_cases h1 : splitV M g x = M.t2
  · rw [h1, Equiv.swap_apply_left]
    exact Or.inr (cls_self _ _ _)
  by_cases h2 : splitV M g x = g
  · rw [h2, Equiv.swap_apply_right]
    exact Or.inl (cls_self _ _ _)
  rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem split_card_vertex (h : SplitHyp M g) :
    Nat.card (OrbitClass (splitV M g)) = Nat.card (OrbitClass M.vertex) + 1 :=
  card_split h.ne.symm h.sc

private theorem split_card_face (h : SplitHyp M g) :
    Nat.card (OrbitClass (splitM M g).face) = Nat.card (OrbitClass M.face) + 1 := by
  rw [splitM_face]
  exact card_split h.ne.symm h.ext

private theorem split_not_g (h : SplitHyp M g) : ¬ sP M g g := by
  intro hg
  have hall : ∀ d, sP M g d := by
    intro d
    rcases split_cover h d with hd | hd
    · exact hd
    · exact cls_sub (sP_closed M g) hg hd
  have hc : RotationConnected M.edge (splitV M g) := by
    rw [rc_iff]
    intro C hC c₀ hc₀ y
    exact cls_sub hC (cls_sub hC hc₀ (cls_symm (hall c₀))) (hall y)
  have he := card_orbitClass_add_card_orbitClass_le M.edge (splitV M g) h.valid.1
    h.valid.2.1 hc
  have hg := h.valid.2.2.2
  have h1 := split_card_vertex h
  have h2 := split_card_face h
  change 2 * (Nat.card (OrbitClass (splitV M g)) +
    Nat.card (OrbitClass (splitM M g).face)) ≤ _ at he
  omega

private theorem split_compl_iff (h : SplitHyp M g) (d : D) :
    ¬ sP M g d ↔ Cls M.edge (splitV M g) g d := by
  constructor
  · intro hd
    exact (split_cover h d).resolve_left hd
  · intro hd hP
    exact split_not_g h (cls_sub (sP_closed M g) hP (cls_symm hd))

private theorem split_not_t1 (h : SplitHyp M g) : ¬ sP M g M.t1 := by
  intro ht
  apply split_not_g h
  have := (sP_face M g M.t1).mpr ht
  rwa [split_face_t1] at this

private theorem split_isExt (h : SplitHyp M g) (d : D) : M.IsExt d ↔
    (splitM M g).face.SameCycle M.t2 d ∨ (splitM M g).face.SameCycle M.t1 d := by
  have hab : M.face.SameCycle M.t2 g := h.ext
  have hgt1 : (splitM M g).face.SameCycle M.t1 g := by
    have := Perm.sameCycle_apply_right.mpr (SameCycle.refl (splitM M g).face M.t1)
    rwa [split_face_t1] at this
  constructor
  · intro hd
    have hd' : M.face.SameCycle M.t2 d := hd
    rcases split_endpoints (b := g) hd' with h' | h'
    · left
      rw [splitM_face]
      exact h'
    · right
      exact hgt1.trans (by rw [splitM_face]; exact h')
  · rintro (h' | h')
    · rw [splitM_face] at h'
      exact split_imp hab h'
    · rw [splitM_face] at h'
      exact (M.isExt_iff_t1 _).mp (split_imp hab h')

/-- The part containing `t2`. -/
private def sT₁ (M : AMap D) (g : D) : AMap {d // sP M g d} where
  edge := M.edge.subtypePerm (sP_edge M g)
  vertex := (splitV M g).subtypePerm (sP_vertex M g)
  root := ⟨M.edge M.t2, (sP_edge M g _).mpr (cls_self _ _ _)⟩

/-- The part containing `t1`. -/
private def sT₂ (h : SplitHyp M g) : AMap {d // ¬ sP M g d} where
  edge := M.edge.subtypePerm (fun d => (sP_edge M g d).not)
  vertex := (splitV M g).subtypePerm (fun d => (sP_vertex M g d).not)
  root := ⟨M.edge M.t1, (sP_edge M g _).not.mpr (split_not_t1 h)⟩

private theorem sT₁_face (M : AMap D) (g : D) :
    (sT₁ M g).face = (splitM M g).face.subtypePerm (sP_face M g) :=
  Equiv.ext fun _ => Subtype.ext rfl

private theorem sT₂_face (h : SplitHyp M g) :
    (sT₂ h).face = (splitM M g).face.subtypePerm (fun d => (sP_face M g d).not) :=
  Equiv.ext fun _ => Subtype.ext rfl

private theorem sT₁_isExt (h : SplitHyp M g) (d : {d // sP M g d}) :
    (sT₁ M g).IsExt d ↔ (splitM M g).face.SameCycle M.t2 d.1 := by
  unfold AMap.IsExt
  rw [sT₁_face, Perm.sameCycle_subtypePerm]
  change (splitM M g).face.SameCycle (M.edge (M.edge M.t2)) d.1 ↔ _
  rw [h.valid.1]

private theorem sT₂_isExt (h : SplitHyp M g) (d : {d // ¬ sP M g d}) :
    (sT₂ h).IsExt d ↔ (splitM M g).face.SameCycle M.t1 d.1 := by
  unfold AMap.IsExt
  rw [sT₂_face, Perm.sameCycle_subtypePerm]
  change (splitM M g).face.SameCycle (M.edge (M.edge M.t1)) d.1 ↔ _
  rw [h.valid.1]

private theorem sT₁_valid (h : SplitHyp M g) : (sT₁ M g).Valid ∧ (sT₂ h).Valid := by
  classical
  have hc₁ : RotationConnected (sT₁ M g).edge (sT₁ M g).vertex :=
    rc_subtype_cls (fun _ => Iff.rfl) (sP_edge M g) (sP_vertex M g)
  have hc₂ : RotationConnected (sT₂ h).edge (sT₂ h).vertex :=
    rc_subtype_cls (split_compl_iff h) (fun d => (sP_edge M g d).not)
      (fun d => (sP_vertex M g d).not)
  have hi₁ : ∀ d, (sT₁ M g).edge ((sT₁ M g).edge d) = d :=
    fun d => Subtype.ext (h.valid.1 d.1)
  have hi₂ : ∀ d, (sT₂ h).edge ((sT₂ h).edge d) = d := fun d => Subtype.ext (h.valid.1 d.1)
  have hf₁ : ∀ d, (sT₁ M g).edge d ≠ d :=
    fun d hd => h.valid.2.1 d.1 (congrArg Subtype.val hd)
  have hf₂ : ∀ d, (sT₂ h).edge d ≠ d := fun d hd => h.valid.2.1 d.1 (congrArg Subtype.val hd)
  have e₁ := card_orbitClass_add_card_orbitClass_le _ _ hi₁ hf₁ hc₁
  have e₂ := card_orbitClass_add_card_orbitClass_le _ _ hi₂ hf₂ hc₂
  change 2 * (Nat.card (OrbitClass (sT₁ M g).vertex) +
    Nat.card (OrbitClass (sT₁ M g).face)) ≤ _ at e₁
  change 2 * (Nat.card (OrbitClass (sT₂ h).vertex) +
    Nat.card (OrbitClass (sT₂ h).face)) ≤ _ at e₂
  have hv := card_orbit_split (splitV M g) (sP M g) (sP_vertex M g)
  have hf := card_orbit_split (splitM M g).face (sP M g) (sP_face M g)
  rw [← sT₁_face, ← sT₂_face h] at hf
  change _ = Nat.card (OrbitClass (sT₁ M g).vertex) +
    Nat.card (OrbitClass (sT₂ h).vertex) at hv
  have hcard : Nat.card D = Nat.card {d // sP M g d} + Nat.card {d // ¬ sP M g d} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (sP M g))).symm
  have hg := h.valid.2.2.2
  have h1 := split_card_vertex h
  have h2 := split_card_face h
  exact ⟨⟨hi₁, hf₁, hc₁, by omega⟩, ⟨hi₂, hf₂, hc₂, by omega⟩⟩

private theorem split_perim (h : SplitHyp M g) :
    (sT₁ M g).perim + (sT₂ h).perim = M.perim := by
  classical
  unfold AMap.perim
  rw [card_split_pred (fun d => M.IsExt d) (sP M g)]
  congr 1
  · rw [← card_subtype_sub (sP M g) (fun d => M.IsExt d ∧ sP M g d) (fun _ h' => h'.2)]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun d => ?_
    rw [sT₁_isExt h]
    constructor
    · intro hd
      exact ⟨(split_isExt h _).mpr (Or.inl hd), d.2⟩
    · rintro ⟨hd, _⟩
      rcases (split_isExt h _).mp hd with hd' | hd'
      · exact hd'
      · exact absurd (sP_sameCycle M g d.2 hd'.symm) (split_not_t1 h)
  · rw [← card_subtype_sub (fun d => ¬ sP M g d) (fun d => M.IsExt d ∧ ¬ sP M g d)
      (fun _ h' => h'.2)]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun d => ?_
    rw [sT₂_isExt h]
    constructor
    · intro hd
      exact ⟨(split_isExt h _).mpr (Or.inr hd), d.2⟩
    · rintro ⟨hd, _⟩
      rcases (split_isExt h _).mp hd with hd' | hd'
      · exact absurd (sP_sameCycle M g (cls_self _ _ _) hd') d.2
      · exact hd'

end Fintype

end Split

end BGW.RandomMaps.RootDecomposition
