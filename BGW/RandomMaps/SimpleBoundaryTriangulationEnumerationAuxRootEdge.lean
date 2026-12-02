/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMaps

/-!
# Root-edge insertion and vertex gluing

Private constructions for Krikun's root-edge decomposition [Krikun2007, §2.1]. `ins` adds a root
edge cutting a triangle off the external face, two corners apart; `glue` identifies a boundary
vertex of one map with a boundary vertex of another. The boundary observables of both
constructions are computed from those of their inputs.
-/

noncomputable section

namespace BGW.RandomMaps.RootDecomposition

open Equiv Equiv.Perm

/-! ### Small facts -/

private theorem sc_step {α : Type} (f : Perm α) (x : α) : f.SameCycle x (f x) :=
  Perm.sameCycle_apply_right.mpr (SameCycle.refl f x)

private theorem bool_sameCycle (a b : Bool) :
    (Equiv.swap true false : Perm Bool).SameCycle a b := by
  have h : ∀ c : Bool, (Equiv.swap true false : Perm Bool).SameCycle true c := by
    intro c
    cases c
    · exact ⟨1, by simp⟩
    · exact SameCycle.refl _ _
  exact (h a).symm.trans (h b)

private theorem card_three {α : Type} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Nat.card {z // z = a ∨ z = b ∨ z = c} = 3 := by
  have h : Nat.card {z // z = a ∨ z = b ∨ z = c} = Nat.card ({a, b, c} : Set α) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => by simp)
  rw [h, Nat.card_coe_set_eq]
  exact Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

private theorem card_class_congr {α : Type} {f : Perm α} {y y' : α} (h : f.SameCycle y y') :
    Nat.card {z // f.SameCycle y z} = Nat.card {z // f.SameCycle y' z} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun hz => h.symm.trans hz,
    fun hz => h.trans hz⟩)

private theorem card_inl_class {α β : Type} (P : α → Prop) :
    Nat.card {z : α ⊕ β // ∃ x, z = Sum.inl x ∧ P x} = Nat.card {x // P x} := by
  symm
  apply Nat.card_eq_of_bijective (fun x : {x // P x} => (⟨Sum.inl x.1, x.1, rfl, x.2⟩ :
    {z : α ⊕ β // ∃ x, z = Sum.inl x ∧ P x}))
  constructor
  · intro a b h
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  · rintro ⟨z, x, rfl, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem card_inr_class {α β : Type} (P : β → Prop) :
    Nat.card {z : α ⊕ β // ∃ x, z = Sum.inr x ∧ P x} = Nat.card {x // P x} := by
  symm
  apply Nat.card_eq_of_bijective (fun x : {x // P x} => (⟨Sum.inr x.1, x.1, rfl, x.2⟩ :
    {z : α ⊕ β // ∃ x, z = Sum.inr x ∧ P x}))
  constructor
  · intro a b h
    exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
  · rintro ⟨z, x, rfl, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-! ### Root data -/

namespace AMap

variable {D : Type} (M : AMap D)

/-- The first external dart, `edge root`. -/
private def t2 : D := M.edge M.root

/-- The external dart before `t2`. -/
private def t1 : D := M.face.symm M.t2

private theorem face_t1 : M.face M.t1 = M.t2 := by simp [t1]

private theorem isExt_t2 : M.IsExt M.t2 := SameCycle.refl _ _

private theorem isExt_t1 : M.IsExt M.t1 := by
  have h := (M.isExt_face_iff M.t1).mp
  rw [face_t1] at h
  exact h M.isExt_t2

private theorem isExt_iff_t1 (x : D) : M.face.SameCycle M.t1 x ↔ M.IsExt x := by
  have h : M.face.SameCycle M.t2 M.t1 := by
    rw [← face_t1]
    exact (sc_step M.face M.t1).symm
  exact ⟨fun hx => h.trans hx, fun hx => h.symm.trans hx⟩

end AMap

/-! ### Root-edge insertion -/

section Ins

variable {D : Type} [DecidableEq D] (M : AMap D)

/-- The vertex rotation after inserting the reverse root dart before `t1`. -/
private def ins0 : Perm (D ⊕ Bool) :=
  Equiv.swap (Sum.inr false) (Sum.inl M.t1) * Perm.sumCongr M.vertex 1

/-- The dart after the new root dart around its origin. -/
private def insX : D ⊕ Bool := ins0 M (Sum.inl (M.edge M.t2))

/-- Insert a root edge from the target of `t2` to the origin of `t1`, cutting off the triangle
`(root, t1, t2)`. -/
private def ins : AMap (D ⊕ Bool) where
  edge := Perm.sumCongr M.edge (Equiv.swap true false)
  vertex := Equiv.swap (Sum.inr true) (insX M) * ins0 M
  root := Sum.inr true

/-- The face permutation before splitting off the triangle. -/
private def psi : Perm (D ⊕ Bool) :=
  Equiv.swap (Sum.inr false) (Sum.inl M.t1) * Perm.sumCongr M.face (Equiv.swap true false)

private theorem ins_face : (ins M).face = Equiv.swap (Sum.inr true) (insX M) * psi M := by
  ext y
  rcases y with x | b <;> rfl

private theorem insX_eq :
    insX M = Equiv.swap (Sum.inr false) (Sum.inl M.t1) (Sum.inl (M.face M.t2)) := rfl

private theorem insX_ne_rI : insX M ≠ Sum.inr true := by
  rw [insX_eq]
  intro h
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h
  cases h

private theorem insX_ne_t1 : insX M ≠ Sum.inl M.t1 := by
  rw [insX_eq]
  intro h
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
  cases h

variable {M}

private theorem insX_ne_t2 (h12 : M.t1 ≠ M.t2) : insX M ≠ Sum.inl M.t2 := by
  rw [insX_eq]
  intro h
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (by simp)
    (by simpa using h12.symm)] at h
  have h' : M.face M.t2 = M.t2 := Sum.inl_injective h
  apply h12
  show M.face.symm M.t2 = M.t2
  rw [Equiv.symm_apply_eq]
  exact h'.symm

variable (M)

private theorem psi_rI : psi M (Sum.inr true) = Sum.inl M.t1 := by
  simp [psi]

private theorem psi_aI : psi M (Sum.inr false) = Sum.inr true := by
  show Equiv.swap (Sum.inr false) (Sum.inl M.t1) (Sum.inr (Equiv.swap true false false)) = _
  rw [Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

variable {M}

private theorem psi_t1 (h12 : M.t1 ≠ M.t2) : psi M (Sum.inl M.t1) = Sum.inl M.t2 := by
  simp only [psi, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, AMap.face_t1]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h12.symm)

variable (M)

private theorem psi_t2 : psi M (Sum.inl M.t2) = insX M := rfl

variable {M}

variable (M) in
private theorem insFace_rI : (ins M).face (Sum.inr true) = Sum.inl M.t1 := by
  rw [ins_face, Perm.mul_apply, psi_rI]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t1 M).symm

private theorem insFace_t1 (h12 : M.t1 ≠ M.t2) :
    (ins M).face (Sum.inl M.t1) = Sum.inl M.t2 := by
  rw [ins_face, Perm.mul_apply, psi_t1 h12]
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t2 h12).symm

variable (M)

private theorem insFace_t2 : (ins M).face (Sum.inl M.t2) = Sum.inr true := by
  rw [ins_face, Perm.mul_apply, psi_t2, Equiv.swap_apply_right]

private theorem insFace_aI : (ins M).face (Sum.inr false) = insX M := by
  rw [ins_face, Perm.mul_apply, psi_aI, Equiv.swap_apply_left]

private theorem ins_edge_rI : (ins M).edge (ins M).root = Sum.inr false := rfl

variable {M}

private theorem psi_sameCycle_rI_X (h12 : M.t1 ≠ M.t2) :
    (psi M).SameCycle (Sum.inr true) (insX M) := by
  have h1 := sc_step (psi M) (Sum.inr true)
  rw [psi_rI] at h1
  have h2 := sc_step (psi M) (Sum.inl M.t1)
  rw [psi_t1 h12] at h2
  have h3 := sc_step (psi M) (Sum.inl M.t2)
  rw [psi_t2] at h3
  exact h1.trans (h2.trans h3)

section Fintype

variable [Fintype D]

/-- The triangle cut off by the new root edge. -/
private theorem ins_triangle (h12 : M.t1 ≠ M.t2) (y : D ⊕ Bool) :
    (ins M).face.SameCycle (Sum.inr true) y ↔
      y = Sum.inr true ∨ y = Sum.inl M.t1 ∨ y = Sum.inl M.t2 := by
  constructor
  · intro h
    apply closed_sameCycle (C := fun z => z = Sum.inr true ∨ z = Sum.inl M.t1 ∨
      z = Sum.inl M.t2) _ (Or.inl rfl) h
    rintro z (rfl | rfl | rfl)
    · exact Or.inr (Or.inl (insFace_rI M))
    · exact Or.inr (Or.inr (insFace_t1 h12))
    · exact Or.inl (insFace_t2 M)
  · rintro (rfl | rfl | rfl)
    · exact SameCycle.refl _ _
    · rw [← insFace_rI M]
      exact sc_step _ _
    · have h := (sc_step (ins M).face (Sum.inr true)).trans (sc_step (ins M).face _)
      rwa [insFace_rI M, insFace_t1 h12] at h

omit [DecidableEq D] [Fintype D] in
private theorem psi_merge_not :
    ¬ (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inr false)
      (Sum.inl M.t1) := by
  intro h
  obtain ⟨x, hx, _⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp h
  cases hx

omit [DecidableEq D] [Fintype D] in
private theorem psi0_sameCycle_inr (b : Bool) (z : D ⊕ Bool) :
    (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inr b) z ↔
      ∃ b', z = Sum.inr b' := by
  rw [sumCongr_sameCycle_inr]
  exact ⟨fun ⟨b', h, _⟩ => ⟨b', h⟩, fun ⟨b', h⟩ => ⟨b', h, bool_sameCycle _ _⟩⟩

omit [DecidableEq D] [Fintype D] in
private theorem psi0_sameCycle_t1 (z : D ⊕ Bool) :
    (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inl M.t1) z ↔
      ∃ x, z = Sum.inl x ∧ M.IsExt x := by
  rw [sumCongr_sameCycle_inl]
  simp only [M.isExt_iff_t1]

/-- The merged cycle: the external face of `M` together with the two new darts. -/
private theorem psi_sameCycle (y : D ⊕ Bool) :
    (psi M).SameCycle (Sum.inr true) y ↔
      y = Sum.inr true ∨ y = Sum.inr false ∨ ∃ x, y = Sum.inl x ∧ M.IsExt x := by
  unfold psi
  rw [merge_sameCycle psi_merge_not, psi0_sameCycle_inr, psi0_sameCycle_inr,
    psi0_sameCycle_inr, psi0_sameCycle_t1, psi0_sameCycle_t1]
  constructor
  · rintro (⟨b, rfl⟩ | ⟨_, ⟨b, rfl⟩ | h⟩)
    · cases b <;> simp
    · cases b <;> simp
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | h)
    · exact Or.inl ⟨true, rfl⟩
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inr ⟨Or.inl ⟨true, rfl⟩, Or.inr h⟩

/-- External darts after the insertion. -/
private theorem ins_isExt (h12 : M.t1 ≠ M.t2) (y : D ⊕ Bool) :
    (ins M).IsExt y ↔ y = Sum.inr false ∨
      ∃ x, y = Sum.inl x ∧ M.IsExt x ∧ x ≠ M.t1 ∧ x ≠ M.t2 := by
  have hX : (ins M).face.SameCycle (Sum.inr false) (insX M) := by
    have := sc_step (ins M).face (Sum.inr false)
    rwa [insFace_aI] at this
  have hRX := psi_sameCycle_rI_X h12
  unfold AMap.IsExt
  rw [ins_edge_rI]
  constructor
  · intro h
    have hXy : (ins M).face.SameCycle (insX M) y := hX.symm.trans h
    rw [ins_face] at hXy
    have hψ : (psi M).SameCycle (Sum.inr true) y := hRX.trans (split_imp hRX hXy)
    have hnot : ¬ (ins M).face.SameCycle (Sum.inr true) y := by
      intro hr
      have := (ins_triangle h12 _).mp (hr.trans h.symm)
      rcases this with h' | h' | h' <;> cases h'
    rw [ins_triangle h12] at hnot
    rcases (psi_sameCycle y).mp hψ with rfl | rfl | ⟨x, rfl, hx⟩
    · exact absurd (Or.inl rfl) hnot
    · exact Or.inl rfl
    · refine Or.inr ⟨x, rfl, hx, fun h => hnot (Or.inr (Or.inl (by rw [h]))),
        fun h => hnot (Or.inr (Or.inr (by rw [h])))⟩
  · rintro (rfl | ⟨x, rfl, hx, h1, h2⟩)
    · exact SameCycle.refl _ _
    · have hψ := (psi_sameCycle (Sum.inl x)).mpr (Or.inr (Or.inr ⟨x, rfl, hx⟩))
      rcases split_endpoints (b := insX M) hψ with h | h
      · rw [← ins_face, ins_triangle h12] at h
        rcases h with h | h | h
        · cases h
        · exact absurd (Sum.inl_injective h) h1
        · exact absurd (Sum.inl_injective h) h2
      · rw [← ins_face] at h
        exact hX.trans h

private theorem ins_perim (h12 : M.t1 ≠ M.t2) : (ins M).perim + 1 = M.perim := by
  unfold AMap.perim
  change Nat.card ({y | (ins M).IsExt y} : Set _) + 1 = Nat.card ({x | M.IsExt x} : Set _)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hset : {y | (ins M).IsExt y} =
      insert (Sum.inr false) (Sum.inl '' ({x | M.IsExt x} \ {M.t1, M.t2})) := by
    ext y
    rw [Set.mem_ofPred_eq, ins_isExt h12]
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro (h | ⟨x, rfl, hx, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    · rintro (h | ⟨x, ⟨hx, h1, h2⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, rfl, hx, h1, h2⟩
  rw [hset, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _
    Sum.inl_injective]
  have hsub : ({M.t1, M.t2} : Set D) ⊆ {x | M.IsExt x} := by
    intro x hx
    rcases hx with rfl | rfl
    · exact M.isExt_t1
    · exact M.isExt_t2
  have h := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [Set.ncard_pair h12] at h
  omega

omit [Fintype D] in
private theorem ins0_fix_rI : ins0 M (Sum.inr true) = Sum.inr true := by
  show Equiv.swap (Sum.inr false) (Sum.inl M.t1) (Sum.inr true) = _
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private theorem ins_card_vertex :
    Nat.card (OrbitClass (ins M).vertex) = Nat.card (OrbitClass M.vertex) := by
  have h0 : Nat.card (OrbitClass (Perm.sumCongr M.vertex (1 : Perm Bool))) =
      Nat.card (OrbitClass M.vertex) + 2 := by
    rw [card_orbit_sumCongr, card_orbit_one_bool]
  have h1 : Nat.card (OrbitClass (ins0 M)) + 1 =
      Nat.card (OrbitClass (Perm.sumCongr M.vertex (1 : Perm Bool))) := by
    apply card_merge (by simp)
    intro h
    obtain ⟨x, hx, _⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp h
    cases hx
  have h2 : Nat.card (OrbitClass (ins M).vertex) + 1 = Nat.card (OrbitClass (ins0 M)) := by
    apply card_merge (insX_ne_rI M).symm
    intro h
    exact insX_ne_rI M (h.eq_of_left ins0_fix_rI).symm
  omega

private theorem ins_card_face (h12 : M.t1 ≠ M.t2) :
    Nat.card (OrbitClass (ins M).face) = Nat.card (OrbitClass M.face) + 1 := by
  have h0 : Nat.card (OrbitClass (Perm.sumCongr M.face (Equiv.swap true false))) =
      Nat.card (OrbitClass M.face) + 1 := by
    rw [card_orbit_sumCongr, card_orbit_swap_bool]
  have h1 : Nat.card (OrbitClass (psi M)) + 1 =
      Nat.card (OrbitClass (Perm.sumCongr M.face (Equiv.swap true false))) :=
    card_merge (by simp) psi_merge_not
  have h2 : Nat.card (OrbitClass (ins M).face) = Nat.card (OrbitClass (psi M)) + 1 := by
    rw [ins_face]
    exact card_split (insX_ne_rI M).symm (psi_sameCycle_rI_X h12)
  omega

private theorem ins_vertex_inl (x y : D) :
    (ins M).vertex.SameCycle (Sum.inl x) (Sum.inl y) ↔ M.vertex.SameCycle x y := by
  change (Equiv.swap (Sum.inr true) (insX M) * ins0 M).SameCycle _ _ ↔ _
  rw [insert_sameCycle ins0_fix_rI (insX_ne_rI M) (by simp) (by simp)]
  unfold ins0
  rw [insert_sameCycle (by simp) (by simp) (by simp) (by simp), sumCongr_sameCycle_inl]
  simp

private theorem ins_vertex_aI (y : D) :
    (ins M).vertex.SameCycle (Sum.inr false) (Sum.inl y) ↔ M.vertex.SameCycle M.t1 y := by
  change (Equiv.swap (Sum.inr true) (insX M) * ins0 M).SameCycle _ _ ↔ _
  rw [insert_sameCycle ins0_fix_rI (insX_ne_rI M) (by simp) (by simp)]
  unfold ins0
  rw [insert_sameCycle_self (by simp) (by simp) (by simp), sumCongr_sameCycle_inl]
  simp

private theorem ins_valid (hM : M.Valid) (h12 : M.t1 ≠ M.t2) : (ins M).Valid := by
  obtain ⟨hi, hf, hc, hg⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | b)
    · simp [ins, hi]
    · cases b <;> rfl
  · rintro (x | b)
    · simpa [ins] using hf x
    · cases b <;> simp [ins]
  · rw [rc_iff] at hc ⊢
    intro C hC y0 hy0 y
    have hvert : ∀ a b, C a → (ins M).vertex.SameCycle a b → C b :=
      fun a b ha hab => closed_sameCycle (fun z hz => (hC z hz).2) ha hab
    have hC' : Closed M.edge M.vertex (fun x => C (Sum.inl x)) := by
      intro x hx
      refine ⟨(hC _ hx).1, hvert _ _ hx ((ins_vertex_inl x _).mpr (sc_step _ _))⟩
    have ht1 : C (Sum.inl M.t1) := by
      have hb : ∀ b, C (Sum.inr b) → C (Sum.inl M.t1) := by
        intro b hb
        have ha : C (Sum.inr false) := by
          cases b
          · exact hb
          · exact (hC _ hb).1
        have := (hC _ ha).2
        change C ((Equiv.swap (Sum.inr true) (insX M) * ins0 M) (Sum.inr false)) at this
        rwa [Perm.mul_apply, show ins0 M (Sum.inr false) = Sum.inl M.t1 by
          exact Equiv.swap_apply_left (Sum.inr false) (Sum.inl M.t1),
          Equiv.swap_apply_of_ne_of_ne (by simp) (insX_ne_t1 M).symm] at this
      rcases y0 with x | b
      · exact hc _ hC' x hy0 M.t1
      · exact hb b hy0
    have hall : ∀ x, C (Sum.inl x) := fun x => hc _ hC' M.t1 ht1 x
    have hR : C (Sum.inr true) := by
      have h := (hC _ ((hC _ (hall M.t2)).1)).2
      have : (ins M).vertex ((ins M).edge (Sum.inl M.t2)) = Sum.inr true := insFace_t2 M
      rwa [this] at h
    rcases y with x | b
    · exact hall x
    · cases b
      · exact (hC _ hR).1
      · exact hR
  · rw [ins_card_vertex, ins_card_face h12, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
    omega

omit [Fintype D] in
private theorem ins_vertex_triangle (h12 : M.t1 ≠ M.t2) :
    (ins M).face ((ins M).face (ins M).root) = Sum.inl M.t2 := by
  change (ins M).face ((ins M).face (Sum.inr true)) = _
  rw [insFace_rI M, insFace_t1 h12]

private theorem ins_simple_iff (h12 : M.t1 ≠ M.t2) : (ins M).Simple ↔
    ∀ x y, M.IsExt x → M.IsExt y → x ≠ M.t2 → y ≠ M.t2 → M.vertex.SameCycle x y → x = y := by
  rw [AMap.simple_iff]
  constructor
  · intro h x y hx hy hx2 hy2 hxy
    let ι : D → D ⊕ Bool := fun z => if z = M.t1 then Sum.inr false else Sum.inl z
    have hext : ∀ z, M.IsExt z → z ≠ M.t2 → (ins M).IsExt (ι z) := by
      intro z hz hz2
      rw [ins_isExt h12]
      by_cases h1 : z = M.t1
      · simp [ι, h1]
      · simp only [ι, h1, ite_false]
        exact Or.inr ⟨z, rfl, hz, h1, hz2⟩
    have hsc : (ins M).vertex.SameCycle (ι x) (ι y) := by
      by_cases h1 : x = M.t1 <;> by_cases h2 : y = M.t1 <;> simp only [ι, h1, h2, ite_true,
        ite_false]
      · exact SameCycle.refl _ _
      · exact (ins_vertex_aI y).mpr (h1 ▸ hxy)
      · exact ((ins_vertex_aI x).mpr (h2 ▸ hxy.symm)).symm
      · exact (ins_vertex_inl x y).mpr hxy
    have heq := h _ _ (hext x hx hx2) (hext y hy hy2) hsc
    by_cases h1 : x = M.t1 <;> by_cases h2 : y = M.t1 <;> simp only [ι, h1, h2, ite_true,
      ite_false] at heq
    · rw [h1, h2]
    · cases heq
    · cases heq
    · exact Sum.inl_injective heq
  · intro h d d' hd hd' hdd
    rw [ins_isExt h12] at hd hd'
    rcases hd with rfl | ⟨x, rfl, hx, hx1, hx2⟩ <;>
      rcases hd' with rfl | ⟨y, rfl, hy, hy1, hy2⟩
    · rfl
    · exact absurd (h _ _ M.isExt_t1 hy h12 hy2 ((ins_vertex_aI y).mp hdd)).symm hy1
    · exact absurd (h _ _ M.isExt_t1 hx h12 hx2 ((ins_vertex_aI x).mp hdd.symm)).symm hx1
    · rw [h x y hx hy hx2 hy2 ((ins_vertex_inl x y).mp hdd)]

private theorem ins_vInner_iff (h12 : M.t1 ≠ M.t2) : (ins M).VInner ↔
    ∀ x, M.IsExt x → x ≠ M.t2 → ¬ M.vertex.SameCycle M.t2 x := by
  unfold AMap.VInner
  rw [ins_vertex_triangle h12]
  constructor
  · intro h x hx hx2 hs
    by_cases h1 : x = M.t1
    · subst h1
      exact h (Sum.inr false) ((ins_isExt h12 _).mpr (Or.inl rfl))
        ((ins_vertex_aI M.t2).mpr hs.symm).symm
    · exact h (Sum.inl x) ((ins_isExt h12 _).mpr (Or.inr ⟨x, rfl, hx, h1, hx2⟩))
        ((ins_vertex_inl _ _).mpr hs)
  · intro h d hd hs
    rw [ins_isExt h12] at hd
    rcases hd with rfl | ⟨x, rfl, hx, hx1, hx2⟩
    · exact h M.t1 M.isExt_t1 h12 ((ins_vertex_aI M.t2).mp hs.symm).symm
    · exact h x hx hx2 ((ins_vertex_inl _ _).mp hs)

private theorem ins_face_inl (h12 : M.t1 ≠ M.t2) {x : D} (hx : ¬ M.IsExt x) (z : D ⊕ Bool) :
    (ins M).face.SameCycle (Sum.inl x) z ↔ ∃ x', z = Sum.inl x' ∧ M.face.SameCycle x x' := by
  have hRX := psi_sameCycle_rI_X h12
  have hout1 : ¬ ((psi M).SameCycle (Sum.inr true) (Sum.inl x) ∨
      (psi M).SameCycle (insX M) (Sum.inl x)) := by
    have hR : ¬ (psi M).SameCycle (Sum.inr true) (Sum.inl x) := by
      rw [psi_sameCycle]
      rintro (h | h | ⟨x', h, hx'⟩)
      · cases h
      · cases h
      · exact hx (Sum.inl_injective h ▸ hx')
    exact fun h => h.elim hR fun h' => hR (hRX.trans h')
  rw [ins_face, split_outside hout1]
  unfold psi
  have hout2 : ¬ ((Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inr false)
      (Sum.inl x) ∨ (Perm.sumCongr M.face (Equiv.swap true false)).SameCycle (Sum.inl M.t1)
      (Sum.inl x)) := by
    rw [psi0_sameCycle_inr, psi0_sameCycle_t1]
    rintro (⟨b, h⟩ | ⟨x', h, hx'⟩)
    · cases h
    · exact hx (Sum.inl_injective h ▸ hx')
  rw [split_outside hout2, sumCongr_sameCycle_inl]

private theorem ins_tri_iff (h12 : M.t1 ≠ M.t2) : (ins M).Tri ↔ M.Tri := by
  rw [AMap.tri_iff, AMap.tri_iff]
  have hinl : ∀ x, ¬ M.IsExt x → Nat.card {z // (ins M).face.SameCycle (Sum.inl x) z} =
      Nat.card {x' // M.face.SameCycle x x'} := by
    intro x hx
    exact (Nat.card_congr (Equiv.subtypeEquivRight (ins_face_inl h12 hx))).trans
      (card_inl_class _)
  have htri : Nat.card {z // (ins M).face.SameCycle (Sum.inr true) z} = 3 := by
    rw [← card_three (show (Sum.inr true : D ⊕ Bool) ≠ Sum.inl M.t1 by simp)
      (show (Sum.inr true : D ⊕ Bool) ≠ Sum.inl M.t2 by simp)
      (show (Sum.inl M.t1 : D ⊕ Bool) ≠ Sum.inl M.t2 by simpa using h12)]
    exact Nat.card_congr (Equiv.subtypeEquivRight (ins_triangle h12))
  constructor
  · intro h x hx
    rw [← hinl x hx]
    apply h
    rw [ins_isExt h12]
    rintro (h' | ⟨x', h', hx', _⟩)
    · cases h'
    · exact hx (Sum.inl_injective h' ▸ hx')
  · intro h y hy
    rcases y with x | b
    · by_cases h1 : x = M.t1
      · subst h1
        rw [← card_class_congr ((ins_triangle h12 _).mpr (Or.inr (Or.inl rfl)))]
        exact htri
      by_cases h2 : x = M.t2
      · subst h2
        rw [← card_class_congr ((ins_triangle h12 _).mpr (Or.inr (Or.inr rfl)))]
        exact htri
      have hx : ¬ M.IsExt x := fun hx =>
        hy ((ins_isExt h12 _).mpr (Or.inr ⟨x, rfl, hx, h1, h2⟩))
      rw [hinl x hx]
      exact h x hx
    · cases b
      · exact absurd ((ins_isExt h12 _).mpr (Or.inl rfl)) hy
      · exact htri

end Fintype

end Ins

/-! ### Vertex gluing -/

section Glue

variable {D₁ D₂ : Type} [DecidableEq D₁] [DecidableEq D₂] (T₁ : AMap D₁) (T₂ : AMap D₂)

/-- The second external dart at the pinch vertex. -/
private def glueG2 : D₁ ⊕ D₂ := Sum.inr (T₂.face T₂.t2)

omit [DecidableEq D₁] [DecidableEq D₂] in
private theorem glueG2_def : (glueG2 (D₁ := D₁) T₂) = Sum.inr (T₂.face T₂.t2) := rfl

/-- Identify the origin of `t2` in `T₁` with the target of `t2` in `T₂`. -/
private def glue : AMap (D₁ ⊕ D₂) where
  edge := Perm.sumCongr T₁.edge T₂.edge
  vertex := Equiv.swap (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) * Perm.sumCongr T₁.vertex T₂.vertex
  root := Sum.inl T₁.root

private theorem glue_face : (glue T₁ T₂).face =
    Equiv.swap (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) * Perm.sumCongr T₁.face T₂.face := by
  ext y
  rcases y with x | x <;> rfl

private theorem glue_t2 : (glue T₁ T₂).t2 = Sum.inl T₁.t2 := rfl

private theorem glue_face_t1 : (glue T₁ T₂).face (Sum.inr T₂.t2) = Sum.inl T₁.t2 := by
  rw [glue_face, Perm.mul_apply]
  exact Equiv.swap_apply_right _ _

private theorem glue_t1 : (glue T₁ T₂).t1 = Sum.inr T₂.t2 := by
  show (glue T₁ T₂).face.symm (Sum.inl T₁.t2) = _
  rw [Equiv.symm_apply_eq, glue_face_t1]

private theorem glue_t12 : (glue T₁ T₂).t1 ≠ (glue T₁ T₂).t2 := by
  rw [glue_t1, glue_t2]
  simp

section Fintype

variable [Fintype D₁] [Fintype D₂]

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype D₁] [Fintype D₂] in
private theorem glue_merge_not (f₁ : Perm D₁) (f₂ : Perm D₂) :
    ¬ (Perm.sumCongr f₁ f₂).SameCycle (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) := by
  intro h
  obtain ⟨x, hx, _⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp h
  cases hx

private theorem glue_isExt (y : D₁ ⊕ D₂) : (glue T₁ T₂).IsExt y ↔
    (∃ x, y = Sum.inl x ∧ T₁.IsExt x) ∨ (∃ x, y = Sum.inr x ∧ T₂.IsExt x) := by
  unfold AMap.IsExt
  change (glue T₁ T₂).face.SameCycle (Sum.inl T₁.t2) y ↔ _
  rw [glue_face, merge_sameCycle (glue_merge_not T₁ T₂ _ _)]
  have hG2 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) z ↔
      ∃ x, z = Sum.inr x ∧ T₂.IsExt x := by
    intro z
    rw [glueG2_def, sumCongr_sameCycle_inr]
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, (sc_step _ _).trans hx⟩
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, (sc_step _ _).symm.trans hx⟩
  have hG1 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) z ↔
      ∃ x, z = Sum.inl x ∧ T₁.IsExt x := by
    intro z
    rw [sumCongr_sameCycle_inl]
    rfl
  rw [hG1, hG1, hG2, hG2]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact h
  · intro h
    exact Or.inr ⟨Or.inl ⟨T₁.t2, rfl, T₁.isExt_t2⟩, h⟩

private theorem glue_perim : (glue T₁ T₂).perim = T₁.perim + T₂.perim := by
  unfold AMap.perim
  change Nat.card ({y | (glue T₁ T₂).IsExt y} : Set _) =
    Nat.card ({x | T₁.IsExt x} : Set _) + Nat.card ({x | T₂.IsExt x} : Set _)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hset : {y | (glue T₁ T₂).IsExt y} =
      Sum.inl '' {x | T₁.IsExt x} ∪ Sum.inr '' {x | T₂.IsExt x} := by
    ext y
    rw [Set.mem_ofPred_eq, glue_isExt]
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨x, rfl, hx⟩
      · exact Or.inr ⟨x, rfl, hx⟩
  rw [hset, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
  cases h

private theorem glue_card_vertex : Nat.card (OrbitClass (glue T₁ T₂).vertex) + 1 =
    Nat.card (OrbitClass T₁.vertex) + Nat.card (OrbitClass T₂.vertex) := by
  rw [← card_orbit_sumCongr]
  exact card_merge (by simp [glueG2_def]) (glue_merge_not T₁ T₂ _ _)

private theorem glue_card_face : Nat.card (OrbitClass (glue T₁ T₂).face) + 1 =
    Nat.card (OrbitClass T₁.face) + Nat.card (OrbitClass T₂.face) := by
  rw [← card_orbit_sumCongr, glue_face]
  exact card_merge (by simp [glueG2_def]) (glue_merge_not T₁ T₂ _ _)

private theorem glue_vertex_sameCycle (y z : D₁ ⊕ D₂) :
    (glue T₁ T₂).vertex.SameCycle y z ↔ (Perm.sumCongr T₁.vertex T₂.vertex).SameCycle y z ∨
      (((Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (Sum.inl T₁.t2) y ∨
        (Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (glueG2 (D₁ := D₁) T₂) y) ∧
      ((Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (Sum.inl T₁.t2) z ∨
        (Perm.sumCongr T₁.vertex T₂.vertex).SameCycle (glueG2 (D₁ := D₁) T₂) z)) :=
  merge_sameCycle (glue_merge_not T₁ T₂ _ _) y z

private theorem glue_join : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) :=
  (glue_vertex_sameCycle T₁ T₂ _ _).mpr (Or.inr ⟨Or.inl (SameCycle.refl _ _),
    Or.inr (SameCycle.refl _ _)⟩)

private theorem glue_valid (h₁ : T₁.Valid) (h₂ : T₂.Valid) : (glue T₁ T₂).Valid := by
  obtain ⟨hi₁, hf₁, hc₁, hg₁⟩ := h₁
  obtain ⟨hi₂, hf₂, hc₂, hg₂⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | x)
    · simp [glue, hi₁]
    · simp [glue, hi₂]
  · rintro (x | x)
    · simpa [glue] using hf₁ x
    · simpa [glue] using hf₂ x
  · rw [rc_iff] at hc₁ hc₂ ⊢
    intro C hC y0 hy0 y
    have hvert : ∀ a b, C a → (glue T₁ T₂).vertex.SameCycle a b → C b :=
      fun a b ha hab => closed_sameCycle (fun z hz => (hC z hz).2) ha hab
    have hstep : ∀ a, C a → C (Perm.sumCongr T₁.vertex T₂.vertex a) := by
      intro a ha
      have hva := (hC a ha).2
      change C ((Equiv.swap (Sum.inl T₁.t2) (glueG2 (D₁ := D₁) T₂) *
        Perm.sumCongr T₁.vertex T₂.vertex) a) at hva
      rw [Perm.mul_apply] at hva
      by_cases h1 : Perm.sumCongr T₁.vertex T₂.vertex a = Sum.inl T₁.t2
      · rw [h1, Equiv.swap_apply_left] at hva
        rw [h1]
        exact hvert _ _ hva (glue_join T₁ T₂).symm
      by_cases h2 : Perm.sumCongr T₁.vertex T₂.vertex a = glueG2 (D₁ := D₁) T₂
      · rw [h2, Equiv.swap_apply_right] at hva
        rw [h2]
        exact hvert _ _ hva (glue_join T₁ T₂)
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2] at hva
    have hC₁ : Closed T₁.edge T₁.vertex (fun x => C (Sum.inl x)) :=
      fun x hx => ⟨(hC _ hx).1, hstep _ hx⟩
    have hC₂ : Closed T₂.edge T₂.vertex (fun x => C (Sum.inr x)) :=
      fun x hx => ⟨(hC _ hx).1, hstep _ hx⟩
    have hG : C (Sum.inl T₁.t2) ↔ C (glueG2 (D₁ := D₁) T₂) :=
      ⟨fun h => hvert _ _ h (glue_join T₁ T₂), fun h => hvert _ _ h (glue_join T₁ T₂).symm⟩
    have hall₁ : C (Sum.inl T₁.t2) → ∀ x, C (Sum.inl x) := fun h x => hc₁ _ hC₁ _ h x
    have hall₂ : C (glueG2 (D₁ := D₁) T₂) → ∀ x, C (Sum.inr x) := fun h x => hc₂ _ hC₂ _ h x
    have hstart : C (Sum.inl T₁.t2) := by
      rcases y0 with x | x
      · exact hc₁ _ hC₁ x hy0 _
      · exact hG.mpr (hc₂ _ hC₂ x hy0 _)
    rcases y with x | x
    · exact hall₁ hstart x
    · exact hall₂ (hG.mp hstart) x
  · have hv := glue_card_vertex T₁ T₂
    have hf := glue_card_face T₁ T₂
    rw [Nat.card_sum]
    omega

private theorem glue_tri (h₁ : T₁.Tri) (h₂ : T₂.Tri) : (glue T₁ T₂).Tri := by
  rw [AMap.tri_iff] at h₁ h₂ ⊢
  intro y hy
  rw [glue_face]
  have hG1 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) z ↔
      ∃ x, z = Sum.inl x ∧ T₁.IsExt x := by
    intro z
    rw [sumCongr_sameCycle_inl]
    rfl
  have hG2 : ∀ z, (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) z ↔
      ∃ x, z = Sum.inr x ∧ T₂.face.SameCycle (T₂.face T₂.t2) x := by
    intro z
    rw [glueG2_def, sumCongr_sameCycle_inr]
  rcases y with x | x
  · have hx : ¬ T₁.IsExt x := fun h => hy ((glue_isExt T₁ T₂ _).mpr (Or.inl ⟨x, rfl, h⟩))
    have hout : ¬ ((Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) (Sum.inl x) ∨
        (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) (Sum.inl x)) := by
      rw [hG1, hG2]
      rintro (⟨x', h, hx'⟩ | ⟨x', h, _⟩)
      · exact hx (Sum.inl_injective h ▸ hx')
      · cases h
    rw [← h₁ x hx]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      rw [split_outside hout, sumCongr_sameCycle_inl])).trans (card_inl_class _)
  · have hx : ¬ T₂.IsExt x := fun h => hy ((glue_isExt T₁ T₂ _).mpr (Or.inr ⟨x, rfl, h⟩))
    have hout : ¬ ((Perm.sumCongr T₁.face T₂.face).SameCycle (Sum.inl T₁.t2) (Sum.inr x) ∨
        (Perm.sumCongr T₁.face T₂.face).SameCycle (glueG2 (D₁ := D₁) T₂) (Sum.inr x)) := by
      rw [hG1, hG2]
      rintro (⟨x', h, _⟩ | ⟨x', h, hx'⟩)
      · cases h
      · apply hx
        rw [Sum.inr_injective h]
        exact (sc_step _ _).trans hx'
    rw [← h₂ x hx]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      rw [split_outside hout, sumCongr_sameCycle_inr])).trans (card_inr_class _)

/-- The pinch vertex carries exactly two external darts when both parts are simple. -/
private theorem glue_pinch (h₁ : T₁.Simple) (h₂ : T₂.Simple) (d : D₁ ⊕ D₂)
    (hd : (glue T₁ T₂).IsExt d) (hs : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) d) :
    d = Sum.inl T₁.t2 ∨ d = glueG2 (D₁ := D₁) T₂ := by
  rw [AMap.simple_iff] at h₁ h₂
  rw [glue_vertex_sameCycle] at hs
  rw [glue_isExt] at hd
  have hG2ext : T₂.IsExt (T₂.face T₂.t2) := (T₂.isExt_face_iff _).mpr T₂.isExt_t2
  rcases hd with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩
  · left
    have h : T₁.vertex.SameCycle T₁.t2 x := by
      rcases hs with hs | ⟨_, hs | hs⟩
      · obtain ⟨x', h, h'⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        exact Sum.inl_injective h ▸ h'
      · obtain ⟨x', h, h'⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        exact Sum.inl_injective h ▸ h'
      · obtain ⟨x', h, _⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp hs
        cases h
    rw [h₁ _ _ T₁.isExt_t2 hx h]
  · right
    have h : T₂.vertex.SameCycle (T₂.face T₂.t2) x := by
      rcases hs with hs | ⟨_, hs | hs⟩
      · obtain ⟨x', h, _⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        cases h
      · obtain ⟨x', h, _⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hs
        cases h
      · obtain ⟨x', h, h'⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp hs
        exact Sum.inr_injective h ▸ h'
    rw [glueG2_def, h₂ _ _ hG2ext hx h]

/-- The boundary condition making `ins (glue T₁ T₂)` simple. -/
private theorem glue_simple_cond (h₁ : T₁.Simple) (h₂ : T₂.Simple) :
    ∀ x y, (glue T₁ T₂).IsExt x → (glue T₁ T₂).IsExt y → x ≠ (glue T₁ T₂).t2 →
      y ≠ (glue T₁ T₂).t2 → (glue T₁ T₂).vertex.SameCycle x y → x = y := by
  have hG2ext : T₂.IsExt (T₂.face T₂.t2) := (T₂.isExt_face_iff _).mpr T₂.isExt_t2
  have key : ∀ x y, (glue T₁ T₂).IsExt x → (glue T₁ T₂).IsExt y → x ≠ (glue T₁ T₂).t2 →
      (glue T₁ T₂).vertex.SameCycle x y → ¬ (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) x →
      x = y := by
    intro x y hx hy hx2 hxy hn
    rw [AMap.simple_iff] at h₁ h₂
    rw [glue_vertex_sameCycle] at hxy
    rcases hxy with hxy | ⟨hqx, _⟩
    · rw [glue_isExt] at hx hy
      rcases hx with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
      · obtain ⟨b, rfl, hab⟩ := (sumCongr_sameCycle_inl _ _ _ _).mp hxy
        rcases hy with ⟨b', hb', hb⟩ | ⟨b', hb', _⟩
        · rw [← Sum.inl_injective hb'] at hb
          rw [h₁ _ _ ha hb hab]
        · cases hb'
      · obtain ⟨b, rfl, hab⟩ := (sumCongr_sameCycle_inr _ _ _ _).mp hxy
        rcases hy with ⟨b', hb', _⟩ | ⟨b', hb', hb⟩
        · cases hb'
        · rw [← Sum.inr_injective hb'] at hb
          rw [h₂ _ _ ha hb hab]
    · exfalso
      apply hn
      rw [glue_vertex_sameCycle]
      exact Or.inr ⟨Or.inl (SameCycle.refl _ _), hqx⟩
  intro x y hx hy hx2 hy2 hxy
  by_cases hn : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) x
  · have hn' : (glue T₁ T₂).vertex.SameCycle (Sum.inl T₁.t2) y := hn.trans hxy
    rcases glue_pinch T₁ T₂ h₁ h₂ x hx hn with h | h
    · exact absurd h hx2
    rcases glue_pinch T₁ T₂ h₁ h₂ y hy hn' with h' | h'
    · exact absurd h' hy2
    rw [h, h']
  · exact key x y hx hy hx2 hxy hn

end Fintype

end Glue

end BGW.RandomMaps.RootDecomposition
