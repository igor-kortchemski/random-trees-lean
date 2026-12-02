/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootEdge

/-!
# Isomorphisms of inserted and glued maps

Root-edge insertion and vertex gluing respect rooted isomorphism, and both can be cancelled:
isomorphic insertions come from isomorphic maps, and isomorphic gluings of connected simple maps
come from isomorphic parts.
-/

noncomputable section

namespace BGW.RandomMaps.RootDecomposition

open Equiv Equiv.Perm

private theorem equiv_swap {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (a b x : α) : e (Equiv.swap a b x) = Equiv.swap (e a) (e b) (e x) := by
  by_cases ha : x = a
  · subst ha
    simp
  by_cases hb : x = b
  · subst hb
    simp
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,
    Equiv.swap_apply_of_ne_of_ne (e.injective.ne ha) (e.injective.ne hb)]

private theorem iso_t2 {D E : Type} {M : AMap D} {N : AMap E} {e : D ≃ E}
    (he : ∀ d, e (M.edge d) = N.edge (e d)) (hr : e M.root = N.root) : e M.t2 = N.t2 := by
  unfold AMap.t2
  rw [he, hr]

private theorem iso_t1 {D E : Type} {M : AMap D} {N : AMap E} {e : D ≃ E}
    (he : ∀ d, e (M.edge d) = N.edge (e d)) (hv : ∀ d, e (M.vertex d) = N.vertex (e d))
    (hr : e M.root = N.root) : e M.t1 = N.t1 := by
  unfold AMap.t1
  rw [← iso_t2 he hr]
  have := conj_symm e (iso_face he hv) (e M.t2)
  simpa using this

/-! ### Respecting isomorphism -/

private theorem ins_aiso {D E : Type} [DecidableEq D] [DecidableEq E] {M : AMap D}
    {N : AMap E} (h : AIso M N) : AIso (ins M) (ins N) := by
  obtain ⟨e, he, hv, hr⟩ := h
  have ht2 := iso_t2 he hr
  have ht1 := iso_t1 he hv hr
  let e' : D ⊕ Bool ≃ E ⊕ Bool := Equiv.sumCongr e (Equiv.refl Bool)
  have hs : ∀ y, e' (Perm.sumCongr M.vertex 1 y) = Perm.sumCongr N.vertex 1 (e' y) := by
    rintro (x | b)
    · exact congrArg Sum.inl (hv x)
    · rfl
  have h0 : ∀ y, e' (ins0 M y) = ins0 N (e' y) := by
    intro y
    simp only [ins0, Perm.mul_apply]
    rw [equiv_swap, hs]
    change Equiv.swap (Sum.inr false) (Sum.inl (e M.t1)) _ = _
    rw [ht1]
  have hX : e' (insX M) = insX N := by
    unfold insX
    rw [h0]
    change ins0 N (Sum.inl (e (M.edge M.t2))) = _
    rw [he, ht2]
  refine ⟨e', ?_, ?_, rfl⟩
  · rintro (x | b)
    · exact congrArg Sum.inl (he x)
    · rfl
  · intro y
    simp only [ins, Perm.mul_apply]
    rw [equiv_swap, h0, hX]
    rfl

private theorem glue_aiso {D₁ D₂ E₁ E₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq E₁] [DecidableEq E₂] {T₁ : AMap D₁} {T₂ : AMap D₂} {U₁ : AMap E₁}
    {U₂ : AMap E₂} (h₁ : AIso T₁ U₁) (h₂ : AIso T₂ U₂) : AIso (glue T₁ T₂) (glue U₁ U₂) := by
  obtain ⟨e₁, he₁, hv₁, hr₁⟩ := h₁
  obtain ⟨e₂, he₂, hv₂, hr₂⟩ := h₂
  let e' : D₁ ⊕ D₂ ≃ E₁ ⊕ E₂ := Equiv.sumCongr e₁ e₂
  have hG1 : e' (Sum.inl T₁.t2) = Sum.inl U₁.t2 := congrArg Sum.inl (iso_t2 he₁ hr₁)
  have hG2 : e' (glueG2 (D₁ := D₁) T₂) = glueG2 (D₁ := E₁) U₂ := by
    rw [glueG2_def, glueG2_def]
    change Sum.inr (e₂ (T₂.face T₂.t2)) = _
    rw [iso_face he₂ hv₂, iso_t2 he₂ hr₂]
  refine ⟨e', ?_, ?_, ?_⟩
  · rintro (x | x)
    · exact congrArg Sum.inl (he₁ x)
    · exact congrArg Sum.inr (he₂ x)
  · intro y
    simp only [glue, Perm.mul_apply]
    rw [equiv_swap, hG1, hG2]
    congr 1
    rcases y with x | x
    · exact congrArg Sum.inl (hv₁ x)
    · exact congrArg Sum.inr (hv₂ x)
  · exact congrArg Sum.inl hr₁

/-! ### Restricting equivalences of sums -/

private def sumLeftEquiv {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inl x)).isLeft) (h' : ∀ y, (e.symm (Sum.inl y)).isLeft) : α ≃ β where
  toFun x := (e (Sum.inl x)).getLeft (h x)
  invFun y := (e.symm (Sum.inl y)).getLeft (h' y)
  left_inv x := by
    have h2 : ∀ (z : α ⊕ γ) (hz : z.isLeft), z = Sum.inl x → z.getLeft hz = x := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inl_getLeft, Equiv.symm_apply_apply]
  right_inv y := by
    have h2 : ∀ (z : β ⊕ δ) (hz : z.isLeft), z = Sum.inl y → z.getLeft hz = y := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inl_getLeft, Equiv.apply_symm_apply]

private theorem sumLeftEquiv_spec {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inl x)).isLeft) (h' : ∀ y, (e.symm (Sum.inl y)).isLeft) (x : α) :
    Sum.inl (sumLeftEquiv e h h' x) = e (Sum.inl x) :=
  Sum.inl_getLeft _ _

private def sumRightEquiv {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inr x)).isRight) (h' : ∀ y, (e.symm (Sum.inr y)).isRight) : γ ≃ δ where
  toFun x := (e (Sum.inr x)).getRight (h x)
  invFun y := (e.symm (Sum.inr y)).getRight (h' y)
  left_inv x := by
    have h2 : ∀ (z : α ⊕ γ) (hz : z.isRight), z = Sum.inr x → z.getRight hz = x := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inr_getRight, Equiv.symm_apply_apply]
  right_inv y := by
    have h2 : ∀ (z : β ⊕ δ) (hz : z.isRight), z = Sum.inr y → z.getRight hz = y := by
      rintro z hz rfl
      rfl
    apply h2
    rw [Sum.inr_getRight, Equiv.apply_symm_apply]

private theorem sumRightEquiv_spec {α β γ δ : Type} (e : α ⊕ γ ≃ β ⊕ δ)
    (h : ∀ x, (e (Sum.inr x)).isRight) (h' : ∀ y, (e.symm (Sum.inr y)).isRight) (x : γ) :
    Sum.inr (sumRightEquiv e h h' x) = e (Sum.inr x) :=
  Sum.inr_getRight _ _

private theorem isLeft_of_ne {α β : Type} {e : α ⊕ Bool ≃ β ⊕ Bool}
    (hR : e (Sum.inr true) = Sum.inr true) (hA : e (Sum.inr false) = Sum.inr false)
    (x : α) : (e (Sum.inl x)).isLeft := by
  rcases hex : e (Sum.inl x) with z | b
  · rfl
  · exfalso
    cases b
    · rw [← hA] at hex
      exact absurd (e.injective hex) (by simp)
    · rw [← hR] at hex
      exact absurd (e.injective hex) (by simp)

/-! ### Cancellation -/

private theorem ins_cancel {D E : Type} [DecidableEq D] [DecidableEq E] {M : AMap D}
    {N : AMap E} (hM : ∀ d, M.edge (M.edge d) = d) (hN : ∀ d, N.edge (N.edge d) = d)
    (h12M : M.t1 ≠ M.t2) (h12N : N.t1 ≠ N.t2) (h : AIso (ins M) (ins N)) : AIso M N := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hR : e (Sum.inr true) = Sum.inr true := hr
  have hA : e (Sum.inr false) = Sum.inr false := by
    have := he (Sum.inr true)
    rw [hR] at this
    exact this
  have hface := iso_face he hv
  have hT1 : e (Sum.inl M.t1) = Sum.inl N.t1 := by
    rw [← insFace_rI M, hface, hR, insFace_rI N]
  have hX : e (insX M) = insX N := by
    have hvX : ∀ {F : Type} [DecidableEq F] (K : AMap F),
        (ins K).vertex (Sum.inr true) = insX K := by
      intro F _ K
      change Equiv.swap (Sum.inr true) (insX K) (ins0 K (Sum.inr true)) = _
      rw [ins0_fix_rI, Equiv.swap_apply_left]
    rw [← hvX M, hv, hR, hvX N]
  have hsum : ∀ {F : Type} [DecidableEq F] (K : AMap F) (y : F ⊕ Bool),
      Perm.sumCongr K.vertex 1 y = Equiv.swap (Sum.inr false) (Sum.inl K.t1)
        (Equiv.swap (Sum.inr true) (insX K) ((ins K).vertex y)) := by
    intro F _ K y
    simp only [ins, ins0, Perm.mul_apply, Equiv.swap_apply_self]
  have h0 : ∀ y, e (Perm.sumCongr M.vertex 1 y) = Perm.sumCongr N.vertex 1 (e y) := by
    intro y
    rw [hsum M, equiv_swap, equiv_swap, hv, hA, hT1, hR, hX, ← hsum N]
  have hl := isLeft_of_ne hR hA
  have hR' : e.symm (Sum.inr true) = Sum.inr true := by rw [← hR, Equiv.symm_apply_apply]
  have hA' : e.symm (Sum.inr false) = Sum.inr false := by rw [← hA, Equiv.symm_apply_apply]
  have hl' := isLeft_of_ne hR' hA'
  refine ⟨sumLeftEquiv e hl hl', ?_, ?_, ?_⟩
  · intro x
    apply Sum.inl_injective
    rw [sumLeftEquiv_spec]
    have := he (Sum.inl x)
    rw [← sumLeftEquiv_spec e hl hl' x] at this
    exact this
  · intro x
    apply Sum.inl_injective
    rw [sumLeftEquiv_spec]
    have := h0 (Sum.inl x)
    rw [← sumLeftEquiv_spec e hl hl' x] at this
    exact this
  · apply Sum.inl_injective
    rw [sumLeftEquiv_spec]
    have hroot : ∀ {F : Type} [DecidableEq F] (K : AMap F), (∀ d, K.edge (K.edge d) = d) →
        K.t1 ≠ K.t2 → Sum.inl K.root =
          (ins K).edge ((ins K).face ((ins K).face (Sum.inr true))) := by
      intro F _ K hK h12
      rw [insFace_rI K, insFace_t1 h12]
      exact congrArg Sum.inl (hK K.root).symm
    rw [hroot M hM h12M, he, hface, hface, hR, ← hroot N hN h12N]

private theorem glue_cancel {D₁ D₂ E₁ E₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
    [DecidableEq E₁] [DecidableEq E₂] [Fintype D₁] [Fintype D₂] [Fintype E₁] [Fintype E₂]
    {T₁ : AMap D₁} {T₂ : AMap D₂} {U₁ : AMap E₁} {U₂ : AMap E₂}
    (hT₁ : T₁.Valid) (hT₂ : T₂.Valid) (hU₁ : U₁.Valid) (hU₂ : U₂.Valid)
    (sU₁ : U₁.Simple) (sU₂ : U₂.Simple)
    (h : AIso (glue T₁ T₂) (glue U₁ U₂)) : AIso T₁ U₁ ∧ AIso T₂ U₂ := by
  obtain ⟨e, he, hv, hr⟩ := h
  have hG1 : e (Sum.inl T₁.t2) = Sum.inl U₁.t2 := iso_t2 he hr
  have hG2 : e (glueG2 (D₁ := D₁) T₂) = glueG2 (D₁ := E₁) U₂ := by
    have hext : (glue U₁ U₂).IsExt (e (glueG2 (D₁ := D₁) T₂)) := by
      rw [iso_isExt he hv hr, glue_isExt]
      refine Or.inr ⟨_, glueG2_def T₂, (T₂.isExt_face_iff _).mpr T₂.isExt_t2⟩
    have hsc : (glue U₁ U₂).vertex.SameCycle (Sum.inl U₁.t2) (e (glueG2 (D₁ := D₁) T₂)) := by
      rw [← hG1, conj_sameCycle e hv]
      exact glue_join T₁ T₂
    rcases glue_pinch U₁ U₂ sU₁ sU₂ _ hext hsc with h | h
    · exfalso
      rw [← hG1] at h
      have := e.injective h
      rw [glueG2_def] at this
      cases this
    · exact h
  have hsum : ∀ {F₁ F₂ : Type} [DecidableEq F₁] [DecidableEq F₂] (K₁ : AMap F₁)
      (K₂ : AMap F₂) (y : F₁ ⊕ F₂), Perm.sumCongr K₁.vertex K₂.vertex y =
        Equiv.swap (Sum.inl K₁.t2) (glueG2 (D₁ := F₁) K₂) ((glue K₁ K₂).vertex y) := by
    intro F₁ F₂ _ _ K₁ K₂ y
    simp only [glue, Perm.mul_apply, Equiv.swap_apply_self]
  have h0 : ∀ y, e (Perm.sumCongr T₁.vertex T₂.vertex y) =
      Perm.sumCongr U₁.vertex U₂.vertex (e y) := by
    intro y
    rw [hsum T₁ T₂, equiv_swap, hv, hG1, hG2, ← hsum U₁ U₂]
  have he' : ∀ y, e (Perm.sumCongr T₁.edge T₂.edge y) = Perm.sumCongr U₁.edge U₂.edge (e y) :=
    he
  -- the left part is the class of `t2`
  have hleft : ∀ {A₁ A₂ B₁ B₂ : Type} [Fintype A₁] [Fintype A₂]
      (f : A₁ ⊕ A₂ ≃ B₁ ⊕ B₂) (a₁ : Perm A₁) (a₂ : Perm A₂) (s₁ : Perm A₁) (s₂ : Perm A₂)
      (b₁ : Perm B₁) (b₂ : Perm B₂) (r₁ : Perm B₁) (r₂ : Perm B₂) (x₀ : A₁),
      RotationConnected a₁ s₁ →
      (∀ y, f (Perm.sumCongr a₁ a₂ y) = Perm.sumCongr b₁ b₂ (f y)) →
      (∀ y, f (Perm.sumCongr s₁ s₂ y) = Perm.sumCongr r₁ r₂ (f y)) →
      (f (Sum.inl x₀)).isLeft → ∀ x, (f (Sum.inl x)).isLeft := by
    intro A₁ A₂ B₁ B₂ _ _ f a₁ a₂ s₁ s₂ b₁ b₂ r₁ r₂ x₀ hc ha hs h₀
    rw [rc_iff] at hc
    have hC : Closed a₁ s₁ (fun x => (f (Sum.inl x)).isLeft) := by
      intro x hx
      constructor
      · change (f (Perm.sumCongr a₁ a₂ (Sum.inl x))).isLeft
        rw [ha]
        rcases hfx : f (Sum.inl x) with z | z
        · rfl
        · rw [hfx] at hx
          cases hx
      · change (f (Perm.sumCongr s₁ s₂ (Sum.inl x))).isLeft
        rw [hs]
        rcases hfx : f (Sum.inl x) with z | z
        · rfl
        · rw [hfx] at hx
          cases hx
    exact hc _ hC x₀ h₀
  have hsymm_conj : ∀ {A B : Type} (f : A ≃ B) (g : Perm A) (k : Perm B),
      (∀ y, f (g y) = k (f y)) → ∀ y, f.symm (k y) = g (f.symm y) := by
    intro A B f g k hfk y
    apply f.injective
    rw [hfk]
    simp
  have hl : ∀ x, (e (Sum.inl x)).isLeft := hleft e _ _ _ _ _ _ _ _ T₁.t2 hT₁.2.2.1 he' h0
    (by rw [hG1]; rfl)
  have hl' : ∀ y, (e.symm (Sum.inl y)).isLeft := hleft e.symm _ _ _ _ _ _ _ _ U₁.t2
    hU₁.2.2.1 (hsymm_conj e _ _ he') (hsymm_conj e _ _ h0)
    (by rw [← hG1, Equiv.symm_apply_apply]; rfl)
  have hr' : ∀ x, (e (Sum.inr x)).isRight := by
    intro x
    rcases hex : e (Sum.inr x) with z | z
    · exfalso
      have := hl' z
      rw [← hex, Equiv.symm_apply_apply] at this
      cases this
    · rfl
  have hr'' : ∀ y, (e.symm (Sum.inr y)).isRight := by
    intro y
    rcases hex : e.symm (Sum.inr y) with z | z
    · exfalso
      have := hl z
      rw [← hex, Equiv.apply_symm_apply] at this
      cases this
    · rfl
  constructor
  · refine ⟨sumLeftEquiv e hl hl', ?_, ?_, ?_⟩
    · intro x
      apply Sum.inl_injective
      rw [sumLeftEquiv_spec]
      have := he' (Sum.inl x)
      rw [← sumLeftEquiv_spec e hl hl' x] at this
      exact this
    · intro x
      apply Sum.inl_injective
      rw [sumLeftEquiv_spec]
      have := h0 (Sum.inl x)
      rw [← sumLeftEquiv_spec e hl hl' x] at this
      exact this
    · apply Sum.inl_injective
      rw [sumLeftEquiv_spec]
      exact hr
  · refine ⟨sumRightEquiv e hr' hr'', ?_, ?_, ?_⟩
    · intro x
      apply Sum.inr_injective
      rw [sumRightEquiv_spec]
      have := he' (Sum.inr x)
      rw [← sumRightEquiv_spec e hr' hr'' x] at this
      exact this
    · intro x
      apply Sum.inr_injective
      rw [sumRightEquiv_spec]
      have := h0 (Sum.inr x)
      rw [← sumRightEquiv_spec e hr' hr'' x] at this
      exact this
    · have ht1 := iso_t1 he hv hr
      rw [glue_t1, glue_t1, ← sumRightEquiv_spec e hr' hr''] at ht1
      have ht : sumRightEquiv e hr' hr'' T₂.t2 = U₂.t2 := Sum.inr_injective ht1
      have hedge : ∀ x, sumRightEquiv e hr' hr'' (T₂.edge x) =
          U₂.edge (sumRightEquiv e hr' hr'' x) := by
        intro x
        apply Sum.inr_injective
        rw [sumRightEquiv_spec]
        have := he' (Sum.inr x)
        rw [← sumRightEquiv_spec e hr' hr'' x] at this
        exact this
      have h1 : T₂.root = T₂.edge T₂.t2 := (hT₂.1 T₂.root).symm
      have h2 : U₂.root = U₂.edge U₂.t2 := (hU₂.1 U₂.root).symm
      rw [h1, h2, hedge, ht]

end BGW.RandomMaps.RootDecomposition
