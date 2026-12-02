/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
import all BGW.RandomMaps.ScoopAuxEulerOrbits

/-!
# Finite-permutation helpers for scoop fillings

A fixed-point-free involution pairs every dart. Subgroup closure gives exactly the words used by
`RotationConnected`, and rotation connectivity is preserved under conjugation by an equivalence.
-/

@[expose] public section

noncomputable section

namespace BGW.RandomMaps

private theorem natCard_eq_two_mul_of_involutive {D : Type*} [Finite D]
    (α : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (hfix : ∀ d, α d ≠ d) :
    ∃ k, Nat.card D = 2 * k := by
  classical
  let _ := Fintype.ofFinite D
  have hsq : α ^ 2 = 1 := by
    ext d
    simp [pow_two, Equiv.Perm.mul_apply, hα]
  obtain ⟨l, hl, hprod, hlength⟩ := ScoopEuler.exists_swap_list_of_sq_eq_one α hsq
  have hsupport : α.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun d => Equiv.Perm.mem_support.mpr (hfix d)
  refine ⟨l.length, ?_⟩
  rw [Nat.card_eq_fintype_card, hlength, hsupport, Finset.card_univ]

private theorem exists_list_of_mem_subgroupClosure {D : Type*} {α σ : Equiv.Perm D}
    {g : Equiv.Perm D} (hg : g ∈ Subgroup.closure {α, σ}) :
    ∃ gs : List (Equiv.Perm D),
      (∀ x ∈ gs, x = α ∨ x = α.symm ∨ x = σ ∨ x = σ.symm) ∧ gs.prod = g := by
  have hg' : g ∈ Submonoid.closure ({α, σ} ∪ ({α, σ} : Set (Equiv.Perm D))⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid]
    exact hg
  obtain ⟨gs, hgs, hprod⟩ := Submonoid.exists_list_of_mem_closure hg'
  refine ⟨gs, ?_, hprod⟩
  intro x hx
  have hx' := hgs x hx
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inv] at hx'
  obtain hx' | hx' := hx'
  · obtain rfl | rfl := hx'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain hx' | hx' := hx'
    · exact Or.inr (Or.inl (by
        simpa only [Equiv.Perm.inv_def, Equiv.symm_symm] using
          congrArg (fun p : Equiv.Perm D => p.symm) hx'))
    · exact Or.inr (Or.inr (Or.inr (by
        simpa only [Equiv.Perm.inv_def, Equiv.symm_symm] using
          congrArg (fun p : Equiv.Perm D => p.symm) hx')))

private theorem foldl_eq_prod_reverse {D : Type*} (gs : List (Equiv.Perm D)) (d : D) :
    gs.reverse.foldl (fun x g => g x) d = gs.prod d := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, List.foldl_append, List.prod_cons, Equiv.Perm.mul_apply, ← ih]
    simp

private theorem rotationConnected_of_closure {D : Type*} {α σ : Equiv.Perm D}
    (h : ∀ d e : D, ∃ g ∈ Subgroup.closure {α, σ}, g d = e) :
    RotationConnected α σ := by
  intro d e
  obtain ⟨g, hg, hge⟩ := h d e
  obtain ⟨gs, hgs, hprod⟩ := exists_list_of_mem_subgroupClosure hg
  refine ⟨gs.reverse, ?_, ?_⟩
  · intro x hx
    exact hgs x (List.mem_reverse.mp hx)
  · rw [foldl_eq_prod_reverse, hprod, hge]

private theorem permCongr_rotationConnected {D E : Type*} (e : D ≃ E) (α σ : Equiv.Perm D)
    (h : RotationConnected α σ) : RotationConnected (e.permCongr α) (e.permCongr σ) := by
  intro x y
  obtain ⟨gs, hgs, hfold⟩ := h (e.symm x) (e.symm y)
  refine ⟨gs.map e.permCongr, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain rfl | rfl | rfl | rfl := hgs g' hg'
    · exact Or.inl rfl
    · right; left
      ext z
      apply (e.permCongr α).injective
      simp [Equiv.permCongr_apply]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · right; right; right
      ext z
      apply (e.permCongr σ).injective
      simp [Equiv.permCongr_apply]
  · induction gs generalizing x with
    | nil => simpa using hfold
    | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, Equiv.permCongr_apply]
      rw [List.foldl_cons] at hfold
      apply ih (e (g (e.symm x))) (fun z hz => hgs z (List.mem_cons_of_mem g hz))
      simpa only [Equiv.symm_apply_apply] using hfold

end BGW.RandomMaps

end
