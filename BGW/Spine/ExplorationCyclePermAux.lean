/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycle classes and adjacent transpositions

Private lemmas describing how multiplication by a transposition merges two different cycle
classes of a finite permutation. The finite Find cycle proof uses this algebraic interface.
-/

@[expose] public section

noncomputable section

open Set

namespace BGW.Spine

private def MergedCycle {α : Type*} (f : Equiv.Perm α) (a b x y : α) : Prop :=
  f.SameCycle x y ∨ (f.SameCycle x a ∧ f.SameCycle y b) ∨
    (f.SameCycle x b ∧ f.SameCycle y a)

private theorem mergedCycle_refl {α : Type*} (f : Equiv.Perm α) (a b x : α) :
    MergedCycle f a b x x := by
  exact Or.inl (Equiv.Perm.SameCycle.refl f x)

private theorem mergedCycle_symm {α : Type*} {f : Equiv.Perm α} {a b x y : α}
    (h : MergedCycle f a b x y) : MergedCycle f a b y x := by
  rcases h with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨hyb, hxa⟩)
  · exact Or.inr (Or.inl ⟨hya, hxb⟩)

private theorem mergedCycle_trans {α : Type*} {f : Equiv.Perm α} {a b x y z : α}
    (hab : ¬f.SameCycle a b) (hxy : MergedCycle f a b x y)
    (hyz : MergedCycle f a b y z) : MergedCycle f a b x z := by
  rcases hxy with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (Or.inl ⟨hxy.trans hya', hzb⟩)
    · exact Or.inr (Or.inr ⟨hxy.trans hyb', hza⟩)
  · rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
    · exact Or.inr (Or.inl ⟨hxa, hyz.symm.trans hyb⟩)
    · exact (hab (hyb.symm.trans hya').symm).elim
    · exact Or.inl (hxa.trans hza.symm)
  · rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
    · exact Or.inr (Or.inr ⟨hxb, hyz.symm.trans hya⟩)
    · exact Or.inl (hxb.trans hzb.symm)
    · exact (hab (hya.symm.trans hyb')).elim

private theorem sameCycle_apply_eq {α : Type*} {f : Equiv.Perm α}
    {x y : α} (h : f x = y) : f.SameCycle x y := by
  refine ⟨1, ?_⟩
  simpa using h

private theorem sameCycle_of_forall_apply {α : Type*} [Finite α] {f g : Equiv.Perm α}
    {x y : α} (hstep : ∀ z, f.SameCycle z (g z)) (h : g.SameCycle x y) :
    f.SameCycle x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  clear h
  revert hn
  induction n generalizing x with
  | zero =>
    intro hn
    simp only [pow_zero, Equiv.Perm.one_apply] at hn
    exact hn ▸ Equiv.Perm.SameCycle.refl f y
  | succ n ih =>
    intro hn
    rw [pow_succ, Equiv.Perm.mul_apply] at hn
    exact (hstep x).trans (ih hn)

private theorem sameCycle_swap_walk {α : Type*} [Finite α] [DecidableEq α]
    {f : Equiv.Perm α} {a b : α} (hab : ¬f.SameCycle a b) :
    (Equiv.swap a b * f).SameCycle b (f.symm b) := by
  have hb : f.SameCycle b (f.symm b) := by
    exact Equiv.Perm.sameCycle_symm_apply_right.mpr (Equiv.Perm.SameCycle.refl f b)
  obtain ⟨n, hn⟩ := hb.exists_nat_pow_eq
  let hex : ∃ j, (f ^ j) b = f.symm b := ⟨n, hn⟩
  let m := Nat.find hex
  have hm : (f ^ m) b = f.symm b := Nat.find_spec hex
  have hne_a (i : ℕ) : (f ^ i) b ≠ a := by
    intro hia
    apply hab
    have hab' : f.SameCycle b a := ⟨(i : ℤ), by simpa using hia⟩
    exact hab'.symm
  have hne_b {i : ℕ} (hi : i < m) : (f ^ (i + 1)) b ≠ b := by
    intro hib
    have hi' : i + 1 ≤ m := hi
    have hshort : (f ^ (m - (i + 1))) b = f.symm b := by
      calc
        (f ^ (m - (i + 1))) b = (f ^ (m - (i + 1))) ((f ^ (i + 1)) b) := by rw [hib]
        _ = (f ^ m) b := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hi']
        _ = f.symm b := hm
    have := Nat.find_min' hex hshort
    omega
  have hwalk (i : ℕ) (hi : i ≤ m) :
      ((Equiv.swap a b * f) ^ i) b = (f ^ i) b := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have him : i < m := by omega
      simp only [pow_succ', Equiv.Perm.mul_apply, ih him.le]
      have hb' : f ((f ^ i) b) ≠ b := by
        simpa only [pow_succ', Equiv.Perm.mul_apply] using hne_b him
      have ha' : f ((f ^ i) b) ≠ a := by
        simpa only [pow_succ', Equiv.Perm.mul_apply] using hne_a (i + 1)
      rw [Equiv.swap_apply_of_ne_of_ne (a := a) (b := b) ha' hb']
  refine ⟨(m : ℤ), ?_⟩
  rw [zpow_natCast, hwalk m le_rfl, hm]

private theorem sameCycle_swap_mul_apply {α : Type*} [Finite α] [DecidableEq α]
    {f : Equiv.Perm α} {a b : α} (hab : ¬f.SameCycle a b) (z : α) :
    (Equiv.swap a b * f).SameCycle z (f z) := by
  let F := Equiv.swap a b * f
  change F.SameCycle z (f z)
  by_cases hza : f z = a
  · have hstep : F.SameCycle z b := by
      apply sameCycle_apply_eq
      simp [F, Equiv.Perm.mul_apply, hza]
    have hwa : F.SameCycle (f.symm b) a := by
      apply sameCycle_apply_eq
      simp [F, Equiv.Perm.mul_apply]
    rw [hza]
    exact hstep.trans ((sameCycle_swap_walk hab).trans hwa)
  · by_cases hzb : f z = b
    · have hstep : F.SameCycle z a := by
        apply sameCycle_apply_eq
        simp [F, Equiv.Perm.mul_apply, hzb]
      have hwa : F.SameCycle (f.symm a) b := by
        apply sameCycle_apply_eq
        simp [F, Equiv.Perm.mul_apply]
      have hwalk : F.SameCycle a (f.symm a) := by
        simpa [F, Equiv.swap_comm] using
          (sameCycle_swap_walk (fun h => hab h.symm) (a := b) (b := a))
      rw [hzb]
      exact hstep.trans (hwalk.trans hwa)
    · exact sameCycle_apply_eq (by
        simp [F, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb])

private theorem sameCycle_swap_mul_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {f : Equiv.Perm α} {a b : α} (hab : ¬f.SameCycle a b) {x y : α}
    (hxy : f.SameCycle x y) : (Equiv.swap a b * f).SameCycle x y := by
  exact sameCycle_of_forall_apply (sameCycle_swap_mul_apply hab) hxy

private theorem sameCycle_swap_mul_cross {α : Type*} [Finite α] [DecidableEq α]
    {f : Equiv.Perm α} {a b : α} (hab : ¬f.SameCycle a b) :
    (Equiv.swap a b * f).SameCycle a b := by
  have hlocal := sameCycle_swap_mul_apply hab (f.symm a)
  have hdirect : (Equiv.swap a b * f).SameCycle (f.symm a) b := by
    apply sameCycle_apply_eq
    simp [Equiv.Perm.mul_apply]
  simpa only [Equiv.apply_symm_apply] using hlocal.symm.trans hdirect

private theorem sameCycle_swap_mul_iff {α : Type*} [Finite α] [DecidableEq α]
    {f : Equiv.Perm α} {a b x y : α} (hab : ¬f.SameCycle a b) :
    (Equiv.swap a b * f).SameCycle x y ↔ MergedCycle f a b x y := by
  let F := Equiv.swap a b * f
  have hstep (z : α) : MergedCycle f a b z (F z) := by
    by_cases hza : f z = a
    · have hb_eq : F z = b := by simp [F, Equiv.Perm.mul_apply, hza]
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [← hza]
        exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl f z)
      · exact hb_eq ▸ Equiv.Perm.SameCycle.refl f b
    · by_cases hzb : f z = b
      · have ha_eq : F z = a := by simp [F, Equiv.Perm.mul_apply, hzb]
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [← hzb]
          exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl f z)
        · exact ha_eq ▸ Equiv.Perm.SameCycle.refl f a
      · refine Or.inl ?_
        have heq : F z = f z := by
          simp [F, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact heq ▸ Equiv.Perm.sameCycle_apply_right.mpr
          (Equiv.Perm.SameCycle.refl f z)
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    clear h
    revert hn
    induction n generalizing x with
    | zero =>
      intro hn
      simp only [pow_zero, Equiv.Perm.one_apply] at hn
      exact hn ▸ mergedCycle_refl f a b y
    | succ n ih =>
      intro hn
      rw [pow_succ, Equiv.Perm.mul_apply] at hn
      exact mergedCycle_trans hab (hstep x) (ih hn)
  · intro h
    have hcross := sameCycle_swap_mul_cross hab
    rcases h with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact sameCycle_swap_mul_of_sameCycle hab hxy
    · exact (sameCycle_swap_mul_of_sameCycle hab hxa).trans
        (hcross.trans (sameCycle_swap_mul_of_sameCycle hab hyb).symm)
    · exact (sameCycle_swap_mul_of_sameCycle hab hxb).trans
        (hcross.symm.trans (sameCycle_swap_mul_of_sameCycle hab hya).symm)


private def EdgeRelated {α : Type*} (l : List (α × α)) (u v : α) : Prop :=
  u = v ∨ ∃ e ∈ l, (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)

private def Linked {α : Type*} (l : List (α × α)) : α → α → Prop :=
  Relation.EqvGen (EdgeRelated l)

private def Forest {α : Type*} (l : List (α × α)) : Prop :=
  ∀ e ∈ l, ∀ l', (∀ f ∈ l', f ∈ l) → e ∉ l' → ¬Linked l' e.1 e.2

private def MergedLinked {α : Type*} (r : α → α → Prop) (a b x y : α) : Prop :=
  r x y ∨ (r x a ∧ r y b) ∨ (r x b ∧ r y a)

private theorem mergedLinked_refl {α : Type*} {r : α → α → Prop}
    (hr : ∀ x, r x x) (a b x : α) : MergedLinked r a b x x :=
  Or.inl (hr x)

private theorem mergedLinked_symm {α : Type*} {r : α → α → Prop}
    (hr : ∀ x y, r x y → r y x) {a b x y : α}
    (h : MergedLinked r a b x y) : MergedLinked r a b y x := by
  rcases h with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · exact Or.inl (hr x y h)
  · exact Or.inr (Or.inr ⟨hyb, hxa⟩)
  · exact Or.inr (Or.inl ⟨hya, hxb⟩)

private theorem mergedLinked_trans {α : Type*} {r : α → α → Prop}
    (hs : ∀ x y, r x y → r y x) (hr : ∀ x y z, r x y → r y z → r x z)
    {a b : α} (hab : ¬r a b) {x y z : α} (hxy : MergedLinked r a b x y)
    (hyz : MergedLinked r a b y z) : MergedLinked r a b x z := by
  rcases hxy with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
    · exact Or.inl (hr x y z hxy hyz)
    · exact Or.inr (Or.inl ⟨hr x y a hxy hya', hzb⟩)
    · exact Or.inr (Or.inr ⟨hr x y b hxy hyb', hza⟩)
  · rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
    · exact Or.inr (Or.inl ⟨hxa, hr z y b (hs y z hyz) hyb⟩)
    · exact (hab (hr a y b (hs y a hya') hyb)).elim
    · exact Or.inl (hr x a z hxa (hs z a hza))
  · rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
    · exact Or.inr (Or.inr ⟨hxb, hr z y a (hs y z hyz) hya⟩)
    · exact Or.inl (hr x b z hxb (hs z b hzb))
    · exact (hab (hr a y b (hs y a hya) hyb')).elim

private theorem linked_mono {α : Type*} {l₁ l₂ : List (α × α)}
    (hl : ∀ e ∈ l₁, e ∈ l₂) {u v : α} (h : Linked l₁ u v) : Linked l₂ u v := by
  induction h with
  | rel a b hab =>
    apply Relation.EqvGen.rel
    rcases hab with rfl | ⟨e, he, huv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, hl e he, huv⟩
  | refl => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ hab hbc => exact Relation.EqvGen.trans _ _ _ hab hbc

private theorem linked_single {α : Type*} {l : List (α × α)} {a b : α}
    (h : EdgeRelated l a b) : Linked l a b :=
  Relation.EqvGen.rel a b h

private theorem linked_refl {α : Type*} (l : List (α × α)) (a : α) : Linked l a a :=
  Relation.EqvGen.refl a

private theorem linked_nil {α : Type*} {u v : α} : Linked [] u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | ⟨e, he, _⟩
      · rfl
      · simp at he
    | refl => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ hab hbc => exact hab.trans hbc
  · rintro rfl
    exact linked_refl [] u

private theorem linked_cons_iff {α : Type*} (e : α × α) (l : List (α × α))
    (he : ¬Linked l e.1 e.2) (u v : α) :
    Linked (e :: l) u v ↔ MergedLinked (Linked l) e.1 e.2 u v := by
  let R := Linked l
  have hRrefl : ∀ x, R x x := linked_refl l
  have hRsymm : ∀ x y, R x y → R y x := fun _ _ h => h.symm
  have hRtrans : ∀ x y z, R x y → R y z → R x z :=
    fun _ _ _ hxy hyz => Relation.EqvGen.trans _ _ _ hxy hyz
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | ⟨f, hf, hab⟩
      · exact mergedLinked_refl hRrefl e.1 e.2 a
      · simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨hRrefl _, hRrefl _⟩)
          · exact Or.inr (Or.inr ⟨hRrefl _, hRrefl _⟩)
        · exact Or.inl (Relation.EqvGen.rel a b (Or.inr ⟨f, hf, hab⟩))
    | refl => exact mergedLinked_refl hRrefl e.1 e.2 _
    | symm a b _ ih => exact mergedLinked_symm hRsymm ih
    | trans a b c _ _ ihab ihbc =>
      exact mergedLinked_trans hRsymm hRtrans he ihab ihbc
  · intro h
    rcases h with h | ⟨hue, hve⟩ | ⟨hue, hve⟩
    · exact linked_mono (l₁ := l) (l₂ := e :: l)
        (fun f hf => List.mem_cons.mpr (Or.inr hf)) h
    · apply Relation.EqvGen.trans _ _ _ (linked_mono (l₁ := l) (l₂ := e :: l)
        (fun f hf => List.mem_cons.mpr (Or.inr hf)) hue)
      apply Relation.EqvGen.trans _ _ _ (linked_single (l := e :: l)
        (Or.inr ⟨e, List.mem_cons.mpr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩))
      exact linked_mono (l₁ := l) (l₂ := e :: l)
        (fun f hf => List.mem_cons.mpr (Or.inr hf)) (hRsymm _ _ hve)
    · apply Relation.EqvGen.trans _ _ _ (linked_mono (l₁ := l) (l₂ := e :: l)
        (fun f hf => List.mem_cons.mpr (Or.inr hf)) hue)
      apply Relation.EqvGen.trans _ _ _ (linked_single (l := e :: l)
        (Or.inr ⟨e, List.mem_cons.mpr (Or.inl rfl), Or.inr ⟨rfl, rfl⟩⟩))
      exact linked_mono (l₁ := l) (l₂ := e :: l)
        (fun f hf => List.mem_cons.mpr (Or.inr hf)) (hRsymm _ _ hve)

private theorem sameCycle_swap_prod {α : Type*} [Finite α] [DecidableEq α]
    (l : List (α × α)) (hl : l.Nodup) (hforest : Forest l) (u v : α) :
    ((l.map (fun e => Equiv.swap e.1 e.2)).prod).SameCycle u v ↔ Linked l u v := by
  induction l generalizing u v with
  | nil => simp only [List.map_nil, List.prod_nil, Equiv.Perm.sameCycle_one, linked_nil]
  | cons e l ih =>
    have hfl : Forest l := by
      intro f hf l' hsub hnot hsmall
      apply hforest f (by simp [hf]) l'
        (fun g hg => by simp [hsub g hg]) hnot hsmall
    have he : ¬Linked l e.1 e.2 := by
      exact hforest e (by simp) l (fun f hf => by simp [hf])
        ((List.nodup_cons.mp hl).1)
    have hne : ¬((l.map (fun e => Equiv.swap e.1 e.2)).prod).SameCycle e.1 e.2 := by
      rw [ih (List.nodup_cons.mp hl).2 hfl e.1 e.2]
      exact he
    rw [List.map_cons, List.prod_cons, sameCycle_swap_mul_iff hne]
    unfold MergedCycle
    simp_rw [ih (List.nodup_cons.mp hl).2 hfl]
    exact (linked_cons_iff e l he u v).symm

end BGW.Spine
