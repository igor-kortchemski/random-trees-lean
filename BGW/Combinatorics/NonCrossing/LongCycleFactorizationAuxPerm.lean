/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Weight

/-!
# Permutation helper for [FerayKortchemski2018] factorizations

These proof-only lemmas identify cycles of disjoint products and ordered list cycles.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPerm

/-- Same-cycle membership for a product of disjoint permutations. -/
theorem sameCycle_mul_of_disjoint {α : Type*} {f g : Equiv.Perm α}
    (h : Equiv.Perm.Disjoint f g) (i j : α) :
    (f * g).SameCycle i j ↔ f.SameCycle i j ∨ g.SameCycle i j := by
  have hc : Commute f g := h.commute
  constructor
  · rintro ⟨z, hz⟩
    rw [hc.mul_zpow, Equiv.Perm.mul_apply] at hz
    rcases h.zpow_disjoint_zpow z z i with hfi | hgi
    · right
      refine ⟨z, ?_⟩
      have hcomm : (g ^ z) ((f ^ z) i) = (f ^ z) ((g ^ z) i) := by
        have hcomm := congrArg (fun p : Equiv.Perm α => p i) (hc.zpow_zpow z z).eq
        simpa only [Equiv.Perm.mul_apply] using hcomm.symm
      calc
        (g ^ z) i = (g ^ z) ((f ^ z) i) := by rw [hfi]
        _ = (f ^ z) ((g ^ z) i) := hcomm
        _ = j := hz
    · left
      exact ⟨z, by simpa only [hgi] using hz⟩
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · rcases h.zpow_disjoint_zpow z z i with hfi | hgi
      · have hij : i = j := by rw [← hz, hfi]
        exact hij.sameCycle _
      · exact ⟨z, by rwa [hc.mul_zpow, Equiv.Perm.mul_apply, hgi]⟩
    · rcases h.zpow_disjoint_zpow z z i with hfi | hgi
      · refine ⟨z, ?_⟩
        rw [hc.mul_zpow, Equiv.Perm.mul_apply]
        have hcomm : (f ^ z) ((g ^ z) i) = (g ^ z) ((f ^ z) i) := by
          have hcomm := congrArg (fun p : Equiv.Perm α => p i) (hc.zpow_zpow z z).eq
          simpa only [Equiv.Perm.mul_apply] using hcomm
        rw [hcomm, hfi]
        exact hz
      · have hij : i = j := by rw [← hz, hgi]
        exact hij.sameCycle _


/-- Same-cycle membership for an increasingly ordered list cycle. -/
theorem sameCycle_formPerm {α : Type*} [DecidableEq α]
    {l : List α} (hl : l.Nodup) (i j : α) :
    l.formPerm.SameCycle i j ↔ (i ∈ l ∧ j ∈ l) ∨ (i = j ∧ i ∉ l) := by
  constructor
  · rintro ⟨z, hz⟩
    by_cases hi : i ∈ l
    · left
      refine ⟨hi, ?_⟩
      have hzmem : (l.formPerm ^ z) i ∈ {a | a ∈ l} :=
        (hl.isCycleOn_formPerm.1.perm_zpow z).mapsTo hi
      rwa [hz] at hzmem
    · right
      have hfix : l.formPerm i = i := List.formPerm_apply_of_notMem hi
      exact ⟨(Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix z).symm.trans hz, hi⟩
  · rintro (⟨hi, hj⟩ | ⟨rfl, hi⟩)
    · exact hl.isCycleOn_formPerm.2 hi hj
    · exact Equiv.Perm.SameCycle.rfl

/-- Same-cycle membership for a product of disjoint list cycles. -/
theorem sameCycle_prod_formPerm {α : Type*} [DecidableEq α] [LinearOrder α]
    [Fintype α] (bs : List (Finset α)) (hdisjoint : bs.Pairwise _root_.Disjoint) (i j : α) :
    ((bs.map fun B => List.formPerm (B.sort (· ≤ ·))).prod).SameCycle i j ↔
      (∃ B ∈ bs, i ∈ B ∧ j ∈ B) ∨ (i = j ∧ ∀ B ∈ bs, i ∉ B) := by
  induction bs with
  | nil => simp [Equiv.Perm.sameCycle_one]
  | cons B bs ih =>
    have hdisjoint' : Equiv.Perm.Disjoint (List.formPerm (B.sort (· ≤ ·)))
        ((bs.map fun C => List.formPerm (C.sort (· ≤ ·))).prod) := by
      apply Equiv.Perm.disjoint_prod_right
      intro g hg
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hg
      have hBC : _root_.Disjoint B C := List.rel_of_pairwise_cons hdisjoint hC
      have hBC' : _root_.Disjoint (B.sort (· ≤ ·)).toFinset
          (C.sort (· ≤ ·)).toFinset := by
        simpa using hBC
      exact Equiv.Perm.disjoint_iff_disjoint_support.mpr
        (hBC'.mono (List.support_formPerm_le (B.sort (· ≤ ·)))
          (List.support_formPerm_le (C.sort (· ≤ ·))))
    rw [List.map_cons, List.prod_cons, sameCycle_mul_of_disjoint hdisjoint',
      sameCycle_formPerm (B.sort_nodup _), ih hdisjoint.of_cons]
    simp only [List.mem_cons, Finset.mem_sort]
    have hfixed {i j : α} (hij : i = j) :
        (∃ C, (C = B ∨ C ∈ bs) ∧ i ∈ C ∧ j ∈ C) ∨
          (i = j ∧ ∀ C, (C = B ∨ C ∈ bs) → i ∉ C) := by
      by_cases h : ∃ C, (C = B ∨ C ∈ bs) ∧ i ∈ C
      · obtain ⟨C, hC, hiC⟩ := h
        exact Or.inl ⟨C, hC, hiC, by rwa [← hij]⟩
      · exact Or.inr ⟨hij, fun C hC hiC => h ⟨C, hC, hiC⟩⟩
    constructor
    · rintro ((⟨hiB, hjB⟩ | ⟨hij, hiB⟩) |
        (⟨C, hC, hiC, hjC⟩ | ⟨hij, hi⟩))
      · exact Or.inl ⟨B, Or.inl rfl, hiB, hjB⟩
      · exact hfixed hij
      · exact Or.inl ⟨C, Or.inr hC, hiC, hjC⟩
      · exact hfixed hij
    · rintro (⟨C, hC, hiC, hjC⟩ | ⟨hij, hi⟩)
      · rcases hC with rfl | hC
        · exact Or.inl (Or.inl ⟨hiC, hjC⟩)
        · exact Or.inr (Or.inl ⟨C, hC, hiC, hjC⟩)
      · exact Or.inl (Or.inr ⟨hij, fun hiB => hi B (Or.inl rfl) hiB⟩)


/-- A function invariant under one permutation step is constant on each cycle. -/
theorem eq_of_sameCycle_of_apply_eq {α β : Type*} [Finite α] {f : Equiv.Perm α}
    {g : α → β} (h : ∀ x, g (f x) = g x) {x y : α}
    (hxy : f.SameCycle x y) : g x = g y := by
  obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
  induction k generalizing y with
  | zero => simpa using congrArg g hk
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply] at hk
    calc
      g x = g ((f ^ k) x) := ih ⟨k, rfl⟩ rfl
      _ = g (f ((f ^ k) x)) := (h _).symm
      _ = g y := congrArg g hk

/-- A refinement with the same number of blocks is the same finite partition. -/
theorem Finpartition.eq_of_le_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Finpartition (Finset.univ : Finset α)}
    (h : P ≤ Q) (hc : P.parts.card = Q.parts.card) : P = Q := by
  classical
  let f : Finset α → Finset α := fun B =>
    if hB : B ∈ P.parts then (h hB).choose else ∅
  have hf (B : Finset α) (hB : B ∈ P.parts) : f B ∈ Q.parts := by
    simp only [f, hB, dite_eq_left]
    exact (h hB).choose_spec.1
  have hsub (B : Finset α) (hB : B ∈ P.parts) : B ≤ f B := by
    simp only [f, hB, dite_eq_left]
    exact (h hB).choose_spec.2
  have hfmaps : Set.MapsTo f P.parts Q.parts := fun B hB => hf B hB
  have hfsurj : Set.SurjOn f P.parts Q.parts := by
    intro C hC
    obtain ⟨B, hB, hBC⟩ := Finpartition.exists_le_of_le h hC
    obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts hB
    refine ⟨B, hB, ?_⟩
    exact (Q.eq_of_mem_parts hC (hf _ hB) (hBC hb) (hsub _ hB hb)).symm
  have hfinj : Set.InjOn f P.parts :=
    Finset.injOn_of_surjOn_of_card_le f hfmaps hfsurj hc.le
  have hf_eq (B : Finset α) (hB : B ∈ P.parts) : B = f B := by
    apply Finset.Subset.antisymm (hsub _ hB)
    intro x hx
    let D := P.part x
    have hD : D ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
    have hxD : x ∈ D := P.mem_part (Finset.mem_univ x)
    have hfD : f D = f B :=
      Q.eq_of_mem_parts (hf _ hD) (hf _ hB) (hsub _ hD hxD) hx
    have hDB : D = B := hfinj hD hB hfD
    rwa [← hDB]
  apply Finpartition.ext
  apply Finset.ext
  intro B
  constructor
  · intro hB
    rw [hf_eq B hB]
    exact hf _ hB
  · intro hB
    obtain ⟨C, hC, hCf⟩ := hfsurj hB
    rw [← hCf, ← hf_eq C hC]
    exact hC


/-- A cyclic successor in a sorted block either follows the previous label in that
block or wraps from its maximum to its minimum. -/
private theorem formPerm_ordered_step {α : Type*} [LinearOrder α]
    (B : Finset α) (x : α) (hx : x ∈ B) :
    let y := (B.sort (· ≤ ·)).formPerm x
    y ∈ B ∧
      ((x < y ∧ ∀ z ∈ B, ¬ (x < z ∧ z < y)) ∨
        ((∀ z ∈ B, z ≤ x) ∧ ∀ z ∈ B, y ≤ z)) := by
  let l := B.sort (· ≤ ·)
  have hsort : l.SortedLT := B.sortedLT_sort
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (show x ∈ l by simpa [l] using hx)
  dsimp only
  change l.formPerm x ∈ B ∧ _
  rw [← hix, List.formPerm_apply_getElem _ hsort.nodup]
  have hpos : 0 < l.length := by omega
  constructor
  · exact (B.mem_sort (· ≤ ·)).mp (List.getElem_mem (Nat.mod_lt _ hpos))
  · by_cases hnext : i + 1 < l.length
    · simp only [Nat.mod_eq_of_lt hnext]
      left
      refine ⟨hsort.getElem_lt_getElem_of_lt (by omega), ?_⟩
      intro z hz hzbetween
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show z ∈ l by simpa [l] using hz)
      have h₁ := hsort.getElem_lt_getElem_iff.mp hzbetween.1
      have h₂ := hsort.getElem_lt_getElem_iff.mp hzbetween.2
      omega
    · have hlast : i + 1 = l.length := by omega
      simp only [hlast, Nat.mod_self]
      right
      constructor <;> intro z hz
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show z ∈ l by simpa [l] using hz)
        exact hsort.sortedLE.getElem_le_getElem_of_le (by omega)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show z ∈ l by simpa [l] using hz)
        exact hsort.sortedLE.getElem_le_getElem_of_le (Nat.zero_le _)

/-- The product of the disjoint sorted block cycles acts as the cycle of the block
containing the input, with the same ordered-step characterization. -/
theorem partition_product_ordered_step {α : Type*} [LinearOrder α] [Fintype α]
    (P : Finpartition (Finset.univ : Finset α)) (x : α) :
    let B := P.part x
    let y := ((P.parts.toList.map fun C : Finset α => (C.sort (· ≤ ·)).formPerm).prod) x
    y ∈ B ∧
      ((x < y ∧ ∀ z ∈ B, ¬ (x < z ∧ z < y)) ∨
        ((∀ z ∈ B, z ≤ x) ∧ ∀ z ∈ B, y ≤ z)) := by
  classical
  let B := P.part x
  let f (C : Finset α) := (C.sort (· ≤ ·)).formPerm
  have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)
  have hx : x ∈ B := P.mem_part (Finset.mem_univ _)
  have hd : ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → (f C).Disjoint (f D) := by
    intro C hC D hD hne
    have hle (E : Finset α) : (f E).support ⊆ E := by
      simpa [f] using List.support_formPerm_le (E.sort (· ≤ ·))
    exact Equiv.Perm.disjoint_iff_disjoint_support.mpr
      ((P.disjoint hC hD hne).mono (hle C) (hle D))
  have hp : (P.parts.toList.map f).Pairwise Equiv.Perm.Disjoint := by
    apply List.pairwise_map.mpr
    exact P.parts.nodup_toList.pairwise_of_forall_ne fun C hC D hD hne =>
      hd C (Finset.mem_toList.mp hC) D (Finset.mem_toList.mp hD) hne
  have heq : (P.parts.toList.map f).prod x = f B x := by
    by_cases h : x ∈ (f B).support
    · exact (Equiv.Perm.eq_on_support_mem_disjoint
        (List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hB, rfl⟩) hp x h).symm
    · rw [Equiv.Perm.notMem_support.mp h]
      apply Equiv.Perm.notMem_support.mp
      intro hs
      obtain ⟨g, hg, hxg⟩ := Equiv.Perm.exists_mem_support_of_mem_support_prod hs
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hg
      have hxC : x ∈ C := by
        simpa using List.support_formPerm_le (C.sort (· ≤ ·)) hxg
      have he := P.eq_of_mem_parts (Finset.mem_toList.mp hC) hB hxC hx
      exact h (he ▸ hxg)
  dsimp only
  change _ ∈ B ∧ _
  rw [show (P.parts.toList.map (fun C : Finset α => (C.sort (· ≤ ·)).formPerm)).prod x =
    f B x from heq]
  exact formPerm_ordered_step B x hx

end BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPerm
