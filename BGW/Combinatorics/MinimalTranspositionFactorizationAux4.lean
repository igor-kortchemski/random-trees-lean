/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Combinatorics.MinimalTranspositionFactorizationAux3
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Restricting one cycle to a finite standard type

This private module transports one block factorization to `Fin B.card` and identifies the cycle
structure needed for Dénes' count. A singleton block is handled by the unique empty word.
-/

namespace BGW.Combinatorics.MinimalTranspositionFactorizationAux4

open Equiv Equiv.Perm

open BGW.Combinatorics.MinimalTranspositionFactorizationAux2

variable {n : ℕ}

def permCongrMul {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β :=
  { Equiv.permCongr e with map_mul' := fun σ τ => (e.permCongr_trans τ σ).symm }

lemma permCongrMul_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x y : α) :
    permCongrMul e (Equiv.swap x y) = Equiv.swap (e x) (e y) := by
  ext z
  by_cases hzx : z = e x
  · subst z
    simp [permCongrMul]
  by_cases hzy : z = e y
  · subst z
    simp [permCongrMul]
  have hx : e.symm z ≠ x := by
    intro h
    apply hzx
    rw [← h, e.apply_symm_apply]
  have hy : e.symm z ≠ y := by
    intro h
    apply hzy
    rw [← h, e.apply_symm_apply]
  simp only [permCongrMul, MulEquiv.coe_mk, Equiv.permCongr_apply,
    Equiv.swap_apply_def, hx, hy, hzx, hzy, ite_false, e.apply_symm_apply]

lemma permCongrMul_isSwap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {τ : Perm α} (hτ : τ.IsSwap) :
    (permCongrMul e τ).IsSwap := by
  obtain ⟨x, y, hxy, rfl⟩ := hτ
  exact ⟨e x, e y, e.injective.ne hxy, permCongrMul_swap e x y⟩

lemma sameCycle_permCongrMul {α β : Type*} (e : α ≃ β) (τ : Perm α) (x y : α) :
    (permCongrMul e τ).SameCycle (e x) (e y) ↔ τ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    rw [← map_zpow (permCongrMul e) τ k] at hk
    simpa only [permCongrMul, MulEquiv.coe_mk, Equiv.permCongr_apply,
      e.symm_apply_apply] using hk
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [← map_zpow (permCongrMul e) τ k]
    simp [permCongrMul]

lemma cycleType_permCongrMul_of_cycleType_eq_singleton {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (τ : Perm α) {k : ℕ}
    (hτ : τ.cycleType = {k}) (hkcard : Fintype.card α = k) :
    (permCongrMul e τ).cycleType = {k} := by
  classical
  have hcycle : τ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [hτ])
  have hsupport : τ.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← τ.sum_cycleType, hτ]
    simpa only [Multiset.sum_singleton] using hkcard.symm
  have hmove (x : α) : τ x ≠ x := by
    apply Equiv.Perm.mem_support.mp
    rw [hsupport]
    exact Finset.mem_univ x
  have htargetMove (y : β) : permCongrMul e τ y ≠ y := by
    intro hy
    apply hmove (e.symm y)
    apply e.injective
    have hy' : y = e (e.symm y) := e.apply_symm_apply y |>.symm
    rw [hy'] at hy
    simpa only [permCongrMul, MulEquiv.coe_mk, Equiv.permCongr_apply,
      e.symm_apply_apply] using hy
  obtain ⟨x, hx, hxSame⟩ := hcycle
  have htargetCycle : (permCongrMul e τ).IsCycle := by
    apply (Equiv.Perm.isCycle_iff_sameCycle (htargetMove (e x))).mpr
    intro y
    exact ⟨fun _ => htargetMove y, fun _ => by
      have hs := hxSame (hmove (e.symm y))
      have ht := (sameCycle_permCongrMul e τ x (e.symm y)).mpr hs
      simpa using ht⟩
  have htargetSupport : (permCongrMul e τ).support = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro y
    exact Equiv.Perm.mem_support.mpr (htargetMove y)
  have hkcardβ : Fintype.card β = k := (Fintype.card_congr e).symm.trans hkcard
  have hcount : (permCongrMul e τ).cycleType.card = 1 :=
    Equiv.Perm.card_cycleType_eq_one.mpr htargetCycle
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcount
  have hsum := (permCongrMul e τ).sum_cycleType
  rw [ha, htargetSupport] at hsum
  have haβ : a = Fintype.card β := by simpa using hsum
  rw [ha, haβ.trans hkcardβ]

lemma permCongrMul_list_prod {α β : Type*} (e : α ≃ β) (l : List (Perm α)) :
    (l.map (permCongrMul e)).prod = permCongrMul e l.prod := by
  exact (map_list_prod (permCongrMul e) l).symm

abbrev LongFactorization {k : ℕ} (τ : Perm (Fin k)) :=
  {f : List.Vector (Perm (Fin k)) (k - 1) //
    (∀ ρ ∈ f.1, ρ.IsSwap) ∧ f.1.reverse.prod = τ}

noncomputable def transportBlock (D : CycleData n) (B : D.P.parts) :
    BlockFactorization D B ≃ LongFactorization (permCongrMul B.1.equivFin (blockPerm D B)) := by
  let e := permCongrMul B.1.equivFin
  refine
    { toFun := fun f => ⟨⟨f.1.1.map e, by simp only [List.length_map, f.1.2]⟩,
        fun τ hτ => ?_, ?_⟩
      invFun := fun f => ⟨⟨f.1.1.map e.symm, by simp only [List.length_map, f.1.2]⟩,
        fun τ hτ => ?_, ?_⟩
      left_inv := fun f => ?_
      right_inv := fun f => ?_ }
  · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
    exact permCongrMul_isSwap B.1.equivFin (f.2.1 ρ hρ)
  · change ((f.1.toList.map e).reverse.prod) = permCongrMul B.1.equivFin (blockPerm D B)
    rw [← List.map_reverse, permCongrMul_list_prod]
    exact congrArg (permCongrMul B.1.equivFin) f.2.2
  · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
    exact permCongrMul_isSwap B.1.equivFin.symm (f.2.1 ρ hρ)
  · change ((f.1.toList.map e.symm).reverse.prod) = blockPerm D B
    dsimp only [e]
    rw [← List.map_reverse, ← map_list_prod]
    exact (congrArg (permCongrMul B.1.equivFin).symm f.2.2).trans
      ((permCongrMul B.1.equivFin).symm_apply_apply _)
  · apply Subtype.ext
    apply List.Vector.toList_injective
    change (f.1.toList.map e).map e.symm = f.1.toList
    rw [List.map_map]
    calc
      _ = f.1.toList.map id := by
        apply List.map_congr_left
        intro τ _
        exact e.left_inv τ
      _ = f.1.toList := List.map_id _
  · apply Subtype.ext
    apply List.Vector.toList_injective
    change (f.1.toList.map e.symm).map e = f.1.toList
    rw [List.map_map]
    calc
      _ = f.1.toList.map id := by
        apply List.map_congr_left
        intro τ _
        exact e.right_inv τ
      _ = f.1.toList := List.map_id _

private lemma block_mem_iff (D : CycleData n) (B : D.P.parts) (z : Fin n) :
    D.σ z ∈ B.1 ↔ z ∈ B.1 := by
  constructor
  · intro hz
    have hz' := Equiv.Perm.perm_symm_on_of_perm_on_finite
      (fun w hw => mapsTo_cycleBlock D B w hw) hz
    simpa using hz'
  · exact fun hz => mapsTo_cycleBlock D B z hz

lemma block_sameCycle (D : CycleData n) (B : D.P.parts) (x y : B.1) :
    (blockPerm D B).SameCycle x y := by
  apply (Equiv.Perm.sameCycle_subtypePerm (h := block_mem_iff D B)).mpr
  apply (D.mem_part x.1 y.1).mp
  rw [D.P.part_eq_of_mem B.2 x.2]
  exact y.2

lemma block_apply_ne (D : CycleData n) (B : D.P.parts) (z : B.1) :
    blockPerm D B z ≠ z ↔ D.σ z.1 ≠ z.1 := by
  constructor
  · intro hfix hσ
    exact hfix (Subtype.ext hσ)
  · intro hσ heq
    exact hσ (congrArg Subtype.val heq)

lemma cycleType_blockPerm_of_two_le (D : CycleData n) (B : D.P.parts)
    (hk : 2 ≤ B.1.card) : (blockPerm D B).cycleType = {B.1.card} := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := B.1)
    (by simpa using (show 1 < B.1.card by omega))
  have hmove (z : B.1) : blockPerm D B z ≠ z := by
    rw [block_apply_ne]
    intro hfix
    have hsx : D.σ.SameCycle x.1 z.1 :=
      (Equiv.Perm.sameCycle_subtypePerm (h := block_mem_iff D B)).mp
        (block_sameCycle D B x z)
    have hsy : D.σ.SameCycle y.1 z.1 :=
      (Equiv.Perm.sameCycle_subtypePerm (h := block_mem_iff D B)).mp
        (block_sameCycle D B y z)
    exact hxy (Subtype.ext ((hsx.eq_of_right hfix).trans (hsy.eq_of_right hfix).symm))
  have hcycle : (blockPerm D B).IsCycle := by
    apply (Equiv.Perm.isCycle_iff_sameCycle (hmove x)).mpr
    intro z
    exact ⟨fun _ => hmove z, fun _ => block_sameCycle D B x z⟩
  have hsupport : (blockPerm D B).support = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro z
    exact Equiv.Perm.mem_support.mpr (hmove z)
  have hcard : (blockPerm D B).support.card = B.1.card := by
    rw [hsupport]
    simp
  have hcount : (blockPerm D B).cycleType.card = 1 :=
    Equiv.Perm.card_cycleType_eq_one.mpr hcycle
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcount
  rw [ha]
  have hs := (blockPerm D B).sum_cycleType
  rw [ha, hcard] at hs
  have haB : a = B.1.card := by simpa using hs
  rw [haB]

lemma card_blockFactorization_of_card_one (D : CycleData n) (B : D.P.parts)
    [Fintype (BlockFactorization D B)] (hk : B.1.card = 1) :
    Fintype.card (BlockFactorization D B) = 1 := by
  classical
  let _ : Subsingleton B.1 := Fintype.card_le_one_iff_subsingleton.mp
    (by simpa only [Fintype.card_coe] using (show B.1.card ≤ 1 by omega))
  let f0 : BlockFactorization D B := ⟨⟨[], by simp [hk]⟩, by
    constructor
    · simp
    · exact Subsingleton.elim _ _⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨f0, fun f => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply List.length_eq_zero_iff.mp
  simp only [f.1.2, hk, Nat.sub_self]

lemma card_longFactorization_transport (D : CycleData n) (B : D.P.parts)
    [Fintype (BlockFactorization D B)]
    [Fintype (LongFactorization (permCongrMul B.1.equivFin (blockPerm D B)))] :
    Fintype.card (BlockFactorization D B) =
      Fintype.card (LongFactorization (permCongrMul B.1.equivFin (blockPerm D B))) := by
  classical
  exact Fintype.card_congr (transportBlock D B)


lemma unique_support_cycleBlock (D : CycleData n) {G : SimpleGraph (Fin n)}
    {l : List (Perm (Fin n))} (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l)
    (hreach : ∀ i j, G.Reachable i j ↔ D.σ.SameCycle i j)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1 := by
  intro τ hτ
  obtain ⟨x, y, hxy, hswap⟩ := hswaps τ hτ
  let B : D.P.parts := ⟨D.P.part x, D.P.part_mem.mpr (Finset.mem_univ x)⟩
  have hxB : x ∈ B.1 := D.P.mem_part (Finset.mem_univ x)
  have hadj : G.Adj x y := (hG x y).mpr ⟨hxy, by rw [← hswap]; exact hτ⟩
  have hyB : y ∈ B.1 := (D.mem_part x y).mpr ((hreach x y).mp hadj.reachable)
  refine ⟨B, ?_, fun C hC => ?_⟩
  · intro z hz
    rw [hswap, Equiv.Perm.support_swap hxy] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxB
    · have hzy : z = y := Finset.mem_singleton.mp hz
      simpa only [hzy] using hyB
  · apply (block_eq_of_mem D hxB ?_).symm
    apply hC
    rw [hswap, Equiv.Perm.support_swap hxy]
    simp


lemma card_globalFactorization_of_parts_empty (D : CycleData n)
    [Fintype (GlobalFactorization D)] (hp : D.P.parts = ∅) :
    Fintype.card (GlobalFactorization D) =
      Nat.multinomial D.P.parts (fun B => B.card - 1) *
        ∏ B ∈ D.P.parts, B.card ^ (B.card - 2) := by
  classical
  have hn : n = 0 := by
    by_contra hn
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hi := D.P.part_mem.mpr (Finset.mem_univ i)
    rw [hp] at hi
    simp at hi
  subst n
  rw [hp, Nat.multinomial_empty, Finset.prod_empty, Nat.mul_one, Fintype.card_eq_one_iff]
  let f0 : GlobalFactorization D := ⟨⟨[], by simp [hp]⟩, by
    constructor
    · simp
    · exact Subsingleton.elim _ _⟩
  refine ⟨f0, fun f => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply List.length_eq_zero_iff.mp
  simp only [f.1.2, hp, Finset.card_empty, Nat.sub_zero]

end BGW.Combinatorics.MinimalTranspositionFactorizationAux4
