/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import all BGW.Combinatorics.MinimalTranspositionFactorization
import all BGW.Combinatorics.NonCrossing.GeodesicKrewerasAux4
import Mathlib.GroupTheory.Perm.Sign

/-!
# Cycle defect and transposition words

Private graph-rank calculations bound the cycle defect by the length of a transposition word.
The triangle inequality for defect then identifies the lengths of all prefixes and suffixes of a
minimal factorization.
-/

@[expose] public section

open BGW BGW.Combinatorics
open scoped BigOperators

namespace BGW.Combinatorics.NonCrossing

noncomputable section

private noncomputable local instance transpositionGraphDecidableRel {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    DecidableRel G.Adj := Classical.decRel _

private lemma card_components_le_cycleParts {n : ℕ} (σ : Equiv.Perm (Fin n))
    (l : List (Equiv.Perm (Fin n))) (hswaps : ∀ τ ∈ l, τ.IsSwap)
    (hprod : l.reverse.prod = σ) :
    Fintype.card (transpositionGraph l).ConnectedComponent ≤
      (cyclePartition σ).parts.card := by
  classical
  let G := transpositionGraph l
  let P := cyclePartition σ
  let partVertex (B : P.parts) : Fin n := (P.nonempty_of_mem_parts B.2).choose
  have hpartVertex (B : P.parts) : partVertex B ∈ B.1 :=
    (P.nonempty_of_mem_parts B.2).choose_spec
  let partComponent (B : P.parts) : G.ConnectedComponent :=
    G.connectedComponentMk (partVertex B)
  have hpartComponent (i : Fin n) :
      partComponent ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ =
        G.connectedComponentMk i := by
    apply SimpleGraph.ConnectedComponent.eq.mpr
    apply reachable_of_sameCycle_reverse_prod l hswaps
    rw [hprod]
    exact (mem_cyclePartition_part_iff σ i _).mp
      (hpartVertex ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩)|>.symm
  have hsurj : Function.Surjective partComponent := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ i => exact ⟨⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩, hpartComponent i⟩
  simpa using Fintype.card_le_of_surjective partComponent hsurj

private lemma card_edges_le_length {n : ℕ} (l : List (Equiv.Perm (Fin n))) :
    Fintype.card (transpositionGraph l).edgeSet ≤ l.length := by
  classical
  have hsub : edgeSwapList (transpositionGraph l) ⊆ l := by
    intro τ hτ
    obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff _ _).mp hτ
    exact hij.2
  rw [← SimpleGraph.edgeFinset_card, ← length_edgeSwapList]
  exact ((nodup_edgeSwapList _).subperm hsub).length_le

/-- The number of labels minus the number of cycle blocks bounds every transposition word. -/
private lemma cycleDefect_le_length {n : ℕ} (σ : Equiv.Perm (Fin n))
    (l : List (Equiv.Perm (Fin n))) (hswaps : ∀ τ ∈ l, τ.IsSwap)
    (hprod : l.reverse.prod = σ) :
    n - (cyclePartition σ).parts.card ≤ l.length := by
  classical
  obtain ⟨F, hFG, hFacyc, hreachFG⟩ :=
    (transpositionGraph l).exists_isAcyclic_reachable_eq_le
  have hcomp : Fintype.card F.ConnectedComponent ≤ (cyclePartition σ).parts.card := by
    let e : F.ConnectedComponent ≃ (transpositionGraph l).ConnectedComponent := by
      unfold SimpleGraph.ConnectedComponent
      exact Quot.congrRight (fun a b => by rw [hreachFG])
    rw [Fintype.card_congr e]
    exact card_components_le_cycleParts σ l hswaps hprod
  have hF_le_G : Fintype.card F.edgeSet ≤ Fintype.card (transpositionGraph l).edgeSet :=
    Fintype.card_le_of_injective (Set.inclusion (SimpleGraph.edgeSet_mono hFG))
      (Set.inclusion_injective (SimpleGraph.edgeSet_mono hFG))
  have hrank := MinimalTranspositionFactorizationAux.card_edgeSet_add_card_components_of_isAcyclic
    F hFacyc
  have hedge := card_edges_le_length l
  simp only [Fintype.card_fin] at hrank
  omega

private lemma nonempty_minimalFactorization {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nonempty (MinimalFactorization σ) := by
  classical
  rw [← Fintype.card_pos_iff, card_minimalFactorization_eq_multinomial_mul_prod]
  apply Nat.mul_pos (Nat.multinomial_pos _ _)
  apply Finset.prod_pos
  intro B hB
  exact pow_pos ((cyclePartition σ).nonempty_of_mem_parts hB).card_pos _

/-- Cycle defect is subadditive under multiplication. -/
private lemma cycleDefect_mul_le {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    n - (cyclePartition (τ * σ)).parts.card ≤
      (n - (cyclePartition σ).parts.card) + (n - (cyclePartition τ).parts.card) := by
  classical
  let f := nonempty_minimalFactorization σ
  let g := nonempty_minimalFactorization τ
  let l := (f.some.1.1 ++ g.some.1.1)
  have hswaps : ∀ ρ ∈ l, ρ.IsSwap := by
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact f.some.2.1 ρ hρ
    · exact g.some.2.1 ρ hρ
  have hprod : l.reverse.prod = τ * σ := by
    simp [l, f.some.2.2, g.some.2.2]
  have h := cycleDefect_le_length (τ * σ) l hswaps hprod
  simpa only [l, List.length_append, f.some.1.2, g.some.1.2] using h

private lemma sameCycle_finRotate {n : ℕ} (i j : Fin n) :
    (finRotate n).SameCycle i j := by
  by_cases hn : 2 ≤ n
  · apply (isCycle_finRotate_of_le hn).sameCycle <;>
      apply Equiv.Perm.mem_support.mp <;>
      rw [support_finRotate_of_le hn] <;> exact Finset.mem_univ _
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact Fin.elim0 i
    · exact (Subsingleton.elim i j).sameCycle _

private lemma card_parts_finRotate {n : ℕ} :
    (cyclePartition (finRotate n)).parts.card = if n = 0 then 0 else 1 := by
  classical
  split_ifs with hn
  · subst n
    simp only [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨i, _⟩ := (cyclePartition (finRotate 0)).nonempty_of_mem_parts hB
    exact Fin.elim0 i
  · have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
      ext j
      simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
      exact sameCycle_finRotate i j
    have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hmem : (Finset.univ : Finset (Fin n)) ∈ (cyclePartition (finRotate n)).parts := by
      let i : Fin n := Classical.choice hne
      have hm := (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i)
      simpa only [hpart] using hm
    rw [show (cyclePartition (finRotate n)).parts = {Finset.univ} by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hmem, fun B hB => ?_⟩
      obtain ⟨i, hi⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
      exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hi).symm.trans (hpart i),
      Finset.card_singleton]

private lemma length_minimalFactorization_finRotate {n : ℕ}
    (f : MinimalFactorization (finRotate n)) : f.1.1.length = n - 1 := by
  rw [f.1.2, card_parts_finRotate]
  split_ifs with hn
  · subst n; rfl
  · rfl

/-- Prefix and suffix products of a minimal long-cycle word have their exact minimal lengths. -/
private lemma lengths_take_drop_minimalFactorization {n K : ℕ}
    (f : MinimalFactorization (finRotate n)) :
      (f.1.1.take K).length = n - (cyclePartition (f.1.1.take K).reverse.prod).parts.card ∧
      (f.1.1.drop K).length = n - (cyclePartition (f.1.1.drop K).reverse.prod).parts.card := by
  let p := f.1.1.take K
  let s := f.1.1.drop K
  let σ := p.reverse.prod
  let τ := s.reverse.prod
  have hswaps_p : ∀ ρ ∈ p, ρ.IsSwap := fun ρ hρ => f.2.1 ρ (List.mem_of_mem_take hρ)
  have hswaps_s : ∀ ρ ∈ s, ρ.IsSwap := fun ρ hρ => f.2.1 ρ (List.mem_of_mem_drop hρ)
  have hprod : τ * σ = finRotate n := by
    rw [show τ * σ = (p ++ s).reverse.prod by simp [τ, σ, List.reverse_append],
      List.take_append_drop, f.2.2]
  have hp := cycleDefect_le_length σ p hswaps_p rfl
  have hs := cycleDefect_le_length τ s hswaps_s rfl
  have hmul := cycleDefect_mul_le σ τ
  have hfull : n - (cyclePartition (finRotate n)).parts.card = n - 1 := by
    rw [card_parts_finRotate]
    split_ifs with hn
    · subst n; rfl
    · rfl
  rw [hprod, hfull] at hmul
  have hlen : p.length + s.length = n - 1 := by
    have h := congrArg List.length (List.take_append_drop K f.1.1)
    rw [List.length_append, length_minimalFactorization_finRotate f] at h
    exact h
  change p.length = n - (cyclePartition σ).parts.card ∧
    s.length = n - (cyclePartition τ).parts.card
  constructor <;> omega


/-- A permutation whose cycles are increasingly oriented and whose cycle blocks do not cross. -/
private def IsGood {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  IsNonCrossing (cyclePartition σ) ∧
    ((cyclePartition σ).parts.toList.map fun B =>
      List.formPerm (B.sort (· ≤ ·))).prod = σ

private lemma formPerm_finRange (n : ℕ) :
    (List.finRange n).formPerm = finRotate n := by
  ext i
  have hi : i.val < (List.finRange n).length := by simp
  have hget : (List.finRange n)[i.val] = i := by simp
  rw [← hget, List.formPerm_apply_getElem _ (List.nodup_finRange n) i.val hi]
  simp [Fin.val_add]

private lemma cyclePartition_increasingProduct_aux {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    cyclePartition (P.parts.toList.map fun B =>
      List.formPerm (B.sort (· ≤ ·))).prod = P := by
  classical
  let σ := (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod
  have hpart (i : Fin n) : (cyclePartition σ).part i = P.part i := by
    ext j
    rw [mem_cyclePartition_part_iff]
    change (P.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod.SameCycle i j ↔ _
    rw [sameCycle_increasingProduct_iff]
    constructor
    · rintro ⟨B, hB, hiB, hjB⟩
      have hBi : P.part i = B := P.part_eq_of_mem hB hiB
      rwa [hBi]
    · intro hj
      exact ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i),
        P.mem_part (Finset.mem_univ i), hj⟩
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
    rw [← (cyclePartition σ).part_eq_of_mem hB hi, hpart]
    exact P.part_mem.mpr (Finset.mem_univ i)
  · intro hB
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hi, ← hpart]
    exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ i)

private lemma isGood_finRotate {n : ℕ} : IsGood (finRotate n) := by
  classical
  by_cases hn : n = 0
  · have hp : (cyclePartition (finRotate n)).parts = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [card_parts_finRotate]
      simp [hn]
    subst n
    constructor
    · intro B hB C hC a b c d
      exact Fin.elim0 a
    · rw [hp]
      simp only [Finset.toList_empty, List.map_nil, List.prod_nil]
      exact Subsingleton.elim _ _
  · have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
      ext j
      simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
      exact sameCycle_finRotate i j
    have hp : (cyclePartition (finRotate n)).parts = {Finset.univ} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have hm := (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i)
        simpa only [hpart] using hm
      · intro B hB
        obtain ⟨i, hi⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
        exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hi).symm.trans (hpart i)
    constructor
    · unfold IsNonCrossing
      intro B hB C hC
      rw [hp, Finset.mem_singleton] at hB hC
      subst B
      subst C
      intro a b c d _ _ _ _ _ _ _
      rfl
    · rw [hp]
      simpa only [Finset.toList_singleton, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Fin.sort_univ] using formPerm_finRange n

private lemma isGood_swap_of_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n)
    (hσ : IsGood σ) (hx : σ.SameCycle x y) :
    IsGood (Equiv.swap x y * σ) := by
  classical
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hy : y ∈ (cyclePartition σ).part x :=
      (mem_cyclePartition_part_iff σ x y).mpr hx
    obtain ⟨Q, hQ, hprod⟩ := split_increasingProduct_exists
      (cyclePartition σ) x y hxy hy hσ.1
    have hc : cyclePartition (Equiv.swap x y * σ) = Q := by
      rw [← hσ.2, ← hprod]
      exact cyclePartition_increasingProduct_aux Q
    rw [IsGood, hc]
    refine ⟨hQ, ?_⟩
    simpa only [hσ.2] using hprod
  · simpa only [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul] using hσ
  · have hy : x ∈ (cyclePartition σ).part y :=
      (mem_cyclePartition_part_iff σ y x).mpr hx.symm
    obtain ⟨Q, hQ, hprod⟩ := split_increasingProduct_exists
      (cyclePartition σ) y x hyx hy hσ.1
    have hc : cyclePartition (Equiv.swap y x * σ) = Q := by
      rw [← hσ.2, ← hprod]
      exact cyclePartition_increasingProduct_aux Q
    rw [Equiv.swap_comm]
    rw [IsGood, hc]
    refine ⟨hQ, ?_⟩
    simpa only [hσ.2] using hprod

private lemma isGood_take_of_all_lengths {n : ℕ}
    (l : List (Equiv.Perm (Fin n))) (hswaps : ∀ τ ∈ l, τ.IsSwap)
    (hlens : ∀ K, (l.take K).length =
      n - (cyclePartition (l.take K).reverse.prod).parts.card)
    (hgood : IsGood l.reverse.prod) (K : ℕ) : IsGood (l.take K).reverse.prod := by
  induction l using List.reverseRecOn generalizing K with
  | nil => simpa using hgood
  | append_singleton l t ih =>
    by_cases hK : K ≤ l.length
    · have hswaps' : ∀ τ ∈ l, τ.IsSwap := fun τ hτ => hswaps τ (by simp [hτ])
      have hgood' : IsGood l.reverse.prod := by
        obtain ⟨x, y, hxy, rfl⟩ := hswaps t (by simp)
        have hlen := hlens (l.length + 1)
        rw [List.take_of_length_le (by simp)] at hlen
        have hg := minimal_word_graph (l ++ [Equiv.swap x y]).reverse.prod
          (l ++ [Equiv.swap x y]) hlen hswaps rfl
        have hadj : (transpositionGraph (l ++ [Equiv.swap x y])).Adj x y :=
          adj_transpositionGraph_append l hxy
        have hsame : (l ++ [Equiv.swap x y]).reverse.prod.SameCycle x y :=
          (hg.2.2 x y).mp hadj.reachable
        have hs := isGood_swap_of_sameCycle (l ++ [Equiv.swap x y]).reverse.prod x y hgood hsame
        simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.prod_cons, mul_assoc, Equiv.swap_mul_self_mul] using hs
      have hshort : l.length = n - (cyclePartition l.reverse.prod).parts.card := by
        simpa using hlens l.length
      have hrec := ih hswaps' (fun J => by
        by_cases hJ : J ≤ l.length
        · have hlen := hlens J
          rw [List.take_append_of_le_length hJ] at hlen
          exact hlen
        · have hJl : l.length ≤ J := by omega
          simp only [List.take_of_length_le hJl, hshort]) hgood' K
      simpa only [List.take_append_of_le_length hK] using hrec
    · have hKl : (l ++ [t]).length ≤ K := by
        simp only [List.length_append, List.length_singleton]
        omega
      simpa only [List.take_of_length_le hKl] using hgood

private lemma isGood_prefixProduct {n K : ℕ}
    (f : MinimalFactorization (finRotate n)) :
    IsGood (f.1.1.take K).reverse.prod := by
  have hgood : IsGood f.1.1.reverse.prod := by
    simpa only [f.2.2] using (isGood_finRotate (n := n))
  exact isGood_take_of_all_lengths f.1.1 f.2.1
    (fun J => (lengths_take_drop_minimalFactorization (K := J) f).1) hgood K

private lemma isGeodesic_increasingCyclePerm_aux {n : ℕ} (P : NonCrossingPartition n) :
    ∃ f : MinimalFactorization (finRotate n),
      (f.1.1.take (n - (cyclePartition
        ((P.1.parts.toList.map fun B =>
        List.formPerm (B.sort (· ≤ ·))).prod)).parts.card)).reverse.prod =
        (P.1.parts.toList.map fun B => List.formPerm (B.sort (· ≤ ·))).prod := by
  exact backward_biane P

end

end BGW.Combinatorics.NonCrossing
