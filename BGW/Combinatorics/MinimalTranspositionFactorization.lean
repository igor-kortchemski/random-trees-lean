/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.LabelledTreeCount
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Order.Partition.Finpartition
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.List.Permutation
import all BGW.Combinatorics.MinimalTranspositionFactorizationAux
import all BGW.Combinatorics.MinimalTranspositionFactorizationAux4

/-!
# Minimal transposition factorizations

Permutations compose by `(f * g) x = f (g x)`. Minimal factorizations retain the stored-word
order and use the reversed list product, so the stored word is multiplied from left to right.
Cycle blocks include fixed points. Natural subtraction and powers are intentional throughout.

The general count is expressed using `Nat.multinomial`, with multiplicity `B.card - 1` at a
block `B`. `Nat.multinomial_spec` then gives the factorial formula in `ℝ≥0`. The full-cycle
count uses trees with an ordering of all edges and conjugation across all long cycles.
-/
@[expose] public section
open scoped BigOperators NNReal
namespace BGW.Combinatorics
noncomputable section
private noncomputable local instance transpositionGraphDecidableRel {n : ℕ}
    (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _
private noncomputable local instance vectorPermDecidablePred {α : Type*} {m : ℕ}
    (s : List α) : DecidablePred (fun v : List.Vector α m => List.Perm v.1 s) :=
  fun _ => Classical.propDecidable _
/-- The simple graph whose edges are the transpositions occurring in a word. Repeated swaps
collapse to one edge, and nonswap entries contribute no edge. -/
def transpositionGraph {n : ℕ} (l : List (Equiv.Perm (Fin n))) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ Equiv.swap i j ∈ l
  symm := ⟨by
    rintro i j ⟨hij, hswap⟩
    exact ⟨hij.symm, by rwa [Equiv.swap_comm]⟩⟩
/-- Adjacency in a transposition graph is membership of the corresponding swap in the word. -/
theorem adj_transpositionGraph_iff {n : ℕ}
    (l : List (Equiv.Perm (Fin n))) (i j : Fin n) :
    (transpositionGraph l).Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l :=
  Iff.rfl
private lemma reachable_transpositionGraph_nil {n : ℕ} {i j : Fin n} :
    (transpositionGraph ([] : List (Equiv.Perm (Fin n)))).Reachable i j ↔ i = j := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ ha _ => simp [transpositionGraph] at ha
  · rintro rfl
    rfl
private lemma transpositionGraph_mono_append {n : ℕ} (l : List (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) : transpositionGraph l ≤ transpositionGraph (l ++ [τ]) := by
  intro i j hij
  exact ⟨hij.1, List.mem_append_left _ hij.2⟩
private lemma adj_transpositionGraph_append {n : ℕ} (l : List (Equiv.Perm (Fin n)))
    {x y : Fin n} (hxy : x ≠ y) :
    (transpositionGraph (l ++ [Equiv.swap x y])).Adj x y := by
  exact ⟨hxy, by simp⟩
/-- Cycles of a word product occur within graph components. -/
private lemma reachable_of_sameCycle_reverse_prod {n : ℕ}
    (l : List (Equiv.Perm (Fin n))) (hswaps : ∀ τ ∈ l, τ.IsSwap) {i j : Fin n}
    (hij : l.reverse.prod.SameCycle i j) : (transpositionGraph l).Reachable i j := by
  induction l using List.reverseRecOn generalizing i j with
  | nil => exact reachable_transpositionGraph_nil.mpr (Equiv.Perm.sameCycle_one.mp hij)
  | append_singleton l τ ih =>
    obtain ⟨x, y, hxy, rfl⟩ := hswaps τ (by simp)
    rw [List.reverse_concat', List.prod_cons] at hij
    have hswaps' : ∀ σ ∈ l, σ.IsSwap := fun σ hσ => hswaps σ (by simp [hσ])
    have hnew : (transpositionGraph (l ++ [Equiv.swap x y])).Adj x y :=
      adj_transpositionGraph_append l hxy
    have hold (a b : Fin n) (hab : l.reverse.prod.SameCycle a b) :
        (transpositionGraph (l ++ [Equiv.swap x y])).Reachable a b :=
      (ih hswaps' hab).mono (transpositionGraph_mono_append l (Equiv.swap x y))
    rcases MinimalTranspositionFactorizationAux.sameCycle_swap_mul_imp _ hij with
      hab | ⟨hix, hyj⟩ | ⟨hiy, hxj⟩
    · exact hold i j hab
    · exact (hold i x hix).trans (hnew.reachable.trans (hold y j hyj))
    · exact (hold i y hiy).trans (hnew.reachable.symm.trans (hold x j hxj))
/-- In a duplicate-free acyclic word, product cycles agree with graph components. -/
private lemma sameCycle_reverse_prod_iff_reachable {n : ℕ}
    (l : List (Equiv.Perm (Fin n))) (hswaps : ∀ τ ∈ l, τ.IsSwap)
    (hnodup : l.Nodup) (hacyc : (transpositionGraph l).IsAcyclic) (i j : Fin n) :
    l.reverse.prod.SameCycle i j ↔ (transpositionGraph l).Reachable i j := by
  constructor
  · exact reachable_of_sameCycle_reverse_prod l hswaps
  · induction l using List.reverseRecOn generalizing i j with
    | nil =>
      intro h
      change (1 : Equiv.Perm (Fin n)).SameCycle i j
      exact Equiv.Perm.sameCycle_one.mpr (reachable_transpositionGraph_nil.mp h)
    | append_singleton l τ ih =>
      obtain ⟨x, y, hxy, rfl⟩ := hswaps τ (by simp)
      rw [List.reverse_concat', List.prod_cons]
      have hswaps' : ∀ σ ∈ l, σ.IsSwap := fun σ hσ => hswaps σ (by simp [hσ])
      have hnewmem : Equiv.swap x y ∉ l := by
        have hn := List.disjoint_of_nodup_append hnodup
        intro hmem
        exact (List.disjoint_right.mp hn) (by simp) hmem
      have hmono := transpositionGraph_mono_append l (Equiv.swap x y)
      have hadj := adj_transpositionGraph_append l hxy
      have hnotreach : ¬(transpositionGraph l).Reachable x y := by
        intro hreach
        have hdelete : transpositionGraph l ≤
            (transpositionGraph (l ++ [Equiv.swap x y])).deleteEdges {s(x, y)} := by
          intro a b hab
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hmono hab, ?_⟩
          simp only [Set.mem_singleton_iff]
          intro heq
          rcases Sym2.eq_iff.mp heq with h | h
          · rcases h with ⟨rfl, rfl⟩
            exact hnewmem hab.2
          · rcases h with ⟨rfl, rfl⟩
            exact hnewmem (by simpa only [Equiv.swap_comm] using hab.2)
        have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc hadj
        exact (SimpleGraph.isBridge_iff.mp hbridge) (hreach.mono hdelete)
      have hprefix : (transpositionGraph l).IsAcyclic := hacyc.anti hmono
      have hprefixnodup : l.Nodup := (List.nodup_append.mp hnodup).1
      have hnotcycle : ¬l.reverse.prod.SameCycle x y := by
        intro hc
        exact hnotreach (reachable_of_sameCycle_reverse_prod l hswaps' hc)
      intro hreach
      rw [MinimalTranspositionFactorizationAux.sameCycle_swap_mul_iff_of_not_sameCycle _
        hnotcycle]
      have hadj_iff (a b : Fin n) :
          (transpositionGraph (l ++ [Equiv.swap x y])).Adj a b ↔
            (transpositionGraph l).Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
        constructor
        · intro hab
          rcases List.mem_append.mp hab.2 with hold | hnew
          · exact Or.inl ⟨hab.1, hold⟩
          · have heq : Equiv.swap a b = Equiv.swap x y := by simpa using hnew
            right
            have ha : a = x ∨ a = y := by
              have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) heq
              simp only [Equiv.swap_apply_left] at h
              simp [Equiv.swap_apply_def] at h
              split_ifs at h <;> simp_all
            have hb : b = x ∨ b = y := by
              have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ b) heq
              simp only [Equiv.swap_apply_right] at h
              simp [Equiv.swap_apply_def] at h
              split_ifs at h <;> simp_all
            aesop
        · rintro (hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hmono hab
          · exact hadj
          · exact hadj.symm
      have hdecomp : (transpositionGraph l).Reachable i j ∨
          ((transpositionGraph l).Reachable i x ∧ (transpositionGraph l).Reachable y j) ∨
          ((transpositionGraph l).Reachable i y ∧ (transpositionGraph l).Reachable x j) := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
        induction hreach with
        | refl => exact Or.inl SimpleGraph.Reachable.rfl
        | tail _ hbc hrec =>
          rw [hadj_iff] at hbc
          rcases hrec with hij | ⟨hix, hyj⟩ | ⟨hiy, hxj⟩ <;>
            rcases hbc with hbc | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first
              | exact Or.inl (hij.trans hbc.reachable)
              | exact Or.inr (Or.inl ⟨hix, hyj.trans hbc.reachable⟩)
              | exact Or.inr (Or.inr ⟨hiy, hxj.trans hbc.reachable⟩)
              | aesop
      rcases hdecomp with hold | ⟨hix, hyj⟩ | ⟨hiy, hxj⟩
      · exact Or.inl ((ih hswaps' hprefixnodup hprefix i j hold))
      · exact Or.inr (Or.inl ⟨(ih hswaps' hprefixnodup hprefix i x hix),
          (ih hswaps' hprefixnodup hprefix y j hyj)⟩)
      · exact Or.inr (Or.inr ⟨(ih hswaps' hprefixnodup hprefix i y hiy),
          (ih hswaps' hprefixnodup hprefix x j hxj)⟩)


/-- A tree together with an ordering of all its edges, encoded by a transposition word of fixed
length `k - 1` whose associated graph is a tree. For nonempty `k`, every edge occurs exactly
once. At `k = 0` the type is empty; at `k = 1` it consists of the unique empty word. -/
abbrev OrderedTranspositionTree (k : ℕ) : Type :=
  {f : List.Vector (Equiv.Perm (Fin k)) (k - 1) //
    (∀ τ ∈ f.1, τ.IsSwap) ∧ (transpositionGraph f.1).IsTree}

/-- Ordered transposition trees form a finite type. -/
noncomputable scoped instance orderedTranspositionTreeFintype (k : ℕ) :
    Fintype (OrderedTranspositionTree k) := by
  classical
  infer_instance

/-- Convert an unordered pair to its transposition. -/
private noncomputable def edgeSwap {k : ℕ} (e : Sym2 (Fin k)) : Equiv.Perm (Fin k) :=
  Sym2.lift ⟨fun i j => Equiv.swap i j, fun i j => Equiv.swap_comm i j⟩ e

@[simp] private lemma edgeSwap_mk {k : ℕ} (i j : Fin k) :
    edgeSwap s(i, j) = Equiv.swap i j := rfl

/-- The canonical word of transpositions indexed by the edges of a graph. -/
private noncomputable def edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k)) :
    List (Equiv.Perm (Fin k)) := by
  classical
  exact G.edgeFinset.toList.map edgeSwap

private lemma edgeSwap_injective_on {k : ℕ} (G : SimpleGraph (Fin k)) :
    Set.InjOn edgeSwap G.edgeSet := by
  classical
  intro e he d hd hed
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.not_isDiag_of_mem_edgeSet he
      have hcd : c ≠ d := G.not_isDiag_of_mem_edgeSet hd
      simp only [edgeSwap_mk] at hed
      have ha : a = c ∨ a = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ a) hed
        simp only [Equiv.swap_apply_left] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      have hb : b = c ∨ b = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ b) hed
        simp only [Equiv.swap_apply_right] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      apply Sym2.eq_iff.mpr
      aesop

private lemma nodup_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k)) :
    (edgeSwapList G).Nodup := by
  classical
  exact List.Nodup.map_on (fun _ he _ hd h => edgeSwap_injective_on G
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he))
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp hd)) h) (Finset.nodup_toList _)

private lemma pair_eq_of_swap_eq {k : ℕ} {i j a b : Fin k}
    (hij : i ≠ j) (hab : a ≠ b) (h : Equiv.swap i j = Equiv.swap a b) :
    s(i, j) = s(a, b) := by
  have hi : i = a ∨ i = b := by
    have h' := congrArg (fun τ : Equiv.Perm (Fin k) => τ i) h
    simp only [Equiv.swap_apply_left] at h'
    simp [Equiv.swap_apply_def] at h'
    split_ifs at h' <;> simp_all
  have hj : j = a ∨ j = b := by
    have h' := congrArg (fun τ : Equiv.Perm (Fin k) => τ j) h
    simp only [Equiv.swap_apply_right] at h'
    simp [Equiv.swap_apply_def] at h'
    split_ifs at h' <;> simp_all
  apply Sym2.eq_iff.mpr
  aesop

private lemma mem_edgeSwapList_iff {k : ℕ} (G : SimpleGraph (Fin k))
    (τ : Equiv.Perm (Fin k)) :
    τ ∈ edgeSwapList G ↔ ∃ i j, G.Adj i j ∧ τ = Equiv.swap i j := by
  classical
  constructor
  · intro hτ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hτ
    induction e using Sym2.ind with
    | _ i j =>
      exact ⟨i, j, SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he), rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    apply List.mem_map.mpr
    refine ⟨s(i, j), ?_, rfl⟩
    exact Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr hij)

private lemma length_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k)) :
    (edgeSwapList G).length = G.edgeFinset.card := by
  classical
  simp [edgeSwapList]

private lemma perm_edgeSwapList_iff {k : ℕ} {G : SimpleGraph (Fin k)}
    (l : List (Equiv.Perm (Fin k))) (hl : l.length = G.edgeFinset.card) :
    List.Perm l (edgeSwapList G) ↔
      (∀ τ ∈ l, τ.IsSwap) ∧ transpositionGraph l = G := by
  constructor
  · intro hp
    constructor
    · intro τ hτ
      obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff G τ).mp (hp.mem_iff.mp hτ)
      exact ⟨i, j, hij.ne, rfl⟩
    · ext i j
      constructor
      · rintro ⟨hij, hswap⟩
        obtain ⟨a, b, hab, heq⟩ := (mem_edgeSwapList_iff G _).mp (hp.mem_iff.mp hswap)
        have hpair := pair_eq_of_swap_eq hij hab.ne heq
        change s(i, j) ∈ G.edgeSet
        rw [hpair]
        exact hab
      · intro hij
        refine ⟨hij.ne, hp.mem_iff.mpr ?_⟩
        exact (mem_edgeSwapList_iff G _).mpr ⟨i, j, hij, rfl⟩
  · rintro ⟨hswaps, hgraph⟩
    have hsub : edgeSwapList G ⊆ l := by
      intro τ hτ
      obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff G τ).mp hτ
      rw [← hgraph] at hij
      exact hij.2
    have hp : List.Perm (edgeSwapList G) l :=
      ((nodup_edgeSwapList G).subperm hsub).perm_of_length_le (by
        rw [length_edgeSwapList, ← hl])
    exact hp.symm

/-- Ordered words over a fixed tree are permutations of its edge-swap word. -/
private noncomputable def fixedTreeWordEquiv {k : ℕ} (hk : 2 ≤ k)
    (T : LabelledTree k) :
    {v : List.Vector (Equiv.Perm (Fin k)) (k - 1) //
      List.Perm v.1 (edgeSwapList T.1)} ≃
      {f : OrderedTranspositionTree k //
        (⟨transpositionGraph f.1.1, f.2.2⟩ : LabelledTree k) = T} := by
  classical
  have hlen : T.1.edgeFinset.card = k - 1 := by
    have h := T.2.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  refine ⟨fun v => ?_, fun f => ?_, ?_, ?_⟩
  · have hp := (perm_edgeSwapList_iff v.1.1 (v.1.2.trans hlen.symm)).mp v.2
    exact ⟨⟨v.1, hp.1, by rw [hp.2]; exact T.2⟩, Subtype.ext hp.2⟩
  · have hg : transpositionGraph f.1.1.1 = T.1 := congrArg Subtype.val f.2
    have hv : f.1.1.1.length = T.1.edgeFinset.card :=
      f.1.1.2.trans hlen.symm
    exact ⟨f.1.1, (perm_edgeSwapList_iff f.1.1.1 hv).mpr ⟨f.1.2.1, hg⟩⟩
  · intro v
    rfl
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The number of words of a fixed length permuting a duplicate-free word. -/
private lemma card_vector_perm {α : Type*} [DecidableEq α] [Fintype α] {m : ℕ}
    (s : List α) (hs : s.Nodup) (hms : s.length = m) :
    Fintype.card {v : List.Vector α m // List.Perm v.1 s} = Nat.factorial m := by
  classical
  let _ : Fintype {l : List α // l ∈ s.permutations} :=
    Fintype.ofFinset (p := {l : List α | l ∈ s.permutations}) s.permutations.toFinset
      (by intro l; simp only [List.mem_toFinset, Set.mem_ofPred_eq])
  let e : {v : List.Vector α m // List.Perm v.1 s} ≃
      {l : List α // l ∈ s.permutations} :=
    { toFun := fun v => ⟨v.1.1, List.mem_permutations.mpr v.2⟩
      invFun := fun l => ⟨⟨l.1, (List.mem_permutations.mp l.2).length_eq.trans hms⟩,
        List.mem_permutations.mp l.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  rw [show Fintype.card {l : List α // l ∈ s.permutations} =
      s.permutations.toFinset.card by exact Fintype.card_ofFinset _ _]
  rw [List.toFinset_card_of_nodup (List.nodup_permutations s hs),
    List.length_permutations, hms]

private lemma cycleType_eq_singleton_of_sameCycle {k : ℕ} (hk : 2 ≤ k)
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ i j, σ.SameCycle i j) : σ.cycleType = {k} := by
  classical
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have := congrArg Fin.val h
    simp [x, y] at this
  have hx : σ x ≠ x := by
    intro h
    exact hxy ((hσ x y).eq_of_left h)
  have hcycle : σ.IsCycle := ⟨x, hx, fun _ _ => hσ _ _⟩
  have hsupport : σ.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Equiv.Perm.mem_support.mpr
    intro hi
    have hxi : x = i := (hσ x i).eq_of_right hi
    subst i
    exact hx hi
  rw [hcycle.cycleType, hsupport, Finset.card_univ, Fintype.card_fin]

private lemma cycleType_singleton_of_tree {k : ℕ} (hk : 2 ≤ k)
    (l : List (Equiv.Perm (Fin k))) (hl : l.length = k - 1)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (htree : (transpositionGraph l).IsTree) :
    l.reverse.prod.cycleType = {k} := by
  apply cycleType_eq_singleton_of_sameCycle hk
  have hlen : l.length = (transpositionGraph l).edgeFinset.card := by
    have hcard := htree.card_edgeFinset
    simp only [Fintype.card_fin] at hcard
    omega
  have hperm := (perm_edgeSwapList_iff l hlen).mpr ⟨hswaps, rfl⟩
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (nodup_edgeSwapList _)
  intro i j
  exact (sameCycle_reverse_prod_iff_reachable l hswaps hnodup htree.isAcyclic i j).mpr
    (htree.connected i j)

private lemma tree_of_cycleType_singleton {k : ℕ} (hk : 2 ≤ k)
    (l : List (Equiv.Perm (Fin k))) (hl : l.length = k - 1)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (hprod : l.reverse.prod.cycleType = {k}) :
    (transpositionGraph l).IsTree := by
  classical
  let σ := l.reverse.prod
  have hcycle : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by
    change l.reverse.prod.cycleType.card = 1
    rw [hprod, Multiset.card_singleton])
  have hsupport : σ.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Equiv.Perm.sum_cycleType, hprod, Multiset.sum_singleton, Fintype.card_fin]
  have hsame (i j : Fin k) : σ.SameCycle i j := by
    apply hcycle.sameCycle <;> apply Equiv.Perm.mem_support.mp <;>
      rw [hsupport] <;> exact Finset.mem_univ _
  have hreach (i j : Fin k) : (transpositionGraph l).Reachable i j :=
    reachable_of_sameCycle_reverse_prod l hswaps (hsame i j)
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hconnected : (transpositionGraph l).Connected := ⟨fun i j => hreach i j⟩
  have hsub : edgeSwapList (transpositionGraph l) ⊆ l := by
    intro τ hτ
    obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff _ _).mp hτ
    exact hij.2
  have hcardle : (transpositionGraph l).edgeFinset.card ≤ k - 1 := by
    rw [← length_edgeSwapList, ← hl]
    exact ((nodup_edgeSwapList _).subperm hsub).length_le
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconnected, ?_⟩
  have hle := hconnected.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card] at hle ⊢
  omega

/-- Cayley's formula with all `(k-1)!` edge orderings retained. -/
theorem card_orderedTranspositionTree {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (OrderedTranspositionTree k) =
      k ^ (k - 2) * Nat.factorial (k - 1) := by
  classical
  let graphOf : OrderedTranspositionTree k → LabelledTree k :=
    fun f => ⟨transpositionGraph f.1.1, f.2.2⟩
  have hfibre (T : LabelledTree k) :
      Fintype.card {f : OrderedTranspositionTree k // graphOf f = T} =
        Nat.factorial (k - 1) := by
    calc
      Fintype.card {f : OrderedTranspositionTree k // graphOf f = T} =
          Fintype.card {v : List.Vector (Equiv.Perm (Fin k)) (k - 1) //
            List.Perm v.1 (edgeSwapList T.1)} :=
        Fintype.card_congr (fixedTreeWordEquiv hk T).symm
      _ = Nat.factorial (k - 1) := by
        apply card_vector_perm _ (nodup_edgeSwapList _)
        rw [length_edgeSwapList]
        have h := T.2.card_edgeFinset
        simp only [Fintype.card_fin] at h
        omega
  calc
    Fintype.card (OrderedTranspositionTree k) =
        ∑ T : LabelledTree k,
          Fintype.card {f : OrderedTranspositionTree k // graphOf f = T} := by
      exact (Fintype.card_congr (Equiv.sigmaFiberEquiv graphOf)).symm.trans
        Fintype.card_sigma
    _ = ∑ T : LabelledTree k, Nat.factorial (k - 1) := by
      apply Finset.sum_congr rfl
      intro T _
      exact hfibre T
    _ = Fintype.card (LabelledTree k) * Nat.factorial (k - 1) := by
      simp
    _ = k ^ (k - 2) * Nat.factorial (k - 1) := by
      rw [card_labelledTree (by omega)]

end

namespace NonCrossing

noncomputable section

open scoped BGW.Combinatorics.NonCrossing

/-- The partition into permutation cycles, including fixed points. -/
noncomputable def cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)

/-- Membership in a cycle block is precisely the `SameCycle` relation. -/
theorem mem_cyclePartition_part_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ (cyclePartition σ).part i ↔ σ.SameCycle i j := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

private lemma minimal_word_graph {k : ℕ} (σ : Equiv.Perm (Fin k))
    (l : List (Equiv.Perm (Fin k)))
    (hl : l.length = k - (cyclePartition σ).parts.card)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (hprod : l.reverse.prod = σ) :
    (transpositionGraph l).IsAcyclic ∧ l.Nodup ∧
      ∀ i j, (transpositionGraph l).Reachable i j ↔ σ.SameCycle i j := by
  classical
  let G := transpositionGraph l
  let P := cyclePartition σ
  obtain ⟨F, hFG, hFacyc, hreachFG⟩ := G.exists_isAcyclic_reachable_eq_le
  have hFacyc' : F.IsAcyclic := hFacyc
  have hsub : edgeSwapList G ⊆ l := by
    intro τ hτ
    obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff _ _).mp hτ
    exact hij.2
  have hGedges_le : Fintype.card G.edgeSet ≤ k - P.parts.card := by
    rw [← SimpleGraph.edgeFinset_card, ← length_edgeSwapList, ← hl]
    exact ((nodup_edgeSwapList _).subperm hsub).length_le
  let partVertex (B : P.parts) : Fin k :=
    (P.nonempty_of_mem_parts B.2).choose
  have hpartVertex (B : P.parts) : partVertex B ∈ B.1 :=
    (P.nonempty_of_mem_parts B.2).choose_spec
  let partComponent (B : P.parts) : G.ConnectedComponent :=
    G.connectedComponentMk (partVertex B)
  have hpartComponent (i : Fin k) :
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
    | _ i =>
      exact ⟨⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩, hpartComponent i⟩
  have hcomp_le : Fintype.card G.ConnectedComponent ≤ P.parts.card := by
    simpa using Fintype.card_le_of_surjective partComponent hsurj
  have hcompeq : Fintype.card F.ConnectedComponent =
      Fintype.card G.ConnectedComponent := by
    let e : F.ConnectedComponent ≃ G.ConnectedComponent := by
      unfold SimpleGraph.ConnectedComponent
      exact Quot.congrRight (fun a b => by rw [hreachFG])
    exact Fintype.card_congr e
  change l.length = k - P.parts.card at hl
  have hrank := MinimalTranspositionFactorizationAux.card_edgeSet_add_card_components_of_isAcyclic
    F hFacyc'
  have hcardP : P.parts.card ≤ k := by
    simpa [P] using P.card_parts_le_card
  have hF_le_G : Fintype.card F.edgeSet ≤ Fintype.card G.edgeSet := by
    exact Fintype.card_le_of_injective (Set.inclusion (SimpleGraph.edgeSet_mono hFG))
      (Set.inclusion_injective (SimpleGraph.edgeSet_mono hFG))
  rw [hcompeq] at hrank
  simp only [Fintype.card_fin] at hrank
  have hedge_eq : Fintype.card G.edgeSet = k - P.parts.card := by omega
  have hcomp_eq : Fintype.card G.ConnectedComponent = P.parts.card := by omega
  have hF_eq_G : F = G := by
    apply SimpleGraph.edgeSet_injective
    apply Set.eq_of_subset_of_card_le (SimpleGraph.edgeSet_mono hFG)
    omega
  have hGacyc : G.IsAcyclic := hF_eq_G ▸ hFacyc
  have hperm : List.Perm (edgeSwapList G) l :=
    ((nodup_edgeSwapList G).subperm hsub).perm_of_length_le (by
      rw [length_edgeSwapList, SimpleGraph.edgeFinset_card, hedge_eq, ← hl])
  have hnodup : l.Nodup := hperm.nodup_iff.mp (nodup_edgeSwapList G)
  have hbij : Function.Bijective partComponent :=
    (Fintype.bijective_iff_surjective_and_card partComponent).mpr
      ⟨hsurj, by simpa using hcomp_eq.symm⟩
  refine ⟨hGacyc, hnodup, fun i j => ⟨?_, ?_⟩⟩
  · intro hij
    have hcomponents : G.connectedComponentMk i = G.connectedComponentMk j :=
      SimpleGraph.ConnectedComponent.eq.mpr hij
    have hparts := hbij.1 (show partComponent
        ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ =
        partComponent ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩ by
      rw [hpartComponent, hpartComponent, hcomponents])
    have hpart : P.part i = P.part j := congrArg Subtype.val hparts
    apply (mem_cyclePartition_part_iff σ i j).mp
    rw [hpart]
    exact P.mem_part (Finset.mem_univ j)
  · intro hij
    apply reachable_of_sameCycle_reverse_prod l hswaps
    rwa [hprod]

private lemma parts_cyclePartition_of_cycleType_eq_singleton {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (hσ : σ.cycleType = {n}) :
    (cyclePartition σ).parts = {Finset.univ} := by
  classical
  have hmem : n ∈ σ.cycleType := by rw [hσ]; simp
  have hn : 2 ≤ n := Equiv.Perm.two_le_of_mem_cycleType hmem
  have hcycle : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [hσ])
  have hcard : σ.support.card = n := by
    rw [← σ.sum_cycleType, hσ]
    simp
  have hsupport : σ.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hcard
  have hsame (i j : Fin n) : σ.SameCycle i j := by
    apply hcycle.sameCycle <;>
      apply Equiv.Perm.mem_support.mp <;> rw [hsupport] <;> exact Finset.mem_univ _
  have hpart (i : Fin n) : (cyclePartition σ).part i = Finset.univ := by
    ext j
    simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
    exact hsame i j
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · have hm := (cyclePartition σ).part_mem.mpr
      (Finset.mem_univ ⟨0, by omega⟩)
    simpa only [hpart] using hm
  · intro B hB
    obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
    exact ((cyclePartition σ).part_eq_of_mem hB hi).symm.trans (hpart i)

private lemma card_parts_cyclePartition_of_cycleType_eq_singleton {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (hσ : σ.cycleType = {n}) :
    (cyclePartition σ).parts.card = 1 := by
  classical
  rw [parts_cyclePartition_of_cycleType_eq_singleton σ hσ, Finset.card_singleton]

/-- Fixed-length transposition words whose reversed product is the target. -/
abbrev MinimalFactorization {n : ℕ} (σ : Equiv.Perm (Fin n)) : Type :=
  {f : List.Vector (Equiv.Perm (Fin n)) (n - (cyclePartition σ).parts.card) //
    (∀ τ ∈ f.1, τ.IsSwap) ∧ f.1.reverse.prod = σ}

/-- Minimal-factorization words form a finite type. -/
noncomputable scoped instance minimalFactorizationFintype {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : Fintype (MinimalFactorization σ) := by
  classical
  infer_instance

/-- The block factor in minimal-factorization enumeration. Its values at sizes one and two are
one; its value at block size zero is the totalized junk value `1`, and no partition block has size
zero. -/
def factorizationWeight (k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) ^ (k - 2) / (Nat.factorial (k - 1) : ℝ≥0)

/-- Test fixture: the totalized block factor is one at sizes zero, one and two. -/
private theorem acceptance_factorizationWeight_boundaries :
    factorizationWeight 0 = 1 ∧ factorizationWeight 1 = 1 ∧ factorizationWeight 2 = 1 := by
  norm_num [factorizationWeight]

/-- The total space of full-cycle minimal factorizations is equivalent to ordered transposition
trees, preserving each underlying word. Successive edges merge forest components and permutation
cycles to produce a full cycle; conversely, a full-cycle product forces connectivity, so the edge
graph of the `(k - 1)`-word is a tree. -/
theorem nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree
    {k : ℕ} (hk : 2 ≤ k) :
    Nonempty {e : (Σ σ : {σ : Equiv.Perm (Fin k) // σ.cycleType = {k}},
          MinimalFactorization σ.1) ≃ OrderedTranspositionTree k //
        ∀ f, (e f).1.1 = f.2.1.1} := by
  classical
  let forward : (Σ σ : {σ : Equiv.Perm (Fin k) // σ.cycleType = {k}},
      MinimalFactorization σ.1) → OrderedTranspositionTree k := by
    intro f
    have hlen : f.2.1.1.length = k - 1 := by
      rw [f.2.1.2, card_parts_cyclePartition_of_cycleType_eq_singleton _ f.1.2]
    have htree := tree_of_cycleType_singleton hk f.2.1.1 hlen f.2.2.1 (by
      rw [f.2.2.2, f.1.2])
    exact ⟨⟨f.2.1.1, hlen⟩, f.2.2.1, htree⟩
  have hinj : Function.Injective forward := by
    rintro ⟨⟨σ, hσ⟩, f⟩ ⟨⟨τ, hτ⟩, g⟩ hfg
    have hlist : f.1.1 = g.1.1 := congrArg (fun t => t.1.1) hfg
    have hs : σ = τ := by
      exact f.2.2.symm.trans ((congrArg (fun l : List (Equiv.Perm (Fin k)) =>
        l.reverse.prod) hlist).trans g.2.2)
    subst τ
    have hf : f = g := by
      apply Subtype.ext
      apply List.Vector.toList_injective
      exact hlist
    cases hf
    rfl
  have hsurj : Function.Surjective forward := by
    intro t
    let σ : Equiv.Perm (Fin k) := t.1.1.reverse.prod
    have hσ : σ.cycleType = {k} :=
      cycleType_singleton_of_tree hk t.1.1 t.1.2 t.2.1 t.2.2
    have hlen : t.1.1.length = k - (cyclePartition σ).parts.card := by
      rw [t.1.2, card_parts_cyclePartition_of_cycleType_eq_singleton _ hσ]
    let f : (Σ σ : {σ : Equiv.Perm (Fin k) // σ.cycleType = {k}},
        MinimalFactorization σ.1) :=
      ⟨⟨σ, hσ⟩, ⟨⟨t.1.1, hlen⟩, t.2.1, rfl⟩⟩
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply List.Vector.toList_injective
    rfl
  let e := Equiv.ofBijective forward ⟨hinj, hsurj⟩
  exact ⟨⟨e, fun _ => rfl⟩⟩

private theorem cyclePartition_conj_parts {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    (cyclePartition (π * σ * π⁻¹)).parts =
      (cyclePartition σ).parts.map (Finset.mapEmbedding π.toEmbedding).toEmbedding := by
  classical
  apply Finset.ext
  intro B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := (cyclePartition (π * σ * π⁻¹)).nonempty_of_mem_parts hB
    have hBi := (cyclePartition (π * σ * π⁻¹)).part_eq_of_mem hB hi
    refine Finset.mem_map.mpr ⟨(cyclePartition σ).part (π⁻¹ i), ?_, ?_⟩
    · exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ _)
    · ext j
      change j ∈ ((cyclePartition σ).part (π⁻¹ i)).map π.toEmbedding ↔ j ∈ B
      rw [← hBi]
      constructor
      · intro hj
        obtain ⟨x, hx, hxj⟩ := Finset.mem_map.mp hj
        have hc := (mem_cyclePartition_part_iff σ (π⁻¹ i) x).mp hx
        apply (mem_cyclePartition_part_iff (π * σ * π⁻¹) i j).mpr
        rw [Equiv.Perm.sameCycle_conj, ← hxj]
        simpa using hc
      · intro hj
        have hc := (mem_cyclePartition_part_iff (π * σ * π⁻¹) i j).mp hj
        rw [Equiv.Perm.sameCycle_conj] at hc
        apply Finset.mem_map.mpr
        refine ⟨π⁻¹ j, (mem_cyclePartition_part_iff σ (π⁻¹ i) (π⁻¹ j)).mpr
          ?_, by simp⟩
        simpa using hc
  · intro hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨i, hi⟩ := (cyclePartition σ).nonempty_of_mem_parts hA
    have hAi := (cyclePartition σ).part_eq_of_mem hA hi
    have hpart : A.map π.toEmbedding =
        (cyclePartition (π * σ * π⁻¹)).part (π i) := by
      ext j
      rw [← hAi]
      constructor
      · intro hj
        obtain ⟨x, hx, hxj⟩ := Finset.mem_map.mp hj
        have hc := (mem_cyclePartition_part_iff σ i x).mp hx
        apply (mem_cyclePartition_part_iff (π * σ * π⁻¹) (π i) j).mpr
        rw [Equiv.Perm.sameCycle_conj, ← hxj]
        simpa using hc
      · intro hj
        have hc := (mem_cyclePartition_part_iff (π * σ * π⁻¹) (π i) j).mp hj
        rw [Equiv.Perm.sameCycle_conj] at hc
        apply Finset.mem_map.mpr
        refine ⟨π⁻¹ j, (mem_cyclePartition_part_iff σ i (π⁻¹ j)).mpr ?_, by simp⟩
        simpa using hc
    change A.map π.toEmbedding ∈ (cyclePartition (π * σ * π⁻¹)).parts
    rw [hpart]
    exact (cyclePartition (π * σ * π⁻¹)).part_mem.mpr (Finset.mem_univ _)

private lemma card_parts_cyclePartition_conj {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    (cyclePartition (π * σ * π⁻¹)).parts.card = (cyclePartition σ).parts.card := by
  classical
  rw [cyclePartition_conj_parts, Finset.card_map]

/-- Conjugation identifies minimal-factorization fibres and preserves their reversed word order. -/
private theorem nonempty_minimalFactorizationConjEquiv {n : ℕ}
    (σ π : Equiv.Perm (Fin n)) :
    Nonempty (MinimalFactorization σ ≃ MinimalFactorization (π * σ * π⁻¹)) := by
  classical
  let conjugate (f : MinimalFactorization σ) : MinimalFactorization (π * σ * π⁻¹) :=
    ⟨⟨f.1.1.map (fun τ => π * τ * π⁻¹), by
        simpa only [List.length_map] using f.1.2.trans (congrArg (n - ·)
          (card_parts_cyclePartition_conj σ π).symm)⟩, by
      constructor
      · intro τ hτ
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
        obtain ⟨x, y, hxy, rfl⟩ := f.2.1 ρ hρ
        refine ⟨π x, π y, π.injective.ne hxy, ?_⟩
        rw [Equiv.mul_swap_eq_swap_mul]
        group
      · have hmap (l : List (Equiv.Perm (Fin n))) :
            (l.map (fun τ => π * τ * π⁻¹)).prod = π * l.prod * π⁻¹ := by
          induction l with
          | nil => simp
          | cons τ l ih => simp only [List.map_cons, List.prod_cons, ih]; group
        rw [← List.map_reverse, hmap, f.2.2]⟩
  let unconjugate (f : MinimalFactorization (π * σ * π⁻¹)) : MinimalFactorization σ :=
    ⟨⟨f.1.1.map (fun τ => π⁻¹ * τ * π), by
        simpa only [List.length_map] using f.1.2.trans (congrArg (n - ·)
          (card_parts_cyclePartition_conj σ π))⟩, by
      constructor
      · intro τ hτ
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
        obtain ⟨x, y, hxy, rfl⟩ := f.2.1 ρ hρ
        refine ⟨π⁻¹ x, π⁻¹ y, π⁻¹.injective.ne hxy, ?_⟩
        rw [Equiv.mul_swap_eq_swap_mul]
        group
      · have hmap (l : List (Equiv.Perm (Fin n))) :
            (l.map (fun τ => π⁻¹ * τ * π)).prod = π⁻¹ * l.prod * π := by
          induction l with
          | nil => simp
          | cons τ l ih => simp only [List.map_cons, List.prod_cons, ih]; group
        rw [← List.map_reverse, hmap, f.2.2]
        group⟩
  refine ⟨{ toFun := conjugate, invFun := unconjugate, left_inv := ?_, right_inv := ?_ }⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [conjugate, unconjugate]
    generalize f.1.1 = l
    induction l with
    | nil => rfl
    | cons τ l ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by group, ih⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [conjugate, unconjugate]
    generalize f.1.1 = l
    induction l with
    | nil => rfl
    | cons τ l ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by group, ih⟩

/-- Conjugation preserves the number of minimal factorizations. -/
theorem card_minimalFactorization_conj {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    Fintype.card (MinimalFactorization (π * σ * π⁻¹)) =
      Fintype.card (MinimalFactorization σ) := by
  classical
  exact Fintype.card_congr (nonempty_minimalFactorizationConjEquiv σ π).some.symm

/-- Full cycles on `k` labels have a scoped finite enumeration. -/
noncomputable scoped instance longCycleFintype (k : ℕ) :
    Fintype {σ : Equiv.Perm (Fin k) // σ.cycleType = {k}} := by
  classical
  infer_instance

/-- There are `(k-1)!` full cycles on `k` labels for `k ≥ 2`. This is the `Fin k` adapter to
Mathlib's cycle-type cardinality formula `Equiv.Perm.card_of_cycleType_singleton`. -/
theorem card_longCycles {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {σ : Equiv.Perm (Fin k) // σ.cycleType = {k}} =
      Nat.factorial (k - 1) := by
  classical
  rw [Fintype.card_subtype]
  simpa using Equiv.Perm.card_of_cycleType_singleton (α := Fin k) hk (by simp)

/-- The natural-number form of Dénes' count for every full cycle. Its proof uses the total-space
count, the number of full cycles and conjugation, not the general permutation formula. -/
theorem card_minimalFactorization_of_cycleType_eq_singleton {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (hσ : σ.cycleType = {k}) :
    Fintype.card (MinimalFactorization σ) = k ^ (k - 2) := by
  classical
  have hk : 2 ≤ k := Equiv.Perm.two_le_of_mem_cycleType (by rw [hσ]; simp)
  let e := (nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree hk).some.1
  have htotal := Fintype.card_congr e
  rw [Fintype.card_sigma, card_orderedTranspositionTree hk] at htotal
  have hconstant (τ : {τ : Equiv.Perm (Fin k) // τ.cycleType = {k}}) :
      Fintype.card (MinimalFactorization τ.1) = Fintype.card (MinimalFactorization σ) := by
    have hc : IsConj σ τ.1 :=
      Equiv.Perm.isConj_of_cycleType_eq (hσ.trans τ.2.symm)
    obtain ⟨π, hπ⟩ := isConj_iff.mp hc
    rw [← hπ]
    exact card_minimalFactorization_conj σ π
  rw [Finset.sum_congr rfl (fun τ _ => hconstant τ)] at htotal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  rw [card_longCycles hk] at htotal
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k - 1))
  simpa [Nat.mul_comm] using htotal

/-- The disjoint-cycle shuffle and full-cycle counts in natural numbers. Each swap lies in a
unique final cycle block by the spanning-forest rank argument: minimality gives `n - b` swaps for
`b` cycles, so every component of the word graph is exactly one final cycle. The full-cycle count
retains the successive prefix-cycle merge proof. Private filtering and interleaving use block
multiplicities `B.card - 1`, and `Nat.multinomial_spec` gives the factorial form without assuming
either final count below. -/
theorem card_minimalFactorization_eq_multinomial_mul_prod {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Fintype.card (MinimalFactorization σ) =
      Nat.multinomial (cyclePartition σ).parts (fun B => B.card - 1) *
        ∏ B ∈ (cyclePartition σ).parts, B.card ^ (B.card - 2) := by
  classical
  let D : MinimalTranspositionFactorizationAux2.CycleData n :=
    ⟨σ, cyclePartition σ, mem_cyclePartition_part_iff σ⟩
  by_cases hparts : D.P.parts.Nonempty
  · let _ : Nonempty D.P.parts := hparts.to_subtype
    let _ : Fintype D.P.parts := Finset.Subtype.fintype D.P.parts
    have hu : ∀ f : MinimalTranspositionFactorizationAux2.GlobalFactorization D,
        ∀ τ ∈ f.1.1, ∃! B : D.P.parts, τ.support ⊆ B.1 := by
      intro f
      obtain ⟨hacyc, hnodup, hreach⟩ :=
        minimal_word_graph σ f.1.1 f.1.2 f.2.1 f.2.2
      exact MinimalTranspositionFactorizationAux4.unique_support_cycleBlock D
        (adj_transpositionGraph_iff f.1.1) hreach f.2.1
    have hl : ∀ (f : MinimalTranspositionFactorizationAux2.GlobalFactorization D)
        (B : D.P.parts), (f.1.1.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1 := by
      intro f B
      obtain ⟨hacyc, hnodup, hreach⟩ :=
        minimal_word_graph σ f.1.1 f.1.2 f.2.1 f.2.2
      exact MinimalTranspositionFactorizationAux2.filter_length_eq_card_sub_one D
        (adj_transpositionGraph_iff f.1.1) hacyc hreach f.2.1 hnodup f.1.2 (hu f) B
    have hN : ∑ B : D.P.parts, MinimalTranspositionFactorizationAux3.Multiplicity D B =
        n - D.P.parts.card := by
      rw [Finset.sum_tsub_distrib _ (fun B _ => Finset.card_pos.mpr
        (D.P.nonempty_of_mem_parts B.2)), Finset.sum_coe_sort, D.P.sum_card_parts]
      simp
    have hblock (B : D.P.parts) :
        Fintype.card (MinimalTranspositionFactorizationAux2.BlockFactorization D B) =
          B.1.card ^ (B.1.card - 2) := by
      by_cases hk : B.1.card = 1
      · rw [MinimalTranspositionFactorizationAux4.card_blockFactorization_of_card_one D B hk, hk]
        norm_num
      · have hk' : 2 ≤ B.1.card :=
          by have := (D.P.nonempty_of_mem_parts B.2).card_pos; omega
        rw [MinimalTranspositionFactorizationAux4.card_longFactorization_transport D B]
        have hτ : (MinimalTranspositionFactorizationAux4.permCongrMul B.1.equivFin
            (MinimalTranspositionFactorizationAux2.blockPerm D B)).cycleType = {B.1.card} :=
          MinimalTranspositionFactorizationAux4.cycleType_permCongrMul_of_cycleType_eq_singleton
            B.1.equivFin _
            (MinimalTranspositionFactorizationAux4.cycleType_blockPerm_of_two_le D B hk')
            (by simp)
        have hn := card_minimalFactorization_of_cycleType_eq_singleton _ hτ
        let e : MinimalTranspositionFactorizationAux4.LongFactorization
            (MinimalTranspositionFactorizationAux4.permCongrMul B.1.equivFin
              (MinimalTranspositionFactorizationAux2.blockPerm D B)) ≃
            MinimalFactorization (MinimalTranspositionFactorizationAux4.permCongrMul
              B.1.equivFin (MinimalTranspositionFactorizationAux2.blockPerm D B)) :=
          Equiv.cast (by
            simp only [MinimalTranspositionFactorizationAux4.LongFactorization,
              MinimalFactorization]
            rw [card_parts_cyclePartition_of_cycleType_eq_singleton _ hτ])
        exact (Fintype.card_congr e).trans hn
    have hmaster := MinimalTranspositionFactorizationAux3.card_globalFactorization D hu hl hN
    simp_rw [hblock] at hmaster
    have hm : Nat.multinomial Finset.univ
        (MinimalTranspositionFactorizationAux3.Multiplicity D) =
        Nat.multinomial D.P.parts (fun B => B.card - 1) :=
      MinimalTranspositionFactorizationAux3.multinomial_multiplicity D
    calc
      Fintype.card (MinimalFactorization σ) =
          Fintype.card (MinimalTranspositionFactorizationAux2.GlobalFactorization D) :=
        Fintype.card_congr (Equiv.refl _)
      _ = Nat.multinomial Finset.univ (MinimalTranspositionFactorizationAux3.Multiplicity D) *
          ∏ B : D.P.parts, B.1.card ^ (B.1.card - 2) := hmaster
      _ = Nat.multinomial (cyclePartition σ).parts (fun B => B.card - 1) *
          ∏ B ∈ (cyclePartition σ).parts, B.card ^ (B.card - 2) := by
        rw [hm]
        exact congrArg (fun t : ℕ => Nat.multinomial D.P.parts (fun B => B.card - 1) * t)
          (Finset.prod_coe_sort D.P.parts (fun B => B.card ^ (B.card - 2)))
  · have hp : D.P.parts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hparts
    exact MinimalTranspositionFactorizationAux4.card_globalFactorization_of_parts_empty D hp

private lemma cyclePartition_one (n : ℕ) :
    cyclePartition (1 : Equiv.Perm (Fin n)) = ⊥ := by
  classical
  have hpart (i : Fin n) : (cyclePartition (1 : Equiv.Perm (Fin n))).part i = {i} := by
    ext j
    simp only [mem_cyclePartition_part_iff, Equiv.Perm.sameCycle_one,
      Finset.mem_singleton, eq_comm]
  apply Finpartition.ext
  apply Finset.ext
  intro B
  rw [Finpartition.mem_bot_iff]
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := (cyclePartition (1 : Equiv.Perm (Fin n))).nonempty_of_mem_parts hB
    exact ⟨i, Finset.mem_univ _, (hpart i).symm.trans
      ((cyclePartition (1 : Equiv.Perm (Fin n))).part_eq_of_mem hB hi)⟩
  · rintro ⟨a, ha, rfl⟩
    have hm := (cyclePartition (1 : Equiv.Perm (Fin n))).part_mem.mpr ha
    simpa only [hpart] using hm

/-- The identity permutation has exactly one minimal factorization, the empty word. -/
theorem card_minimalFactorization_one (n : ℕ) :
    Fintype.card (MinimalFactorization (1 : Equiv.Perm (Fin n))) = 1 := by
  classical
  let f0 : MinimalFactorization (1 : Equiv.Perm (Fin n)) :=
    ⟨⟨[], by simp [cyclePartition_one]⟩, by simp⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨f0, fun f => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply List.length_eq_zero_iff.mp
  simpa only [cyclePartition_one, Finpartition.card_bot, Finset.card_univ, Fintype.card_fin,
    Nat.sub_self] using f.1.2

/-- [FerayKortchemski2018], Lemma `lem:minfact`: the product formula for every permutation. -/
theorem card_minimalFactorization {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fintype.card (MinimalFactorization σ) : ℝ≥0) =
      (Nat.factorial (n - (cyclePartition σ).parts.card) : ℝ≥0) *
        ∏ B ∈ (cyclePartition σ).parts, factorizationWeight B.card := by
  classical
  rw [card_minimalFactorization_eq_multinomial_mul_prod]
  have hsum : ∑ B ∈ (cyclePartition σ).parts, (B.card - 1) =
      n - (cyclePartition σ).parts.card := by
    rw [Finset.sum_tsub_distrib _ (fun B hB => Finset.card_pos.mpr
      ((cyclePartition σ).nonempty_of_mem_parts hB)), Finpartition.sum_card_parts]
    simp
  have hspec := Nat.multinomial_spec (cyclePartition σ).parts (fun B => B.card - 1)
  rw [hsum] at hspec
  push_cast
  rw [← hspec]
  simp only [factorizationWeight, Finset.prod_div_distrib]
  push_cast
  have hF : (∏ B ∈ (cyclePartition σ).parts,
      (Nat.factorial (B.card - 1) : ℝ≥0)) ≠ 0 := by positivity
  field_simp [hF]

/-- [FerayKortchemski2018], equation `eq:cardFn`: Dénes' theorem for `finRotate n`. At `n = 0`
and `n = 1`, `finRotate n` is the identity, with the unique empty factorization and count one. -/
theorem card_longCycleFactorization {n : ℕ} :
    (Fintype.card (MinimalFactorization (finRotate n)) : ℝ≥0) =
      (n : ℝ≥0) ^ (n - 2) := by
  classical
  by_cases hn : 2 ≤ n
  · have h := card_minimalFactorization_of_cycleType_eq_singleton (finRotate n)
      (cycleType_finRotate_of_le hn)
    exact_mod_cast h
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · have hone : finRotate 0 = (1 : Equiv.Perm (Fin 0)) := Subsingleton.elim _ _
      rw [hone, card_minimalFactorization_one]
      norm_num
    · have hone : finRotate 1 = (1 : Equiv.Perm (Fin 1)) := Subsingleton.elim _ _
      rw [hone, card_minimalFactorization_one]
      norm_num


end

end NonCrossing

end BGW.Combinatorics
