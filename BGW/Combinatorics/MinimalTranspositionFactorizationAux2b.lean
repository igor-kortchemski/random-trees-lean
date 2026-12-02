/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import all BGW.Combinatorics.MinimalTranspositionFactorizationAux2

/-!
# Cycle-block graphs and local words

This private module counts swaps in one final cycle block using the induced tree on that block,
and defines the supported restriction of a global permutation to a block.
-/

namespace BGW.Combinatorics.MinimalTranspositionFactorizationAux2

open Equiv Equiv.Perm

open scoped BigOperators

variable {n : ℕ}

section GraphBlockCounts

noncomputable local instance {G : SimpleGraph (Fin n)} : Fintype G.edgeSet :=
  Fintype.ofFinite G.edgeSet

lemma swap_pair_eq {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (h : Equiv.swap i j = Equiv.swap a b) : s(i, j) = s(a, b) := by
  have hi : i = a ∨ i = b := by
    have h' := congrArg (fun τ : Perm (Fin n) => τ i) h
    simp only [Equiv.swap_apply_left] at h'
    simp [Equiv.swap_apply_def] at h'
    split_ifs at h' <;> simp_all
  have hj : j = a ∨ j = b := by
    have h' := congrArg (fun τ : Perm (Fin n) => τ j) h
    simp only [Equiv.swap_apply_right] at h'
    simp [Equiv.swap_apply_def] at h'
    split_ifs at h' <;> simp_all
  exact Sym2.eq_iff.mpr (by aesop)

lemma reachable_comap_cycleBlock (D : CycleData n) {G : SimpleGraph (Fin n)}
    (hreach : ∀ i j, G.Reachable i j ↔ D.σ.SameCycle i j)
    (B : D.P.parts) {x y : Fin n} (hx : x ∈ B.1) (hy : y ∈ B.1)
    (hxy : G.Reachable x y) :
    (G.comap (Subtype.val : B.1 → Fin n)).Reachable (⟨x, hx⟩ : B.1) ⟨y, hy⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
  induction hxy with
  | refl => exact .refl
  | @tail y z hxy hyz ih =>
    have hxpart : D.P.part x = B.1 := D.P.part_eq_of_mem B.2 hx
    have hyB : y ∈ B.1 := by
      rw [← hxpart, D.mem_part]
      have hxzReach : G.Reachable x z := by
        rw [SimpleGraph.reachable_iff_reflTransGen]
        exact hxy.trans (Relation.ReflTransGen.single hyz)
      have hxz : D.σ.SameCycle x z := (hreach x z).mp hxzReach
      have hzy : D.σ.SameCycle y z := (hreach y z).mp hyz.reachable
      exact hxz.trans hzy.symm
    exact (ih hyB).trans (Relation.ReflTransGen.single
      (show (G.comap (Subtype.val : B.1 → Fin n)).Adj ⟨y, hyB⟩ ⟨z, hy⟩ from hyz))

lemma isTree_comap_cycleBlock (D : CycleData n) {G : SimpleGraph (Fin n)}
    (hacyc : G.IsAcyclic) (hreach : ∀ i j, G.Reachable i j ↔ D.σ.SameCycle i j)
    (B : D.P.parts) : (G.comap (Subtype.val : B.1 → Fin n)).IsTree := by
  classical
  obtain ⟨x, hx⟩ := D.P.nonempty_of_mem_parts B.2
  let xB : B.1 := ⟨x, hx⟩
  have hconn : (G.comap (Subtype.val : B.1 → Fin n)).Connected :=
    { preconnected := fun x y => reachable_comap_cycleBlock D hreach B x.2 y.2
        ((hreach x.1 y.1).mpr ((D.mem_part x.1 y.1).mp (by
          rw [D.P.part_eq_of_mem B.2 x.2]
          exact y.2)))
      nonempty := ⟨xB⟩ }
  exact ⟨hconn, hacyc.of_comap (Function.Embedding.subtype _)⟩

noncomputable def filteredSwapEdge (D : CycleData n) {G : SimpleGraph (Fin n)}
    {l : List (Perm (Fin n))}
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l) (hswaps : ∀ τ ∈ l, τ.IsSwap)
    (B : D.P.parts) (τ : {τ // τ ∈ l.filter (fun τ => τ.support ⊆ B.1)}) :
    (G.comap (Subtype.val : B.1 → Fin n)).edgeSet := by
  have hτ := List.mem_filter.mp τ.2
  have hsupport : τ.1.support ⊆ B.1 := by simpa using hτ.2
  choose x y hxy hswap using hswaps τ.1 hτ.1
  have hx : x ∈ B.1 := by apply hsupport; rw [hswap, support_swap hxy]; simp
  have hy : y ∈ B.1 := by apply hsupport; rw [hswap, support_swap hxy]; simp
  refine ⟨s((⟨x, hx⟩ : B.1), ⟨y, hy⟩), ?_⟩
  change G.Adj x y
  exact (hG x y).mpr ⟨hxy, by rw [← hswap]; exact hτ.1⟩

lemma filteredSwapEdge_pair_eq (D : CycleData n) {G : SimpleGraph (Fin n)}
    {l : List (Perm (Fin n))}
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (B : D.P.parts)
    (τ : {τ // τ ∈ l.filter (fun τ => τ.support ⊆ B.1)}) :
    (filteredSwapEdge D hG hswaps B τ).1.map Subtype.val =
      s((hswaps τ.1 (List.mem_filter.mp τ.2).1).choose,
        (hswaps τ.1 (List.mem_filter.mp τ.2).1).choose_spec.choose) := by
  let h := hswaps τ.1 (List.mem_filter.mp τ.2).1
  change s((⟨h.choose, _⟩ : B.1), ⟨h.choose_spec.choose, _⟩).map Subtype.val = _
  apply swap_pair_eq h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.1
  rfl

lemma filteredSwapEdge_val_eq (D : CycleData n) {G : SimpleGraph (Fin n)}
    {l : List (Perm (Fin n))}
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (B : D.P.parts)
    (τ : {τ // τ ∈ l.filter (fun τ => τ.support ⊆ B.1)})
    {x y : Fin n} (hxy : x ≠ y) (hswap : τ.1 = Equiv.swap x y) :
    (filteredSwapEdge D hG hswaps B τ).1.map Subtype.val = s(x, y) := by
  rw [filteredSwapEdge_pair_eq]
  let h := hswaps τ.1 (List.mem_filter.mp τ.2).1
  apply swap_pair_eq h.choose_spec.choose_spec.1 hxy
  rw [← h.choose_spec.choose_spec.2, hswap]

lemma filteredSwapEdge_injective (D : CycleData n) {G : SimpleGraph (Fin n)}
    {l : List (Perm (Fin n))} (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (B : D.P.parts) :
    Function.Injective (filteredSwapEdge D (l := l) (B := B) hG hswaps) := by
  intro τ ρ h
  apply Subtype.ext
  obtain ⟨x, y, hxy, txs⟩ := hswaps τ.1 (List.mem_filter.mp τ.2).1
  obtain ⟨a, b, hab, rbs⟩ := hswaps ρ.1 (List.mem_filter.mp ρ.2).1
  rw [txs, rbs]
  have hval := congrArg (fun e : (G.comap (Subtype.val : B.1 → Fin n)).edgeSet =>
    e.1.map Subtype.val) h
  rw [filteredSwapEdge_val_eq D hG hswaps B τ hxy txs,
    filteredSwapEdge_val_eq D hG hswaps B ρ hab rbs] at hval
  have hp : s(x, y) = s(a, b) := hval
  rcases Sym2.eq_iff.mp hp with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · rw [hxa, hyb]
  · rw [hxb, hya, Equiv.swap_comm]

lemma filter_length_le_card_sub_one (D : CycleData n) {G : SimpleGraph (Fin n)}
    {l : List (Perm (Fin n))}
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l)
    (hacyc : G.IsAcyclic) (hreach : ∀ i j, G.Reachable i j ↔ D.σ.SameCycle i j)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (hnodup : l.Nodup) (B : D.P.parts) :
    (l.filter (fun τ => τ.support ⊆ B.1)).length ≤ B.1.card - 1 := by
  classical
  let H := G.comap (Subtype.val : B.1 → Fin n)
  let q := l.filter (fun τ => τ.support ⊆ B.1)
  have hq : q.Nodup := hnodup.filter _
  let e : Fin q.length → H.edgeSet := fun i =>
    filteredSwapEdge D hG hswaps B ⟨q.get i, List.get_mem q i⟩
  have he : Function.Injective e := by
    intro i j hij
    apply hq.injective_get
    have hs := filteredSwapEdge_injective D hG hswaps B hij
    exact congrArg Subtype.val hs
  have hcard : q.length ≤ H.edgeFinset.card := by
    simpa only [Fintype.card_fin, SimpleGraph.edgeFinset_card] using
      Fintype.card_le_of_injective e he
  have hrank : H.edgeFinset.card + 1 = B.1.card := by
    simpa only [H, Fintype.card_coe] using
      (isTree_comap_cycleBlock D hacyc hreach B).card_edgeFinset
  change q.length ≤ B.1.card - 1
  omega

lemma sum_filter_length (D : CycleData n) [Nonempty D.P.parts]
    (l : List (Perm (Fin n))) (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) :
    ∑ B : D.P.parts, (l.filter (fun τ => τ.support ⊆ B.1)).length = l.length := by
  classical
  simp_rw [← filter_wordColour_eq_support D l hu]
  induction l with
  | nil => simp
  | cons τ l ih =>
    have hu' : ∀ ρ ∈ l, ∃! B : D.P.parts, ρ.support ⊆ B.1 := fun ρ hρ =>
      hu ρ (by simp [hρ])
    have hcons : ∑ B : D.P.parts, ((τ :: l).filter (fun ρ => wordColour D ρ = B)).length =
        ∑ B : D.P.parts, ((l.filter (fun ρ => wordColour D ρ = B)).length +
          if wordColour D τ = B then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hB : wordColour D τ = B <;> simp [hB]
    rw [hcons, Finset.sum_add_distrib, List.length_cons, ← ih hu',
      Finset.sum_ite_eq Finset.univ (wordColour D τ) (fun _ => 1)]
    simp

lemma eq_of_sum_le_sum_eq {ι : Type*} [Fintype ι] (a b : ι → ℕ)
    (hle : ∀ i, a i ≤ b i) (hsum : ∑ i, a i = ∑ i, b i) (i : ι) : a i = b i := by
  have hz : ∑ j, (b j - a j) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun j _ => hle j), ← hsum, Nat.sub_self]
  have hi : b i - a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz
    i (Finset.mem_univ i)
  exact Nat.le_antisymm (hle i) (Nat.sub_eq_zero_iff_le.mp hi)

lemma filter_length_eq_card_sub_one (D : CycleData n) [Nonempty D.P.parts]
    {G : SimpleGraph (Fin n)} {l : List (Perm (Fin n))}
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ Equiv.swap i j ∈ l)
    (hacyc : G.IsAcyclic) (hreach : ∀ i j, G.Reachable i j ↔ D.σ.SameCycle i j)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (hnodup : l.Nodup)
    (hlength : l.length = n - D.P.parts.card)
    (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) (B : D.P.parts) :
    (l.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1 := by
  have hsum := sum_filter_length D l hu
  have hsumCards : ∑ B : D.P.parts, B.1.card = n := by
    calc
      ∑ B : D.P.parts, B.1.card = ∑ B ∈ D.P.parts, B.card :=
        Finset.sum_attach D.P.parts (fun B => B.card)
      _ = Finset.univ.card := D.P.sum_card_parts
      _ = n := by simp
  have hsumSub : ∑ B : D.P.parts, (B.1.card - 1) = n - D.P.parts.card := by
    rw [Finset.sum_tsub_distrib _ (fun B _ => Finset.card_pos.mpr
      (D.P.nonempty_of_mem_parts B.2)), hsumCards]
    simp
  apply eq_of_sum_le_sum_eq (ι := D.P.parts)
    (fun B => (l.filter (fun τ => τ.support ⊆ B.1)).length) (fun B => B.1.card - 1)
  · exact fun B => filter_length_le_card_sub_one D hG hacyc hreach hswaps hnodup B
  · rw [hsum, hsumSub, hlength]

end GraphBlockCounts

noncomputable def restrictToBlock {n : ℕ} (D : CycleData n)
    (τ : Perm (Fin n)) (B : D.P.parts) : Perm B :=
  if h : τ.support ⊆ B.1 then
    τ.subtypePermOfFintype (fun _ hx => apply_mem_of_support_subset D B h hx)
  else 1

lemma ofSubtype_restrictToBlock {n : ℕ} (D : CycleData n)
    (τ : Perm (Fin n)) (B : D.P.parts) (h : τ.support ⊆ B.1) :
    Equiv.Perm.ofSubtype (restrictToBlock D τ B) = τ := by
  simp only [restrictToBlock, h, dite_eq_left]
  exact Equiv.Perm.ofSubtype_subtypePerm _ fun x hx =>
    h (Equiv.Perm.mem_support.mpr hx)

lemma restrictToBlock_isSwap {n : ℕ} (D : CycleData n)
    {τ : Perm (Fin n)} (hτ : τ.IsSwap) (B : D.P.parts) (h : τ.support ⊆ B.1) :
    (restrictToBlock D τ B).IsSwap := by
  obtain ⟨x, y, hxy, rfl⟩ := hτ
  have hx : x ∈ B.1 := by apply h; rw [support_swap hxy]; simp
  have hy : y ∈ B.1 := by apply h; rw [support_swap hxy]; simp
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun he => hxy (congrArg Subtype.val he), ?_⟩
  apply Equiv.Perm.ofSubtype_injective (p := fun x : Fin n => x ∈ B.1)
  rw [ofSubtype_restrictToBlock D _ B h, Equiv.Perm.ofSubtype_swap_eq]

noncomputable def globalWord {n : ℕ} (D : CycleData n) (B : D.P.parts)
    (l : List (Perm B.1)) : List (Perm (Fin n)) := l.map Equiv.Perm.ofSubtype

noncomputable def localWord {n : ℕ} (D : CycleData n) (B : D.P.parts)
    (l : List (Perm (Fin n))) : List (Perm B.1) := l.map (restrictToBlock D · B)

lemma globalWord_localWord_filter {n : ℕ} (D : CycleData n) (B : D.P.parts)
    (l : List (Perm (Fin n))) :
    globalWord D B (localWord D B (l.filter (fun τ => τ.support ⊆ B.1))) =
      l.filter (fun τ => τ.support ⊆ B.1) := by
  rw [globalWord, localWord, List.map_map]
  conv_rhs => rw [← List.map_id (l.filter (fun τ => τ.support ⊆ B.1))]
  apply List.map_congr_left
  intro τ hτ
  apply ofSubtype_restrictToBlock D τ B
  have hmem : τ ∈ l.filter (fun ρ => ρ.support ⊆ B.1) := hτ
  simpa using (List.mem_filter.mp hmem).2

lemma globalWord_isSwap {n : ℕ} (D : CycleData n) (B : D.P.parts)
    {l : List (Perm B.1)} (hl : ∀ τ ∈ l, τ.IsSwap) : ∀ τ ∈ globalWord D B l, τ.IsSwap := by
  intro τ hτ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
  exact (hl ρ hρ).of_subtype_isSwap

lemma localWord_isSwap {n : ℕ} (D : CycleData n) (B : D.P.parts)
    {l : List (Perm (Fin n))} (hl : ∀ τ ∈ l, τ.IsSwap)
    (hsupport : ∀ τ ∈ l, τ.support ⊆ B.1) : ∀ τ ∈ localWord D B l, τ.IsSwap := by
  intro τ hτ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
  exact restrictToBlock_isSwap D (hl ρ hρ) B (hsupport ρ hρ)

lemma globalWord_support_unique {n : ℕ} (D : CycleData n) (B : D.P.parts)
    {τ : Perm B.1} (hτ : τ.IsSwap) :
    ∃! C : D.P.parts, (Equiv.Perm.ofSubtype τ : Perm (Fin n)).support ⊆ C.1 := by
  obtain ⟨x, y, hxy, rfl⟩ := hτ
  rw [Equiv.Perm.ofSubtype_swap_eq]
  have hxy' : (x : Fin n) ≠ y := fun h => hxy (Subtype.ext h)
  refine ⟨B, ?_, fun C hC => ?_⟩
  · intro z hz
    rw [support_swap hxy'] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact y.2
  · apply (block_eq_of_mem D x.2 ?_).symm
    apply hC
    rw [support_swap hxy']
    simp

abbrev BlockFactorization {n : ℕ} (D : CycleData n) (B : D.P.parts) :=
  {f : List.Vector (Perm B.1) (B.1.card - 1) //
    (∀ τ ∈ f.1, τ.IsSwap) ∧ f.1.reverse.prod = blockPerm D B}

abbrev GlobalFactorization {n : ℕ} (D : CycleData n) :=
  {f : List.Vector (Perm (Fin n)) (n - D.P.parts.card) //
    (∀ τ ∈ f.1, τ.IsSwap) ∧ f.1.reverse.prod = D.σ}

lemma localWord_reverse_prod {n : ℕ} (D : CycleData n) [Nonempty D.P.parts]
    {l : List (Perm (Fin n))} (hprod : l.reverse.prod = D.σ)
    (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) (B : D.P.parts) :
    (localWord D B (l.filter (fun τ => τ.support ⊆ B.1))).reverse.prod = blockPerm D B := by
  apply Equiv.Perm.ofSubtype_injective (p := fun x : Fin n => x ∈ B.1)
  rw [map_list_prod Equiv.Perm.ofSubtype, List.map_reverse]
  change (globalWord D B (localWord D B
    (l.filter (fun τ => τ.support ⊆ B.1)))).reverse.prod = blockExtend D B
  rw [globalWord_localWord_filter, list_reverse_filter,
    filter_reverse_prod_eq_blockExtend D l hprod hu B]

lemma localWord_globalWord {n : ℕ} (D : CycleData n) (B : D.P.parts)
    (l : List (Perm B.1)) : localWord D B (globalWord D B l) = l := by
  have hs (τ : Perm B.1) : (Equiv.Perm.ofSubtype τ : Perm (Fin n)).support ⊆ B.1 := by
    intro x hx
    obtain ⟨hxB, _⟩ := (Equiv.Perm.mem_support_ofSubtype x τ).mp hx
    exact hxB
  rw [localWord, globalWord, List.map_map]
  calc
    _ = l.map id := by
      apply List.map_congr_left
      intro τ _
      apply Equiv.Perm.ofSubtype_injective (p := fun x : Fin n => x ∈ B.1)
      change Equiv.Perm.ofSubtype (restrictToBlock D (Equiv.Perm.ofSubtype τ) B) =
        Equiv.Perm.ofSubtype τ
      rw [ofSubtype_restrictToBlock D _ B (hs τ)]
    _ = l := List.map_id l

end BGW.Combinatorics.MinimalTranspositionFactorizationAux2
