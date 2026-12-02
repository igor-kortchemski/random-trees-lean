/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Fintype.Vector
import all BGW.Combinatorics.MinimalTranspositionFactorizationAux2b

/-!
# The disjoint-cycle shuffle

This private module packages filtering by cycle blocks and interleaving by block colours as an
equivalence between a global factorization and a colouring together with all local factorizations.
-/

namespace BGW.Combinatorics.MinimalTranspositionFactorizationAux3

open scoped BigOperators

open Equiv Equiv.Perm

open BGW.Combinatorics.MinimalTranspositionFactorizationAux2

variable {n : ℕ}

abbrev Multiplicity (D : CycleData n) (B : D.P.parts) : ℕ := B.1.card - 1

abbrev FactorizationData (D : CycleData n) :=
  Σ _ : Colouring (Multiplicity D) (n - D.P.parts.card), ∀ B, BlockFactorization D B

lemma colouring_count {ι : Type*} [DecidableEq ι] {m : ι → ℕ} {N : ℕ}
    (c : Colouring m N) (B : ι) : (List.ofFn c.1).count B = m B := by
  let v : List.Vector ι N := List.Vector.ofFn c.1
  have h := Fin.card_filter_univ_eq_vector_get_eq_count B v
  have hc := c.2 B
  rw [Fintype.card_subtype] at hc
  have h' : (Finset.univ.filter (fun i => c.1 i = B)).card =
      (List.ofFn c.1).count B := by
    simpa [v] using h
  exact h'.symm.trans hc

lemma encoding_count (D : CycleData n) [Nonempty D.P.parts]
    (f : GlobalFactorization D)
    (hu : ∀ τ ∈ f.1.1, ∃! B : D.P.parts, τ.support ⊆ B.1)
    (hl : ∀ (B : D.P.parts),
      (f.1.1.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1)
    (B : D.P.parts) : @List.count D.P.parts instBEqOfDecidableEq B
      (f.1.map (wordColour D)).toList = Multiplicity D B := by
  change @List.count D.P.parts instBEqOfDecidableEq B
    (f.1.toList.map (wordColour D)) = B.1.card - 1
  rw [count_map_eq_length_filter]
  exact (congrArg List.length
    (filter_wordColour_eq_support D f.1.toList hu B)).trans (hl B)

noncomputable def encodeBlock (D : CycleData n) [Nonempty D.P.parts]
    (f : GlobalFactorization D)
    (hu : ∀ τ ∈ f.1.1, ∃! B : D.P.parts, τ.support ⊆ B.1)
    (hl : ∀ (B : D.P.parts),
      (f.1.1.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1)
    (B : D.P.parts) : BlockFactorization D B := by
  let l := f.1.1.filter (fun τ => τ.support ⊆ B.1)
  refine ⟨⟨localWord D B l, by rw [localWord, List.length_map, hl B]⟩, ?_, ?_⟩
  · apply localWord_isSwap D B (l := l)
    · intro τ hτ
      exact f.2.1 τ (List.mem_filter.mp hτ).1
    · intro τ hτ
      simpa using (List.mem_filter.mp hτ).2
  · exact localWord_reverse_prod D f.2.2 hu B

noncomputable def encode (D : CycleData n) [Nonempty D.P.parts]
    (f : GlobalFactorization D)
    (hu : ∀ τ ∈ f.1.1, ∃! B : D.P.parts, τ.support ⊆ B.1)
    (hl : ∀ (B : D.P.parts),
      (f.1.1.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1) :
    FactorizationData D := by
  exact ⟨Colouring.ofVector _ (f.1.map (wordColour D)) (encoding_count D f hu hl),
    encodeBlock D f hu hl⟩

noncomputable def stitchedIndices (D : CycleData n) (x : FactorizationData D) :=
  List.ofFn x.1.1

noncomputable def stitchedWords (D : CycleData n) (x : FactorizationData D) (B : D.P.parts) :
    List (Perm (Fin n)) := globalWord D B (x.2 B).1.1

lemma stitchedWords_length (D : CycleData n) (x : FactorizationData D) (B : D.P.parts) :
    (stitchedWords D x B).length =
      @List.count D.P.parts instBEqOfDecidableEq B (stitchedIndices D x) := by
  calc
    (stitchedWords D x B).length = B.1.card - 1 := by
      simp [stitchedWords, globalWord, (x.2 B).1.2]
    _ = @List.count D.P.parts instBEqOfDecidableEq B (List.ofFn x.1.1) := by
      exact (colouring_count x.1 B).symm

lemma stitchedWords_colour (D : CycleData n) [Nonempty D.P.parts] (x : FactorizationData D)
    (B : D.P.parts) (a : Perm (Fin n)) (ha : a ∈ stitchedWords D x B) : wordColour D a = B := by
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ha
  have hu := globalWord_support_unique D B ((x.2 B).2.1 τ hτ)
  have hB : (Equiv.Perm.ofSubtype τ : Perm (Fin n)).support ⊆ B.1 := by
    obtain ⟨x, y, hxy, rfl⟩ := (x.2 B).2.1 τ hτ
    rw [Equiv.Perm.ofSubtype_swap_eq]
    have hxy' : (x : Fin n) ≠ y := fun h => hxy (Subtype.ext h)
    intro z hz
    rw [support_swap hxy'] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact y.2
  exact (wordColour_eq_iff D hu B).mpr hB

lemma stitchedWords_commute (D : CycleData n) [Nonempty D.P.parts] (x : FactorizationData D)
    {B C : D.P.parts} (hBC : B ≠ C) {a b : Perm (Fin n)}
    (ha : a ∈ stitchedWords D x B) (hb : b ∈ stitchedWords D x C) : Commute a b := by
  have hcola := stitchedWords_colour D x B a ha
  have hcolb := stitchedWords_colour D x C b hb
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hb
  have ha' := wordColour_support D
    (globalWord_support_unique D B ((x.2 B).2.1 τ hτ)).exists
  have hb' := wordColour_support D
    (globalWord_support_unique D C ((x.2 C).2.1 ρ hρ)).exists
  apply Equiv.Perm.Disjoint.commute
  rw [disjoint_iff_disjoint_support]
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  rw [hcola] at ha'
  rw [hcolb] at hb'
  exact hBC (block_eq_of_mem D (ha' hza) (hb' hzb))


lemma prod_flatMap_eq_prod_map {ι M : Type*} [Monoid M] (order : List ι)
    (words : ι → List M) (f : ι → M) (h : ∀ B ∈ order, (words B).prod = f B) :
    (order.flatMap words).prod = (order.map f).prod := by
  induction order with
  | nil => rfl
  | cons B order ih =>
    rw [List.flatMap_cons, List.map_cons, List.prod_append, List.prod_cons,
      h B (by simp), ih (fun C hC => h C (by simp [hC]))]

lemma stitched_reverse_prod (D : CycleData n) [Nonempty D.P.parts] (x : FactorizationData D) :
    (stitch (stitchedIndices D x) (stitchedWords D x)).reverse.prod = D.σ := by
  let l := stitch (stitchedIndices D x) (stitchedWords D x)
  have hp : l.Pairwise (fun a b => wordColour D a ≠ wordColour D b → Commute a b) :=
    stitch_pairwise_commute (wordColour D) _ _ (stitchedWords_colour D x)
      (fun B C hBC a ha b hb => stitchedWords_commute D x hBC ha hb)
  have hr := pairwise_reverse_commute (wordColour D) l hp
  have hflat := prod_flatMap_of_filters (wordColour D) l.reverse D.P.parts.attach.toList
    D.P.parts.attach.nodup_toList (fun B => (stitchedWords D x B).reverse) (by
      intro a _
      exact Finset.mem_toList.mpr (Finset.mem_attach _ _)) (by
      intro B _
      rw [← list_reverse_filter, stitch_filter (wordColour D) _ _ (stitchedWords_length D x)
        (stitchedWords_colour D x) B]) hr
  rw [← hflat]
  calc
    _ = (D.P.parts.attach.toList.map (blockExtend D)).prod := by
      apply prod_flatMap_eq_prod_map
      intro B _
      change ((globalWord D B (x.2 B).1.1).reverse.prod) = blockExtend D B
      rw [globalWord, ← List.map_reverse, ← map_list_prod, (x.2 B).2.2]
      rfl
    _ = D.σ := prod_blockExtend D

noncomputable def decode (D : CycleData n) [Nonempty D.P.parts]
    (x : FactorizationData D) : GlobalFactorization D := by
  refine ⟨⟨stitch (stitchedIndices D x) (stitchedWords D x), ?_⟩, ?_, stitched_reverse_prod D x⟩
  · rw [stitch_length, stitchedIndices]
    simp
  · exact stitch_forall _ _ _ (stitchedWords_length D x) (by
      intro B a ha
      exact globalWord_isSwap D B (x.2 B).2.1 a ha)

lemma decode_encode_word (D : CycleData n) [Nonempty D.P.parts]
    (f : GlobalFactorization D)
    (hu : ∀ τ ∈ f.1.1, ∃! B : D.P.parts, τ.support ⊆ B.1)
    (hl : ∀ (B : D.P.parts),
      (f.1.1.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1) :
    stitch (stitchedIndices D (encode D f hu hl)) (stitchedWords D (encode D f hu hl)) = f.1.1 := by
  have hi : stitchedIndices D (encode D f hu hl) = f.1.1.map (wordColour D) := by
    change List.ofFn (f.1.map (wordColour D)).get = f.1.1.map (wordColour D)
    calc
      List.ofFn (f.1.map (wordColour D)).get = (f.1.map (wordColour D)).toList := by
        rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
      _ = f.1.1.map (wordColour D) := List.Vector.toList_map _ _
  rw [hi]
  have hw : stitchedWords D (encode D f hu hl) = fun B =>
      f.1.1.filter (fun τ => wordColour D τ = B) := by
    funext B
    change globalWord D B (localWord D B
      (f.1.1.filter (fun τ => τ.support ⊆ B.1))) =
        f.1.1.filter (fun τ => wordColour D τ = B)
    rw [globalWord_localWord_filter, filter_wordColour_eq_support D f.1.1 hu B]
  rw [hw, stitch_colourIndices]

noncomputable def factorizationEquiv (D : CycleData n) [Nonempty D.P.parts]
    (hu : ∀ f : GlobalFactorization D, ∀ τ ∈ f.1.1, ∃! B : D.P.parts, τ.support ⊆ B.1)
    (hl : ∀ (f : GlobalFactorization D) (B : D.P.parts),
      (f.1.1.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1) :
    GlobalFactorization D ≃ FactorizationData D := by
  refine
    { toFun := fun f => encode D f (hu f) (hl f)
      invFun := decode D
      left_inv := fun f => by
        apply Subtype.ext
        apply Subtype.ext
        exact decode_encode_word D f (hu f) (hl f)
      right_inv := fun x => by
        let l := stitch (stitchedIndices D x) (stitchedWords D x)
        have hlen := stitchedWords_length D x
        have hmap : l.map (wordColour D) = List.ofFn x.1.1 := by
          exact stitch_map_colour (wordColour D) _ _ hlen (stitchedWords_colour D x)
        have hcol : (encode D (decode D x) (hu (decode D x)) (hl (decode D x))).1 = x.1 := by
          apply Subtype.ext
          apply List.ofFn_injective
          let v : List.Vector (Perm (Fin n)) (n - D.P.parts.card) :=
            ⟨l, by rw [stitch_length, stitchedIndices]; simp⟩
          change List.ofFn (v.map (wordColour D)).get = List.ofFn x.1.1
          calc
            List.ofFn (v.map (wordColour D)).get = (v.map (wordColour D)).toList := by
              rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
            _ = l.map (wordColour D) := List.Vector.toList_map _ _
            _ = List.ofFn x.1.1 := hmap
        apply Sigma.ext hcol
        apply heq_of_eq
        funext B
        apply Subtype.ext
        apply Subtype.ext
        change localWord D B (l.filter (fun τ => τ.support ⊆ B.1)) = (x.2 B).1.1
        have huout : ∀ τ ∈ l, ∃! C : D.P.parts, τ.support ⊆ C.1 := by
          dsimp only [l]
          refine stitch_forall (stitchedIndices D x) (stitchedWords D x)
            (fun τ => ∃! C : D.P.parts, τ.support ⊆ C.1) hlen ?_
          intro C a ha
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ha
          exact globalWord_support_unique D C ((x.2 C).2.1 τ hτ)
        rw [← filter_wordColour_eq_support D l huout B]
        change localWord D B (l.filter (fun τ => wordColour D τ = B)) = (x.2 B).1.1
        rw [stitch_filter (wordColour D) _ _ hlen (stitchedWords_colour D x) B]
        exact localWord_globalWord D B (x.2 B).1.1 }

lemma multinomial_multiplicity (D : CycleData n) :
    Nat.multinomial Finset.univ (Multiplicity D) =
      Nat.multinomial D.P.parts (fun B => B.card - 1) := by
  unfold Nat.multinomial
  have hs : (∑ B : D.P.parts, Multiplicity D B) =
      ∑ B ∈ D.P.parts, (B.card - 1) :=
    Finset.sum_coe_sort D.P.parts (fun B => B.card - 1)
  have hp : (∏ B : D.P.parts, Nat.factorial (Multiplicity D B)) =
      ∏ B ∈ D.P.parts, Nat.factorial (B.card - 1) :=
    Finset.prod_coe_sort D.P.parts (fun B => Nat.factorial (B.card - 1))
  rw [hs, hp]

lemma card_globalFactorization (D : CycleData n) [Nonempty D.P.parts]
    [Fintype (GlobalFactorization D)] [∀ B, Fintype (BlockFactorization D B)]
    (hu : ∀ f : GlobalFactorization D, ∀ τ ∈ f.1.1, ∃! B : D.P.parts, τ.support ⊆ B.1)
    (hl : ∀ (f : GlobalFactorization D) (B : D.P.parts),
      (f.1.1.filter (fun τ => τ.support ⊆ B.1)).length = B.1.card - 1)
    (hN : ∑ B : D.P.parts, Multiplicity D B = n - D.P.parts.card) :
    Fintype.card (GlobalFactorization D) =
      Nat.multinomial Finset.univ (Multiplicity D) *
        ∏ B, Fintype.card (BlockFactorization D B) := by
  rw [Fintype.card_congr (factorizationEquiv D hu hl), Fintype.card_sigma]
  simp_rw [Fintype.card_pi]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  rw [card_colouring _ _ hN]

end BGW.Combinatorics.MinimalTranspositionFactorizationAux3
