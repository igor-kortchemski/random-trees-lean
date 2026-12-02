/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Partition.Finpartition

/-!
# Auxiliary enumeration of coloured sequences

This module counts functions with prescribed colour multiplicities by regarding them as
an orbit under precomposition by a permutation of the positions. The cardinality formula is a
direct consequence of orbit--stabilizer and `Nat.multinomial_spec`.
-/

namespace BGW.Combinatorics.MinimalTranspositionFactorizationAux2

open scoped BigOperators

open Equiv MulAction

noncomputable local instance domMulActFintype (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype (Perm α)ᵈᵐᵃ := Fintype.ofEquiv _ DomMulAct.mk

noncomputable local instance orbitFintype {G X : Type*} [Fintype X] [Group G]
    [MulAction G X] (x : X) : Fintype (MulAction.orbit G x) :=
  Fintype.ofFinite _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Functions whose fibres have prescribed finite cardinalities. -/
abbrev Colouring (m : ι → ℕ) (N : ℕ) :=
  {f : Fin N → ι // ∀ B, Fintype.card {i // f i = B} = m B}

noncomputable def colourReference (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) : Fin N → ι :=
  fun i => ((Fintype.equivFinOfCardEq (α := Σ B, Fin (m B)) (by simpa using hN)).symm i).1

noncomputable def colourReferenceEquiv (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) : Fin N ≃ Σ B, Fin (m B) :=
  (Fintype.equivFinOfCardEq (by simpa using hN)).symm

omit [DecidableEq ι] in
lemma colourReference_apply (m : ι → ℕ) (N : ℕ) (hN : ∑ B, m B = N) (i : Fin N) :
    colourReference m N hN i = (colourReferenceEquiv m N hN i).1 := rfl

noncomputable def colourReferenceFiberEquiv (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) (B : ι) :
    {i // colourReference m N hN i = B} ≃ Fin (m B) where
  toFun i := Fin.cast (congrArg m i.2) (colourReferenceEquiv m N hN i.1).2
  invFun j := ⟨(colourReferenceEquiv m N hN).symm ⟨B, j⟩, by simp [colourReference_apply]⟩
  left_inv := by
    rintro ⟨i, rfl⟩
    apply Subtype.ext
    simp [colourReference_apply]
  right_inv j := by
    dsimp only
    apply Fin.ext
    change (((colourReferenceEquiv m N hN)
      ((colourReferenceEquiv m N hN).symm ⟨B, j⟩)).2 : ℕ) = (j : ℕ)
    exact congrArg (fun q : Σ B, Fin (m B) => (q.2 : ℕ))
      ((colourReferenceEquiv m N hN).apply_symm_apply ⟨B, j⟩)

lemma card_colourReferenceFiber (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) (B : ι) :
    Fintype.card {i // colourReference m N hN i = B} = m B := by
  rw [Fintype.card_congr (colourReferenceFiberEquiv m N hN B), Fintype.card_fin]

noncomputable def recolourEquiv (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) (f : Fin N → ι)
    (hf : ∀ B, Fintype.card {i // f i = B} = m B) (B : ι) :
    {i // colourReference m N hN i = B} ≃ {i // f i = B} :=
  Fintype.equivOfCardEq ((card_colourReferenceFiber m N hN B).trans (hf B).symm)

noncomputable def recolourPerm (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) (f : Fin N → ι)
    (hf : ∀ B, Fintype.card {i // f i = B} = m B) : Perm (Fin N) :=
  Equiv.ofFiberEquiv (recolourEquiv m N hN f hf)

lemma recolourPerm_spec (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) (f : Fin N → ι)
    (hf : ∀ B, Fintype.card {i // f i = B} = m B) (i : Fin N) :
    f (recolourPerm m N hN f hf i) = colourReference m N hN i :=
  Equiv.ofFiberEquiv_map (recolourEquiv m N hN f hf) i

noncomputable def orbitFiberEquiv (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) (g : (Perm (Fin N))ᵈᵐᵃ) (B : ι) :
    {i // (g • colourReference m N hN) i = B} ≃
      {i // colourReference m N hN i = B} where
  toFun i := ⟨DomMulAct.mk.symm g i.1, i.2⟩
  invFun i := ⟨(DomMulAct.mk.symm g).symm i.1, by
    change colourReference m N hN (DomMulAct.mk.symm g
      ((DomMulAct.mk.symm g).symm i.1)) = B
    simpa using i.2⟩
  left_inv i := by apply Subtype.ext; exact (DomMulAct.mk.symm g).left_inv i.1
  right_inv i := by apply Subtype.ext; exact (DomMulAct.mk.symm g).right_inv i.1

lemma mem_orbit_colourReference_iff (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) (f : Fin N → ι) :
    f ∈ orbit (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN) ↔
      ∀ B, Fintype.card {i // f i = B} = m B := by
  constructor
  · rintro ⟨g, rfl⟩ B
    rw [Fintype.card_congr (orbitFiberEquiv m N hN g B)]
    exact card_colourReferenceFiber m N hN B
  · intro hf
    refine ⟨DomMulAct.mk (recolourPerm m N hN f hf).symm, ?_⟩
    ext i
    change colourReference m N hN ((recolourPerm m N hN f hf).symm i) = f i
    rw [← recolourPerm_spec m N hN f hf ((recolourPerm m N hN f hf).symm i)]
    simp


noncomputable def colouringEquivOrbit (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) :
    Colouring m N ≃ orbit (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN) :=
  Equiv.subtypeEquiv (Equiv.refl _) fun f => (mem_orbit_colourReference_iff m N hN f).symm

lemma stabilizer_card_colourReference (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) :
    Fintype.card (stabilizer (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN)) =
      ∏ B, Nat.factorial (m B) := by
  classical
  let e : stabilizer (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN) ≃
      {g : Perm (Fin N) // colourReference m N hN ∘ g = colourReference m N hN} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm fun g => by
      simpa using (DomMulAct.mem_stabilizer_iff (f := colourReference m N hN) (g := g))
  calc
    Fintype.card (stabilizer (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN)) = _ :=
      Fintype.card_congr e
    _ = ∏ B, Nat.factorial (Fintype.card {i // colourReference m N hN i = B}) :=
      DomMulAct.stabilizer_card _
    _ = ∏ B, Nat.factorial (m B) :=
      Finset.prod_congr rfl fun B _ => by rw [card_colourReferenceFiber m N hN B]

lemma card_orbit_colourReference (m : ι → ℕ) (N : ℕ)
    (hN : ∑ B, m B = N) :
    Fintype.card (orbit (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN)) =
      Nat.multinomial Finset.univ m := by
  classical
  have hcard := card_orbit_mul_card_stabilizer_eq_card_group
    (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN)
  have hcard' : Fintype.card (orbit (Perm (Fin N))ᵈᵐᵃ (colourReference m N hN)) *
      (∏ B, Nat.factorial (m B)) = Fintype.card (Perm (Fin N))ᵈᵐᵃ :=
    (congrArg (fun t => Fintype.card (orbit (Perm (Fin N))ᵈᵐᵃ
      (colourReference m N hN)) * t) (stabilizer_card_colourReference m N hN)).symm.trans hcard
  have hgroup : Fintype.card (Perm (Fin N))ᵈᵐᵃ = Nat.factorial N := by
    rw [← Fintype.card_congr DomMulAct.mk, Fintype.card_perm, Fintype.card_fin]
  rw [hgroup] at hcard'
  have hspec := Nat.multinomial_spec Finset.univ m
  rw [hN] at hspec
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun B _ => Nat.factorial_pos (m B))
  simpa only [Nat.mul_comm] using hcard'.trans hspec.symm

lemma card_colouring (m : ι → ℕ) (N : ℕ) (hN : ∑ B, m B = N) :
    Fintype.card (Colouring m N) = Nat.multinomial Finset.univ m := by
  classical
  rw [Fintype.card_congr (colouringEquivOrbit m N hN)]
  exact card_orbit_colourReference m N hN


section Stitch

variable {M : Type*} [Monoid M]

/-- Consume the next element of the word of each requested colour. The `1` branch is outside
the compatible use considered below and makes the definition total without an inhabited-word
assumption. -/
def stitch : List ι → (ι → List M) → List M
  | [], _ => []
  | B :: indices, words =>
    match words B with
    | [] => 1 :: stitch indices words
    | a :: rest => a :: stitch indices (Function.update words B rest)

omit [Fintype ι] in
lemma stitch_length (indices : List ι) (words : ι → List M) :
    (stitch indices words).length = indices.length := by
  induction indices generalizing words with
  | nil => rfl
  | cons B indices ih =>
    cases h : words B <;> simp [stitch, h, ih]

omit [Fintype ι] in
lemma stitch_mem (indices : List ι) (words : ι → List M) {a : M}
    (ha : a ∈ stitch indices words) : a = 1 ∨ ∃ B, a ∈ words B := by
  induction indices generalizing words with
  | nil => simp [stitch] at ha
  | cons B indices ih =>
    cases h : words B with
    | nil =>
      simp only [stitch, h, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inl rfl
      · exact ih words ha
    | cons b rest =>
      simp only [stitch, h, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inr ⟨B, by simp [h]⟩
      · rcases ih _ ha with rfl | ⟨C, hC⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨C, ?_⟩
          by_cases hCB : C = B
          · subst C
            simp only [Function.update_self] at hC
            simp [h, hC]
          · simpa only [Function.update_of_ne hCB] using hC

omit [Fintype ι] [Monoid M] in
lemma stitch_update_length (indices : List ι) (words : ι → List M)
    {B : ι} {a : M} {rest : List M}
    (hlength : ∀ C, (words C).length = (B :: indices).count C) (hw : words B = a :: rest) :
    ∀ C, (Function.update words B rest C).length = indices.count C := by
  have hB := hlength B
  intro C
  by_cases hCB : C = B
  · subst C
    simp only [Function.update_self]
    simp [hw] at hB
    omega
  · have hBC : B ≠ C := fun h => hCB h.symm
    rw [Function.update_of_ne hCB, hlength C]
    simp [hBC]

omit [Fintype ι] in
lemma stitch_filter (colour : M → ι) (indices : List ι) (words : ι → List M)
    (hlength : ∀ B, (words B).length = indices.count B)
    (hcolour : ∀ B a, a ∈ words B → colour a = B) (C : ι) :
    (stitch indices words).filter (fun a => colour a = C) = words C := by
  induction indices generalizing words C with
  | nil =>
    have h := hlength C
    simp only [List.count_nil] at h
    have hw : words C = [] := List.length_eq_zero_iff.mp h
    simp [stitch, hw]
  | cons B indices ih =>
    have hB := hlength B
    cases hw : words B with
    | nil => simp [hw] at hB
    | cons a rest =>
      have hupdate := stitch_update_length indices words hlength hw
      have hrec := ih (Function.update words B rest) hupdate (by
        intro D b hb
        by_cases hDB : D = B
        · subst D
          exact hcolour B b (by simp only [Function.update_self] at hb; simp [hw, hb])
        · exact hcolour D b (by simpa only [Function.update_of_ne hDB] using hb)) C
      by_cases hCB : C = B
      · subst C
        simp only [stitch, hw]
        rw [List.filter_cons_of_pos (by simp [hcolour B a (by simp [hw])]),
          List.cons.injEq]
        refine ⟨rfl, ?_⟩
        simpa only [Function.update_self] using hrec
      · have hBC : B ≠ C := fun h => hCB h.symm
        simp only [stitch, hw]
        rw [List.filter_cons_of_neg (by simp [hcolour B a (by simp [hw]), hBC])]
        simpa only [Function.update_of_ne hCB] using hrec

omit [Fintype ι] in
lemma stitch_pairwise_commute (colour : M → ι) (indices : List ι)
    (words : ι → List M) (hcolour : ∀ B a, a ∈ words B → colour a = B)
    (hcomm : ∀ B C, B ≠ C → ∀ a ∈ words B, ∀ b ∈ words C, Commute a b) :
    (stitch indices words).Pairwise (fun a b => colour a ≠ colour b → Commute a b) := by
  induction indices generalizing words with
  | nil => exact List.Pairwise.nil
  | cons B indices ih =>
    cases hw : words B with
    | nil =>
      simp only [stitch, hw]
      apply List.Pairwise.cons
      · intro b _ hab
        exact Commute.one_left b
      · exact ih words hcolour hcomm
    | cons a rest =>
      simp only [stitch, hw]
      apply List.Pairwise.cons
      · intro b hb hab
        rcases stitch_mem indices _ hb with rfl | ⟨C, hC⟩
        · exact Commute.one_right a
        · by_cases hCB : C = B
          · subst C
            simp only [Function.update_self] at hC
            have ha' : colour a = B := hcolour B a (by simp [hw])
            have hb' : colour b = B := hcolour B b (by simp [hw, hC])
            exact (hab (ha'.trans hb'.symm)).elim
          · apply hcomm B C (Ne.symm hCB) a (by simp [hw]) b
              (by simpa only [Function.update_of_ne hCB] using hC)
      · apply ih
        · intro C b hb
          by_cases hCB : C = B
          · subst C
            simp only [Function.update_self] at hb
            exact hcolour B b (by simp [hw, hb])
          · exact hcolour C b (by simpa only [Function.update_of_ne hCB] using hb)
        · intro C D hCD b hb c hc
          apply hcomm C D hCD b _ c _
          · by_cases hCB : C = B
            · subst C
              simp only [Function.update_self] at hb
              simp [hw, hb]
            · simpa only [Function.update_of_ne hCB] using hb
          · by_cases hDB : D = B
            · subst D
              simp only [Function.update_self] at hc
              simp [hw, hc]
            · simpa only [Function.update_of_ne hDB] using hc

omit [Fintype ι] in
lemma prod_filter_split (colour : M → ι) (l : List M) (B : ι)
    (hp : l.Pairwise (fun a b => colour a ≠ colour b → Commute a b)) :
    ((l.filter (fun a => colour a = B)).prod *
      (l.filter (fun a => ¬colour a = B)).prod) = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hp' := List.pairwise_cons.mp hp
    by_cases ha : colour a = B
    · have hrec := ih hp'.2
      have heq := congrArg (fun p => a * p) hrec
      simpa [List.filter_cons, ha, List.prod_cons, List.prod_append, mul_assoc] using heq
    · have hcomm : Commute a (l.filter (fun b => colour b = B)).prod := by
        apply Commute.list_prod_right
        intro b hb
        have hb' := List.mem_filter.mp hb
        apply hp'.1 b hb'.1
        intro hac
        apply ha
        rw [hac]
        simpa using hb'.2
      have hrec := ih hp'.2
      have heq :
          (l.filter (fun b => colour b = B)).prod *
              (a :: l.filter (fun b => ¬colour b = B)).prod =
            a * l.prod := by
        calc
          _ = (l.filter (fun b => colour b = B)).prod * a *
              (l.filter (fun b => ¬colour b = B)).prod := by rw [List.prod_cons, mul_assoc]
          _ = a * (l.filter (fun b => colour b = B)).prod *
              (l.filter (fun b => ¬colour b = B)).prod := by rw [← hcomm.eq]
          _ = a * ((l.filter (fun b => colour b = B)).prod *
              (l.filter (fun b => ¬colour b = B)).prod) := by rw [mul_assoc]
          _ = a * l.prod := by rw [hrec]
      simpa [List.filter_cons, ha, List.prod_cons, List.prod_append] using heq

omit [Fintype ι] in
lemma prod_flatMap_of_filters (colour : M → ι) (l : List M)
    (order : List ι) (hnodup : order.Nodup) (words : ι → List M)
    (hcover : ∀ a ∈ l, colour a ∈ order)
    (hfilters : ∀ B ∈ order, l.filter (fun a => colour a = B) = words B)
    (hp : l.Pairwise (fun a b => colour a ≠ colour b → Commute a b)) :
    (order.flatMap words).prod = l.prod := by
  induction order generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons a l => have h := hcover a (by simp); simp at h
  | cons B order ih =>
    have hsplit := prod_filter_split colour l B hp
    have hrest : (order.flatMap words).prod =
        (l.filter (fun a => ¬colour a = B)).prod := by
      apply ih (l.filter (fun a => ¬colour a = B)) (List.nodup_cons.mp hnodup).2
      · intro a ha
        have ha' := List.mem_filter.mp ha
        have hmem := hcover a ha'.1
        simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · have hnot : colour a ≠ B := by simpa using ha'.2
          exact (hnot h).elim
        · exact h
      · intro C hC
        rw [List.filter_filter]
        by_cases hCB : C = B
        · subst C
          exact ((List.nodup_cons.mp hnodup).1 (by simpa using hC)).elim
        · rw [← hfilters C (by simp [hC])]
          apply List.filter_congr
          intro a _
          by_cases ha : colour a = C
          · simp [ha, hCB]
          · simp [ha]
      · exact hp.sublist List.filter_sublist
    rw [List.flatMap_cons, ← hfilters B (by simp), List.prod_append, hrest, hsplit]


omit [Fintype ι] in
lemma stitch_colourIndices (colour : M → ι) (l : List M) :
    stitch (l.map colour) (fun B => l.filter (fun a => colour a = B)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hfilter : (a :: l).filter (fun b => colour b = colour a) =
        a :: l.filter (fun b => colour b = colour a) := by simp
    have hupdate : Function.update (fun B => (a :: l).filter (fun b => colour b = B))
        (colour a) (l.filter (fun b => colour b = colour a)) =
        (fun B => l.filter (fun b => colour b = B)) := by
      funext B
      by_cases hB : B = colour a
      · subst B; simp
      · simp only [Function.update_of_ne hB, List.filter_cons]
        by_cases ha : colour a = B
        · exact (hB ha.symm).elim
        · simp [ha]
    simp only [List.map_cons, stitch, hfilter, List.cons.injEq, true_and]
    rw [hupdate, ih]



omit [Fintype ι] in
lemma stitch_forall (indices : List ι) (words : ι → List M) (p : M → Prop)
    (hlength : ∀ B, (words B).length = indices.count B)
    (hp : ∀ B a, a ∈ words B → p a) : ∀ a ∈ stitch indices words, p a := by
  induction indices generalizing words with
  | nil => simp [stitch]
  | cons B indices ih =>
    cases hw : words B with
    | nil =>
      have h := hlength B
      simp [hw] at h
    | cons a rest =>
      have hupdate := stitch_update_length indices words hlength hw
      have hrec := ih (Function.update words B rest) hupdate (by
        intro C b hb
        by_cases hCB : C = B
        · subst C
          exact hp B b (by simp only [Function.update_self] at hb; simp [hw, hb])
        · exact hp C b (by simpa only [Function.update_of_ne hCB] using hb))
      intro b hb
      simp only [stitch, hw, List.mem_cons] at hb
      rcases hb with hba | hb
      · rw [hba]
        exact hp B a (by simp [hw])
      · exact hrec b hb

omit [Fintype ι] in
lemma stitch_map_colour (colour : M → ι) (indices : List ι) (words : ι → List M)
    (hlength : ∀ B, (words B).length = indices.count B)
    (hcolour : ∀ B a, a ∈ words B → colour a = B) :
    (stitch indices words).map colour = indices := by
  induction indices generalizing words with
  | nil => rfl
  | cons B indices ih =>
    cases hw : words B with
    | nil =>
      have h := hlength B
      simp [hw] at h
    | cons a rest =>
      have hupdate := stitch_update_length indices words hlength hw
      have hrec := ih (Function.update words B rest) hupdate (by
        intro C b hb
        by_cases hCB : C = B
        · subst C
          exact hcolour B b (by simp only [Function.update_self] at hb; simp [hw, hb])
        · exact hcolour C b (by simpa only [Function.update_of_ne hCB] using hb))
      simp only [stitch, hw, List.map_cons, List.cons.injEq]
      exact ⟨hcolour B a (by simp [hw]), hrec⟩

omit [Fintype ι] [DecidableEq ι] in
lemma pairwise_reverse_commute (colour : M → ι) (l : List M)
    (hp : l.Pairwise (fun a b => colour a ≠ colour b → Commute a b)) :
    l.reverse.Pairwise (fun a b => colour a ≠ colour b → Commute a b) := by
  exact hp.reverse.imp fun h hne => (h (Ne.symm hne)).symm

end Stitch

lemma list_reverse_filter {M : Type*} (l : List M) (p : M → Prop) [DecidablePred p] :
    (l.filter p).reverse = l.reverse.filter p :=
  List.filter_reverse.symm

section CycleBlocks

open Equiv.Perm

variable {n : ℕ}

structure CycleData (n : ℕ) where
  σ : Perm (Fin n)
  P : Finpartition (Finset.univ : Finset (Fin n))
  mem_part : ∀ i j, j ∈ P.part i ↔ σ.SameCycle i j

variable (D : CycleData n)

lemma mapsTo_cycleBlock (B : D.P.parts) (x : Fin n) (hx : x ∈ B.1) :
    D.σ x ∈ B.1 := by
  have hp : D.P.part x = B.1 := D.P.part_eq_of_mem B.2 hx
  rw [← hp, D.mem_part]
  exact sameCycle_apply_right.mpr SameCycle.rfl

noncomputable def blockPerm (B : D.P.parts) : Perm B :=
  D.σ.subtypePermOfFintype (fun x hx => mapsTo_cycleBlock D B x hx)

noncomputable def blockExtend (B : D.P.parts) : Perm (Fin n) :=
  Equiv.Perm.ofSubtype (blockPerm D B)

lemma blockExtend_apply_of_mem (B : D.P.parts) (x : Fin n) (hx : x ∈ B.1) :
    blockExtend D B x = D.σ x := by
  rw [blockExtend, Equiv.Perm.ofSubtype_apply_of_mem _ hx]
  rfl

lemma blockExtend_apply_of_not_mem (B : D.P.parts) (x : Fin n)
    (hx : x ∉ B.1) : blockExtend D B x = x := by
  rw [blockExtend, Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]

lemma blockExtend_mem (B : D.P.parts) (x : Fin n) (hx : x ∈ B.1) :
    blockExtend D B x ∈ B.1 := by
  rw [blockExtend_apply_of_mem D B x hx]
  exact mapsTo_cycleBlock D B x hx

lemma blockExtend_support_subset (B : D.P.parts) :
    (blockExtend D B).support ⊆ B.1 := by
  intro x hx
  by_contra hxB
  have hne := Equiv.Perm.mem_support.mp hx
  exact hne (blockExtend_apply_of_not_mem D B x hxB)

lemma block_eq_of_mem {B C : D.P.parts} {x : Fin n}
    (hxB : x ∈ B.1) (hxC : x ∈ C.1) : B = C := by
  apply Subtype.ext
  exact D.P.eq_of_mem_parts B.2 C.2 hxB hxC

lemma blockExtend_of_other (B C : D.P.parts) (hBC : B ≠ C)
    (x : Fin n) (hxB : x ∈ B.1) : blockExtend D C x = x := by
  apply blockExtend_apply_of_not_mem
  intro hxC
  exact hBC (block_eq_of_mem D hxB hxC)

lemma list_prod_blockExtend_fixes (B : D.P.parts) (order : List D.P.parts)
    (horder : ∀ C ∈ order, C ≠ B) (x : Fin n) (hx : x ∈ B.1) :
    (order.map (blockExtend D)).prod x = x := by
  induction order with
  | nil => rfl
  | cons C order ih =>
    have hC : C ≠ B := horder C (by simp)
    rw [List.map_cons, List.prod_cons, mul_apply, ih (fun E hE => horder E (by simp [hE])),
    blockExtend_of_other D B C hC.symm x hx]

lemma list_prod_blockExtend_mem (B : D.P.parts) (order : List D.P.parts)
    (x : Fin n) (hx : x ∈ B.1) : (order.map (blockExtend D)).prod x ∈ B.1 := by
  induction order with
  | nil => exact hx
  | cons C order ih =>
    by_cases hCB : C = B
    · subst C
      rw [List.map_cons, List.prod_cons, mul_apply]
      exact blockExtend_mem D B _ ih
    · rw [List.map_cons, List.prod_cons, mul_apply,
        blockExtend_of_other D B C (fun h => hCB h.symm) _ ih]
      exact ih

lemma list_prod_blockExtend (order : List D.P.parts) (hnodup : order.Nodup)
    (B : D.P.parts) (hB : B ∈ order) (x : Fin n) (hx : x ∈ B.1) :
    (order.map (blockExtend D)).prod x = D.σ x := by
  induction order with
  | nil => simp at hB
  | cons C order ih =>
    by_cases hCB : C = B
    · subst C
      rw [List.map_cons, List.prod_cons, mul_apply,
        list_prod_blockExtend_fixes D B order (fun E hE hEB =>
          (List.nodup_cons.mp hnodup).1 (hEB ▸ hE)) x hx,
        blockExtend_apply_of_mem D B x hx]
    · have hB' : B ∈ order := (List.mem_cons.mp hB).resolve_left (fun h => hCB h.symm)
      have hmem := list_prod_blockExtend_mem D B order x hx
      rw [List.map_cons, List.prod_cons, mul_apply,
        blockExtend_of_other D B C (fun h => hCB h.symm) _ hmem,
        ih (List.nodup_cons.mp hnodup).2 hB']

lemma prod_blockExtend :
    (D.P.parts.attach.toList.map (blockExtend D)).prod = D.σ := by
  apply Equiv.ext
  intro x
  let B : D.P.parts := ⟨D.P.part x, D.P.part_mem.mpr (Finset.mem_univ x)⟩
  have hxB : x ∈ B.1 := D.P.mem_part (Finset.mem_univ x)
  exact list_prod_blockExtend D D.P.parts.attach.toList D.P.parts.attach.nodup_toList B
    (Finset.mem_toList.mpr (by simp)) x hxB


variable [Nonempty D.P.parts]

noncomputable def wordColour (τ : Perm (Fin n)) : D.P.parts :=
  if h : ∃ B : D.P.parts, τ.support ⊆ B.1 then h.choose else Classical.choice inferInstance

lemma wordColour_support {τ : Perm (Fin n)}
    (h : ∃ B : D.P.parts, τ.support ⊆ B.1) : τ.support ⊆ (wordColour D τ).1 := by
  simp only [wordColour, h, dite_eq_left]
  exact h.choose_spec

lemma wordColour_eq_iff {τ : Perm (Fin n)}
    (h : ∃! B : D.P.parts, τ.support ⊆ B.1) (B : D.P.parts) :
    wordColour D τ = B ↔ τ.support ⊆ B.1 := by
  constructor
  · intro hτ
    rw [← hτ]
    exact wordColour_support D h.exists
  · exact fun hB => h.unique (wordColour_support D h.exists) hB

lemma wordColour_pairwise_commute (l : List (Perm (Fin n)))
    (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) :
    l.Pairwise (fun a b => wordColour D a ≠ wordColour D b → Commute a b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    apply List.Pairwise.cons
    · intro b hb hab
      have ha := hu a (by simp)
      have hb' := hu b (by simp [hb])
      let A := wordColour D a
      let B := wordColour D b
      have haA : a.support ⊆ A.1 := wordColour_support D ha.exists
      have hbB : b.support ⊆ B.1 := wordColour_support D hb'.exists
      have hAB : A ≠ B := hab
      apply Equiv.Perm.Disjoint.commute
      rw [disjoint_iff_disjoint_support]
      apply Finset.disjoint_left.mpr
      intro x hxa hxb
      exact hAB (block_eq_of_mem D (haA hxa) (hbB hxb))
    · exact ih (fun τ hτ => hu τ (by simp [hτ]))

lemma filter_wordColour_eq_support (l : List (Perm (Fin n)))
    (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) (B : D.P.parts) :
    l.filter (fun τ => wordColour D τ = B) = l.filter (fun τ => τ.support ⊆ B.1) := by
  apply List.filter_congr
  intro τ hτ
  simp only [decide_eq_decide]
  exact wordColour_eq_iff D (hu τ hτ) B

lemma support_filtered (l : List (Perm (Fin n)))
    (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) (B : D.P.parts)
    {τ : Perm (Fin n)} (hτ : τ ∈ l.filter (fun τ => wordColour D τ = B)) :
    τ.support ⊆ B.1 := by
  have h := List.mem_filter.mp hτ
  exact (wordColour_eq_iff D (hu τ h.1) B).mp (by simpa using h.2)

omit [Nonempty D.P.parts] in
lemma apply_mem_of_support_subset (B : D.P.parts) {τ : Perm (Fin n)}
    (hτ : τ.support ⊆ B.1) {x : Fin n} (hx : x ∈ B.1) : τ x ∈ B.1 := by
  by_cases hfix : τ x = x
  · rwa [hfix]
  · exact hτ (Equiv.Perm.mem_support.mpr (fun h => hfix (τ.injective h)))

omit [Nonempty D.P.parts] in
lemma list_prod_mem_of_support_subset (B : D.P.parts) (l : List (Perm (Fin n)))
    (hl : ∀ τ ∈ l, τ.support ⊆ B.1) (x : Fin n) (hx : x ∈ B.1) :
    l.prod x ∈ B.1 := by
  induction l with
  | nil => exact hx
  | cons τ l ih =>
    rw [List.prod_cons, mul_apply]
    exact apply_mem_of_support_subset D B (hl τ (by simp))
      (ih (fun ρ hρ => hl ρ (by simp [hρ])))

omit [Nonempty D.P.parts] in
lemma list_prod_fixes_of_support_subset (B : D.P.parts) (l : List (Perm (Fin n)))
    (hl : ∀ τ ∈ l, τ.support ⊆ B.1) (x : Fin n) (hx : x ∉ B.1) : l.prod x = x := by
  induction l with
  | nil => rfl
  | cons τ l ih =>
    rw [List.prod_cons, mul_apply, ih (fun ρ hρ => hl ρ (by simp [hρ]))]
    apply Equiv.Perm.notMem_support.mp
    exact fun hmem => hx (hl τ (by simp) hmem)

lemma filter_not_colour_fixes (l : List (Perm (Fin n)))
    (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) (B : D.P.parts)
    {x : Fin n} (hx : x ∈ B.1) :
    (l.filter (fun τ => ¬wordColour D τ = B)).prod x = x := by
  induction l with
  | nil => rfl
  | cons τ l ih =>
    by_cases hτ : wordColour D τ = B
    · rw [List.filter_cons_of_neg (by simp [hτ])]
      exact ih (fun ρ hρ => hu ρ (by simp [hρ]))
    · rw [List.filter_cons_of_pos (by simp [hτ]), List.prod_cons, mul_apply,
        ih (fun ρ hρ => hu ρ (by simp [hρ]))]
      apply Equiv.Perm.notMem_support.mp
      intro hmem
      have hsub := wordColour_support D (hu τ (by simp)).exists
      exact hτ (block_eq_of_mem D hx (hsub hmem)).symm

lemma filter_reverse_prod_eq_blockExtend (D : CycleData n) [Nonempty D.P.parts]
    (l : List (Perm (Fin n))) (hprod : l.reverse.prod = D.σ)
    (hu : ∀ τ ∈ l, ∃! B : D.P.parts, τ.support ⊆ B.1) (B : D.P.parts) :
    (l.reverse.filter (fun τ => τ.support ⊆ B.1)).prod = blockExtend D B := by
  let r := l.reverse
  change (r.filter (fun τ => τ.support ⊆ B.1)).prod = blockExtend D B
  have hur : ∀ τ ∈ r, ∃! B : D.P.parts, τ.support ⊆ B.1 := by
    intro τ hτ
    exact hu τ (by simpa [r] using hτ)
  have hp := wordColour_pairwise_commute D r hur
  have hsplit := prod_filter_split (wordColour D) r B hp
  have hdecomp : (r.filter (fun τ => wordColour D τ = B)).prod *
      (r.filter (fun τ => ¬wordColour D τ = B)).prod = D.σ := by
    rw [hsplit, hprod]
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ B.1
  · rw [blockExtend_apply_of_mem D B x hx]
    have h := congrArg (fun ρ : Perm (Fin n) => ρ x) hdecomp
    rw [mul_apply, filter_not_colour_fixes D r hur B hx] at h
    rw [← h, filter_wordColour_eq_support D r hur B]
  · rw [blockExtend_apply_of_not_mem D B x hx]
    apply list_prod_fixes_of_support_subset D B
    intro τ hτ
    exact (by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hτ).2)
    exact hx

end CycleBlocks


omit [Fintype ι] in
lemma count_map_eq_length_filter {M : Type*} (colour : M → ι) (l : List M) (B : ι) :
    (l.map colour).count B = (l.filter (fun a => colour a = B)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    split_ifs <;> simp_all

def Colouring.ofVector (m : ι → ℕ) {N : ℕ} (v : List.Vector ι N)
    (hv : ∀ B, v.toList.count B = m B) : Colouring m N := by
  refine ⟨v.get, fun B => ?_⟩
  rw [Fintype.card_subtype, Fin.card_filter_univ_eq_vector_get_eq_count, hv B]



end BGW.Combinatorics.MinimalTranspositionFactorizationAux2
