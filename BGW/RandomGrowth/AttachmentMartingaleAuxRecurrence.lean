/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.AttachmentMartingaleAuxLeaf
import BGW.RandomGrowth.AttachmentMartingaleAuxPattern
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Degree-weighted graft recurrence

Split embeddings according to whether they use the new vertex. The new-vertex
fibers are indexed by the degree-one, label-one vertices of the pattern.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingaleAux

open scoped Classical BGW.RandomGrowth

private theorem mul_descFactorial_succ_left (d k : ℕ) :
    d * (d + 1).descFactorial k =
      (d + k) * d.descFactorial k + k * (k - 1) * d.descFactorial (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (d + 1).descFactorial (k + 1) =
        d.descFactorial (k + 1) + (k + 1) * d.descFactorial k := by
      calc
        _ = d.descFactorial k * d + d.descFactorial k := by
          rw [Nat.succ_descFactorial_succ]
          ring
        _ = _ := by rw [Nat.descFactorial_mul_self]; ring
    rw [h, Nat.mul_add, show k + 1 - 1 = k by omega]
    calc
      _ = d * d.descFactorial (k + 1) + (k + 1) * (d.descFactorial k * d) := by ring
      _ = _ := by rw [Nat.descFactorial_mul_self]; ring

private theorem sum_degree_old_embedding {U V : Type*} [Fintype U] [Fintype V]
    (f : U ↪ V) (d : V → ℕ) (k : U → ℕ) :
    (∑ v : V, d v * ∏ u : U, (d (f u) + if f u = v then 1 else 0).descFactorial (k u)) =
      ((∑ v : V, d v) + ∑ u : U, k u) * (∏ u : U, (d (f u)).descFactorial (k u)) +
      ∑ u : U, k u * (k u - 1) *
        ∏ x : U, (d (f x)).descFactorial (if x = u then k x - 1 else k x) := by
  classical
  let b (u : U) := (d (f u)).descFactorial (k u)
  let p (v : V) (u : U) := (d (f u) + if f u = v then 1 else 0).descFactorial (k u)
  let q (u x : U) := (d (f x)).descFactorial (if x = u then k x - 1 else k x)
  let w := ∏ u : U, b u
  let r (u : U) := k u * w + k u * (k u - 1) * ∏ x : U, q u x
  change (∑ v, d v * ∏ u, p v u) = ((∑ v, d v) + ∑ u, k u) * w +
    ∑ u, k u * (k u - 1) * ∏ x, q u x
  have hv (v : V) : d v * (∏ u, p v u) =
      d v * w + ∑ u : U, if f u = v then r u else 0 := by
    by_cases h : ∃ u, f u = v
    · obtain ⟨u, rfl⟩ := h
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u) (fun x _ hxu =>
        ite_eq_right (fun hx => hxu (f.injective hx))), ite_eq_left rfl]
      let z := ∏ x ∈ (Finset.univ : Finset U).erase u, b x
      have hb : w = b u * z := (Finset.mul_prod_erase _ b (Finset.mem_univ u)).symm
      have hp : (∏ x, p (f u) x) = (d (f u) + 1).descFactorial (k u) * z := by
        rw [← Finset.mul_prod_erase _ (p (f u)) (Finset.mem_univ u)]
        have hprod : (∏ x ∈ Finset.univ.erase u, p (f u) x) = z := by
          apply Finset.prod_congr rfl
          intro x hx
          have hne := (Finset.mem_erase.mp hx).1
          simp [p, b, f.injective.ne hne]
        rw [hprod]
        simp [p]
      have hq : (∏ x, q u x) = (d (f u)).descFactorial (k u - 1) * z := by
        rw [← Finset.mul_prod_erase _ (q u) (Finset.mem_univ u)]
        have hprod : (∏ x ∈ Finset.univ.erase u, q u x) = z := by
          apply Finset.prod_congr rfl
          intro x hx
          simp [q, b, (Finset.mem_erase.mp hx).1]
        rw [hprod]
        simp [q]
      rw [hp, ← mul_assoc, mul_descFactorial_succ_left]
      dsimp only [r]
      rw [hb, hq]
      dsimp only [b]
      ring
    · have hne (x : U) : f x ≠ v := fun hx => h ⟨x, hx⟩
      simp [p, b, w, hne]
  simp_rw [hv, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  have hr (u : U) : (∑ v : V, if f u = v then r u else 0) = r u := by
    simp [eq_comm]
  simp_rw [hr]
  dsimp only [r]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_mul, add_assoc]

private theorem sum_degree_graft_lower {V : Type*} [Fintype V]
    (G : SimpleGraph V) (τ : DecoratedTree) :
    (decoratedObservable weightOne G + τ.weight) * decoratedObservable τ G ≤
      ∑ v, G.degree v * decoratedObservable τ (adjoinLeafGraph G v) := by
  classical
  let d (v : V) := G.degree v
  let k (u : Fin τ.vertexCount) := (τ.label u : ℕ)
  let w (f : DecoratedEmbedding τ G) := ∏ u, (d (f.1 u)).descFactorial (k u)
  let w' (v : V) (f : DecoratedEmbedding τ G) :=
    ∏ u, (d (f.1 u) + if f.1 u = v then 1 else 0).descFactorial (k u)
  have hφ (f : DecoratedEmbedding τ G) :
      ((∑ v, d v) + ∑ u, k u) * w f ≤ ∑ v, d v * w' v f := by
    have h := sum_degree_old_embedding ⟨fun u => f.1 u, f.2⟩ d k
    change (∑ v, d v * w' v f) = _ at h
    rw [h]
    exact Nat.le_add_right _ _
  have hle (v : V) : (∑ f, w' v f) ≤ decoratedObservable τ (adjoinLeafGraph G v) := by
    let j : G →g adjoinLeafGraph G v :=
      ⟨some, fun {_ _} h => (adjoinLeaf_adj_some _ _ _ _).mpr h⟩
    let e : DecoratedEmbedding τ G ↪ DecoratedEmbedding τ (adjoinLeafGraph G v) :=
      ⟨fun f => ⟨j.comp f.1, (Option.some_injective _).comp f.2⟩, by
        intro f f' hf
        apply Subtype.ext
        ext u
        exact Option.some_injective _ (congrArg (fun g : DecoratedEmbedding τ
          (adjoinLeafGraph G v) => g.1 u) hf)⟩
    let b (f : DecoratedEmbedding τ (adjoinLeafGraph G v)) :=
      ∏ u, ((adjoinLeafGraph G v).degree (f.1 u)).descFactorial (k u)
    change (∑ f, w' v f) ≤ ∑ f, b f
    calc
      _ = ∑ f, b (e f) := by
        apply Finset.sum_congr rfl
        intro f _
        apply Finset.prod_congr rfl
        intro u _
        exact congrArg (fun a : ℕ => a.descFactorial (k u))
          (degree_adjoinLeaf_some G v (f.1 u)).symm
      _ ≤ _ := by
        rw [← Finset.sum_map]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [decoratedObservable_weightOne]
  change ((∑ v, d v) + ∑ u, k u) * (∑ f, w f) ≤ _
  calc
    _ = ∑ f, ((∑ v, d v) + ∑ u, k u) * w f := Finset.mul_sum _ _ _
    _ ≤ ∑ f, ∑ v, d v * w' v f := Finset.sum_le_sum (fun f _ => hφ f)
    _ = ∑ v, d v * ∑ f, w' v f := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun v _ => Nat.mul_le_mul_left (d v) (hle v))

/-- The diagonal part of the weighted graft sum gives a lower bound on the next mean. -/
theorem observable_le_next_mean (τ : DecoratedTree) (t : PlaneTree)
    (ht : 2 ≤ t.size) (M : ℝ)
    (hM : M = ((2 * t.size - 2 : ℕ) : ℝ)⁻¹ *
      ∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
        decoratedObservable τ (adjoinLeafGraph t.vertexGraph u)) :
    (1 + (τ.weight : ℝ) / (2 * (t.size : ℝ) - 2)) *
        (decoratedObservable τ t.vertexGraph : ℝ) ≤ M := by
  have h := sum_degree_graft_lower t.vertexGraph τ
  rw [decoratedObservable_weightOne_planeTree] at h
  have hden : (0 : ℝ) < 2 * (t.size : ℝ) - 2 := by
    have ht' : (2 : ℝ) ≤ t.size := by exact_mod_cast ht
    linarith
  have he : (((2 * t.size - 2 : ℕ) : ℝ)) = 2 * (t.size : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hreal := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hreal
  rw [he] at hreal
  rw [hM, he]
  calc
    _ = (2 * (t.size : ℝ) - 2)⁻¹ *
        ((2 * (t.size : ℝ) - 2 + τ.weight) * decoratedObservable τ t.vertexGraph) := by
          generalize 2 * (t.size : ℝ) - 2 = d at hden ⊢
          field_simp [hden.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hden.le)

private noncomputable def leafDeletionEquiv {V : Type*} (G : SimpleGraph V) (u : V)
    (τ : DecoratedTree) (w a : Fin τ.vertexCount) (hwa : τ.graph.Adj w a)
    (hu : ∀ y, τ.graph.Adj w y → y = a) :
    {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none} ≃
      {f : τ.graph.induce ({w}ᶜ : Set (Fin τ.vertexCount)) →g G //
        Function.Injective f ∧ f ⟨a, hwa.ne.symm⟩ = u} := by
  classical
  let restrict (φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none})
      (x : ({w}ᶜ : Set (Fin τ.vertexCount))) : V :=
    (φ.1.1 x).getD u
  have hrestrict (φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none})
      (x : ({w}ᶜ : Set (Fin τ.vertexCount))) :
      some (restrict φ x) = φ.1.1 x := by
    dsimp [restrict]
    cases h : φ.1.1 x with
    | none => exact (x.2 (φ.1.2 (h.trans φ.2.symm))).elim
    | some v => rfl
  let toFun (φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none}) :
      {f : τ.graph.induce ({w}ᶜ : Set (Fin τ.vertexCount)) →g G //
        Function.Injective f ∧ f ⟨a, hwa.ne.symm⟩ = u} :=
    ⟨⟨restrict φ, fun {x y} hxy => (adjoinLeaf_adj_some G u _ _).mp (by
      rw [hrestrict, hrestrict]
      exact φ.1.1.map_adj (show τ.graph.Adj x y from hxy))⟩,
      fun x y h => Subtype.ext (φ.1.2 ((hrestrict φ x).symm.trans
        ((congrArg some h).trans (hrestrict φ y)))),
      (adjoinLeaf_adj_none G u _).mp (by
        change (adjoinLeafGraph G u).Adj (some (restrict φ ⟨a, hwa.ne.symm⟩)) none
        rw [hrestrict]
        simpa only [φ.2] using φ.1.1.map_adj hwa.symm)⟩
  let invFun (f : {f : τ.graph.induce ({w}ᶜ : Set (Fin τ.vertexCount)) →g G //
      Function.Injective f ∧ f ⟨a, hwa.ne.symm⟩ = u}) :
      {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none} := by
    let g := extendLeafHom τ.graph G u w a hwa hu f.1 f.2.2
    exact ⟨⟨g, extendLeafHom_injective τ.graph G u w a hwa hu f.1 f.2.2 f.2.1⟩,
      by simp [g, extendLeafHom_apply]⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro φ
    apply Subtype.ext
    apply Subtype.ext
    apply RelHom.ext
    intro x
    change (invFun (toFun φ)).1.1 x = _
    by_cases hx : x = w
    · subst x
      exact (invFun (toFun φ)).2.trans φ.2.symm
    · change extendLeafHom τ.graph G u w a hwa hu (toFun φ).1 (toFun φ).2.2 x = _
      rw [extendLeafHom_apply, dite_eq_right hx]
      exact hrestrict φ ⟨x, hx⟩
  · intro f
    apply Subtype.ext
    apply RelHom.ext
    intro x
    change (extendLeafHom τ.graph G u w a hwa hu f.1 f.2.2 x).getD u = f.1 x
    rw [extendLeafHom_apply, dite_eq_right (show (x : Fin τ.vertexCount) ≠ w from x.2)]
    rfl

private theorem newLeafEmbedding_weight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (τ : DecoratedTree) (w a : Fin τ.vertexCount)
    (hwa : τ.graph.Adj w a) (hu : ∀ y, τ.graph.Adj w y → y = a) (hw : τ.label w = 1) :
    (∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none},
      ∏ x, ((adjoinLeafGraph G u).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ)) =
      ∑ f : {f : τ.graph.induce ({w}ᶜ : Set (Fin τ.vertexCount)) →g G //
          Function.Injective f ∧ f ⟨a, hwa.ne.symm⟩ = u},
        ∏ x : ({w}ᶜ : Set (Fin τ.vertexCount)),
          (G.degree (f.1 x) + if f.1 x = u then 1 else 0).descFactorial (τ.label x : ℕ) := by
  classical
  let e := leafDeletionEquiv G u τ w a hwa hu
  refine (Fintype.sum_equiv e.symm _ _ (fun f => ?_)).symm
  let φ := e.symm f
  let p (x : Fin τ.vertexCount) :=
    ((adjoinLeafGraph G u).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ)
  change (∏ x : ({w}ᶜ : Set (Fin τ.vertexCount)), _) = ∏ x, p x
  have hfirst : p w = 1 := by
    dsimp only [p]
    rw [φ.2, degree_adjoinLeaf_none, hw]
    rfl
  rw [← Finset.mul_prod_erase _ p (Finset.mem_univ w), hfirst, one_mul,
    Finset.prod_subtype (p := (· ∈ ({w}ᶜ : Set (Fin τ.vertexCount))))
      (Finset.univ.erase w) (by simp) p]
  apply Finset.prod_congr rfl
  intro x _
  have hp : φ.1.1 x = some (f.1 x) := by
    change extendLeafHom τ.graph G u w a hwa hu f.1 f.2.2 x = _
    rw [extendLeafHom_apply, dite_eq_right (show (x : Fin τ.vertexCount) ≠ w from x.2)]
  have hd := (congrArg (fun v : Option V => (adjoinLeafGraph G u).degree v) hp).trans
    (degree_adjoinLeaf_some G u (f.1 x))
  exact congrArg (fun i : ℕ => i.descFactorial (τ.label x : ℕ)) hd.symm

private theorem sum_degree_newLeafEmbedding {V : Type*} [Fintype V]
    (G : SimpleGraph V) (τ : DecoratedTree) (w a : Fin τ.vertexCount)
    (hwa : τ.graph.Adj w a) (hu : ∀ y, τ.graph.Adj w y → y = a) (hw : τ.label w = 1) :
    let A : Set (Fin τ.vertexCount) := {w}ᶜ
    let a' : A := ⟨a, hwa.ne.symm⟩
    (∑ u : V, G.degree u *
      ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none},
        ∏ x, ((adjoinLeafGraph G u).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ)) =
      ∑ f : {f : τ.graph.induce A →g G // Function.Injective f},
        G.degree (f.1 a') * ∏ x : A,
          (G.degree (f.1 x) + if x = a' then 1 else 0).descFactorial (τ.label x : ℕ) := by
  classical
  dsimp only
  simp_rw [newLeafEmbedding_weight G _ τ w a hwa hu hw, Finset.mul_sum]
  let A : Set (Fin τ.vertexCount) := {w}ᶜ
  let a' : A := ⟨a, hwa.ne.symm⟩
  let E (u : V) := {f : τ.graph.induce A →g G // Function.Injective f ∧ f a' = u}
  let e : (Σ u, E u) ≃ {f : τ.graph.induce A →g G // Function.Injective f} :=
    { toFun p := ⟨p.2.1, p.2.2.1⟩
      invFun f := ⟨f.1 a', f.1, f.2, rfl⟩
      left_inv := by
        rintro ⟨u, f, hi, hc⟩
        subst u
        rfl
      right_inv _ := rfl }
  let b (u : V) (f : E u) := G.degree u * ∏ x : A,
    (G.degree (f.1 x) + if f.1 x = u then 1 else 0).descFactorial (τ.label x : ℕ)
  change (∑ u, ∑ f, b u f) = _
  calc
    _ = ∑ p : (Σ u, E u), b p.1 p.2 :=
      (Fintype.sum_sigma' b).symm
    _ = _ := by
      refine Fintype.sum_equiv e _ _ (fun p => ?_)
      rcases p with ⟨u, f, hf, rfl⟩
      dsimp only [b, e]
      congr 1
      apply Finset.prod_congr rfl
      intro x _
      simp only [hf.eq_iff]
      rfl

private theorem use_new_leaf_has_unique_neighbor {V : Type*} (G : SimpleGraph V) (u : V)
    (τ : DecoratedTree) (ht : 1 < τ.vertexCount)
    (φ : DecoratedEmbedding τ (adjoinLeafGraph G u)) (w : Fin τ.vertexCount)
    (hw : φ.1 w = none) : ∃! a, τ.graph.Adj w a := by
  classical
  have : Nontrivial (Fin τ.vertexCount) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simpa using ht)
  obtain ⟨a, ha⟩ := (τ.graph.degree_pos_iff_exists_adj w).mp
    (τ.isTree.connected.preconnected.degree_pos_of_nontrivial w)
  have hcenter (x) (hx : τ.graph.Adj w x) : φ.1 x = some u := by
    have hadj := φ.1.map_adj hx.symm
    have hn : φ.1 x ≠ none := fun h => hx.ne (φ.2 (hw.trans h.symm))
    rw [hw] at hadj
    cases hφ : φ.1 x with
    | none => exact (hn hφ).elim
    | some v =>
      rw [hφ, adjoinLeaf_adj_none] at hadj
      exact congrArg some hadj
  exact ⟨a, ha, fun y hy => φ.2 ((hcenter y hy).trans (hcenter a ha).symm)⟩

private theorem deleted_isTree (τ : DecoratedTree) (w a : Fin τ.vertexCount)
    (hwa : τ.graph.Adj w a) (hu : ∀ y, τ.graph.Adj w y → y = a) :
    (τ.graph.induce ({w}ᶜ : Set (Fin τ.vertexCount))).IsTree :=
  ⟨τ.isTree.connected.induce_compl_singleton_of_degree_eq_one
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨a, hwa, hu⟩),
    τ.isTree.isAcyclic.induce _⟩

private noncomputable def fixedLeafCoefficients (τ : DecoratedTree) (w a : Fin τ.vertexCount)
    (hwa : τ.graph.Adj w a) (hu : ∀ y, τ.graph.Adj w y → y = a) : DecoratedTree →₀ ℝ :=
  let A : Set (Fin τ.vertexCount) := {w}ᶜ
  AttachmentMartingale.coefficients (AttachmentMartingale.pattern (τ.graph.induce A) (deleted_isTree τ w a hwa hu)
    (fun x => τ.label x) ⟨a, hwa.ne.symm⟩) (τ.label a)

private theorem cast_degree_newLeafEmbedding {V : Type*} [Fintype V]
    (G : SimpleGraph V) (τ : DecoratedTree) (w : Fin τ.vertexCount) :
    ((∑ u : V, G.degree u *
      ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none},
        ∏ x, ((adjoinLeafGraph G u).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ) : ℕ) : ℝ) =
    ∑ u : V, (G.degree u : ℝ) *
      ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none},
        ∏ x, (((adjoinLeafGraph G u).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ) : ℝ) := by
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]

private theorem sum_degree_fixed_leaf {V : Type*} [Fintype V] (G : SimpleGraph V)
    (τ : DecoratedTree) (w a : Fin τ.vertexCount) (hwa : τ.graph.Adj w a)
    (hu : ∀ y, τ.graph.Adj w y → y = a) (hw : τ.label w = 1) :
    let c := fixedLeafCoefficients τ w a hwa hu
    ((∑ u : V, G.degree u *
      ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none},
        ∏ x, ((adjoinLeafGraph G u).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ) : ℕ) : ℝ) =
      ∑ σ ∈ c.support, c σ * (decoratedObservable σ G : ℝ) := by
  have h := (sum_degree_newLeafEmbedding G τ w a hwa hu hw).trans
    (AttachmentMartingale.deleted_embedding_sum_eq_restrictedWeight G τ w a hwa)
  exact (congrArg (Nat.cast : ℕ → ℝ) h).trans
    (AttachmentMartingale.sum_restricted_embeddings _ (deleted_isTree τ w a hwa hu)
      (fun x => τ.label x) ⟨a, hwa.ne.symm⟩ G)


private theorem sum_subtype_eq_sum_ite {E R : Type*} [Fintype E] [AddCommMonoid R]
    (p : E → Prop) [DecidablePred p] [Fintype (Subtype p)] (f : E → R) :
    (∑ x : Subtype p, f x) = ∑ x, if p x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) f).symm

private theorem sum_new_vertex_fibers {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (τ : DecoratedTree)
    (b : DecoratedEmbedding τ (adjoinLeafGraph G u) → ℝ) :
    (∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // ∃ w, φ.1 w = none}, b φ) =
      ∑ w : Fin τ.vertexCount,
        ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none}, b φ := by
  simp_rw [sum_subtype_eq_sum_ite _ b]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  by_cases h : ∃ w, φ.1 w = none
  · obtain ⟨w, hw⟩ := h
    rw [ite_eq_left ⟨w, hw⟩, Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
    · exact (ite_eq_left hw).symm
    · intro x _ hx
      exact ite_eq_right (fun he => hx (φ.2 (he.trans hw.symm)))
  · simp only [ite_eq_right h, ite_eq_right (fun hx => h ⟨_, hx⟩), Finset.sum_const_zero]

/-- A vertex that can be sent to the newly attached leaf. -/
def IsLabelOneLeaf (τ : DecoratedTree) (w : Fin τ.vertexCount) : Prop :=
  τ.label w = 1 ∧ ∃! a, τ.graph.Adj w a

private noncomputable def leafCoefficients (τ : DecoratedTree) (w : Fin τ.vertexCount) :
    DecoratedTree →₀ ℝ :=
  if h : IsLabelOneLeaf τ w then
    let a := h.2.exists.choose
    fixedLeafCoefficients τ w a h.2.exists.choose_spec
      (fun _ hy => h.2.unique hy h.2.exists.choose_spec)
  else 0

private theorem single_nonneg (σ ρ : DecoratedTree) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Finsupp.single σ r ρ := by
  rw [Finsupp.single_apply]
  split
  · exact hr
  · exact le_rfl

private theorem leafCoefficients_nonneg (τ : DecoratedTree) (w : Fin τ.vertexCount)
    (σ : DecoratedTree) : 0 ≤ leafCoefficients τ w σ := by
  unfold leafCoefficients
  split
  · simp only [fixedLeafCoefficients, AttachmentMartingale.coefficients, Finsupp.add_apply]
    apply add_nonneg
      (add_nonneg (single_nonneg _ _ zero_le_one) (single_nonneg _ _ (by positivity)))
    split
    · exact single_nonneg _ _ (by positivity)
    · exact le_rfl
  · exact le_rfl

private theorem deleted_pattern_lt (τ : DecoratedTree) (w a : Fin τ.vertexCount)
    (hwa : τ.graph.Adj w a) (hu : ∀ y, τ.graph.Adj w y → y = a)
    (hw : τ.label w = 1) (j : ℕ+) (hj : (j : ℕ) ≤ (τ.label a : ℕ) + 1) :
    AttachmentMartingale.pattern (τ.graph.induce ({w}ᶜ : Set (Fin τ.vertexCount)))
      (deleted_isTree τ w a hwa hu) (fun x => τ.label x) ⟨a, hwa.ne.symm⟩ j < τ := by
  let A : Set (Fin τ.vertexCount) := {w}ᶜ
  let a' : A := ⟨a, hwa.ne.symm⟩
  let P := AttachmentMartingale.pattern (τ.graph.induce A) (deleted_isTree τ w a hwa hu)
    (fun x => τ.label x) a' j
  have hcard : P.vertexCount = τ.vertexCount - 1 := by
    change Fintype.card A = _
    calc
      _ = Fintype.card {x : Fin τ.vertexCount // ¬ x = w} := Fintype.card_congr (Equiv.refl _)
      _ = _ := by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hrest : (∑ x : A, (τ.label x : ℕ)) + 1 = τ.weight := by
    rw [← Finset.sum_subtype (p := (· ∈ A)) (Finset.univ.erase w)
      (by simp [A]) (fun x => (τ.label x : ℕ))]
    simpa only [DecoratedTree.weight, hw, PNat.val_ofNat] using
      Finset.sum_erase_add Finset.univ (fun x => (τ.label x : ℕ)) (Finset.mem_univ w)
  have hweight : P.weight + (τ.label a : ℕ) = (∑ x : A, (τ.label x : ℕ)) + (j : ℕ) :=
    AttachmentMartingale.pattern_weight_add _ _ _ _ j
  have hn := w.isLt
  change (P.weight < τ.weight ∧ P.vertexCount ≤ τ.vertexCount) ∨
    (P.weight = τ.weight ∧ P.vertexCount < τ.vertexCount)
  omega

private theorem leafCoefficients_eq_zero (τ : DecoratedTree) (w : Fin τ.vertexCount)
    (σ : DecoratedTree) (hσ : ¬ σ < τ) : leafCoefficients τ w σ = 0 := by
  unfold leafCoefficients
  split
  · rename_i h
    let a := h.2.exists.choose
    have ha : τ.graph.Adj w a := h.2.exists.choose_spec
    have hu (y) (hy : τ.graph.Adj w y) : y = a := h.2.unique hy ha
    let P := AttachmentMartingale.pattern (τ.graph.induce ({w}ᶜ : Set (Fin τ.vertexCount)))
      (deleted_isTree τ w a ha hu) (fun x => τ.label x) ⟨a, ha.ne.symm⟩
    have hz (j : ℕ+) (hj : (j : ℕ) ≤ (τ.label a : ℕ) + 1) (r : ℝ) :
        Finsupp.single (P j) r σ = 0 := by
      apply Finsupp.single_apply_eq_zero.mpr
      intro he
      exact (hσ (he ▸ deleted_pattern_lt τ w a ha hu h.1 j hj)).elim
    change AttachmentMartingale.coefficients P (τ.label a) σ = 0
    simp only [AttachmentMartingale.coefficients, Finsupp.add_apply, hz (τ.label a + 1) (by rfl) (1 : ℝ),
      hz (τ.label a) (Nat.le_succ _) _, add_zero, zero_add]
    split
    · exact hz _ (Nat.sub_le .. |>.trans (Nat.le_succ _)) _
    · rfl
  · rfl

private theorem new_vertex_fiber_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (w : Fin τ.vertexCount) (hw : ¬ IsLabelOneLeaf τ w) :
    (∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) // φ.1 w = none},
      ∏ x, (((adjoinLeafGraph G u).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ) : ℝ)) = 0 := by
  apply Finset.sum_eq_zero
  intro φ _
  by_cases hl : τ.label w = 1
  · have hn : 1 < τ.vertexCount := by
      by_contra! hh
      have hs (x : Fin τ.vertexCount) : x = w := Fin.ext (by have := x.isLt; have := w.isLt; omega)
      have he : τ.weight = (τ.label w : ℕ) := by
        unfold DecoratedTree.weight
        exact Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
          (fun x _ hx => (hx (hs x)).elim)
      rw [hl] at he
      exact (Nat.ne_of_gt hτ) he
    exact (hw ⟨hl, use_new_leaf_has_unique_neighbor G u τ hn φ.1 w φ.2⟩).elim
  · apply Finset.prod_eq_zero (Finset.mem_univ w)
    rw [φ.2, degree_adjoinLeaf_none, Nat.descFactorial_of_lt, Nat.cast_zero]
    have hne : (τ.label w : ℕ) ≠ 1 := fun h => hl (PNat.eq h)
    exact lt_of_le_of_ne (τ.label w).property (Ne.symm hne)

private theorem sum_degree_new_vertex_contribution (τ : DecoratedTree)
    (hτ : 1 < τ.weight) :
    ∃ c : DecoratedTree →₀ ℝ,
      (∀ σ, 0 ≤ c σ) ∧ (∀ σ, c σ ≠ 0 → σ < τ) ∧
      ∀ t : PlaneTree, 2 ≤ t.size →
        (∑ v : t.Vertex, (t.vertexGraph.degree v : ℝ) *
          ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph t.vertexGraph v) //
              ∃ w, φ.1 w = none},
            ∏ x, (((adjoinLeafGraph t.vertexGraph v).degree (φ.1.1 x)).descFactorial
              (τ.label x : ℕ) : ℝ)) =
          ∑ σ ∈ c.support, c σ * (decoratedObservable σ t.vertexGraph : ℝ) := by
  let c := ∑ w : Fin τ.vertexCount, leafCoefficients τ w
  refine ⟨c, ?_, ?_, ?_⟩
  · intro σ
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg (fun w _ => leafCoefficients_nonneg τ w σ)
  · intro σ h
    by_contra hσ
    apply h
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero (fun w _ => leafCoefficients_eq_zero τ w σ hσ)
  · intro t _
    let G := t.vertexGraph
    let L := Finsupp.linearCombination ℝ (fun σ => (decoratedObservable σ G : ℝ))
    let b (v : t.Vertex) (φ : DecoratedEmbedding τ (adjoinLeafGraph G v)) : ℝ :=
      ∏ x, (((adjoinLeafGraph G v).degree (φ.1 x)).descFactorial (τ.label x : ℕ) : ℝ)
    change (∑ v, (G.degree v : ℝ) *
      ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // ∃ w, φ.1 w = none},
        b v φ) = L c
    simp_rw [sum_new_vertex_fibers G _ τ (b _), Finset.mul_sum]
    rw [Finset.sum_comm, map_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [← Finset.mul_sum]
    unfold leafCoefficients
    by_cases hw : IsLabelOneLeaf τ w
    · rw [dite_eq_left hw]
      let a := hw.2.exists.choose
      have ha : τ.graph.Adj w a := hw.2.exists.choose_spec
      exact (cast_degree_newLeafEmbedding G τ w).symm.trans
        (sum_degree_fixed_leaf G τ w a ha (fun _ hy => hw.2.unique hy ha) hw.1)
    · rw [dite_eq_right hw, map_zero]
      apply Finset.sum_eq_zero
      intro v _
      exact mul_eq_zero_of_right _ (new_vertex_fiber_zero G v τ hτ w hw)

private noncomputable def oldEmbeddingEquiv {V : Type*} (G : SimpleGraph V) (v : V)
    (τ : DecoratedTree) :
    DecoratedEmbedding τ G ≃
      {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // ¬ ∃ w, φ.1 w = none} := by
  let j : G →g adjoinLeafGraph G v :=
    ⟨some, fun {_ _} h => (adjoinLeaf_adj_some G v _ _).mpr h⟩
  let put (f : DecoratedEmbedding τ G) :
      {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // ¬ ∃ w, φ.1 w = none} :=
    ⟨⟨j.comp f.1, (Option.some_injective _).comp f.2⟩, by
      rintro ⟨x, hx⟩
      change some (f.1 x) = none at hx
      exact Option.some_ne_none _ hx⟩
  let get (φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // ¬ ∃ w, φ.1 w = none})
      (x : Fin τ.vertexCount) : V := (φ.1.1 x).getD v
  have hs (φ) (x) : some (get φ x) = φ.1.1 x := by
    dsimp only [get]
    cases he : φ.1.1 x with
    | none => exact (φ.2 ⟨x, he⟩).elim
    | some a => rfl
  refine ⟨put, fun φ => ⟨⟨get φ, fun {x y} h => (adjoinLeaf_adj_some G v _ _).mp ?_⟩,
    fun x y h => φ.1.2 ((hs φ x).symm.trans ((congrArg some h).trans (hs φ y)))⟩, ?_, ?_⟩
  · rw [hs, hs]
    exact φ.1.1.map_adj h
  · intro f
    apply Subtype.ext
    apply RelHom.ext
    intro x
    rfl
  · intro φ
    apply Subtype.ext
    apply Subtype.ext
    apply RelHom.ext
    exact hs φ

private theorem sum_old_vertex_fiber {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (τ : DecoratedTree) :
    (∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // ¬ ∃ w, φ.1 w = none},
      ∏ x, (((adjoinLeafGraph G v).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ) : ℝ)) =
    ∑ f : DecoratedEmbedding τ G,
      ∏ x, ((G.degree (f.1 x) + if f.1 x = v then 1 else 0).descFactorial (τ.label x : ℕ) : ℝ) := by
  symm
  refine Fintype.sum_equiv (oldEmbeddingEquiv G v τ) _ _ (fun f => ?_)
  refine Finset.prod_congr rfl (fun x _ => ?_)
  change _ = (((adjoinLeafGraph G v).degree (some (f.1 x))).descFactorial (τ.label x : ℕ) : ℝ)
  exact congrArg (fun d : ℕ => (d.descFactorial (τ.label x : ℕ) : ℝ))
    (degree_adjoinLeaf_some G v (f.1 x)).symm

/-- Split a grafted observable into the bumped old embeddings and the fibers at new leaves. -/
theorem decorated_adjoinLeaf_eq_old_add_fibers {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (τ : DecoratedTree) :
    (decoratedObservable τ (adjoinLeafGraph G v) : ℝ) =
      (∑ f : DecoratedEmbedding τ G,
        ∏ x, ((G.degree (f.val x) + if f.val x = v then 1 else 0).descFactorial
          (τ.label x : ℕ) : ℝ)) +
      ∑ w : Fin τ.vertexCount,
        ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // φ.val w = none},
          ∏ x, (((adjoinLeafGraph G v).degree (φ.val.val x)).descFactorial
            (τ.label x : ℕ) : ℝ) := by
  let E := DecoratedEmbedding τ (adjoinLeafGraph G v)
  let p (φ : E) : Prop := ∃ x, φ.val x = none
  let b (φ : E) : ℝ :=
    ∏ x, (((adjoinLeafGraph G v).degree (φ.val x)).descFactorial (τ.label x : ℕ) : ℝ)
  have hsplit : (decoratedObservable τ (adjoinLeafGraph G v) : ℝ) =
      (∑ φ : {φ : E // ¬ p φ}, b φ) + ∑ φ : {φ : E // p φ}, b φ := by
    unfold decoratedObservable
    simp only [Nat.cast_sum, Nat.cast_prod]
    rw [sum_subtype_eq_sum_ite (fun φ : E => ¬ p φ) b,
      sum_subtype_eq_sum_ite p b, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro φ _
    by_cases hφ : p φ <;> simp [hφ, b]
  rw [hsplit, sum_old_vertex_fiber G v τ, sum_new_vertex_fibers G v τ b]

/-- The contribution when the new vertex is the image of a given vertex.
An eligible leaf leaves a rooted embedding of the deleted tree. -/
theorem graft_fiber_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (w : Fin τ.vertexCount) :
    (∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // φ.val w = none},
      ∏ x, (((adjoinLeafGraph G v).degree (φ.val.val x)).descFactorial (τ.label x : ℕ) : ℝ)) =
      if h : IsLabelOneLeaf τ w then
        let a := h.2.exists.choose
        let A : Set (Fin τ.vertexCount) := {w}ᶜ
        ∑ f : {f : τ.graph.induce A →g G //
            Function.Injective f ∧ f ⟨a, h.2.exists.choose_spec.ne.symm⟩ = v},
          ∏ x : A, ((G.degree (f.val x) + if f.val x = v then 1 else 0).descFactorial
            (τ.label x : ℕ) : ℝ)
      else 0 := by
  by_cases h : IsLabelOneLeaf τ w
  · rw [dite_eq_left h]
    have he := congrArg (Nat.cast : ℕ → ℝ)
      (newLeafEmbedding_weight G v τ w h.2.exists.choose h.2.exists.choose_spec
        (fun _ hx => h.2.unique hx h.2.exists.choose_spec) h.1)
    simpa only [Nat.cast_sum, Nat.cast_prod] using he
  · rw [dite_eq_right h]
    exact new_vertex_fiber_zero G v τ hτ w h

private def relabel (τ : DecoratedTree) (w : Fin τ.vertexCount) (j : ℕ+) : DecoratedTree :=
  { τ with label := fun x => if x = w then j else τ.label x }

private theorem relabel_label (τ : DecoratedTree) (w : Fin τ.vertexCount) (j : ℕ+)
    (x : Fin τ.vertexCount) :
    (relabel τ w j).label x = (if x = w then j else τ.label x) := rfl

private theorem relabel_weight (τ : DecoratedTree) (w : Fin τ.vertexCount) (j : ℕ+) :
    (relabel τ w j).weight + (τ.label w : ℕ) = τ.weight + (j : ℕ) := by
  let k (x : Fin τ.vertexCount) := ((relabel τ w j).label x : ℕ)
  let l (x : Fin τ.vertexCount) := (τ.label x : ℕ)
  change (∑ x, k x) + l w = (∑ x, l x) + (j : ℕ)
  rw [← Finset.sum_erase_add _ k (Finset.mem_univ w),
    ← Finset.sum_erase_add _ l (Finset.mem_univ w)]
  have hrest : ∑ x ∈ Finset.univ.erase w, k x = ∑ x ∈ Finset.univ.erase w, l x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [k, l, relabel, ite_eq_right (Finset.mem_erase.mp hx).1]
  have hk : k w = (j : ℕ) := by
    change ((if w = w then j else τ.label w : ℕ+) : ℕ) = _
    rw [ite_eq_left rfl]
  rw [hrest, hk]
  ac_rfl

private noncomputable def oldCoefficients (τ : DecoratedTree) (w : Fin τ.vertexCount) :
    DecoratedTree →₀ ℝ :=
  let k := (τ.label w : ℕ)
  if h : 1 < k then Finsupp.single (relabel τ w ⟨k - 1, by omega⟩) ((k * (k - 1) : ℕ) : ℝ)
  else 0

private theorem oldCoefficients_nonneg (τ : DecoratedTree) (w : Fin τ.vertexCount)
    (σ : DecoratedTree) : 0 ≤ oldCoefficients τ w σ := by
  dsimp only [oldCoefficients]
  split
  · exact single_nonneg _ _ (Nat.cast_nonneg _)
  · exact le_rfl

private theorem oldCoefficients_eq_zero (τ : DecoratedTree) (w : Fin τ.vertexCount)
    (σ : DecoratedTree) (hσ : ¬ σ < τ) : oldCoefficients τ w σ = 0 := by
  dsimp only [oldCoefficients]
  split
  · rename_i hw
    apply Finsupp.single_apply_eq_zero.mpr
    intro he
    apply (hσ (he ▸ ?_)).elim
    let j : ℕ+ := ⟨(τ.label w : ℕ) - 1, by omega⟩
    have h := relabel_weight τ w j
    change (relabel τ w j).weight + (τ.label w : ℕ) = τ.weight + ((τ.label w : ℕ) - 1) at h
    have hsub := Nat.sub_add_cancel (show 1 ≤ (τ.label w : ℕ) from (τ.label w).property)
    have hw' : (relabel τ w j).weight < τ.weight := by omega
    exact (show relabel τ w j < τ from Or.inl ⟨hw', le_rfl⟩)
  · rfl

private theorem relabel_lower_label (τ : DecoratedTree) (w x : Fin τ.vertexCount)
    (hk : 1 < (τ.label w : ℕ)) :
    ((relabel τ w ⟨(τ.label w : ℕ) - 1, by omega⟩).label x : ℕ) =
      @ite ℕ (x = w) (Classical.propDecidable _) ((τ.label x : ℕ) - 1) (τ.label x : ℕ) := by
  let j : ℕ+ := ⟨(τ.label w : ℕ) - 1, by omega⟩
  have h := congrArg (fun l : ℕ+ => (l : ℕ)) (relabel_label τ w j x)
  refine h.trans ?_
  by_cases hx : x = w
  · subst x
    simp only [ite_true]
    rfl
  · rw [ite_eq_right hx, ite_eq_right hx]

private theorem evaluate_oldCoefficients {V : Type*} [Fintype V] (G : SimpleGraph V)
    (τ : DecoratedTree) (w : Fin τ.vertexCount) :
    let k := (τ.label w : ℕ)
    let L := Finsupp.linearCombination ℝ (fun σ => (decoratedObservable σ G : ℝ))
    L (oldCoefficients τ w) =
      ((k * (k - 1) : ℕ) : ℝ) * ∑ f : DecoratedEmbedding τ G,
        ∏ x, ((G.degree (f.1 x)).descFactorial
          (@ite ℕ (x = w) (Classical.propDecidable _) ((τ.label x : ℕ) - 1) (τ.label x : ℕ)) :
          ℝ) := by
  intro k L
  by_cases hk : 1 < k
  · rw [oldCoefficients, dite_eq_left (show 1 < (τ.label w : ℕ) from hk)]
    simp only [L, Finsupp.linearCombination_single, smul_eq_mul]
    congr 1
    unfold decoratedObservable
    push_cast
    apply Finset.sum_congr
    · exact congrArg (fun k => @Finset.univ _ k) (Subsingleton.elim _ _)
    intro f _
    apply Finset.prod_congr rfl
    intro x _
    exact congrArg (fun d : ℕ => ((G.degree (f.1 x)).descFactorial d : ℝ))
      (relabel_lower_label τ w x (show 1 < (τ.label w : ℕ) from hk))
  · have he : k - 1 = 0 := by omega
    simp only [oldCoefficients, dite_eq_right (show ¬ 1 < (τ.label w : ℕ) from hk), map_zero,
      he, Nat.mul_zero, Nat.cast_zero, zero_mul]

private theorem sum_degree_old_vertex_contribution {V : Type*} [Fintype V]
    (G : SimpleGraph V) (τ : DecoratedTree) :
    let c := ∑ w : Fin τ.vertexCount, oldCoefficients τ w
    (∑ v : V, (G.degree v : ℝ) *
      ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // ¬ ∃ w, φ.1 w = none},
        ∏ x, (((adjoinLeafGraph G v).degree (φ.1.1 x)).descFactorial (τ.label x : ℕ) : ℝ)) =
      ((decoratedObservable weightOne G : ℝ) + τ.weight) * decoratedObservable τ G +
        ∑ σ ∈ c.support, c σ * (decoratedObservable σ G : ℝ) := by
  intro c
  let d (v : V) := G.degree v
  let k (w : Fin τ.vertexCount) := (τ.label w : ℕ)
  let p (v : V) (f : DecoratedEmbedding τ G) : ℝ :=
    ∏ x, ((d (f.1 x) + if f.1 x = v then 1 else 0).descFactorial (k x) : ℝ)
  let b (f : DecoratedEmbedding τ G) : ℝ := ∏ x, ((d (f.1 x)).descFactorial (k x) : ℝ)
  let q (w) (f : DecoratedEmbedding τ G) : ℝ := ∏ x, ((d (f.1 x)).descFactorial
    (@ite ℕ (x = w) (Classical.propDecidable _) (k x - 1) (k x)) : ℝ)
  let r (w) : ℝ := ((k w * (k w - 1) : ℕ) : ℝ)
  let D : ℝ := (decoratedObservable weightOne G : ℝ) + τ.weight
  let L := Finsupp.linearCombination ℝ (fun σ => (decoratedObservable σ G : ℝ))
  have h (f : DecoratedEmbedding τ G) :
      (∑ v, (d v : ℝ) * p v f) = D * b f + ∑ w, r w * q w f := by
    have hn := sum_degree_old_embedding ⟨fun u => f.1 u, f.2⟩ d k
    have hr := congrArg (Nat.cast : ℕ → ℝ) hn
    simpa only [p, b, q, r, D, d, k, Function.Embedding.coeFn_mk,
      decoratedObservable_weightOne, DecoratedTree.weight,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod] using hr
  have hbase : (∑ f, b f) = (decoratedObservable τ G : ℝ) := by
    unfold decoratedObservable
    simp only [Nat.cast_sum, Nat.cast_prod, b, d, k]
  change _ = D * (decoratedObservable τ G : ℝ) + L c
  calc
    _ = ∑ v, (d v : ℝ) * ∑ f, p v f := by
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg ((d v : ℝ) * ·) (sum_old_vertex_fiber G v τ)
    _ = ∑ f, ∑ v, (d v : ℝ) * p v f := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ f, (D * b f + ∑ w, r w * q w f) := Finset.sum_congr rfl (fun f _ => h f)
    _ = D * (decoratedObservable τ G : ℝ) + ∑ w, r w * ∑ f, q w f := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbase,
        Finset.sum_comm (s := (Finset.univ : Finset (DecoratedEmbedding τ G)))]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [map_sum]
      congr 1
      exact Finset.sum_congr rfl (fun w _ => (evaluate_oldCoefficients G τ w).symm)

/-- The degree-weighted graft sum has the diagonal term and a lower triangular forcing. -/
theorem sum_degree_decorated_adjoinLeaf :
    ∃ c : DecoratedTree → DecoratedTree →₀ ℝ,
      (∀ τ σ, 0 ≤ c τ σ) ∧
      (∀ τ σ, c τ σ ≠ 0 → σ < τ) ∧
      ∀ (τ : DecoratedTree), 1 < τ.weight →
        ∀ (t : PlaneTree), 2 ≤ t.size →
          (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
            decoratedObservable τ (adjoinLeafGraph t.vertexGraph u)) =
          ((decoratedObservable weightOne t.vertexGraph : ℝ) + τ.weight) *
            decoratedObservable τ t.vertexGraph +
          ∑ σ ∈ (c τ).support, c τ σ * decoratedObservable σ t.vertexGraph := by
  have h (τ : DecoratedTree) : ∃ c : DecoratedTree →₀ ℝ,
      (∀ σ, 0 ≤ c σ) ∧ (∀ σ, c σ ≠ 0 → σ < τ) ∧
      (1 < τ.weight → ∀ (t : PlaneTree), 2 ≤ t.size →
        (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          decoratedObservable τ (adjoinLeafGraph t.vertexGraph u)) =
        ((decoratedObservable weightOne t.vertexGraph : ℝ) + τ.weight) *
          decoratedObservable τ t.vertexGraph +
        ∑ σ ∈ c.support, c σ * decoratedObservable σ t.vertexGraph) := by
    by_cases hτ : 1 < τ.weight
    · obtain ⟨fresh, hn, ht, hf⟩ := sum_degree_new_vertex_contribution τ hτ
      let old := ∑ w : Fin τ.vertexCount, oldCoefficients τ w
      refine ⟨old + fresh, ?_, ?_, ?_⟩
      · intro σ
        rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
        exact add_nonneg (Finset.sum_nonneg (fun w _ => oldCoefficients_nonneg τ w σ)) (hn σ)
      · intro σ hσ
        by_contra hlt
        apply hσ
        rw [Finsupp.add_apply, Finsupp.finsetSum_apply,
          Finset.sum_eq_zero (fun w _ => oldCoefficients_eq_zero τ w σ hlt),
          zero_add]
        by_contra hz
        exact hlt (ht σ hz)
      · intro _ t ht'
        let G := t.vertexGraph
        let L := Finsupp.linearCombination ℝ (fun σ => (decoratedObservable σ G : ℝ))
        let b (u : t.Vertex) (φ : DecoratedEmbedding τ (adjoinLeafGraph G u)) : ℝ :=
          ∏ x, (((adjoinLeafGraph G u).degree (φ.1 x)).descFactorial (τ.label x : ℕ) : ℝ)
        have hsplit (u : t.Vertex) :
            (decoratedObservable τ (adjoinLeafGraph G u) : ℝ) =
              (∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) //
                ¬ ∃ w, φ.1 w = none}, b u φ) +
              ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G u) //
                ∃ w, φ.1 w = none}, b u φ := by
          unfold decoratedObservable
          simp only [Nat.cast_sum, Nat.cast_prod]
          let E := DecoratedEmbedding τ (adjoinLeafGraph G u)
          let p (φ : E) := ∃ w, φ.1 w = none
          rw [sum_subtype_eq_sum_ite (fun φ : E => ¬ p φ) (b u),
            sum_subtype_eq_sum_ite p (b u), ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro φ _
          by_cases hφ : p φ <;> simp [hφ, b]
        change (∑ u : t.Vertex, (G.degree u : ℝ) *
          decoratedObservable τ (adjoinLeafGraph G u)) =
          ((decoratedObservable weightOne G : ℝ) + τ.weight) * decoratedObservable τ G +
            L (old + fresh)
        simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
        rw [sum_degree_old_vertex_contribution G τ, hf t ht', map_add]
        exact add_assoc _ _ _
    · exact ⟨0, fun _ => le_rfl, fun _ hz => (hz rfl).elim, fun h => (hτ h).elim⟩
  choose c hn hlt he using h
  exact ⟨c, hn, hlt, fun τ => (he τ)⟩

/-- Dividing the degree-weighted recurrence by total degree gives the one-step mean. -/
theorem graft_mean_from_weighted_sum (τ : DecoratedTree) (t : PlaneTree) (m : ℕ)
    (hm : t.size = m) (hm₂ : 2 ≤ m) (r : ℝ)
    (h : (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
      decoratedObservable τ (adjoinLeafGraph t.vertexGraph u)) =
      ((decoratedObservable weightOne t.vertexGraph : ℝ) + τ.weight) *
        decoratedObservable τ t.vertexGraph + r) :
    ((2 * t.size - 2 : ℕ) : ℝ)⁻¹ *
        (∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          decoratedObservable τ (adjoinLeafGraph t.vertexGraph u)) =
      (1 + (τ.weight : ℝ) / (2 * (m : ℝ) - 2)) * decoratedObservable τ t.vertexGraph +
        (2 * (m : ℝ) - 2)⁻¹ * r := by
  have hc : (2 * t.size - 2 : ℕ) = 2 * m - 2 := by rw [hm]
  have hcast : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hpos : (0 : ℝ) < 2 * (m : ℝ) - 2 := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm₂
    linarith
  rw [h, decoratedObservable_weightOne_planeTree, hc, hcast]
  generalize 2 * (m : ℝ) - 2 = d at hpos ⊢
  field_simp [hpos.ne']

end BGW.RandomGrowth.AttachmentMartingaleAux
