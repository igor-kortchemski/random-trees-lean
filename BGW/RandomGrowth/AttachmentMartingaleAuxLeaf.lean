/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.DecoratedEmbedding
import Mathlib.Algebra.BigOperators.Fin

/-!
# Degrees after adjoining a graph leaf

The degree identities and the corresponding calculation for the two-vertex pattern.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingaleAux

open scoped Classical

/-- Adjoin one fresh leaf at `u` using a mapped graph and one extra edge. -/
def adjoinLeafGraph {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (Option V) :=
  G.map some ⊔ SimpleGraph.edge (some u) none

/-- A graph isomorphism extends to graphs with one newly attached leaf. -/
noncomputable def adjoinLeafGraph_congr {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (u : V) :
    adjoinLeafGraph G u ≃g adjoinLeafGraph H (e u) := by
  let E := Equiv.optionCongr e.toEquiv
  exact
    { __ := E
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;>
          simp [adjoinLeafGraph, E, SimpleGraph.map_adj', SimpleGraph.edge_adj, e.map_rel_iff] }

private theorem degree_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v = ∑ w, if G.Adj v w then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Adjoining a leaf leaves adjacency between old vertices unchanged. -/
theorem adjoinLeaf_adj_some {V : Type*} (G : SimpleGraph V) (u v w : V) :
    (adjoinLeafGraph G u).Adj (some v) (some w) ↔ G.Adj v w := by
  simp [adjoinLeafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj]
  exact fun h => h.ne

/-- The old vertex adjacent to the new leaf is the graft center. -/
theorem adjoinLeaf_adj_none {V : Type*} (G : SimpleGraph V) (u v : V) :
    (adjoinLeafGraph G u).Adj (some v) none ↔ v = u := by
  simp [adjoinLeafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj, eq_comm]

open scoped Classical in
/-- The center's degree increases by one and the other old degrees stay fixed. -/
theorem degree_adjoinLeaf_some {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    (adjoinLeafGraph G u).degree (some v) = G.degree v + if v = u then 1 else 0 := by
  rw [degree_eq_sum, Fintype.sum_option, degree_eq_sum G v]
  simp only [adjoinLeaf_adj_some, adjoinLeaf_adj_none, add_comm]

open scoped Classical in
/-- The new leaf has degree one. -/
theorem degree_adjoinLeaf_none {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    (adjoinLeafGraph G u).degree none = 1 := by
  rw [degree_eq_sum, Fintype.sum_option]
  simp only [SimpleGraph.irrefl, ite_false, zero_add]
  simp_rw [(adjoinLeafGraph G u).adj_comm none, adjoinLeaf_adj_none]
  simp

open scoped BGW.RandomGrowth in
/-- The adjacent label-one pattern is enumerated by ordered adjacent pairs. -/
theorem twoVertex_observable_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    decoratedObservable twoVertex G =
      ∑ u, ∑ v, if G.Adj u v then G.degree u * G.degree v else 0 := by
  classical
  let A := {p : V × V // G.Adj p.1 p.2}
  let pair (p : A) : Fin 2 → V := Fin.cases p.1.1 (fun _ => p.1.2)
  have adj01 : twoVertex.graph.Adj (0 : Fin 2) (1 : Fin 2) := by
    change (SimpleGraph.pathGraph 2).Adj 0 1
    simp [SimpleGraph.pathGraph_adj]
  let e : DecoratedEmbedding twoVertex G ≃ A :=
    { toFun φ := ⟨(φ.1 (0 : Fin 2), φ.1 (1 : Fin 2)), φ.1.map_rel adj01⟩
      invFun p :=
        ⟨{ toFun := pair p
           map_rel' := by
             intro x y h
             change (SimpleGraph.pathGraph 2).Adj x y at h
             fin_cases x <;> fin_cases y
             · exact ((SimpleGraph.pathGraph 2).irrefl h).elim
             · exact p.2
             · exact p.2.symm
             · exact ((SimpleGraph.pathGraph 2).irrefl h).elim },
          by
            intro x y h
            change pair p x = pair p y at h
            fin_cases x <;> fin_cases y
            · rfl
            · exact (p.2.ne h).elim
            · exact (p.2.ne h.symm).elim
            · rfl⟩
      left_inv φ := by
        apply Subtype.ext
        ext u
        change pair _ (u : Fin 2) = φ.1 u
        fin_cases u <;> rfl
      right_inv _ := rfl }
  unfold decoratedObservable
  calc
    _ = ∑ p : A, G.degree p.1.1 * G.degree p.1.2 := by
      apply Fintype.sum_equiv e
      intro φ
      change (∏ u : Fin 2, (G.degree (φ.1 u)).descFactorial 1) =
        G.degree (φ.1 (0 : Fin 2)) * G.degree (φ.1 (1 : Fin 2))
      simp [Fin.prod_univ_two]
    _ = ∑ p : V × V, if G.Adj p.1 p.2 then G.degree p.1 * G.degree p.2 else 0 := by
      change (∑ p : {p : V × V // G.Adj p.1 p.2}, G.degree p.1.1 * G.degree p.1.2) = _
      rw [← Finset.subtype_univ (fun p : V × V => G.Adj p.1 p.2)]
      rw [Finset.sum_subtype_eq_sum_filter (fun p : V × V => G.degree p.1 * G.degree p.2),
        Finset.sum_filter]
    _ = _ := Fintype.sum_prod_type _

open scoped BGW.RandomGrowth in
/-- The singleton of label two counts falling factorials of the target degrees. -/
theorem singletonLabelTwo_observable_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    decoratedObservable singletonLabelTwo G = ∑ v, (G.degree v).descFactorial 2 := by
  classical
  let e : DecoratedEmbedding singletonLabelTwo G ≃ V :=
    { toFun φ := φ.1 (0 : Fin 1)
      invFun v :=
        ⟨{ toFun := fun _ => v
           map_rel' := by
             intro x y h
             have hxy : x = y := @Subsingleton.elim (Fin 1) inferInstance x y
             exact (singletonLabelTwo.graph.irrefl (hxy ▸ h)).elim },
          fun x y _ => @Subsingleton.elim (Fin 1) inferInstance x y⟩
      left_inv φ := by
        apply Subtype.ext
        ext u
        change φ.1 (0 : Fin 1) = φ.1 u
        rw [@Subsingleton.elim (Fin 1) inferInstance 0 u]
      right_inv _ := rfl }
  unfold decoratedObservable
  refine Fintype.sum_equiv e _ _ (fun φ => ?_)
  change (∏ u : Fin 1, (G.degree (φ.1 u)).descFactorial 2) =
    (G.degree (φ.1 (0 : Fin 1))).descFactorial 2
  simp

open scoped BGW.RandomGrowth in
/-- The change in the adjacent-pair observable after adjoining a leaf. -/
theorem twoVertex_adjoinLeaf {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    decoratedObservable twoVertex (adjoinLeafGraph G u) =
      decoratedObservable twoVertex G +
        2 * (G.degree u + 1 + ∑ v, if G.Adj u v then G.degree v else 0) := by
  classical
  let H := adjoinLeafGraph G u
  let d := fun v => G.degree v
  let D := fun v => H.degree v
  let b := fun v => if G.Adj u v then d v else 0
  have hnone : D none = 1 := degree_adjoinLeaf_none G u
  have hs (v : V) : D (some v) = d v + if v = u then 1 else 0 :=
    degree_adjoinLeaf_some G u v
  rw [twoVertex_observable_eq H, twoVertex_observable_eq G]
  change (∑ v : Option V, ∑ w : Option V, if H.Adj v w then D v * D w else 0) =
    (∑ v : V, ∑ w : V, if G.Adj v w then d v * d w else 0) +
      2 * (d u + 1 + ∑ v, b v)
  rw [Fintype.sum_option]
  simp_rw [Fintype.sum_option (α := V)]
  simp only [SimpleGraph.irrefl, ite_false, zero_add, hnone, one_mul, mul_one]
  have hNH (v : V) : H.Adj none (some v) ↔ v = u :=
    (H.adj_comm _ _).trans (adjoinLeaf_adj_none G u v)
  simp_rw [hNH, show ∀ v, H.Adj (some v) none ↔ v = u from adjoinLeaf_adj_none G u,
    show ∀ v w, H.Adj (some v) (some w) ↔ G.Adj v w from adjoinLeaf_adj_some G u]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs u]
  have hprod (v w : V) :
      (if G.Adj v w then D (some v) * D (some w) else 0) =
        (if G.Adj v w then d v * d w else 0) +
          (if v = u then b w else 0) + (if w = u then b v else 0) := by
    by_cases hv : v = u
    · subst v
      by_cases hw : w = u
      · subst w
        simp [b]
      · by_cases ha : G.Adj u w <;> simp [b, hs, hw, ha, Nat.add_mul]
    · by_cases hw : w = u
      · subst w
        by_cases ha : G.Adj u v
        · simp [b, hs, hv, ha, ha.symm, Nat.mul_add]
        · have ha' : ¬ G.Adj v u := fun h => ha (h.symm)
          simp [b, hv, ha, ha']
      · simp [hs, hv, hw]
  simp_rw [hprod, Finset.sum_add_distrib]
  have hv (v : V) :
      (∑ w : V, if v = u then b w else 0) = if v = u then ∑ w, b w else 0 := by
    split <;> simp_all
  simp_rw [hv]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

open scoped BGW.RandomGrowth in
/-- Summing the adjacent-pair observable against the unnormalized degree masses. -/
theorem sum_degree_twoVertex_adjoinLeaf {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ u, (G.degree u : ℝ) * decoratedObservable twoVertex (adjoinLeafGraph G u)) =
      ((decoratedObservable weightOne G : ℝ) + 2) * decoratedObservable twoVertex G +
        2 * decoratedObservable singletonLabelTwo G + 4 * decoratedObservable weightOne G := by
  classical
  let d (u : V) : ℝ := G.degree u
  let b (u v : V) : ℝ := if G.Adj u v then d v else 0
  have hcast (u : V) :
      (decoratedObservable twoVertex (adjoinLeafGraph G u) : ℝ) =
        decoratedObservable twoVertex G + 2 * (d u + 1 + ∑ v, b u v) := by
    rw [twoVertex_adjoinLeaf]
    push_cast
    rfl
  have hsum : (∑ u, d u * ∑ v, b u v) = decoratedObservable twoVertex G := by
    rw [twoVertex_observable_eq G]
    push_cast
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj u v <;> simp [b, d, h]
  have hsq (u : V) : d u * (d u + 1) = (G.degree u).descFactorial 2 + 2 * d u := by
    have heq (k : ℕ) : k * (k + 1) = k.descFactorial 2 + 2 * k := by
      cases k with
      | zero => decide
      | succ k => simp [Nat.descFactorial_succ]; ring
    dsimp only [d]
    exact_mod_cast heq (G.degree u)
  have hd : (∑ u, d u) = decoratedObservable weightOne G := by
    rw [decoratedObservable_weightOne]
    push_cast
    rfl
  calc
    _ = ∑ u, (d u * decoratedObservable twoVertex G +
          2 * ((G.degree u).descFactorial 2 : ℝ) + 4 * d u + 2 * (d u * ∑ v, b u v)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hcast]
      change d u * _ = _
      calc
        _ = d u * decoratedObservable twoVertex G + 2 * (d u * (d u + 1)) +
            2 * (d u * ∑ v, b u v) := by ring
        _ = _ := by rw [hsq]; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, hd]
      rw [← Nat.cast_sum, ← singletonLabelTwo_observable_eq]
      ring

/-- Extend a graph homomorphism across a deleted leaf at its prescribed center. -/
noncomputable def extendLeafHom {W V : Type*} (H : SimpleGraph W)
    (G : SimpleGraph V) (u : V) (w a : W) (hwa : H.Adj w a) (hu : ∀ y, H.Adj w y → y = a)
    (f : H.induce ({w}ᶜ : Set W) →g G) (hf : f ⟨a, hwa.ne.symm⟩ = u) :
    H →g adjoinLeafGraph G u := by
  classical
  let g (x : W) : Option V := if h : x = w then none else some (f ⟨x, h⟩)
  refine ⟨g, ?_⟩
  intro x y hxy
  by_cases hx : x = w
  · subst x
    have hy := hxy.ne.symm
    have hy' : (⟨y, hy⟩ : ({w}ᶜ : Set W)) = ⟨a, hwa.ne.symm⟩ :=
      Subtype.ext (hu y hxy)
    simp only [g, dite_eq_left rfl, dite_eq_right hy, hy']
    rw [SimpleGraph.adj_comm, adjoinLeaf_adj_none]
    exact hf
  · by_cases hy : y = w
    · subst y
      have hx' : (⟨x, hx⟩ : ({w}ᶜ : Set W)) = ⟨a, hwa.ne.symm⟩ :=
        Subtype.ext (hu x hxy.symm)
      simp [g, hx, hx', adjoinLeaf_adj_none, hf]
    · simp only [g, dite_eq_right hx, dite_eq_right hy, adjoinLeaf_adj_some]
      exact f.map_adj (show (H.induce {w}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

/-- The extension takes the deleted vertex to the new leaf. -/
theorem extendLeafHom_apply {W V : Type*} (H : SimpleGraph W)
    (G : SimpleGraph V) (u : V) (w a : W) (hwa : H.Adj w a) (hu : ∀ y, H.Adj w y → y = a)
    (f : H.induce ({w}ᶜ : Set W) →g G) (hf : f ⟨a, hwa.ne.symm⟩ = u) (x : W) :
    extendLeafHom H G u w a hwa hu f hf x =
      if h : x = w then none else some (f ⟨x, h⟩) := by
  classical
  rfl

/-- Extending an injective homomorphism across a leaf preserves injectivity. -/
theorem extendLeafHom_injective {W V : Type*} (H : SimpleGraph W)
    (G : SimpleGraph V) (u : V) (w a : W) (hwa : H.Adj w a) (hu : ∀ y, H.Adj w y → y = a)
    (f : H.induce ({w}ᶜ : Set W) →g G)
    (hc : f ⟨a, hwa.ne.symm⟩ = u) (hf : Function.Injective f) :
    Function.Injective (extendLeafHom H G u w a hwa hu f hc) := by
  classical
  intro x y hxy
  rw [extendLeafHom_apply, extendLeafHom_apply] at hxy
  by_cases hx : x = w <;> by_cases hy : y = w
  · exact hx.trans hy.symm
  · simp [hx, hy] at hxy
  · simp [hx, hy] at hxy
  · have h' : f ⟨x, hx⟩ = f ⟨y, hy⟩ := by simpa [hx, hy] using hxy
    exact congrArg Subtype.val (hf h')

end BGW.RandomGrowth.AttachmentMartingaleAux
