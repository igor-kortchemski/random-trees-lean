/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.VertexGraphTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import BGW.RandomGrowth.DecoratedEmbeddingAux

/-!
# Decorated embeddings

A decorated tree is a finite unrooted tree with a positive natural label at every vertex.
Embeddings are injective graph homomorphisms. The observable is the sum, over embeddings, of
products of descending factorials of degrees. The strict order first compares total weight and
then vertex count, with the vertex-count restriction when the weight decreases.
-/

@[expose] public section

namespace BGW.RandomGrowth

open scoped BigOperators

/-- A finite unrooted tree with a strictly positive natural weight at every vertex. -/
structure DecoratedTree where
  /-- The number of vertices. -/
  vertexCount : ℕ
  /-- The tree graph on the vertices `Fin vertexCount`. -/
  graph : SimpleGraph (Fin vertexCount)
  isTree : graph.IsTree
  /-- The positive label of each vertex. -/
  label : Fin vertexCount → ℕ+

/-- The sum of the positive vertex labels of a decorated tree. -/
def DecoratedTree.weight (τ : DecoratedTree) : ℕ :=
  ∑ u, (τ.label u : ℕ)

/-- The paper's strict clauses and their reflexive closure form one partial order. -/
instance decoratedTreePartialOrder : PartialOrder DecoratedTree where
  le τ σ := τ = σ ∨
    ((τ.weight < σ.weight ∧ τ.vertexCount ≤ σ.vertexCount) ∨
      (τ.weight = σ.weight ∧ τ.vertexCount < σ.vertexCount))
  lt τ σ := (τ.weight < σ.weight ∧ τ.vertexCount ≤ σ.vertexCount) ∨
    (τ.weight = σ.weight ∧ τ.vertexCount < σ.vertexCount)
  le_refl τ := Or.inl rfl
  le_trans τ σ ρ hτσ hσρ := by
    rcases hτσ with rfl | hτσ
    · exact hσρ
    rcases hσρ with rfl | hσρ
    · exact Or.inr hτσ
    refine Or.inr ?_
    rcases hτσ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases hσρ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> omega
  le_antisymm τ σ hτσ hστ := by
    rcases hτσ with rfl | hτσ
    · rfl
    rcases hστ with rfl | hστ
    · rfl
    rcases hτσ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases hστ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> omega
  lt_iff_le_not_ge τ σ := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      intro h'
      rcases h' with rfl | h'
      · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
      · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> omega
    · rintro ⟨h, h'⟩
      rcases h with rfl | h
      · exact (h' (Or.inl rfl)).elim
      · exact h

/-- An injective graph homomorphism from the pattern to the target graph. -/
def DecoratedEmbedding (τ : DecoratedTree) {V : Type*} (G : SimpleGraph V) : Type _ :=
  {f : τ.graph →g G // Function.Injective f}

open scoped Classical in
/-- There are finitely many injective homomorphisms into a finite target graph. -/
noncomputable scoped instance decoratedEmbeddingFintype (τ : DecoratedTree) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype (DecoratedEmbedding τ G) :=
  Fintype.ofInjective (fun φ => φ.1) (fun _ _ h => Subtype.ext h)

open scoped BGW.RandomGrowth

open scoped Classical in
/-- The falling-factorial embedding observable `D_τ(G)`, as a natural number.
The sum is zero when no embedding exists. A factor is zero when a positive label exceeds
its image degree, including at a degree-zero vertex. Both `observableProcess` and
`seededObservable` cast it to `ℝ`. -/
noncomputable def decoratedObservable (τ : DecoratedTree) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  ∑ φ : DecoratedEmbedding τ G, ∏ u : Fin τ.vertexCount,
    (G.degree (φ.1 u)).descFactorial (τ.label u : ℕ)

private def embeddingCongr (τ : DecoratedTree) {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) :
    DecoratedEmbedding τ G ≃ DecoratedEmbedding τ H where
  toFun φ := ⟨e.toHom.comp φ.1, e.injective.comp φ.2⟩
  invFun φ := ⟨e.symm.toHom.comp φ.1, e.symm.injective.comp φ.2⟩
  left_inv φ := by
    apply Subtype.ext
    ext u
    simp
  right_inv φ := by
    apply Subtype.ext
    ext u
    simp

open scoped Classical in
/-- Target graph isomorphism preserves the observable, by postcomposition and degree
preservation. -/
theorem decoratedObservable_congr (τ : DecoratedTree) {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) :
    decoratedObservable τ G = decoratedObservable τ H := by
  unfold decoratedObservable
  refine Fintype.sum_equiv (embeddingCongr τ G H e) _ _ (fun φ => ?_)
  apply Finset.prod_congr rfl
  intro u _
  exact congrArg (fun d : ℕ => d.descFactorial (τ.label u : ℕ))
    (DecoratedEmbeddingAux.degree_iso G H e (φ.1 u)).symm

/-- The singleton decorated tree whose only label is one. -/
def weightOne : DecoratedTree where
  vertexCount := 1
  graph := SimpleGraph.pathGraph 1
  isTree := SimpleGraph.isTree_pathGraph_add_one 0
  label _ := 1

/-- Every decorated tree of weight one equals `weightOne`, so none is strictly below it. -/
theorem not_lt_weightOne (σ : DecoratedTree) : ¬ σ < weightOne := by
  intro h
  have hn : Nonempty (Fin σ.vertexCount) := σ.isTree.connected.nonempty
  have hv : 0 < σ.vertexCount := by simpa using Fintype.card_pos_iff.mpr hn
  have hw : 0 < σ.weight := by
    unfold DecoratedTree.weight
    exact Finset.sum_pos (fun u _ => (σ.label u).property) Finset.univ_nonempty
  have hwo : weightOne.weight = 1 := by
    change (∑ _ : Fin 1, ((1 : ℕ+) : ℕ)) = 1
    simp
  have hvc : weightOne.vertexCount = 1 := rfl
  change ((σ.weight < weightOne.weight ∧ σ.vertexCount ≤ weightOne.vertexCount) ∨
    (σ.weight = weightOne.weight ∧ σ.vertexCount < weightOne.vertexCount)) at h
  rw [hwo, hvc] at h
  omega

/-- The singleton decorated tree whose only label is two. -/
def singletonLabelTwo : DecoratedTree where
  vertexCount := 1
  graph := SimpleGraph.pathGraph 1
  isTree := SimpleGraph.isTree_pathGraph_add_one 0
  label _ := 2

/-- Two adjacent vertices, both with label one. -/
def twoVertex : DecoratedTree where
  vertexCount := 2
  graph := SimpleGraph.pathGraph 2
  isTree := SimpleGraph.isTree_pathGraph_add_one 1
  label _ := 1

open scoped Classical in
/-- The weight-one observable is the total degree, including on an empty target. -/
theorem decoratedObservable_weightOne {V : Type*} [Fintype V] (G : SimpleGraph V) :
    decoratedObservable weightOne G = ∑ v, G.degree v := by
  let z : Fin weightOne.vertexCount := ⟨0, by simp [weightOne]⟩
  let e : DecoratedEmbedding weightOne G ≃ V :=
    { toFun φ := φ.1 z
      invFun v := ⟨
        { toFun := fun _ => v
          map_rel' := by
            intro x y hxy
            change weightOne.graph.Adj x y at hxy
            rw [show weightOne.graph = SimpleGraph.pathGraph weightOne.vertexCount from rfl,
              SimpleGraph.pathGraph_adj] at hxy
            have hx := x.isLt
            have hy := y.isLt
            simp only [weightOne] at hx hy
            omega }, fun x y _ => by
              apply Fin.ext
              have hx := x.isLt
              have hy := y.isLt
              change x.val < 1 at hx
              change y.val < 1 at hy
              omega⟩
      left_inv φ := by
        apply Subtype.ext
        ext u
        change φ.1 z = φ.1 u
        have hzu : z = u := by
          apply Fin.ext
          have hu := u.isLt
          change u.val < 1 at hu
          simp [z]
          omega
        rw [hzu]
      right_inv _ := rfl }
  unfold decoratedObservable
  refine Fintype.sum_equiv e _ _ (fun φ => ?_)
  change (∏ u : Fin weightOne.vertexCount,
    (G.degree (φ.1 u)).descFactorial 1) = G.degree (e φ)
  simp only [Nat.descFactorial_one]
  change (∏ u : Fin weightOne.vertexCount, G.degree (φ.1 u)) = G.degree (φ.1 z)
  apply Finset.prod_eq_single_of_mem z (Finset.mem_univ z)
  intro b _ hbz
  exfalso
  apply hbz
  apply Fin.ext
  have hb := b.isLt
  have hz := z.isLt
  change b.val < 1 at hb
  change z.val < 1 at hz
  omega


open scoped Classical in
/-- On an `n`-vertex plane tree, the weight-one observable is `2n - 2`. -/
theorem decoratedObservable_weightOne_planeTree (t : PlaneTree) :
    decoratedObservable weightOne t.vertexGraph = 2 * t.size - 2 := by
  rw [decoratedObservable_weightOne]
  exact DecoratedEmbeddingAux.sum_vertexGraph_degrees t

/-- The singleton pattern has weight one. -/
@[simp] theorem weightOne_weight : weightOne.weight = 1 := by
  change (∑ _ : Fin 1, ((1 : ℕ+) : ℕ)) = 1
  simp

/-- The two-vertex pattern has weight two. -/
@[simp] theorem twoVertex_weight : twoVertex.weight = 2 := by
  change (∑ _ : Fin 2, ((1 : ℕ+) : ℕ)) = 2
  simp

end BGW.RandomGrowth
