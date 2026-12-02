/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.DecoratedEmbedding
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Relabelling after deleting a leaf

A single enumeration of the remaining vertices transports both the graph and all
three choices of the former neighbour's label.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingale

open scoped Classical BGW.RandomGrowth

variable {A : Type} [Fintype A] (H : SimpleGraph A) (hH : H.IsTree)
    (l : A → ℕ+) (a : A)

/-- Encode the induced tree in the fixed finite carrier of a decorated pattern. -/
noncomputable def pattern (j : ℕ+) : DecoratedTree :=
  let e := (Fintype.equivFin A).symm
  { vertexCount := Fintype.card A
    graph := H.comap e
    isTree := (SimpleGraph.Iso.comap e H).isTree_iff.mpr hH
    label := fun x => if e x = a then j else l (e x) }

/-- Relabeling the distinguished vertex changes only its contribution to the weight. -/
theorem pattern_weight_add (j : ℕ+) :
    (pattern H hH l a j).weight + (l a : ℕ) = (∑ x, (l x : ℕ)) + (j : ℕ) := by
  classical
  let e := Fintype.equivFin A
  let k (x : A) : ℕ := if x = a then (j : ℕ) else (l x : ℕ)
  have hsum : (pattern H hH l a j).weight = ∑ x, k x := by
    symm
    refine Fintype.sum_equiv e k _ (fun x => ?_)
    change k x = ((if e.symm (e x) = a then j else l (e.symm (e x))) : ℕ+)
    rw [e.symm_apply_apply]
    by_cases hx : x = a
    · simp only [k, ite_eq_left hx]
    · simp only [k, ite_eq_right hx]
  rw [hsum, ← Finset.sum_erase_add _ k (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (fun x => (l x : ℕ)) (Finset.mem_univ a)]
  have hrest : ∑ x ∈ Finset.univ.erase a, k x =
      ∑ x ∈ Finset.univ.erase a, (l x : ℕ) :=
    Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1)
  rw [hrest, show k a = (j : ℕ) from ite_eq_left rfl]
  ac_rfl

/-- The three coefficients at a fixed deleted leaf. -/
noncomputable def coefficients (P : ℕ+ → DecoratedTree) (k : ℕ+) : DecoratedTree →₀ ℝ :=
  Finsupp.single (P (k + 1)) (1 : ℝ) + Finsupp.single (P k) (2 * ((k : ℕ) : ℝ)) +
    if h : 1 < (k : ℕ) then
      Finsupp.single (P ⟨(k : ℕ) - 1, by omega⟩)
        (((k : ℕ) : ℝ) * (((k : ℕ) - 1 : ℕ) : ℝ))
    else 0

private noncomputable def sourceEquiv {V : Type*} (G : SimpleGraph V) (j : ℕ+) :
    {f : H →g G // Function.Injective f} ≃ DecoratedEmbedding (pattern H hH l a j) G :=
  let e := SimpleGraph.Iso.comap (Fintype.equivFin A).symm H
  { toFun := fun f => ⟨f.1.comp e.toHom, f.2.comp e.injective⟩
    invFun := fun f => ⟨f.1.comp e.symm.toHom, f.2.comp e.symm.injective⟩
    left_inv := by
      intro f
      apply Subtype.ext
      apply RelHom.ext
      intro x
      exact congrArg f.1 (e.apply_symm_apply x)
    right_inv := by
      intro f
      apply Subtype.ext
      apply RelHom.ext
      intro x
      exact congrArg f.1 (e.symm_apply_apply x) }

private theorem pattern_observable {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ+) :
    decoratedObservable (pattern H hH l a j) G =
      ∑ f : {f : H →g G // Function.Injective f},
        ∏ x : A, (G.degree (f.1 x)).descFactorial (if x = a then (j : ℕ) else (l x : ℕ)) := by
  classical
  unfold decoratedObservable
  symm
  refine Fintype.sum_equiv (sourceEquiv H hH l a G j) _ _ (fun f => ?_)
  refine Fintype.prod_equiv (Fintype.equivFin A) _ _ (fun x => ?_)
  change (G.degree (f.1 x)).descFactorial _ =
    (G.degree (f.1 ((Fintype.equivFin A).symm (Fintype.equivFin A x)))).descFactorial _
  let e := Fintype.equivFin A
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  change _ = (G.degree (f.1 (e.symm (e x)))).descFactorial
    ((if e.symm (e x) = a then j else l (e.symm (e x)) : ℕ+) : ℕ)
  rw [hx]
  split <;> rfl

/-- Separate the common factors away from the distinguished vertex. -/
private theorem product_at (d : A → ℕ) (k : A → ℕ) (j : ℕ) :
    (∏ x, (d x).descFactorial (if x = a then j else k x)) =
      (d a).descFactorial j * ∏ x ∈ Finset.univ.erase a, (d x).descFactorial (k x) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  congr 1
  · rw [ite_eq_left rfl]
  apply Finset.prod_congr rfl
  intro x hx
  rw [ite_eq_right (Finset.mem_erase.mp hx).1]

private theorem product_at_bumped (d : A → ℕ) (k : A → ℕ) :
    (∏ x, (d x + if x = a then 1 else 0).descFactorial (k x)) =
      (d a + 1).descFactorial (k a) *
        ∏ x ∈ Finset.univ.erase a, (d x).descFactorial (k x) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  congr 1
  · rw [ite_eq_left rfl]
  apply Finset.prod_congr rfl
  intro x hx
  rw [ite_eq_right (Finset.mem_erase.mp hx).1, Nat.add_zero]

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

private theorem mul_descFactorial_leaf (d k : ℕ) :
    d * (d + 1).descFactorial k =
      d.descFactorial (k + 1) + 2 * k * d.descFactorial k +
        k * (k - 1) * d.descFactorial (k - 1) := by
  rw [mul_descFactorial_succ_left, Nat.add_mul, Nat.mul_comm d (d.descFactorial k),
    Nat.descFactorial_mul_self]
  ring

/-- The weight of one deleted-tree embedding, with a degree bump at the neighbour. -/
noncomputable def restrictedEmbeddingWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : {f : H →g G // Function.Injective f}) : ℕ :=
  G.degree (f.1 a) *
    ∏ x : A, (G.degree (f.1 x) + if x = a then 1 else 0).descFactorial (l x : ℕ)

/-- The natural sum over the deleted-tree embeddings. -/
noncomputable def restrictedWeight {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ f, restrictedEmbeddingWeight H l a G f

private theorem univ_eq {E : Type*} (i j : Fintype E) :
    @Finset.univ E i = @Finset.univ E j :=
  congrArg (fun k : Fintype E => @Finset.univ E k) (Subsingleton.elim i j)

/-- Identify the natural sum from the leaf-deletion reindexing with the named weight. -/
theorem deleted_embedding_sum_eq_restrictedWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (τ : DecoratedTree) (w v : Fin τ.vertexCount)
    (hwv : τ.graph.Adj w v) :
    let A : Set (Fin τ.vertexCount) := {w}ᶜ
    let a' : A := ⟨v, hwv.ne.symm⟩
    (∑ f : {f : τ.graph.induce A →g G // Function.Injective f},
      G.degree (f.1 a') * ∏ x : A,
        (G.degree (f.1 x) + if x = a' then 1 else 0).descFactorial (τ.label x : ℕ)) =
      restrictedWeight (τ.graph.induce A) (fun x => τ.label x) a' G := by
  intro A a'
  unfold restrictedWeight restrictedEmbeddingWeight
  refine Finset.sum_congr ?_ (fun f _ => ?_)
  · exact univ_eq _ _
  refine congrArg (fun p : ℕ => G.degree (f.1 a') * p) ?_
  refine Finset.prod_congr ?_ (fun x _ => ?_)
  · exact univ_eq _ _
  by_cases hx : x = a'
  · simp only [ite_eq_left hx]
  · simp only [ite_eq_right hx]

/-- Evaluate the three singleton coefficients by expanding the factor at the neighbour. -/
theorem sum_restricted_embeddings {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    let c := coefficients (pattern H hH l a) (l a)
    (restrictedWeight H l a G : ℝ) =
      ∑ σ ∈ c.support, c σ * (decoratedObservable σ G : ℝ) := by
  classical
  unfold restrictedWeight restrictedEmbeddingWeight
  let k := (l a : ℕ)
  let P := pattern H hH l a
  let L := Finsupp.linearCombination ℝ (fun σ => (decoratedObservable σ G : ℝ))
  change _ = L (coefficients P (l a))
  let E := {f : H →g G // Function.Injective f}
  let r (f : E) := ∏ x ∈ Finset.univ.erase a, (G.degree (f.1 x)).descFactorial (l x : ℕ)
  let b (j : ℕ) (f : E) := (G.degree (f.1 a)).descFactorial j * r f
  have obs (j : ℕ+) : decoratedObservable (P j) G = ∑ f, b (j : ℕ) f := by
    rw [pattern_observable]
    exact Finset.sum_congr rfl fun f _ => product_at a _ _ _
  have h (f : E) : G.degree (f.1 a) *
        (∏ x : A, (G.degree (f.1 x) + if x = a then 1 else 0).descFactorial (l x : ℕ)) =
      b (k+1) f + 2*k * b k f + k*(k-1) * b (k-1) f := by
    rw [product_at_bumped a (fun x => G.degree (f.1 x)) (fun x => (l x : ℕ)),
      ← Nat.mul_assoc, mul_descFactorial_leaf]
    dsimp only [b, r, k]
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hk : 1 < k
  · have hk₁ : 1 < (l a : ℕ) := hk
    rw [coefficients, dite_eq_left hk₁]
    simp only [L, map_add, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    let j : ℕ+ := ⟨k - 1, by omega⟩
    erw [obs (l a + 1), obs (l a), obs j]
    push_cast
    rfl
  · have hp : 0 < k := (l a).property
    have he : (l a : ℕ) = 1 := (show k = 1 by omega)
    rw [coefficients, dite_eq_right (show ¬ 1 < (l a : ℕ) from hk), add_zero]
    simp only [L, map_add, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    rw [obs, obs]
    simp [k, he]
    rfl

end BGW.RandomGrowth.AttachmentMartingale
