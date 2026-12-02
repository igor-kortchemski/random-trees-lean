/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.DecoratedEmbedding
import Mathlib.Data.Fintype.Sigma

/-!
# Finiteness of bounded decorated patterns

Bounding the total weight bounds the number of vertices and every vertex label.
-/

public section

namespace BGW.RandomGrowth.AttachmentMartingale

open scoped Classical BigOperators

/-- Each vertex contributes at least one to the weight. -/
theorem vertexCount_le_weight (τ : DecoratedTree) : τ.vertexCount ≤ τ.weight := by
  calc
    _ = ∑ _ : Fin τ.vertexCount, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun u _ => (τ.label u).property)

private theorem label_le_weight (τ : DecoratedTree) (u : Fin τ.vertexCount) :
    (τ.label u : ℕ) ≤ τ.weight :=
  Finset.single_le_sum (f := fun u => (τ.label u : ℕ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

/-- The set of patterns of bounded total weight is finite. -/
theorem finite_weight_le (W : ℕ) : Set.Finite {τ : DecoratedTree | τ.weight ≤ W} := by
  classical
  let A := Σ i : Fin (W + 1), SimpleGraph (Fin i.val) × (Fin i.val → Fin (W + 1))
  let code (τ : {τ : DecoratedTree // τ.weight ≤ W}) : A :=
    ⟨⟨τ.1.vertexCount, Nat.lt_succ_of_le ((vertexCount_le_weight τ.1).trans τ.2)⟩,
      τ.1.graph, fun i => ⟨τ.1.label i, Nat.lt_succ_of_le ((label_le_weight τ.1 i).trans τ.2)⟩⟩
  have hcode : Function.Injective code := by
    rintro ⟨⟨a, G, hG, l⟩, ha⟩ ⟨⟨b, H, hH, k⟩, hb⟩ hab
    have hn : a = b := congrArg (fun z : A => z.1.val) hab
    subst b
    have h₁ (i : Fin a) : (l i : ℕ) < W + 1 :=
      Nat.lt_succ_of_le ((label_le_weight ⟨a, G, hG, l⟩ i).trans ha)
    have h₂ (i : Fin a) : (k i : ℕ) < W + 1 :=
      Nat.lt_succ_of_le ((label_le_weight ⟨a, H, hH, k⟩ i).trans hb)
    have hp : (G, fun i => (⟨l i, h₁ i⟩ : Fin (W + 1))) =
        (H, fun i => (⟨k i, h₂ i⟩ : Fin (W + 1))) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    have hgraph : G = H := congrArg Prod.fst hp
    have hlabel : l = k := by
      funext i
      apply PNat.eq
      exact congrArg (fun z : SimpleGraph (Fin a) × (Fin a → Fin (W + 1)) => (z.2 i).val) hp
    subst H
    subst k
    rfl
  exact @Set.toFinite _ _ (Finite.of_injective code hcode)

/-- A pattern has finitely many strict predecessors. -/
theorem finite_predecessors (τ : DecoratedTree) : (Set.Iio τ).Finite := by
  refine (finite_weight_le τ.weight).subset (fun σ h => ?_)
  change σ < τ at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact h.le
  · exact h.le

end BGW.RandomGrowth.AttachmentMartingale
