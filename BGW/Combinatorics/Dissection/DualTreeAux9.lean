/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux7
public import Mathlib.Data.List.ProdSigma

/-!
# Small dissection certificates

Enumerating the endpoint pairs implements maximal-child lookup using decidable predicates.
The resulting finite calculation agrees with the abstract span tree.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

variable {n : ℕ} {D : PolygonDissection n}

/-- An endpoint pair in coordinates cut after the root dart. -/
abbrev CutPair (n : ℕ) := Fin (n+1) × Fin (n+1)

/-- The pair represents an edge span when its endpoints are ordered and joined by an edge. -/
def IsSpanPair (D : PolygonDissection n) (p : CutPair n) : Prop :=
  p.1 < p.2 ∧ IsEdge D s(cutVertex p.1, cutVertex p.2)

/-- The inner pair is contained in the outer pair. -/
def pairInside (q p : CutPair n) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2

/-- Maximal proper subinterval relation, expressed over all endpoint pairs. -/
def IsChildPair (D : PolygonDissection n) (p q : CutPair n) : Prop :=
  IsSpanPair D q ∧ q ≠ p ∧ pairInside q p ∧
    ∀ r : CutPair n, IsSpanPair D r → pairInside r p → pairInside q r → r = q ∨ r = p

/-- Decidability of valid ordered endpoint pairs. -/
@[instance_reducible] def spanPairDecision (D : PolygonDissection n) (p : CutPair n) :
    Decidable (IsSpanPair D p) := by
  unfold IsSpanPair IsEdge IsBoundary
  infer_instance

/-- Decidability of containment of endpoint pairs. -/
@[instance_reducible] def pairInsideDecision (q p : CutPair n) : Decidable (pairInside q p) := by
  unfold pairInside
  infer_instance

attribute [local instance] spanPairDecision pairInsideDecision

/-- Decidability of being a maximal proper child interval. -/
def childPairDecision (D : PolygonDissection n) (p q : CutPair n) :
    Decidable (IsChildPair D p q) := by
  unfold IsChildPair
  infer_instance

private theorem isChildPair_iff (P : Span D) (q : CutPair n) :
    IsChildPair D P.1 q ↔ ∃ Q ∈ kids P, Q.1 = q := by
  constructor
  · rintro ⟨hq, hn, hi, hm⟩
    let Q : Span D := ⟨q,hq⟩
    refine ⟨Q, mem_kids.mpr ⟨fun H => hn (congrArg Subtype.val H), hi, ?_⟩, rfl⟩
    intro R hr hqr
    exact (hm R.1 R.2 hr hqr).imp Subtype.ext Subtype.ext
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨hn, hi, hm⟩ := mem_kids.mp hQ
    refine ⟨Q.2, fun h => hn (Subtype.ext h), hi, ?_⟩
    intro r hr hi hqr
    exact (hm ⟨r,hr⟩ hi hqr).imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- Enumerate maximal proper child intervals in left-to-right order. -/
def childPairs (D : PolygonDissection n) (p : CutPair n) : List (CutPair n) :=
  ((List.finRange (n+1)).product (List.finRange (n+1))).filter
    (fun q => @decide (IsChildPair D p q) (childPairDecision D p q))

private theorem mem_childPairs (D : PolygonDissection n) (p q : CutPair n) :
    q ∈ childPairs D p ↔ IsChildPair D p q := by
  obtain ⟨a,b⟩ := q
  simp [childPairs, List.mem_finRange]

/-- The enumerated pairs give exactly the endpoints in the noncomputable child list. -/
theorem childPairs_eq (P : Span D) : childPairs D P.1 = (kids P).map Subtype.val := by
  have hd : (childPairs D P.1).Nodup :=
    ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
  have hp : List.Perm (childPairs D P.1) ((kids P).map Subtype.val) :=
    (List.perm_ext_iff_of_nodup hd ((nodup_kids P).map Subtype.val_injective)).mpr
      (fun q => (mem_childPairs D P.1 q).trans ((isChildPair_iff P q).trans List.mem_map.symm))
  refine List.Perm.eq_of_pairwise (le := fun q r => q.1 ≤ r.1) ?_ ?_ ?_ hp
  · intro q r hq hr hqr hrq
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hq)
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hr
    exact congrArg Subtype.val (child_eq_of_left_eq hQ hR (le_antisymm hqr hrq))
  · unfold childPairs
    apply List.Pairwise.filter
    rw [List.product, List.pairwise_flatMap]
    refine ⟨?_, (List.pairwise_le_finRange _).imp ?_⟩
    · intro a _
      rw [List.pairwise_map]
      exact (List.pairwise_le_finRange (n+1)).imp (fun _ => le_rfl)
    · intro a b h x hx y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact h
  · exact List.pairwise_map.mpr (kids_pairwise_left_le P)

/-- Evaluate a span tree to a bounded depth using only finite lists. -/
def evaluateSpanTree (D : PolygonDissection n) : ℕ → CutPair n → BGW.PlaneTree
  | 0, _ => leaf
  | fuel+1, p => node ((childPairs D p).map (evaluateSpanTree D fuel))

/-- A unit interval contains no proper child interval. -/
theorem childPairs_unit (D : PolygonDissection n) (p : CutPair n)
    (h : p.2.val = p.1.val + 1) : childPairs D p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨⟨hlt,_⟩,hne,hin,_⟩ := (mem_childPairs D p q).mp hq
  have h₁ := Fin.le_def.mp hin.1
  have h₂ := Fin.le_def.mp hin.2
  have hlt' := Fin.lt_def.mp hlt
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Any depth bound at least the span width evaluates the complete interval tree. -/
theorem spanTree_eq_evaluate (P : Span D) (fuel : ℕ) (h : width P ≤ fuel) :
    spanTree P = evaluateSpanTree D fuel P.1 := by
  induction fuel generalizing P with
  | zero => exact (Nat.not_lt_zero _ ((span_width_pos P).trans_le h)).elim
  | succ fuel ih =>
    apply BGW.PlaneTree.ext
    rw [children_spanTree, evaluateSpanTree, children_node, childPairs_eq, List.map_map]
    apply List.map_congr_left
    intro Q hQ
    apply ih
    have hlt := kid_width_lt hQ
    omega

end BGW.Combinatorics.Dissection.Internal
