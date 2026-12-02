/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Gluing

import all BGW.ContinuumTrees.GluingSeparationAuxLimit
import all BGW.ContinuumTrees.GluingSeparationAuxChain

/-!
# Separation of infinitely glued labelled real trees

On a compact binary real tree with pairwise-distinct degree-one labels, the equivalence generated
by the attachment pairs is closed. Zero distance in the infinite metric identification quotient
is exactly generated equivalence, so the quotient projection has precisely the source's classes.

## References

* [CurienDuquesneKortchemskiManolescu2015], source label `lem:delta`.
-/

@[expose] public section

open scoped ENNReal

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

/-- A real tree is binary when every point has degree at most three, measured by connected
components of its complement. The predicate holds vacuously on an empty carrier and holds on a
singleton, whose degree is zero. In particular, branch points have degree three. -/
def IsBinary (X : Type*) [MetricSpace X] : Prop :=
  ∀ u : X, degree u ≤ 3

/-- On a binary real tree with pairwise-distinct degree-one labels, generated equivalence at the
infinite cutoff is exactly equality or one prescribed attachment-pair comparison. -/
theorem eqvGen_gluPair_iff (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1)
    (hbinary : IsBinary X) (u v : X) :
    Relation.EqvGen
        (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
          (gluRight h4 hseg x (⊤ : ℕ∞))) u v ↔
      u = v ∨ ∃ i : GluIndex (⊤ : ℕ∞),
        (u = x (i.1 + 1) ∧ v = attachmentPoint h4 hseg x i.1) ∨
          (u = attachmentPoint h4 hseg x i.1 ∧ v = x (i.1 + 1)) := by
  constructor
  · intro h
    induction h with
    | rel u v h =>
        obtain ⟨i, hi | hi⟩ := h
        · exact Or.inr ⟨i, Or.inl hi⟩
        · exact Or.inr ⟨i, Or.inr hi⟩
    | refl u => exact Or.inl rfl
    | symm u v _ ih =>
        rcases ih with h | ⟨i, hi | hi⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨i, Or.inr ⟨hi.2, hi.1⟩⟩
        · exact Or.inr ⟨i, Or.inl ⟨hi.2, hi.1⟩⟩
    | trans u v w _ _ huv hvw =>
        rcases huv with rfl | ⟨i, hi⟩
        · exact hvw
        by_cases hdiagi : attachmentPoint h4 hseg x i.1 = x (i.1 + 1)
        · have huv' : u = v := by
            rcases hi with hi | hi <;> rw [hi.1, hi.2, hdiagi]
          subst v
          exact hvw
        rcases hvw with rfl | ⟨j, hj⟩
        · exact Or.inr ⟨i, hi⟩
        by_cases hdiagj : attachmentPoint h4 hseg x j.1 = x (j.1 + 1)
        · have hvw' : v = w := by
            rcases hj with hj | hj <;> rw [hj.1, hj.2, hdiagj]
          rw [← hvw']
          exact Or.inr ⟨i, hi⟩
        exact Or.inl (attachment_chain_eq h4 hseg x hx hxdegree hbinary hdiagi hdiagj hi hj)
  · rintro (rfl | ⟨i, hi | hi⟩)
    · exact Relation.EqvGen.refl u
    · exact Relation.EqvGen.rel _ _ ⟨i, Or.inl hi⟩
    · exact Relation.EqvGen.rel _ _ ⟨i, Or.inr hi⟩

/-- The generated attachment equivalence on a compact binary real tree with pairwise-distinct
degree-one labels is a closed relation. This is the closedness step of
[CurienDuquesneKortchemskiManolescu2015], `lem:delta`. -/
theorem isClosed_eqvGen_gluPair [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1)
    (hbinary : IsBinary X) :
    IsClosed {w : X × X |
      Relation.EqvGen
        (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
          (gluRight h4 hseg x (⊤ : ℕ∞))) w.1 w.2} := by
  have hc := isClosed_explicit_attachment_relation h4 hseg x
  convert hc using 1
  ext w
  exact eqvGen_gluPair_iff h4 hseg x hx hxdegree hbinary w.1 w.2

/-- [CurienDuquesneKortchemskiManolescu2015], `lem:delta`: on a compact binary real tree with
pairwise-distinct degree-one labels, two points have zero distance after infinite gluing exactly
when they are generated-equivalent. -/
theorem dist_gluProj_eq_zero_iff_eqvGen [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1)
    (hbinary : IsBinary X) (u v : X) :
    dist (gluProj h4 hseg x (⊤ : ℕ∞) u) (gluProj h4 hseg x (⊤ : ℕ∞) v) = 0 ↔
      Relation.EqvGen
        (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
          (gluRight h4 hseg x (⊤ : ℕ∞))) u v := by
  constructor
  · intro hzero
    by_cases huv : u = v
    · subst v
      exact Relation.EqvGen.refl u
    by_cases hu : u ∈ closure (allLabelSpans x)
    · by_cases hv : v ∈ closure (allLabelSpans x)
      · let p : ℕ → X × X := fun k ↦
          (spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j) u,
            spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j) v)
        have hp (k : ℕ) : Relation.EqvGen
            (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
              (gluRight h4 hseg x (⊤ : ℕ∞))) (p k).1 (p k).2 := by
          apply eqvGen_of_dist_gluProj_prefix_zero h4 hseg x k
          rw [dist_gluProj_prefix_eq h4 hseg x (N := (⊤ : ℕ∞)) le_top
            (spanProjection_mem h4 hseg _ u) (spanProjection_mem h4 hseg _ v)]
          exact le_antisymm ((dist_gluProj_spanProjection_le h4 hseg x k u v).trans
            (le_of_eq hzero)) dist_nonneg
        have hlim : Filter.Tendsto p Filter.atTop (nhds (u, v)) :=
          (tendsto_spanProjection_of_mem_closure h4 hseg x hu).prodMk_nhds
            (tendsto_spanProjection_of_mem_closure h4 hseg x hv)
        exact (isClosed_eqvGen_gluPair h4 hseg x hx hxdegree hbinary).mem_of_tendsto
          hlim (Filter.Eventually.of_forall hp)
      · have hpos := dist_gluProj_pos_of_not_mem_closure h4 hseg x hv (Ne.symm huv)
        rw [dist_comm] at hpos
        exact (ne_of_gt hpos hzero).elim
    · have hpos := dist_gluProj_pos_of_not_mem_closure h4 hseg x hu huv
      exact (ne_of_gt hpos hzero).elim
  · exact dist_gluProj_eq_zero_of_eqvGen h4 hseg x

/-- Two points of a compact binary real tree have the same infinite-gluing projection exactly
when they are equivalent under the relation generated by the attachment pairs. -/
theorem gluProj_eq_iff [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1)
    (hbinary : IsBinary X) (u v : X) :
    gluProj h4 hseg x (⊤ : ℕ∞) u = gluProj h4 hseg x (⊤ : ℕ∞) v ↔
      Relation.EqvGen
        (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
          (gluRight h4 hseg x (⊤ : ℕ∞))) u v := by
  rw [← dist_eq_zero, dist_gluProj_eq_zero_iff_eqvGen h4 hseg x hx hxdegree hbinary]

end BGW.ContinuumTrees.RealTree
