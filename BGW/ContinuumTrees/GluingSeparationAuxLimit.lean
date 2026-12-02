/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.GluingSeparationAuxClosed

/-!
# Private limit helpers for infinite gluing separation

Finite-span projections converge on the closure of their union. Outside that closure, an explicit
Lipschitz bump separates a point from every other point while collapsing all prescribed pairs.
-/

open Set Filter Topology Metric
open scoped ENNReal NNReal Topology

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

private def allLabelSpans (x : ℕ → X) : Set X :=
  ⋃ n, span (fun j : Fin (n + 1) ↦ x j)

private theorem label_mem_allLabelSpans (x : ℕ → X) (i : ℕ) : x i ∈ allLabelSpans x := by
  exact mem_iUnion_of_mem i (sample_mem_span _ ⟨i, by omega⟩)

private theorem attachment_mem_allLabelSpans (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) :
    attachmentPoint h4 hseg x i ∈ allLabelSpans x := by
  exact mem_iUnion_of_mem i (spanProjection_mem h4 hseg _ (x (i + 1)))

private theorem prescribedEnd_mem_allLabelSpans (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {u v : X}
    (h : IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
      (gluRight h4 hseg x (⊤ : ℕ∞)) u v) :
    u ∈ allLabelSpans x ∧ v ∈ allLabelSpans x := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨hi.1 ▸ label_mem_allLabelSpans x (i.1 + 1),
      hi.2 ▸ attachment_mem_allLabelSpans h4 hseg x i.1⟩
  · exact ⟨hi.1 ▸ attachment_mem_allLabelSpans h4 hseg x i.1,
      hi.2 ▸ label_mem_allLabelSpans x (i.1 + 1)⟩

private theorem dist_gluProj_pos_of_not_mem_closure (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {u v : X}
    (hu : u ∉ closure (allLabelSpans x)) (huv : u ≠ v) :
    0 < dist (gluProj h4 hseg x (⊤ : ℕ∞) u) (gluProj h4 hseg x (⊤ : ℕ∞) v) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl u hu
  let g : X → ℝ := fun z ↦ max 0 (ε - dist u z)
  have hg : LipschitzWith 1 g := by
    simpa only [g, zero_add] using
      ((LipschitzWith.const ε).sub (LipschitzWith.dist_right u)).const_max 0
  have hzero (z : allLabelSpans x) : g z = 0 := by
    have hdist : ε ≤ dist u z := by
      apply le_of_not_gt
      intro hlt
      exact hball (by simpa only [mem_ball, dist_comm] using hlt) (subset_closure z.2)
    simp only [g, max_eq_left_iff]
    linarith
  have hgu : g u = ε := by simp [g, hε.le]
  have hpair (i : GluIndex (⊤ : ℕ∞)) :
      dist (g (gluLeft x (⊤ : ℕ∞) i)) (g (gluRight h4 hseg x (⊤ : ℕ∞) i)) = 0 := by
    rw [hzero ⟨gluLeft x (⊤ : ℕ∞) i, label_mem_allLabelSpans x (i.1 + 1)⟩,
      hzero ⟨gluRight h4 hseg x (⊤ : ℕ∞) i, attachment_mem_allLabelSpans h4 hseg x i.1⟩,
      dist_self]
  have hle := IdentificationQuotient.le_dist_proj (gluLeft x (⊤ : ℕ∞))
    (gluRight h4 hseg x (⊤ : ℕ∞)) g hg hpair u v
  have hpos : 0 < dist (g u) (g v) := by
    rw [dist_pos]
    intro heq
    apply huv
    rw [hgu] at heq
    have hgv : max 0 (ε - dist u v) = ε := heq.symm
    have hd : dist u v = 0 := by
      by_contra hd
      have hdpos : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
      have hle' : ε - dist u v < ε := by linarith
      have hgv' : max 0 (ε - dist u v) < ε := max_lt hε hle'
      exact ne_of_lt hgv' hgv
    exact dist_eq_zero.mp hd
  exact hpos.trans_le hle

private theorem tendsto_spanProjection_of_mem_closure (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {u : X}
    (hu : u ∈ closure (allLabelSpans x)) :
    Tendsto (fun n ↦ spanProjection h4 hseg (fun j : Fin (n + 1) ↦ x j) u) atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq, hdq⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨n, hn⟩ := mem_iUnion.mp hq
  refine ⟨n, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  calc
    dist (spanProjection h4 hseg (fun j : Fin (m + 1) ↦ x j) u) u =
        dist u (spanProjection h4 hseg (fun j : Fin (m + 1) ↦ x j) u) := dist_comm _ _
    _ ≤ dist u q := dist_spanProjection_le h4 hseg _ _ (span_mono_prefix x hm hn)
    _ < ε := hdq

private theorem dist_gluProj_spanProjection_le (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) (u v : X) :
    dist (gluProj h4 hseg x (⊤ : ℕ∞)
        (spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j) u))
      (gluProj h4 hseg x (⊤ : ℕ∞)
        (spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j) v)) ≤
      dist (gluProj h4 hseg x (⊤ : ℕ∞) u) (gluProj h4 hseg x (⊤ : ℕ∞) v) := by
  let r := spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j)
  have hr : LipschitzWith 1 r := lipschitzWith_spanProjection h4 hseg _
  have hpair : ∀ i : GluIndex (⊤ : ℕ∞),
      IdentificationQuotient.IsPrescribedPair (gluLeft x (k + 1 : ℕ∞))
        (gluRight h4 hseg x (k + 1 : ℕ∞)) (r (gluLeft x (⊤ : ℕ∞) i))
          (r (gluRight h4 hseg x (⊤ : ℕ∞) i)) ∨
        r (gluLeft x (⊤ : ℕ∞) i) = r (gluRight h4 hseg x (⊤ : ℕ∞) i) := by
    intro i
    by_cases hi : (i.1 + 1 : ℕ∞) < (k + 1 : ℕ∞)
    · have hik : i.1 + 1 < k + 1 := by exact_mod_cast hi
      apply Or.inl
      refine ⟨⟨i.1, hi⟩, Or.inl ⟨?_, ?_⟩⟩
      · exact spanProjection_of_mem h4 hseg _ _ (sample_mem_span _ ⟨i.1 + 1, hik⟩)
      · apply spanProjection_of_mem
        exact attachment_mem_prefix_later h4 hseg x (show i.1 ≤ k by omega)
    · apply Or.inr
      have hki : k ≤ i.1 := by
        have : k + 1 ≤ i.1 + 1 := by exact_mod_cast (not_lt.mp hi)
        omega
      change r (x (i.1 + 1)) = r (spanProjection h4 hseg (fun j : Fin (i.1 + 1) ↦ x j) _)
      exact (spanProjection_spanProjection_of_subset h4 hseg _ _ (span_mono_prefix x hki) _).symm
  have hmap := IdentificationQuotient.dist_proj_map_le r hr hpair u v
  change dist (gluProj h4 hseg x (k + 1 : ℕ∞)
      (spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j) u))
    (gluProj h4 hseg x (k + 1 : ℕ∞)
      (spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j) v)) ≤ _ at hmap
  rw [dist_gluProj_prefix_eq h4 hseg x (N := (⊤ : ℕ∞)) le_top
    (spanProjection_mem h4 hseg _ u) (spanProjection_mem h4 hseg _ v)] at hmap
  exact hmap

private theorem dist_gluProj_eq_zero_of_eqvGen (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {u v : X}
    (h : Relation.EqvGen (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
      (gluRight h4 hseg x (⊤ : ℕ∞))) u v) :
    dist (gluProj h4 hseg x (⊤ : ℕ∞) u) (gluProj h4 hseg x (⊤ : ℕ∞) v) = 0 := by
  induction h with
  | rel u v h =>
      obtain ⟨i, hi | hi⟩ := h
      · rw [hi.1, hi.2]
        change dist (gluProj h4 hseg x (⊤ : ℕ∞) (x (i.1 + 1)))
          (gluProj h4 hseg x (⊤ : ℕ∞) (attachmentPoint h4 hseg x i.1)) = 0
        rw [gluProj_label_eq, dist_self]
      · rw [hi.1, hi.2]
        change dist (gluProj h4 hseg x (⊤ : ℕ∞) (attachmentPoint h4 hseg x i.1))
          (gluProj h4 hseg x (⊤ : ℕ∞) (x (i.1 + 1))) = 0
        rw [dist_comm, gluProj_label_eq, dist_self]
  | refl u => exact dist_self _
  | symm u v _ ih => exact dist_comm _ _ |>.trans ih
  | trans u v w _ _ huv hvw =>
      apply le_antisymm _ dist_nonneg
      calc
        dist (gluProj h4 hseg x (⊤ : ℕ∞) u) (gluProj h4 hseg x (⊤ : ℕ∞) w) ≤
            dist (gluProj h4 hseg x (⊤ : ℕ∞) u) (gluProj h4 hseg x (⊤ : ℕ∞) v) +
              dist (gluProj h4 hseg x (⊤ : ℕ∞) v) (gluProj h4 hseg x (⊤ : ℕ∞) w) :=
          dist_triangle _ _ _
        _ = 0 := by rw [huv, hvw, add_zero]
        _ ≤ 0 := le_rfl


private theorem eqvGen_of_prefix (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {u v : X} (k : ℕ)
    (h : Relation.EqvGen (IdentificationQuotient.IsPrescribedPair (gluLeft x (k + 1 : ℕ∞))
      (gluRight h4 hseg x (k + 1 : ℕ∞))) u v) :
    Relation.EqvGen (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
      (gluRight h4 hseg x (⊤ : ℕ∞))) u v := by
  induction h with
  | rel u v h =>
      obtain ⟨i, hi | hi⟩ := h
      · exact Relation.EqvGen.rel _ _ ⟨⟨i.1, lt_of_lt_of_le i.2 le_top⟩, Or.inl hi⟩
      · exact Relation.EqvGen.rel _ _ ⟨⟨i.1, lt_of_lt_of_le i.2 le_top⟩, Or.inr hi⟩
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ huv hvw => exact Relation.EqvGen.trans _ _ _ huv hvw

end BGW.ContinuumTrees.RealTree
