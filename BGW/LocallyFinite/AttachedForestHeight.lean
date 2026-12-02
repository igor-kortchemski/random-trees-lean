/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.AttachedForestHeight
public import BGW.LocallyFinite.FiniteTreeEvent
public import BGW.LocallyFinite.SizeConditioning
public import BGW.LocallyFinite.Law
public import BGW.LocallyFinite.MaximumDeletion

import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite height events and size-conditioned attached-forest laws

The finite-tree events record full height, selected attached-forest height, and the latter jointly
with the selected depth and an actual attached component. Their masses under the actual
size-conditioned Bienaymé law are sums of conditioned singleton weights. Event inclusion gives the
corresponding monotone bounds; no product law is assigned to the selected forest.

Provenance for M declarations: project `arXiv-2503.07530v2`, read-only revision
`a406f0387164ec7ce22108a97aa634c129b6b8c8` (abbreviated `a406f03`),
`SubcriticalCauchy/MaxDegree.lean` (`positiveAddress_lt_iff` and `positiveAddress_le_iff`).
-/

@[expose] public section

namespace BGW.PlaneTree

open BGW.LocallyFinite

/-- Conversion to positive locally finite addresses preserves strict lexicographic order. -/
theorem positiveAddress_lt_iff (u v : List ℕ) :
    positiveAddress u < positiveAddress v ↔ u < v := by
  induction u generalizing v with
  | nil => cases v <;> simp [positiveAddress]
  | cons a u ih =>
    cases v with
    | nil => simp [positiveAddress]
    | cons b v =>
      simp only [positiveAddress_cons]
      constructor
      · intro h
        cases h with
        | rel h => exact List.Lex.rel (by omega)
        | cons h => exact List.Lex.cons ((ih v).mp h)
      · intro h
        cases h with
        | rel h => exact List.Lex.rel (by omega)
        | cons h => exact List.Lex.cons ((ih v).mpr h)

/-- Conversion to positive locally finite addresses preserves non-strict lexicographic order. -/
theorem positiveAddress_le_iff (u v : List ℕ) :
    positiveAddress u ≤ positiveAddress v ↔ u ≤ v := by
  have hinj : Function.Injective positiveAddress := List.map_injective_iff.mpr Nat.succ_injective
  constructor
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact ((positiveAddress_lt_iff u v).mp hlt).le
    · exact le_of_eq (hinj heq)
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact ((positiveAddress_lt_iff u v).mpr hlt).le
    · exact le_of_eq (congrArg positiveAddress heq)

/-- The selected maximum-degree address is precisely the DFS vertex at C/C2's first maximum
index, so tied maxima use the same first-occurrence convention as `deleteMaxCounts`. -/
theorem maxDegreeVertex_eq_getElem?_firstMaxIndex (t : PlaneTree) :
    t.vertices[firstMaxIndex t.degrees]? = some (maxDegreeVertex t) := by
  simpa only [firstMaxIndex, maxDegree] using maxDegreeVertex_eq_getElem?_idxOf t

end BGW.PlaneTree

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Classical decidable equality on plane trees, local to this file, for the finset operations
below. -/
local instance : DecidableEq BGW.PlaneTree := Classical.typeDecidableEq _

private theorem mem_finiteTreeEvent_iff (Q : PlaneTree → Prop) (t : PlaneTree) :
    t.toLocallyFinite ∈ BGW.StableTrees.LeafConditioning.finiteTreeEvent Q ↔ Q t := by
  constructor
  · rintro ⟨s, hs, hQ⟩
    have hst : s = t := PlaneTree.toLocallyFinite_injective hs
    subst s
    exact hQ
  · intro hQ
    exact ⟨t, rfl, hQ⟩

/-- Embedded finite trees whose edge-based height reaches threshold `g`. -/
def finiteTreeHeightEvent (g : ℕ) : Set Tree :=
  BGW.StableTrees.LeafConditioning.finiteTreeEvent (fun t => g ≤ t.treeHeight)

/-- Embedded finite trees whose selected attached forest has height at least `g`. -/
def finiteAttachedForestHeightEvent (g : ℕ) : Set Tree :=
  BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t => g ≤ PlaneTree.attachedForestHeight t)

/-- Embedded finite trees with selected depth exactly `d`, a genuine attached component, and
attached height at least `g`. The nonemptiness conjunct makes the shifted height transport valid
even at `g = 0`. -/
def finiteDepthAttachedForestHeightEvent (d g : ℕ) : Set Tree :=
  BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t => PlaneTree.attachedForest t ≠ [] ∧
      PlaneTree.maxDegreeDepth t = d ∧ g ≤ PlaneTree.attachedForestHeight t)

/-- Membership of an embedded finite tree in the height event is exactly `g ≤ t.treeHeight`. -/
theorem toLocallyFinite_mem_finiteTreeHeightEvent_iff (t : PlaneTree) (g : ℕ) :
    t.toLocallyFinite ∈ finiteTreeHeightEvent g ↔ g ≤ t.treeHeight := by
  exact mem_finiteTreeEvent_iff _ _

/-- Membership of an embedded finite tree in the attached-height event is exactly its finite-tree
predicate. -/
theorem toLocallyFinite_mem_finiteAttachedForestHeightEvent_iff
    (t : PlaneTree) (g : ℕ) :
    t.toLocallyFinite ∈ finiteAttachedForestHeightEvent g ↔
      g ≤ t.attachedForestHeight := by
  exact mem_finiteTreeEvent_iff _ _

/-- Membership of an embedded finite tree in the joint depth/attached-height event is exactly its
finite-tree predicate, including the genuine-component requirement. -/
theorem toLocallyFinite_mem_finiteDepthAttachedForestHeightEvent_iff
    (t : PlaneTree) (d g : ℕ) :
    t.toLocallyFinite ∈ finiteDepthAttachedForestHeightEvent d g ↔
      (t.attachedForest ≠ [] ∧
        t.maxDegreeDepth = d ∧ g ≤ t.attachedForestHeight) := by
  exact mem_finiteTreeEvent_iff _ _

/-- Finite height events are measurable on the locally finite carrier. -/
theorem measurableSet_finiteTreeHeightEvent (g : ℕ) :
    MeasurableSet (finiteTreeHeightEvent g) := by
  exact BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _

/-- Finite attached-height events are measurable on the locally finite carrier. -/
theorem measurableSet_finiteAttachedForestHeightEvent (g : ℕ) :
    MeasurableSet (finiteAttachedForestHeightEvent g) := by
  exact BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _

/-- Finite joint depth/attached-height events are measurable on the locally finite carrier. -/
theorem measurableSet_finiteDepthAttachedForestHeightEvent (d g : ℕ) :
    MeasurableSet (finiteDepthAttachedForestHeightEvent d g) := by
  exact BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _

/-- Exact event inclusion: attached height cannot exceed full finite-tree height, including an
empty attached forest. -/
theorem finiteAttachedForestHeightEvent_subset_finiteTreeHeightEvent (g : ℕ) :
    finiteAttachedForestHeightEvent g ⊆ finiteTreeHeightEvent g := by
  rintro T ⟨t, rfl, ht⟩
  apply (toLocallyFinite_mem_finiteTreeHeightEvent_iff t g).mpr
  exact ht.trans (PlaneTree.attachedForestHeight_le_treeHeight t)

/-- Exact event inclusion: with an actual attached component, reaching joint depth `d` and
attached height `g` forces full height at least `d + 1 + g`. -/
theorem finiteDepthAttachedForestHeightEvent_subset_finiteTreeHeightEvent (d g : ℕ) :
    finiteDepthAttachedForestHeightEvent d g ⊆ finiteTreeHeightEvent (d + 1 + g) := by
  rintro T ⟨t, rfl, hne, hdepth, ht⟩
  apply (toLocallyFinite_mem_finiteTreeHeightEvent_iff t (d + 1 + g)).mpr
  have hbound := PlaneTree.depth_add_one_add_attachedForestHeight_le t hne
  omega

private theorem conditioned_finiteTreeEvent_eq_tsum_aux
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) (Q : PlaneTree → Prop)
    [DecidablePred Q] :
    (bienaymeLaw μ)[|sizeEvent n]
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent Q) =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if Q t.1 then 1 else 0) := by
  let A : Set Tree := BGW.StableTrees.LeafConditioning.finiteTreeEvent Q
  have hA : MeasurableSet A := BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent Q
  have hB : MeasurableSet (sizeEvent n ∩ A) := (measurableSet_sizeEvent n).inter hA
  have hsub : sizeEvent n ∩ A ⊆ {T | FiniteVertices T} := fun _ hT => hT.1.1
  have hrestrict : bienaymeLaw μ (sizeEvent n ∩ A) =
      (bienaymeLaw μ).restrict {T | FiniteVertices T} (sizeEvent n ∩ A) := by
    rw [Measure.restrict_apply hB, Set.inter_eq_left.mpr hsub]
  have hsum : bienaymeLaw μ (sizeEvent n ∩ A) =
      ∑' t : PlaneTree, PlaneTree.weight (fun d => μ {d}) t *
        (if t.toLocallyFinite ∈ sizeEvent n ∩ A then 1 else 0) := by
    rw [hrestrict, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hB]
    apply tsum_congr
    intro t
    rw [Measure.smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul, Set.indicator_apply]
    by_cases ht : t.toLocallyFinite ∈ sizeEvent n ∩ A <;> simp [ht]
  change (bienaymeLaw μ)[|sizeEvent n] A = _
  rw [cond_apply (measurableSet_sizeEvent n), hsum, ← ENNReal.tsum_mul_left]
  refine (tsum_congr ?_).trans (tsum_subtype {t : PlaneTree | t.size = n}
    (fun t => (bienaymeLaw μ)[|sizeEvent n] {t.toLocallyFinite} * if Q t then 1 else 0)).symm
  intro t
  by_cases ht : t.size = n
  · rw [Set.indicator_of_mem (s := {t : PlaneTree | t.size = n}) ht,
      cond_sizeEvent_singleton]
    by_cases hQ : Q t <;>
      simp [A, ht, hQ, mem_finiteTreeEvent_iff, toLocallyFinite_mem_sizeEvent_iff,
        ENNReal.div_eq_inv_mul]
  · rw [Set.indicator_of_notMem (s := {t : PlaneTree | t.size = n}) ht]
    simp [ht, toLocallyFinite_mem_sizeEvent_iff]

/-- Exact atomic formula for the actual size-conditioned height-event mass. It also holds at a
null size, where the conditional measure is zero. -/
theorem conditioned_finiteTreeHeightEvent_eq_tsum
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n g : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteTreeHeightEvent g) =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if g ≤ t.1.treeHeight then 1 else 0) := by
  exact conditioned_finiteTreeEvent_eq_tsum_aux μ n (fun t => g ≤ t.treeHeight)

/-- Exact atomic formula for the actual size-conditioned attached-height-event mass. No product
law is assigned to the selected forest. -/
theorem conditioned_finiteAttachedForestHeightEvent_eq_tsum
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n g : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteAttachedForestHeightEvent g) =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if g ≤ t.1.attachedForestHeight then 1 else 0) := by
  exact conditioned_finiteTreeEvent_eq_tsum_aux μ n
    (fun t => g ≤ t.attachedForestHeight)

/-- Exact atomic formula for the actual size-conditioned joint depth/attached-height-event mass. -/
theorem conditioned_finiteDepthAttachedForestHeightEvent_eq_tsum
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n d g : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteDepthAttachedForestHeightEvent d g) =
      ∑' t : {t : PlaneTree // t.size = n},
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if t.1.attachedForest ≠ [] ∧
              t.1.maxDegreeDepth = d ∧ g ≤ t.1.attachedForestHeight then 1 else 0) := by
  exact conditioned_finiteTreeEvent_eq_tsum_aux μ n
    (fun t => t.attachedForest ≠ [] ∧
      t.maxDegreeDepth = d ∧ g ≤ t.attachedForestHeight)

/-- Conditioned mass transport for the forest-to-tree height inclusion, in `ℝ≥0∞`; this is
just measure monotonicity for the exact finite-tree events, not an independent-forest comparison. -/
theorem conditioned_finiteAttachedForestHeightEvent_le
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n g : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteAttachedForestHeightEvent g) ≤
      (bienaymeLaw μ)[|sizeEvent n] (finiteTreeHeightEvent g) := by
  exact measure_mono (finiteAttachedForestHeightEvent_subset_finiteTreeHeightEvent g)

/-- Real conditioned mass transport for the forest-to-tree height inclusion. -/
theorem conditioned_finiteAttachedForestHeightEvent_real_le
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n g : ℕ) :
    ((bienaymeLaw μ)[|sizeEvent n] (finiteAttachedForestHeightEvent g)).toReal ≤
      ((bienaymeLaw μ)[|sizeEvent n] (finiteTreeHeightEvent g)).toReal := by
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (conditioned_finiteAttachedForestHeightEvent_le μ n g)

/-- Conditioned mass transport for the joint shifted bound, in `ℝ≥0∞`; the attachment edge
remains in the threshold `d + 1 + g`. -/
theorem conditioned_finiteDepthAttachedForestHeightEvent_le
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n d g : ℕ) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteDepthAttachedForestHeightEvent d g) ≤
      (bienaymeLaw μ)[|sizeEvent n] (finiteTreeHeightEvent (d + 1 + g)) := by
  exact measure_mono (finiteDepthAttachedForestHeightEvent_subset_finiteTreeHeightEvent d g)

/-- Real conditioned mass transport for the joint shifted bound; the attachment edge remains in
the threshold `d + 1 + g`. -/
theorem conditioned_finiteDepthAttachedForestHeightEvent_real_le
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n d g : ℕ) :
    ((bienaymeLaw μ)[|sizeEvent n]
      (finiteDepthAttachedForestHeightEvent d g)).toReal ≤
    ((bienaymeLaw μ)[|sizeEvent n] (finiteTreeHeightEvent (d + 1 + g))).toReal := by
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (conditioned_finiteDepthAttachedForestHeightEvent_le μ n d g)

end

end BGW.LocallyFinite
