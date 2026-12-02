/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs


/-!
# Setwise bounds for total variation

A uniform setwise estimate gives a bound on total variation. We use Mathlib's
full `L^1` convention for `MeasureTheory.tvDist` and `etvDist`, without an
additional factor of one half.

Provenance: `SubcriticalCauchy/PaperRoute/ALProofTV.lean` of the Cauchy project (arXiv:2503.07530)
at revision `a406f03`, SHA-256
`40ff3dcd3786c9e82ce4268359dd22437739bbde5b85cf8e2b02354cabd889f4`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace BGW.Probability.TotalVariation

noncomputable section

/-- If every measurable set has measure difference at most `η` in absolute value,
then the Mathlib total-variation distance is at most `2η`. The measures `Q` and `R` need not
have equal mass: `hQR` at `Set.univ` already bounds the mass difference. -/
theorem tvDist_le_of_forall_set {α : Type*} [MeasurableSpace α]
    (Q R : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure R] (η : ℝ)
    (hQR : ∀ s : Set α, MeasurableSet s → |Q.real s - R.real s| ≤ η) :
    tvDist Q R ≤ 2 * η := by
  classical
  rw [tvDist_eq_iSup_finPartition_abs]
  refine ciSup_le fun P => ?_
  let V : SignedMeasure α := Q.toSignedMeasure - R.toSignedMeasure
  have hV (s : Set α) (hs : MeasurableSet s) : V s = Q.real s - R.real s := by
    simp only [V, Measure.toSignedMeasure_sub_apply hs, Measure.real]
  have hdisj : (P.parts : Set (Subtype (MeasurableSet (α := α)))).PairwiseDisjoint
      (fun p => (p : Set α)) := by
    intro a ha b hb hab
    simpa [disjoint_iff, Subtype.ext_iff] using P.disjoint ha hb hab
  have hsum (s : Finset (Subtype (MeasurableSet (α := α)))) (hs : s ⊆ P.parts) :
      V (⋃ p ∈ s, (p : Set α)) = ∑ p ∈ s, V p := by
    apply V.of_biUnion_finset
    · exact hdisj.subset (by simpa using hs)
    · exact fun p _ => p.property
  let pos : Finset (Subtype (MeasurableSet (α := α))) :=
    P.parts.filter fun p => 0 ≤ V (p : Set α)
  let neg : Finset (Subtype (MeasurableSet (α := α))) :=
    P.parts.filter fun p => ¬0 ≤ V (p : Set α)
  have hpos : (∑ p ∈ pos, |Q.real (p : Set α) - R.real (p : Set α)|) =
      V (⋃ p ∈ pos, (p : Set α)) := by
    calc
      _ = ∑ p ∈ pos, V p := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : 0 ≤ V p := (Finset.mem_filter.mp hp).2
        rw [← hV (p : Set α) p.property, abs_of_nonneg hp']
      _ = _ := (hsum pos (Finset.filter_subset _ _)).symm
  have hneg : (∑ p ∈ neg, |Q.real (p : Set α) - R.real (p : Set α)|) =
      -V (⋃ p ∈ neg, (p : Set α)) := by
    calc
      _ = ∑ p ∈ neg, -V p := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : V p < 0 := lt_of_not_ge (Finset.mem_filter.mp hp).2
        rw [← hV (p : Set α) p.property, abs_of_neg hp']
      _ = -(∑ p ∈ neg, V p) := by rw [Finset.sum_neg_distrib]
      _ = _ := by rw [← hsum neg (Finset.filter_subset _ _)]
  have hpos_bound : V (⋃ p ∈ pos, (p : Set α)) ≤ η := by
    have hm : MeasurableSet (⋃ p ∈ pos, (p : Set α)) :=
      Finset.measurableSet_biUnion _ fun p _ => p.property
    exact (le_abs_self _).trans (by simpa [hV _ hm] using hQR _ hm)
  have hneg_bound : -V (⋃ p ∈ neg, (p : Set α)) ≤ η := by
    have hm : MeasurableSet (⋃ p ∈ neg, (p : Set α)) :=
      Finset.measurableSet_biUnion _ fun p _ => p.property
    exact (neg_le_abs _).trans (by simpa [hV _ hm] using hQR _ hm)
  rw [← Finset.sum_filter_add_sum_filter_not P.parts (fun p => 0 ≤ V p)]
  change (∑ p ∈ pos, |Q.real (p : Set α) - R.real (p : Set α)|) +
      (∑ p ∈ neg, |Q.real (p : Set α) - R.real (p : Set α)|) ≤ 2 * η
  rw [hpos, hneg]
  linarith

/-- Probability-specialized convenience wrapper of `tvDist_le_of_forall_set`, which applies more
generally to finite measures. -/
theorem tvDist_le_of_forall_set_prob {α : Type*} [MeasurableSpace α]
    (Q R : Measure α) [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (η : ℝ)
    (hQR : ∀ s : Set α, MeasurableSet s → |Q.real s - R.real s| ≤ η) :
    tvDist Q R ≤ 2 * η :=
  tvDist_le_of_forall_set Q R η hQR

end
end BGW.Probability.TotalVariation
