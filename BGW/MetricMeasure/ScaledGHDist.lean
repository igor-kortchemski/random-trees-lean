/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.RootedScalingBase
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff distance under metric rescaling

The identity correspondence bounds the Gromov–Hausdorff distance between two positively rescaled
copies of a compact metric space by half the distortion of that correspondence. More generally,
an equivalence with bounded pairwise distance distortion gives the half-distortion bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Topology
open GromovHausdorff

universe u v

namespace BGW.MetricMeasure

/-- Sharp generic GH scaling bound (blueprint §5, "Amplitude"). The identity correspondence
between the two scaled carriers has
distortion at most `|c - c'| * diam X`; under Mathlib's normalization its GH
bound is half the distortion. Thus the blueprint's bound without the factor
`1 / 2` is valid but not optimal. -/
theorem ghDist_scaledMetric_scaledMetric_le_half
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (c c' : Set.Ioi (0 : ℝ)) :
    ghDist (ScaledMetric c X) (ScaledMetric c' X) ≤
      |(c : ℝ) - (c' : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by
  let Φ : ↥(Set.univ : Set (ScaledMetric c X)) → ScaledMetric c' X :=
    fun x ↦ ScaledMetric.toScaled c' (ScaledMetric.ofScaled c x.1)
  calc
    ghDist (ScaledMetric c X) (ScaledMetric c' X) ≤
        0 + (|(c : ℝ) - (c' : ℝ)| * Metric.diam (Set.univ : Set X)) / 2 + 0 := by
      apply ghDist_le_of_approx_subsets Φ
      · intro x
        exact ⟨x, mem_univ _, by simp⟩
      · intro x
        refine ⟨⟨ScaledMetric.toScaled c (ScaledMetric.ofScaled c' x), mem_univ _⟩, ?_⟩
        simp [Φ]
      · intro x y
        change |(c : ℝ) * dist (ScaledMetric.ofScaled c x.1) (ScaledMetric.ofScaled c y.1) -
          (c' : ℝ) * dist (ScaledMetric.ofScaled c x.1) (ScaledMetric.ofScaled c y.1)| ≤ _
        rw [← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
        exact mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
          (abs_nonneg _)
    _ = |(c : ℝ) - (c' : ℝ)| * Metric.diam (Set.univ : Set X) / 2 := by ring

/-- The exact
constant requested by blueprint §5, "Amplitude". -/
theorem ghDist_scaledMetric_scaledMetric_le
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (c c' : Set.Ioi (0 : ℝ)) :
    ghDist (ScaledMetric c X) (ScaledMetric c' X) ≤
      |(c : ℝ) - (c' : ℝ)| * Metric.diam (Set.univ : Set X) := by
  have h := ghDist_scaledMetric_scaledMetric_le_half (X := X) c c'
  have hnonneg : 0 ≤ |(c : ℝ) - (c' : ℝ)| * Metric.diam (Set.univ : Set X) :=
    mul_nonneg (abs_nonneg _) Metric.diam_nonneg
  linarith

/-- An equivalence with uniformly bounded pairwise distortion gives the sharp GH estimate. -/
theorem ghDist_le_half_of_equiv_distortion {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [CompactSpace X] [Nonempty Y] [CompactSpace Y]
    (e : X ≃ Y) {δ : ℝ} (h : ∀ x y, |dist x y - dist (e x) (e y)| ≤ δ) :
    GromovHausdorff.ghDist X Y ≤ δ / 2 := by
  classical
  simpa only [zero_add, zero_div, add_zero] using
    (GromovHausdorff.ghDist_le_of_approx_subsets (X := X) (Y := Y)
      (s := Set.univ) (fun x => e x.1) (ε₁ := 0) (ε₂ := δ) (ε₃ := 0)
      (fun x => ⟨x, Set.mem_univ x, by simp⟩)
      (fun y => ⟨⟨e.symm y, Set.mem_univ _⟩, by simp⟩)
      (fun x y => h x.1 y.1))

end BGW.MetricMeasure
