/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.GromovHausdorffProkhorov
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Decorated metric and metric-measure spaces

A decoration attaches every point of a metric space to a distinguished isometrically embedded
base. Quantitative GH and GHP comparison of the bases yields comparison of the decorated spaces.
-/

@[expose] public section

open MeasureTheory Metric Set

universe u

namespace BGW.MetricMeasure

/-- A metric space `X` with a distinguished isometric base `B` and an attachment map `foot` which
fixes the embedded base. No measurability or measure-support condition is imposed. -/
structure BaseDecoration (B X : Type u) [MetricSpace B] [MetricSpace X] where
  /-- The isometric embedding of the base. -/
  base : B → X
  /-- The base embedding is an isometry. -/
  base_isometry : Isometry base
  /-- The attachment map, sending each point to its base point. -/
  foot : X → B
  /-- The attachment map fixes the embedded base. -/
  foot_base : Function.LeftInverse foot base

/-- Every decorated point lies within `h` of its attached embedded base point. -/
def BaseDecoration.WithinHeight {B X : Type u} [MetricSpace B] [MetricSpace X]
    (D : BaseDecoration B X) (h : ℝ) : Prop :=
  ∀ x, dist x (D.base (D.foot x)) ≤ h

/-- The identity decoration of a metric space: both the base embedding and the foot are the
identity function. -/
def BaseDecoration.id (B : Type u) [MetricSpace B] : BaseDecoration B B where
  base := _root_.id
  base_isometry := isometry_id
  foot := _root_.id
  foot_base := fun _ => rfl

/-- The identity decoration has height zero. -/
theorem BaseDecoration.id_withinHeight_zero (B : Type u) [MetricSpace B] :
    (BaseDecoration.id B).WithinHeight 0 := by
  intro x
  simp [BaseDecoration.id]

private theorem distortion_foot_comp {B B' X Y : Type u}
    [MetricSpace B] [MetricSpace B'] [MetricSpace X] [MetricSpace Y]
    (DX : BaseDecoration B X) (DY : BaseDecoration B' Y)
    {hX : ℝ} (hDX : DX.WithinHeight hX) (f : B → B') {δ : ℝ}
    (hdis : ∀ b b', |dist b b' - dist (f b) (f b')| ≤ 2 * δ) :
    ∀ x x' : X, |dist x x' - dist (DY.base (f (DX.foot x))) (DY.base (f (DX.foot x')))| ≤
      2 * (hX + δ) := by
  intro x x'
  have hdecor : |dist x x' - dist (DX.base (DX.foot x)) (DX.base (DX.foot x'))| ≤
      hX + hX := by
    have h := dist_dist_dist_le x x' (DX.base (DX.foot x)) (DX.base (DX.foot x'))
    rw [Real.dist_eq] at h
    simpa only [dist_comm x' (DX.base (DX.foot x'))] using
      h.trans (add_le_add (hDX x) (hDX x'))
  calc
    |dist x x' - dist (DY.base (f (DX.foot x))) (DY.base (f (DX.foot x')))| ≤
        |dist x x' - dist (DX.base (DX.foot x)) (DX.base (DX.foot x'))| +
          |dist (DX.base (DX.foot x)) (DX.base (DX.foot x')) -
            dist (DY.base (f (DX.foot x))) (DY.base (f (DX.foot x')))| := abs_sub_le _ _ _
    _ ≤ (hX + hX) + 2 * δ := by
      apply add_le_add hdecor
      simpa only [DX.base_isometry.dist_eq, DY.base_isometry.dist_eq] using
        hdis (DX.foot x) (DX.foot x')
    _ = 2 * (hX + δ) := by ring

private theorem dense_foot_comp {B B' X Y : Type u}
    [MetricSpace B] [MetricSpace B'] [MetricSpace X] [MetricSpace Y]
    (DX : BaseDecoration B X) (DY : BaseDecoration B' Y)
    {hY : ℝ} (hDY : DY.WithinHeight hY) (f : B → B') {r : ℝ}
    (hdense : ∀ b', ∃ b, dist b' (f b) ≤ r) :
    ∀ y : Y, ∃ x : X, dist y (DY.base (f (DX.foot x))) ≤ r + hY := by
  intro y
  obtain ⟨b, hb⟩ := hdense (DY.foot y)
  refine ⟨DX.base b, ?_⟩
  calc
    dist y (DY.base (f (DX.foot (DX.base b)))) = dist y (DY.base (f b)) := by rw [DX.foot_base]
    _ ≤ dist y (DY.base (DY.foot y)) + dist (DY.base (DY.foot y)) (DY.base (f b)) :=
      dist_triangle _ _ _
    _ ≤ hY + r := by
      apply add_le_add (hDY y)
      simpa only [DY.base_isometry.dist_eq] using hb
    _ = r + hY := add_comm _ _

/-- Base distortion `2 * δ` and target-base density `r`, together with the two decoration heights,
bound GH distance by `hX + δ + r + hY`. -/
theorem ghDist_le_of_base_approx
    {B B' X Y : Type u}
    [MetricSpace B] [MetricSpace B'] [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [Nonempty X] [CompactSpace Y] [Nonempty Y]
    (DX : BaseDecoration B X) (DY : BaseDecoration B' Y)
    {hX hY : ℝ} (hDX : DX.WithinHeight hX) (hDY : DY.WithinHeight hY)
    (f : B → B') {δ r : ℝ}
    (hdis : ∀ b b', |dist b b' - dist (f b) (f b')| ≤ 2 * δ)
    (hdense : ∀ b', ∃ b, dist b' (f b) ≤ r) :
    GromovHausdorff.ghDist X Y ≤ δ + r + hX + hY := by
  have hdis' := distortion_foot_comp DX DY hDX f hdis
  have hdense' := dense_foot_comp DX DY hDY f hdense
  have h := GromovHausdorff.ghDist_le_of_approx_subsets
    (s := (Set.univ : Set X)) (fun x => DY.base (f (DX.foot x.1)))
    (ε₁ := 0) (ε₂ := 2 * (hX + δ)) (ε₃ := r + hY)
    (fun x => ⟨x, Set.mem_univ x, by simp⟩)
    (fun y => by
      obtain ⟨x, hx⟩ := hdense' y
      exact ⟨⟨x, Set.mem_univ x⟩, hx⟩)
    (fun x x' => hdis' x.1 x'.1)
  convert h using 1
  ring

/-- GHP comparison through the explicit decorated attachment map. The pushed source base measure is
`(μ.map DX.foot).map f`, the pushed target base measure is `ν.map DY.foot`, and their
Lévy–Prokhorov discrepancy is at most `p`. The final bound is
`2 * δ + r + p + 2 * hX + 2 * hY`; positivity concerns the total distortion parameter `hX + δ`. -/
theorem ghpDistance_le_of_base_approx
    {B B' X Y : Type u}
    [MetricSpace B] [MeasurableSpace B]
    [MetricSpace B'] [MeasurableSpace B'] [BorelSpace B']
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
    (DX : BaseDecoration B X) (DY : BaseDecoration B' Y)
    {hX hY : ℝ} (hDX : DX.WithinHeight hX) (hDY : DY.WithinHeight hY)
    (hfootX : Measurable DX.foot) (hfootY : Measurable DY.foot)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : B → B') (hf : Measurable f) {δ r p : ℝ} (hδ : 0 < hX + δ)
    (hdis : ∀ b b', |dist b b' - dist (f b) (f b')| ≤ 2 * δ)
    (hdense : ∀ b', ∃ b, dist b' (f b) ≤ r)
    (hprob : levyProkhorovDist ((μ.map DX.foot).map f) (ν.map DY.foot) ≤ p) :
    ghpDistance μ ν ≤ 2 * δ + r + p + 2 * hX + 2 * hY := by
  have hdis' := distortion_foot_comp DX DY hDX f hdis
  have hdense' := dense_foot_comp DX DY hDY f hdense
  have hprob0 := (levyProkhorovDist_map_le ((μ.map DX.foot).map f) (ν.map DY.foot)
    DY.base_isometry.lipschitzWith).trans hprob
  rw [Measure.map_map DY.base_isometry.continuous.measurable hf,
    Measure.map_map (DY.base_isometry.continuous.measurable.comp hf) hfootX,
    Measure.map_map DY.base_isometry.continuous.measurable hfootY] at hprob0
  have hprob' : levyProkhorovDist (μ.map (fun x => DY.base (f (DX.foot x))))
      (ν.map (fun y => DY.base (DY.foot y))) ≤ p := by
    simpa only [Function.comp_def] using hprob0
  have hhY : 0 ≤ hY := dist_nonneg.trans (hDY (Classical.choice inferInstance))
  have hnear := levyProkhorovDist_map_le_of_dist_le ν
    (DY.base_isometry.continuous.measurable.comp hfootY) measurable_id hhY
    (fun y => by simpa only [id_eq, dist_comm, Function.comp_def] using hDY y)
  rw [Measure.map_id] at hnear
  have hprob'' : levyProkhorovDist (μ.map (fun x => DY.base (f (DX.foot x)))) ν ≤
      p + hY :=
    (levyProkhorovDist_triangle _ (ν.map (fun y => DY.base (DY.foot y))) _).trans
      (add_le_add hprob' hnear)
  have h := ghpDistance_le_of_approx μ ν (fun x => DY.base (f (DX.foot x)))
    (DY.base_isometry.continuous.measurable.comp (hf.comp hfootX)) hδ hdis' hdense' hprob''
  convert h using 1
  ring

end BGW.MetricMeasure
