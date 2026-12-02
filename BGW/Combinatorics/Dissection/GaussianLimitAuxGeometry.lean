/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.MetricMeasure.RootedUnderlyingGH
import BGW.MetricMeasure.ScaledGHDist
import BGW.MetricMeasure.RootedScaling
import BGW.Combinatorics.Dissection.DualTree
import BGW.Tree.VertexFinite

/-!
# Private Gromov–Hausdorff scaling identities

Common positive scaling preserves scaled Gromov–Hausdorff distances, and forgetting the root and
mass commutes with positive scaling of a rooted measured class.
-/

@[expose] public section

noncomputable section

open Filter BGW.MetricMeasure
open scoped Topology

namespace BGW.Combinatorics.Dissection.GaussianLimitAux

universe u v

private theorem forget_scale_toRooted (X : BGW.MetricMeasure.RootedCompactMeasuredSpace.{u})
    (c : Set.Ioi (0 : ℝ)) :
    BGW.ContinuumTrees.Coding.forgetToGH
      (RootedMeasuredGHSpace.scale (c : ℝ) c.2
        (BGW.MetricMeasure.toRootedMeasuredGHSpace X)) =
      GromovHausdorff.toGHSpace (ScaledMetric c X.space) := rfl

private theorem ghDist_scaledMetric_le {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (c : Set.Ioi (0 : ℝ)) :
    GromovHausdorff.ghDist (ScaledMetric c X) (ScaledMetric c Y) ≤
      (c : ℝ) * GromovHausdorff.ghDist X Y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hdist⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  let Φ' := ScaledMetric.toScaled c ∘ Φ ∘ ScaledMetric.ofScaled c
  let Ψ' := ScaledMetric.toScaled c ∘ Ψ ∘ ScaledMetric.ofScaled c
  have hΦ' : Isometry Φ' := Isometry.of_dist_eq fun x y => by
    change (c : ℝ) * dist (Φ (ScaledMetric.ofScaled c x)) (Φ (ScaledMetric.ofScaled c y)) =
      (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y)
    rw [hΦ.dist_eq]
  have hΨ' : Isometry Ψ' := Isometry.of_dist_eq fun x y => by
    change (c : ℝ) * dist (Ψ (ScaledMetric.ofScaled c x)) (Ψ (ScaledMetric.ofScaled c y)) =
      (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y)
    rw [hΨ.dist_eq]
  calc
    _ ≤ Metric.hausdorffDist (Set.range Φ') (Set.range Ψ') :=
      GromovHausdorff.ghDist_le_hausdorffDist hΦ' hΨ'
    _ = Metric.hausdorffDist (ScaledMetric.toScaled c '' Set.range Φ)
        (ScaledMetric.toScaled c '' Set.range Ψ) := by
        congr 1 <;> dsimp [Φ', Ψ'] <;> rw [Set.range_comp, Set.range_comp]
        all_goals rw [show Set.range (ScaledMetric.ofScaled c) = Set.univ from
          Set.range_eq_univ.mpr fun x => ⟨ScaledMetric.toScaled c x, rfl⟩, Set.image_univ]
    _ ≤ (c : ℝ) * Metric.hausdorffDist (Set.range Φ) (Set.range Ψ) :=
      BGW.MetricMeasure.hausdorffDist_image_le_mul_of_lipschitz
        (ScaledMetric.lipschitzWith_toScaled c)
        (isCompact_range hΦ.continuous) (isCompact_range hΨ.continuous)
        (Set.range_nonempty _) (Set.range_nonempty _)
    _ = _ := by rw [← hdist]

private theorem toGHSpace_scaledMetric_mul {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (c d : Set.Ioi (0 : ℝ)) :
    GromovHausdorff.toGHSpace (ScaledMetric c (ScaledMetric d X)) =
      GromovHausdorff.toGHSpace
        (ScaledMetric ⟨(c : ℝ) * d, mul_pos c.2 d.2⟩ X) := by
  apply GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let e : ScaledMetric c (ScaledMetric d X) ≃ᵢ
      ScaledMetric ⟨(c : ℝ) * d, mul_pos c.2 d.2⟩ X :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change dist (ScaledMetric.toScaled ⟨(c : ℝ) * d, mul_pos c.2 d.2⟩
          (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c x)))
          (ScaledMetric.toScaled ⟨(c : ℝ) * d, mul_pos c.2 d.2⟩
            (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c y))) =
          dist (ScaledMetric.toScaled c (ScaledMetric.toScaled d
            (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c x))))
          (ScaledMetric.toScaled c (ScaledMetric.toScaled d
            (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c y))))
        rw [ScaledMetric.dist_toScaled, ScaledMetric.dist_toScaled,
          ScaledMetric.dist_toScaled, mul_assoc] }
  exact ⟨e⟩

private theorem scale_ghSpace {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (c : Set.Ioi (0 : ℝ)) :
    GromovHausdorff.toGHSpace X = GromovHausdorff.toGHSpace
      (ScaledMetric ⟨(c : ℝ)⁻¹, inv_pos.mpr c.2⟩ (ScaledMetric c X)) := by
  apply GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let c' : Set.Ioi (0 : ℝ) := ⟨(c : ℝ)⁻¹, inv_pos.mpr c.2⟩
  let e : X ≃ᵢ ScaledMetric c' (ScaledMetric c X) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change (c : ℝ)⁻¹ * ((c : ℝ) * dist x y) = dist x y
        field_simp [c.2.ne'] }
  exact ⟨e⟩

private theorem ghDist_scaledMetric_same {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (c : Set.Ioi (0 : ℝ)) :
    GromovHausdorff.ghDist (ScaledMetric c X) (ScaledMetric c Y) =
      (c : ℝ) * GromovHausdorff.ghDist X Y := by
  apply le_antisymm (ghDist_scaledMetric_le c)
  have h := ghDist_scaledMetric_le (X := ScaledMetric c X) (Y := ScaledMetric c Y)
    ⟨(c : ℝ)⁻¹, inv_pos.mpr c.2⟩
  change dist (GromovHausdorff.toGHSpace
    (ScaledMetric ⟨(c : ℝ)⁻¹, inv_pos.mpr c.2⟩ (ScaledMetric c X)))
    (GromovHausdorff.toGHSpace
      (ScaledMetric ⟨(c : ℝ)⁻¹, inv_pos.mpr c.2⟩ (ScaledMetric c Y))) ≤ _ at h
  rw [← scale_ghSpace (X := X) c, ← scale_ghSpace (X := Y) c] at h
  have hc : (c : ℝ) ≠ 0 := c.2.ne'
  calc
    (c : ℝ) * GromovHausdorff.ghDist X Y ≤
        (c : ℝ) * ((c : ℝ)⁻¹ *
          GromovHausdorff.ghDist (ScaledMetric c X) (ScaledMetric c Y)) :=
      mul_le_mul_of_nonneg_left h c.2.le
    _ = _ := by field_simp



private theorem graphDist_zero_cons (u v : List ℕ) :
    BGW.PlaneTree.graphDist (0 :: u) (0 :: v) = BGW.PlaneTree.graphDist u v := by
  simp only [BGW.PlaneTree.graphDist, BGW.PlaneTree.lca, eq_self, ite_true, List.length_cons]
  omega

private noncomputable def plantVertexLift {t : BGW.PlaneTree} (x : t.Vertex) :
    (plantTree t).1.Vertex :=
  ⟨0 :: x.1, x.2⟩

private theorem ghDist_plantTree_le (t : BGW.PlaneTree) :
    GromovHausdorff.ghDist t.Vertex (plantTree t).1.Vertex ≤ 1 := by
  let Φ : ↥(Set.univ : Set t.Vertex) → (plantTree t).1.Vertex :=
    fun x => plantVertexLift x.1
  apply (GromovHausdorff.ghDist_le_of_approx_subsets Φ
    (ε₁ := 0) (ε₂ := 0) (ε₃ := 1) ?_ ?_ ?_).trans_eq (by norm_num)
  · intro x
    exact ⟨x, Set.mem_univ _, by simp⟩
  · intro y
    obtain ⟨w, hw⟩ := y.2
    cases y with
    | mk addr haddr =>
      cases addr with
    | nil =>
        refine ⟨⟨⟨[], BGW.PlaneTree.isVertex_nil t⟩, Set.mem_univ _⟩, ?_⟩
        change ((BGW.PlaneTree.graphDist [] [0] : ℕ) : ℝ) ≤ 1
        norm_num [BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]
    | cons j u =>
        have hchildren : (plantTree t).1.children = [t] := rfl
        have hj : j = 0 := by
          have hh := haddr
          obtain ⟨w', hw'⟩ := hh
          cases j with
          | zero => rfl
          | succ k =>
              simp only [BGW.PlaneTree.fringe?, hchildren] at hw'
              simp at hw'
        subst j
        have hu : t.IsVertex u := by
          have hh := haddr
          obtain ⟨w', hw'⟩ := hh
          simp only [BGW.PlaneTree.fringe?, hchildren] at hw'
          simp at hw'
          exact ⟨w', hw'⟩
        refine ⟨⟨⟨u, hu⟩, Set.mem_univ _⟩, ?_⟩
        change ((BGW.PlaneTree.graphDist (0 :: u) (0 :: u) : ℕ) : ℝ) ≤ 1
        simp [BGW.PlaneTree.graphDist]
        omega
  · intro x y
    change |((BGW.PlaneTree.graphDist x.1.1 y.1.1 : ℕ) : ℝ) -
      ((BGW.PlaneTree.graphDist (0 :: x.1.1) (0 :: y.1.1) : ℕ) : ℝ)| ≤ 0
    rw [graphDist_zero_cons, sub_self, abs_zero]


private noncomputable def ghScale (c : Set.Ioi (0 : ℝ))
    (X : GromovHausdorff.GHSpace) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace (ScaledMetric c X.Rep)

private theorem ghScale_toGHSpace {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (c : Set.Ioi (0 : ℝ)) :
    ghScale c (GromovHausdorff.toGHSpace X) = GromovHausdorff.toGHSpace (ScaledMetric c X) := by
  apply GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  obtain ⟨e : (GromovHausdorff.toGHSpace X).Rep ≃ᵢ X⟩ :=
    GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
      (GromovHausdorff.toGHSpace X).toGHSpace_rep
  let iso : ScaledMetric c (GromovHausdorff.toGHSpace X).Rep ≃ᵢ ScaledMetric c X :=
    { toFun := fun x => ScaledMetric.toScaled c (e (ScaledMetric.ofScaled c x))
      invFun := fun x => ScaledMetric.toScaled c (e.symm (ScaledMetric.ofScaled c x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change (c : ℝ) * dist (e (ScaledMetric.ofScaled c x))
          (e (ScaledMetric.ofScaled c y)) =
          (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y)
        rw [e.dist_eq] }
  exact ⟨iso⟩

private theorem lipschitzWith_ghScale (c : Set.Ioi (0 : ℝ)) :
    LipschitzWith ⟨(c : ℝ), c.2.le⟩ (ghScale c) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  change GromovHausdorff.ghDist (ScaledMetric c X.Rep) (ScaledMetric c Y.Rep) ≤
    (c : ℝ) * dist X Y
  rw [ghDist_scaledMetric_same, GromovHausdorff.dist_ghDist]

private theorem continuous_ghScale (c : Set.Ioi (0 : ℝ)) : Continuous (ghScale c) :=
  (lipschitzWith_ghScale c).continuous

private theorem dist_ghScale_scale_le (c d : Set.Ioi (0 : ℝ))
    (X : GromovHausdorff.GHSpace) :
    dist (ghScale c X) (ghScale d X) ≤
      |(c : ℝ) - (d : ℝ)| * Metric.diam (Set.univ : Set X.Rep) := by
  exact BGW.MetricMeasure.ghDist_scaledMetric_scaledMetric_le c d

private theorem continuous_ghScale_joint :
    Continuous (fun p : Set.Ioi (0 : ℝ) × GromovHausdorff.GHSpace => ghScale p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨c, X⟩
  let D : ℝ := Metric.diam (Set.univ : Set X.Rep)
  have hcont : Continuous (fun p : Set.Ioi (0 : ℝ) × GromovHausdorff.GHSpace =>
      max (p.1 : ℝ) 1 * dist p.2 X + |(p.1 : ℝ) - (c : ℝ)| * D) := by
    fun_prop
  have hzero : Tendsto (fun p : Set.Ioi (0 : ℝ) × GromovHausdorff.GHSpace =>
      max (p.1 : ℝ) 1 * dist p.2 X + |(p.1 : ℝ) - (c : ℝ)| * D)
      (𝓝 (c, X)) (𝓝 0) := by
    simpa only [dist_self, sub_self, abs_zero, mul_zero, zero_mul, add_zero, zero_add] using
      hcont.tendsto (c, X)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) ?_ hzero
  intro p
  calc
    dist (ghScale p.1 p.2) (ghScale c X) ≤
        dist (ghScale p.1 p.2) (ghScale p.1 X) + dist (ghScale p.1 X) (ghScale c X) :=
      dist_triangle _ _ _
    _ ≤ max (p.1 : ℝ) 1 * dist p.2 X + |(p.1 : ℝ) - (c : ℝ)| * D := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_right (le_max_left (p.1 : ℝ) 1) dist_nonneg).trans'
          ((lipschitzWith_ghScale p.1).dist_le_mul p.2 X)
      · exact dist_ghScale_scale_le p.1 c X

private theorem ghScale_forgetToGH (c : Set.Ioi (0 : ℝ))
    (Z : BGW.MetricMeasure.RootedMeasuredGHSpace) :
    ghScale c (BGW.ContinuumTrees.Coding.forgetToGH Z) =
      BGW.ContinuumTrees.Coding.forgetToGH
        (RootedMeasuredGHSpace.scale (c : ℝ) c.2 Z) := by
  induction Z using Quotient.inductionOn with
  | _ X =>
      change ghScale c (GromovHausdorff.toGHSpace X.space) = _
      rw [ghScale_toGHSpace]
      exact (forget_scale_toRooted X c).symm

end BGW.Combinatorics.Dissection.GaussianLimitAux
