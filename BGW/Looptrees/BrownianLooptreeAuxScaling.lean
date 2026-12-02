/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Gluing
public import BGW.MetricMeasure.ScaledGHDist
import BGW.MetricMeasure.RootedScaling

/-!
# Positive scaling of gluing for the Brownian looptree
-/

public section

open Set Filter Topology Metric GromovHausdorff
open scoped ENNReal NNReal Topology

local notation "ℓ_infty_ℝ" => lp (fun _ : ℕ => ℝ) ∞

namespace BGW.Looptrees.BrownianLooptreeGluing

open BGW.MetricMeasure BGW.ContinuumTrees.RealTree

variable {X : Type*} [MetricSpace X]

/-- GH distance between positively rescaled copies is bounded by the rescaled original distance. -/
theorem ghDist_scaled_le {Y : Type*} [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] (c : Ioi (0 : ℝ)) :
    ghDist (ScaledMetric c X) (ScaledMetric c Y) ≤ (c : ℝ) * ghDist X Y := by
  obtain ⟨f, g, hf, hg, hdist⟩ := ghDist_eq_hausdorffDist X Y
  let fs : ScaledMetric c X → ScaledMetric c ℓ_infty_ℝ :=
    ScaledMetric.toScaled c ∘ f ∘ ScaledMetric.ofScaled c
  let gs : ScaledMetric c Y → ScaledMetric c ℓ_infty_ℝ :=
    ScaledMetric.toScaled c ∘ g ∘ ScaledMetric.ofScaled c
  have hfs : Isometry fs := Isometry.of_dist_eq fun x y => by
    simp only [fs, Function.comp_apply, ScaledMetric.dist_toScaled, hf.dist_eq]
    rfl
  have hgs : Isometry gs := Isometry.of_dist_eq fun x y => by
    simp only [gs, Function.comp_apply, ScaledMetric.dist_toScaled, hg.dist_eq]
    rfl
  have hscale : LipschitzWith ⟨c, c.property.le⟩
      (ScaledMetric.toScaled c : ℓ_infty_ℝ → ScaledMetric c ℓ_infty_ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => (ScaledMetric.dist_toScaled c x y).le
  have hfs_range : range fs = ScaledMetric.toScaled c '' range f := by
    change range (ScaledMetric.toScaled c ∘ f ∘ ⇑(ScaledMetric.equiv c X).symm) = _
    rw [range_comp, range_comp, (ScaledMetric.equiv c X).symm.surjective.range_eq, image_univ]
  have hgs_range : range gs = ScaledMetric.toScaled c '' range g := by
    change range (ScaledMetric.toScaled c ∘ g ∘ ⇑(ScaledMetric.equiv c Y).symm) = _
    rw [range_comp, range_comp, (ScaledMetric.equiv c Y).symm.surjective.range_eq, image_univ]
  refine (ghDist_le_hausdorffDist hfs hgs).trans ?_
  rw [hdist, hfs_range, hgs_range]
  exact hausdorffDist_image_le_mul_of_lipschitz hscale
    (isCompact_range hf.continuous) (isCompact_range hg.continuous)
    (range_nonempty f) (range_nonempty g)

/-- Positive scaling on GH classes, using a compact representative. -/
noncomputable def scaleGH (c : Ioi (0 : ℝ)) (p : GHSpace) : GHSpace :=
  toGHSpace (ScaledMetric c p.Rep)

/-- Scaling descends to GH classes independently of the chosen compact representative. -/
theorem scaleGH_toGHSpace (c : Ioi (0 : ℝ))
    (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    scaleGH c (toGHSpace X) = toGHSpace (ScaledMetric c X) := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (toGHSpace X).toGHSpace_rep
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨ScaledMetric.isometryEquiv c e⟩

/-- Positive scaling is continuous in the GH metric. -/
theorem continuous_scaleGH (c : Ioi (0 : ℝ)) : Continuous (scaleGH c) := by
  apply (show LipschitzWith ⟨c, c.property.le⟩ (scaleGH c) from
    LipschitzWith.of_dist_le_mul fun p q => ?_).continuous
  rw [dist_ghDist p q]
  exact ghDist_scaled_le c

/-- Positive scaling preserves the four-point inequality. -/
theorem scaled_fourPoint (c : Ioi (0 : ℝ)) (h4 : FourPoint X) :
    FourPoint (ScaledMetric c X) := by
  intro x y z w
  let e := ScaledMetric.ofScaled (X := X) c
  change (c : ℝ) * dist (e x) (e y) + (c : ℝ) * dist (e z) (e w) ≤
    max ((c : ℝ) * dist (e x) (e z) + (c : ℝ) * dist (e y) (e w))
      ((c : ℝ) * dist (e x) (e w) + (c : ℝ) * dist (e y) (e z))
  simpa only [mul_add, mul_max_of_nonneg _ _ c.property.le] using
    mul_le_mul_of_nonneg_left (h4 (e x) (e y) (e z) (e w)) c.property.le

/-- Rescaling the segment parameter gives geodesics for the rescaled metric. -/
theorem scaled_segments (c : Ioi (0 : ℝ))
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (a b : ScaledMetric c X) : ∃ γ, IsSegment a b γ := by
  let x := ScaledMetric.ofScaled c a
  let y := ScaledMetric.ofScaled c b
  obtain ⟨γ, hγ⟩ := hseg x y
  refine ⟨fun t => ScaledMetric.toScaled c (γ (t / c)), ?_, ?_, ?_⟩
  · simp only [zero_div, hγ.1, x, ScaledMetric.toScaled_ofScaled]
  · change ScaledMetric.toScaled c (γ (((c : ℝ) * dist x y) / c)) = b
    rw [mul_div_cancel_left₀ _ c.property.ne', hγ.2.1]
    exact ScaledMetric.toScaled_ofScaled c b
  · intro s hs t ht
    have hparam (v : ℝ) (hv : v ∈ Icc 0 (dist a b)) : v / (c : ℝ) ∈ Icc 0 (dist x y) :=
      ⟨div_nonneg hv.1 c.property.le, (div_le_iff₀ c.property).mpr
        (by
          have hv' : v ≤ (c : ℝ) * dist x y := hv.2
          simpa only [mul_comm] using hv')⟩
    rw [ScaledMetric.dist_toScaled, hγ.2.2 _ (hparam s hs) _ (hparam t ht),
      ← sub_div, abs_div, abs_of_pos c.property, mul_comm, div_mul_cancel₀ _ c.property.ne']

private theorem scaled_attachment (c : Ioi (0 : ℝ)) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) :
    attachmentPoint (scaled_fourPoint c h4) (scaled_segments c hseg)
        (ScaledMetric.toScaled c ∘ x) i =
      ScaledMetric.toScaled c (attachmentPoint h4 hseg x i) := by
  let e := ScaledMetric.toScaled (X := X) c
  let p : Fin (i + 1) → X := fun j => x j
  have hspan (z : X) : e z ∈ span (e ∘ p) ↔ z ∈ span p := by
    simp only [span, mem_iUnion, Function.comp_apply, mem_segment_iff, e,
      ScaledMetric.dist_toScaled,
      ← mul_add, mul_right_inj' c.property.ne']
  unfold attachmentPoint
  symm
  apply eq_spanProjection
  · exact (hspan _).mpr (spanProjection_mem h4 hseg p _)
  · intro q hq
    obtain ⟨q, rfl⟩ := (ScaledMetric.equiv c X).surjective q
    exact mul_le_mul_of_nonneg_left
      (dist_spanProjection_le h4 hseg p _ ((hspan q).mp hq)) c.property.le

private theorem dist_scaled_identification {ι : Type*} (c : Ioi (0 : ℝ))
    (a b : ι → X) (u v : X) :
    dist (IdentificationQuotient.proj (ScaledMetric.toScaled c ∘ a)
        (ScaledMetric.toScaled c ∘ b) (ScaledMetric.toScaled c u))
      (IdentificationQuotient.proj (ScaledMetric.toScaled c ∘ a)
        (ScaledMetric.toScaled c ∘ b) (ScaledMetric.toScaled c v)) =
      (c : ℝ) * dist (IdentificationQuotient.proj a b u)
        (IdentificationQuotient.proj a b v) := by
  let p := IdentificationQuotient.proj a b
  let e := ScaledMetric.toScaled (X := X) c
  let q := IdentificationQuotient.proj (e ∘ a) (e ∘ b)
  apply le_antisymm
  · let f : X → ℝ := fun w => dist (q (e w)) (q (e v)) / c
    have hf : LipschitzWith 1 f := by
      apply LipschitzWith.mk_one
      intro r s
      change |dist (q (e r)) (q (e v)) / (c : ℝ) -
        dist (q (e s)) (q (e v)) / (c : ℝ)| ≤ dist r s
      rw [← sub_div, abs_div, abs_of_pos c.property, div_le_iff₀ c.property, mul_comm]
      exact (abs_dist_sub_le _ _ _).trans (IdentificationQuotient.dist_proj_le _ _ _ _)
    have h := IdentificationQuotient.le_dist_proj a b f hf
      (fun i => by
        change dist (dist (q (e (a i))) (q (e v)) / (c : ℝ))
          (dist (q (e (b i))) (q (e v)) / (c : ℝ)) = 0
        rw [show q (e (a i)) = q (e (b i)) from
          IdentificationQuotient.proj_left_eq_right (e ∘ a) (e ∘ b) i, dist_self]) u v
    change dist (f u) (f v) ≤ dist (p u) (p v) at h
    rw [show f v = 0 by simp [f], Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg dist_nonneg c.property.le), div_le_iff₀ c.property,
      mul_comm] at h
    exact h
  · let f := ScaledMetric.toScaled c ∘ p ∘ ScaledMetric.ofScaled (X := X) c
    have hf : LipschitzWith 1 f := by
      apply LipschitzWith.mk_one
      intro r s
      exact mul_le_mul_of_nonneg_left
        (IdentificationQuotient.dist_proj_le a b _ _) c.property.le
    exact IdentificationQuotient.le_dist_proj (e ∘ a) (e ∘ b) f hf
      (fun i => by
        change dist (ScaledMetric.toScaled c (p (a i))) (ScaledMetric.toScaled c (p (b i))) = 0
        rw [show p (a i) = p (b i) from IdentificationQuotient.proj_left_eq_right a b i,
          dist_self]) (e u) (e v)

/-- Gluing commutes with positive scaling, canonically on representatives. -/
theorem exists_isometryEquiv_scaled_glu (c : Ioi (0 : ℝ)) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (N : ℕ∞) :
    ∃ F : ScaledMetric c (Glu h4 hseg x N) ≃ᵢ
        Glu (scaled_fourPoint c h4) (scaled_segments c hseg) (ScaledMetric.toScaled c ∘ x) N,
      ∀ u, F (ScaledMetric.toScaled c (gluProj h4 hseg x N u)) =
        gluProj (scaled_fourPoint c h4) (scaled_segments c hseg)
          (ScaledMetric.toScaled c ∘ x) N (ScaledMetric.toScaled c u) := by
  let e := ScaledMetric.toScaled (X := X) c
  let p := ScaledMetric.toScaled c ∘ gluProj h4 hseg x N
  let q := gluProj (scaled_fourPoint c h4) (scaled_segments c hseg) (e ∘ x) N ∘ e
  have hq : ∀ u v, dist (q u) (q v) = dist (p u) (p v) := by
    intro u v
    have hr : gluRight (scaled_fourPoint c h4) (scaled_segments c hseg) (e ∘ x) N =
        e ∘ gluRight h4 hseg x N := funext fun i => scaled_attachment c h4 hseg x i.1
    change dist (IdentificationQuotient.proj (e ∘ gluLeft x N) _ (e u))
      (IdentificationQuotient.proj (e ∘ gluLeft x N) _ (e v)) = _
    rw [hr]
    exact dist_scaled_identification c _ _ u v
  have hp : Function.Surjective p := (ScaledMetric.equiv c (Glu h4 hseg x N)).surjective.comp
    (IdentificationQuotient.proj_surjective (gluLeft x N) (gluRight h4 hseg x N))
  let F := q ∘ Function.surjInv hp
  have hF (u : X) : F (p u) = q u := by
    rw [← dist_eq_zero]
    change dist (q (Function.surjInv hp (p u))) (q u) = 0
    rw [hq, Function.rightInverse_surjInv hp _, dist_self]
  have hiso : Isometry F := Isometry.of_dist_eq fun z w => by
    obtain ⟨u, rfl⟩ := hp z
    obtain ⟨v, rfl⟩ := hp w
    rw [hF, hF, hq]
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨v, rfl⟩ := IdentificationQuotient.proj_surjective _ _ z
    obtain ⟨u, rfl⟩ := (ScaledMetric.equiv c X).surjective v
    exact ⟨p u, hF u⟩
  exact ⟨⟨Equiv.ofBijective F ⟨hiso.injective, hsurj⟩, hiso⟩, hF⟩

end BGW.Looptrees.BrownianLooptreeGluing
