/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExactPlaneTreeLaw

/-!
# Conditioned contour mirroring for normalized-height reversal

This proof-only auxiliary identifies the second coordinate of the exact-size height/contour
law after mirroring with the reversed second coordinate before mirroring.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.StableTrees.ExcursionHeightReversalAux

open BGW.StableTrees.DiscreteForest BGW.StableTrees.ExactContour

/-- Mirroring exactly reverses the library-clock contour on the exact-size finite carrier. -/
theorem map_contourReverse_exactHeightLibContourLaw {μ : PMF ℕ} {B : ℕ → ℝ} {n : ℕ}
    (hn : Admissible μ n) :
    ((exactTreeLaw μ n).map (heightLibContourPath B n)).map
        (fun p => p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) =
      ((exactTreeLaw μ n).map (heightLibContourPath B n)).map Prod.snd := by
  let G : BGW.LocallyFinite.Tree → C(unitInterval, ℝ) :=
    fun τ => (heightLibContourPath B n τ).2
  let F : BGW.LocallyFinite.Tree → C(unitInterval, ℝ) :=
    fun τ => (G τ).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hG : Measurable G := measurable_snd.comp (measurable_heightLibContourPath B n)
  have hGF : F =ᵐ[(exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree)] G ∘ treeMirror := by
    filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size hn] with τ hτ
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    have ht : t.size = n := by
      rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] at hτ
      exact hτ.2
    ext x
    change ((heightLibContourPath B n t.toLocallyFinite).2.comp
      ⟨unitInterval.symm, unitInterval.continuous_symm⟩) x =
        (heightLibContourPath B n (treeMirror t.toLocallyFinite)).2 x
    rw [treeMirror_toLocallyFinite]
    simp only [heightLibContourPath]
    rw [dite_eq_left t.finiteVertices_toLocallyFinite,
      dite_eq_left t.mirror.finiteVertices_toLocallyFinite]
    have he : PlaneTree.equivFiniteVertices.symm
        ⟨t.toLocallyFinite, t.finiteVertices_toLocallyFinite⟩ = t := by
      rw [show (⟨t.toLocallyFinite, t.finiteVertices_toLocallyFinite⟩ :
        {τ // LocallyFinite.FiniteVertices τ}) = PlaneTree.equivFiniteVertices t from rfl,
        Equiv.symm_apply_apply]
    have hem : PlaneTree.equivFiniteVertices.symm
        ⟨t.mirror.toLocallyFinite, t.mirror.finiteVertices_toLocallyFinite⟩ = t.mirror := by
      rw [show (⟨t.mirror.toLocallyFinite, t.mirror.finiteVertices_toLocallyFinite⟩ :
        {τ // LocallyFinite.FiniteVertices τ}) = PlaneTree.equivFiniteVertices t.mirror from rfl,
        Equiv.symm_apply_apply]
    simp only [he, hem, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, PlaneTree.contourFunction_eq_contourLin, PlaneTree.size_mirror, ht]
    have hnpos : 1 ≤ n := by
      rw [← ht]
      exact PlaneTree.size_pos t
    have hN : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hnpos]
      norm_num
    have hs0 : 0 ≤ ((2 * (n - 1) : ℕ) : ℝ) * (x : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) x.property.1
    have hs : ((2 * (n - 1) : ℕ) : ℝ) * (x : ℝ) ≤ 2 * ((t.size : ℝ) - 1) := by
      rw [hN, ht]
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
      nlinarith [x.property.2]
    rw [PlaneTree.contourLin_mirror t hs0 hs, hN, ht]
    congr 2
    simp only [unitInterval.coe_symm_eq]
    ring
  apply Subtype.ext
  change Measure.map (fun p => p.2.comp
      ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      ((exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map (heightLibContourPath B n)) =
    Measure.map Prod.snd
      ((exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map (heightLibContourPath B n))
  rw [Measure.map_map (by fun_prop) (measurable_heightLibContourPath B n),
    Measure.map_map measurable_snd (measurable_heightLibContourPath B n)]
  change (exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map F =
    (exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map G
  calc
    _ = (exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map (G ∘ treeMirror) :=
      Measure.map_congr hGF
    _ = ((exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map treeMirror).map G :=
      (Measure.map_map hG measurable_treeMirror).symm
    _ = (exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map G := by
      rw [show (exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree).map treeMirror =
        (exactTreeLaw μ n : Measure BGW.LocallyFinite.Tree) from
          congrArg ProbabilityMeasure.toMeasure (map_treeMirror_exactTreeLaw μ n)]

end BGW.StableTrees.ExcursionHeightReversalAux
