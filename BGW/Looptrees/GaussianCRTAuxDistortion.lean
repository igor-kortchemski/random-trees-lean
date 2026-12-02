/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.LoopCodingGH
import BGW.ContinuumTrees.ContourComparison
import Mathlib.Tactic.Linarith

/-!
# Distortion from vertex loop-height estimates

The first contour visits carry the discrete tree metric exactly. The remaining distortion
comes from the vertex residuals, the coding path error, and the two time shifts.
-/

open BGW.PlaneTree BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open BGW.MetricMeasure GromovHausdorff

namespace BGW.Looptrees

private theorem codingDist_scaled_at_vertices (τ : PlaneTree)
    (b : ℝ) (hb : 0 ≤ b) (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    codingDist (b • τ.contourFunction)
      (FiniteTree.vertexTime τ (τ.dfsEquiv i)) (FiniteTree.vertexTime τ (τ.dfsEquiv j)) =
      b * (τ.height i + τ.height j - 2 * (τ.height m : ℝ)) := by
  rw [Coding.codingDist_smul τ.contourFunction b hb]
  congr 1
  have hd := (FiniteTree.isometry_vertexEmbedding τ).dist_eq (τ.dfsEquiv i) (τ.dfsEquiv j)
  change codingDist τ.contourFunction
    (FiniteTree.vertexTime τ (τ.dfsEquiv i)) (FiniteTree.vertexTime τ (τ.dfsEquiv j)) =
      (graphDist (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 : ℝ) at hd
  rw [hd]
  have he := congrArg (fun n : ℕ => (n : ℝ))
    (graphDist_add_two_lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1)
  simp only [← hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
  change (graphDist (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 : ℝ) =
    ((τ.dfsEquiv i).1.length : ℝ) + (τ.dfsEquiv j).1.length -
      2 * ((τ.dfsEquiv m).1.length : ℝ)
  linarith

private theorem ghDist_loop_codedTree_le_of_vertex_error
    (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) (b : ℝ) (hb : 0 ≤ b)
    (g : C(unitInterval, ℝ)) {E P η M : ℝ}
    (hvertex : ∀ i : Fin τ.size, |(c : ℝ) * loopHeight τ i - b * τ.height i| ≤ E)
    (hpath : ‖b • τ.contourFunction - g‖ ≤ P)
    (hclock : ∀ s : unitInterval,
      |(FiniteTree.vertexTime τ (τ.dfsEquiv (loopCodingIndex τ s)) : ℝ) - s| ≤ η)
    (hosc : ∀ s t : unitInterval, |(s : ℝ) - t| ≤ η → |g s - g t| ≤ M) :
    ghDist (ScaledMetric c (LoopPoint τ)) (Coding.Space g) ≤
      ((c : ℝ) * τ.maxDegree + 4 * E + 4 * P + 4 * M) / 2 + c := by
  apply ghDist_loop_codedTree_le
  intro s t
  let i := loopCodingIndex τ s
  let j := loopCodingIndex τ t
  have hmem : τ.IsVertex (lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :=
    isVertex_lca (τ.dfsEquiv i).2 (τ.dfsEquiv j).2
  let m := τ.dfsEquiv.symm ⟨_, hmem⟩
  have hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 :=
    congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply ⟨_, hmem⟩)
  let u := FiniteTree.vertexTime τ (τ.dfsEquiv i)
  let v := FiniteTree.vertexTime τ (τ.dfsEquiv j)
  have hlca := mul_le_mul_of_nonneg_left
    (abs_dist_loopPrime_sub_loopHeight_lca_le_maxDegree τ i j m hm) c.property.le
  have hlca' :
      |(c : ℝ) * ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℝ) -
        (c : ℝ) * ((loopHeight τ i : ℝ) + loopHeight τ j - 2 * (loopHeight τ m : ℝ))| ≤
        (c : ℝ) * τ.maxDegree := by
    rw [← mul_sub, abs_mul, abs_of_nonneg c.property.le]
    exact hlca
  have hscaled := codingDist_scaled_at_vertices τ b hb i j m hm
  change codingDist (b • τ.contourFunction) u v = _ at hscaled
  have hshape :
      |(c : ℝ) * ((loopHeight τ i : ℝ) + loopHeight τ j - 2 * (loopHeight τ m : ℝ)) -
        codingDist (b • τ.contourFunction) u v| ≤ 4 * E := by
    rw [hscaled]
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp (hvertex i)
    obtain ⟨hj₁, hj₂⟩ := abs_le.mp (hvertex j)
    obtain ⟨hm₁, hm₂⟩ := abs_le.mp (hvertex m)
    apply abs_le.mpr
    constructor <;> nlinarith only [hi₁, hi₂, hj₁, hj₂, hm₁, hm₂]
  have hcompare := (abs_codingDist_sub_le_norm (b • τ.contourFunction) g u v).trans
    (mul_le_mul_of_nonneg_left hpath (by norm_num))
  have hu := codingDist_le_of_oscillation g (hclock s) hosc
  have hv := codingDist_le_of_oscillation g (hclock t) hosc
  have hshift := dist_dist_dist_le (projection g u) (projection g v)
    (projection g s) (projection g t)
  simp only [Real.dist_eq, dist_projection] at hshift
  change |(c : ℝ) * ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℝ) -
    codingDist g s t| ≤ _
  have h₁ := abs_sub_le ((c : ℝ) * ((loopPrimeGraph τ).dist
    ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℝ))
    ((c : ℝ) * ((loopHeight τ i : ℝ) + loopHeight τ j - 2 * (loopHeight τ m : ℝ)))
    (codingDist g s t)
  have h₂ := abs_sub_le
    ((c : ℝ) * ((loopHeight τ i : ℝ) + loopHeight τ j - 2 * (loopHeight τ m : ℝ)))
    (codingDist (b • τ.contourFunction) u v) (codingDist g s t)
  have h₃ := abs_sub_le (codingDist (b • τ.contourFunction) u v)
    (codingDist g u v) (codingDist g s t)
  linarith only [h₁, h₂, h₃, hlca', hshape, hcompare, hu, hv, hshift]

end BGW.Looptrees
