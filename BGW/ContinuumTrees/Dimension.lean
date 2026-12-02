/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.CodingQuotient
public import BGW.Geometry.Dimension.HausdorffBounds

import Mathlib.Tactic.Linarith

/-!
# Hausdorff dimension of spaces coded by real functions

A Hölder coding function gives a Hölder separation-quotient projection with twice the constant.
Surjectivity then bounds the dimension of the coded space by the reciprocal Hölder exponent.

Provenance of the imported unit-interval Hausdorff-dimension bound: Lévy-maps project,
`LevyMaps/Geometry/HausdorffBounds.lean`;
SHA-256 `e45ca5badc09f16c7f4e67a7dfb69063ab8a32c96754606b404a1c11a18d2ebd`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace BGW.ContinuumTrees.Coding

/-- Hölder continuity of a real coding function gives Hölder continuity of its separation-quotient
projection with the same exponent and twice the constant. The factor two is exactly the two-coding-
oscillation estimate; no positivity, endpoint, or nondegeneracy condition on `g` is needed. -/
theorem holderWith_projection
    {g : C(unitInterval, ℝ)} {C r : ℝ≥0}
    (hg : HolderWith C r g) :
    HolderWith (2 * C) r (projection g) := by
  intro s t
  rw [edist_nndist, edist_nndist, ENNReal.coe_mul,
    ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg]
  norm_cast
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, ← dist_nndist]
  obtain ⟨u, hu, hmin⟩ := exists_intervalMin g s t
  have hu' : (u : ℝ) ∈ Set.uIcc (s : ℝ) (t : ℝ) := by
    rw [Set.mem_uIcc] at hu ⊢
    exact hu
  have hsu : dist s u ≤ dist s t := by
    change dist (s : ℝ) (u : ℝ) ≤ dist (s : ℝ) (t : ℝ)
    exact Real.dist_left_le_of_mem_uIcc hu'
  have hut : dist u t ≤ dist s t := by
    change dist (u : ℝ) (t : ℝ) ≤ dist (s : ℝ) (t : ℝ)
    exact Real.dist_right_le_of_mem_uIcc hu'
  have hs : g s - g u ≤ (C : ℝ) * dist s t ^ (r : ℝ) := by
    calc
      g s - g u ≤ dist (g s) (g u) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      _ ≤ (C : ℝ) * dist s u ^ (r : ℝ) := hg.dist_le s u
      _ ≤ (C : ℝ) * dist s t ^ (r : ℝ) := by gcongr
  have ht : g t - g u ≤ (C : ℝ) * dist s t ^ (r : ℝ) := by
    calc
      g t - g u ≤ dist (g t) (g u) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      _ ≤ (C : ℝ) * dist t u ^ (r : ℝ) := hg.dist_le t u
      _ ≤ (C : ℝ) * dist s t ^ (r : ℝ) := by
        gcongr
        simpa only [dist_comm] using hut
  rw [dist_projection, codingDist, hmin]
  nlinarith

/-- A real coding function which is Hölder with positive exponent codes a compact metric space
whose whole-space Hausdorff dimension is at most the reciprocal Hölder exponent. -/
theorem dimH_univ_le_of_holder
    {g : C(unitInterval, ℝ)} {C r : ℝ≥0}
    (hg : HolderWith C r g) (hr : 0 < r) :
    dimH (Set.univ : Set (Space g)) ≤ 1 / (r : ℝ≥0∞) := by
  exact BGW.Geometry.Dimension.dimH_univ_le_inv_of_unitInterval_holder_surjective
    (holderWith_projection hg) hr (projection_surjective g)

end BGW.ContinuumTrees.Coding
