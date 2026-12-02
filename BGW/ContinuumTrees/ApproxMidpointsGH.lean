/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RealTree

/-!
# Approximate midpoints and Gromov–Hausdorff distance

Approximate midpoints transfer between compact metric spaces with a loss controlled by their
Gromov–Hausdorff distance.  The resulting properties define closed subsets of `GHSpace`.
-/

@[expose] public section

noncomputable section

open Metric Set Topology Filter
open GromovHausdorff
open BGW.ContinuumTrees.RealTree

universe u v

namespace BGW.ContinuumTrees.ApproxMidpointsGH

private theorem ApproxMidpoints.mono' {X : Type u} [MetricSpace X] {ε η : ℝ}
    (h : ApproxMidpoints ε X) (hεη : ε ≤ η) : ApproxMidpoints η X := by
  intro x y
  obtain ⟨m, hm⟩ := h x y
  exact ⟨m, hm.1.trans (by linarith), hm.2.trans (by linarith)⟩

private theorem approxMidpoints_of_forall_pos_add {X : Type u} [MetricSpace X] [CompactSpace X]
    {ε : ℝ} (h : ∀ δ > 0, ApproxMidpoints (ε + δ) X) : ApproxMidpoints ε X := by
  intro x y
  choose m hm using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity) x y
  obtain ⟨z, -, φ, hφ, hz⟩ := isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (m n))
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have key : ∀ (f : X → ℝ), Continuous f →
      (∀ n, |f (m n) - dist x y / 2| ≤ ε + 1 / ((n : ℝ) + 1)) →
      |f z - dist x y / 2| ≤ ε := by
    intro f hf hb
    have hfz : Tendsto (fun n ↦ f (m (φ n))) atTop (𝓝 (f z)) :=
      (hf.tendsto z).comp hz
    have habs : Tendsto (fun n ↦ |f (m (φ n)) - dist x y / 2|) atTop
        (𝓝 |f z - dist x y / 2|) := (hfz.sub_const _).abs
    have hlim : Tendsto (fun n : ℕ ↦ ε + 1 / ((φ n : ℝ) + 1)) atTop
        (𝓝 (ε + 0)) := tendsto_const_nhds.add hε
    have hlim' : Tendsto (fun n : ℕ ↦ ε + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 ε) := by
      simpa using hlim
    exact le_of_tendsto_of_tendsto' habs hlim' (fun n ↦ hb (φ n))
  exact ⟨z, key (dist x) (continuous_const.dist continuous_id) (fun n ↦ (hm n).1),
    key (fun w ↦ dist w y) (continuous_id.dist continuous_const) (fun n ↦ (hm n).2)⟩

/-- Midpoint transfer across a non-strict GH estimate (blueprint §4;
[CurienKortchemski2014] l. 1027--1031). Mathlib's `ghDist` is the infimum of Hausdorff distances of
isometric copies. A common realization with Hausdorff error `g` therefore moves
an `ε`-midpoint with error at most `ε + 3g`: `g` at each endpoint match (`g` in total
after halving the endpoint distance), and `2g` from matching the selected midpoint.
Equivalently, distortion `D = 2g` contributes `3D / 2`. The non-strict
form is true by approximating the Hausdorff error from above; no strict GH
hypothesis is needed. -/
theorem approxMidpoints_of_ghDist_le
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (g ε : ℝ)
    (hXY : ghDist X Y ≤ g) (hY : ApproxMidpoints ε Y) :
    ApproxMidpoints (ε + 3 * g) X := by
  apply approxMidpoints_of_forall_pos_add
  intro δ hδ
  obtain ⟨Φ, Ψ, hΦ, hΨ, hdist⟩ := ghDist_eq_hausdorffDist X Y
  have hHD : hausdorffDist (range Φ) (range Ψ) < g + δ / 3 := by
    rw [← hdist]
    linarith
  have hfin : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  intro x y
  obtain ⟨-, ⟨x', rfl⟩, hx⟩ :=
    exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) hHD hfin
  obtain ⟨-, ⟨y', rfl⟩, hy⟩ :=
    exists_dist_lt_of_hausdorffDist_lt (mem_range_self y) hHD hfin
  obtain ⟨m', hm'⟩ := hY x' y'
  obtain ⟨-, ⟨m, rfl⟩, hm⟩ :=
    exists_dist_lt_of_hausdorffDist_lt' (mem_range_self m') hHD hfin
  refine ⟨m, ?_⟩
  have hD := dist_dist_dist_le (Φ x) (Φ y) (Ψ x') (Ψ y')
  have hM₁ := dist_dist_dist_le (Φ x) (Φ m) (Ψ x') (Ψ m')
  have hM₂ := dist_dist_dist_le (Φ m) (Φ y) (Ψ m') (Ψ y')
  rw [Real.dist_eq, hΦ.dist_eq, hΨ.dist_eq] at hD hM₁ hM₂
  have hD' : |dist x y - dist x' y'| < 2 * (g + δ / 3) :=
    hD.trans_lt ((add_lt_add hx hy).trans_eq (by ring))
  have hM₁' : |dist x m - dist x' m'| < 2 * (g + δ / 3) :=
    hM₁.trans_lt ((add_lt_add hx hm).trans_eq (by ring))
  have hM₂' : |dist m y - dist m' y'| < 2 * (g + δ / 3) :=
    hM₂.trans_lt ((add_lt_add hm hy).trans_eq (by ring))
  rw [abs_lt] at hD' hM₁' hM₂'
  simp only [abs_le] at hm' ⊢
  constructor <;> constructor <;> linarith [hm'.1.1, hm'.1.2, hm'.2.1, hm'.2.2]

/-- The subset of `GHSpace` represented by spaces having `ε`-approximate
midpoints (blueprint §4). `GHSpace.Rep` supplies a canonical
nonempty compact representative. -/
def ghApproxMidpoints (ε : ℝ) : Set GHSpace :=
  {p | ApproxMidpoints ε p.Rep}

/-- Approximate-midpoint classes are closed in `GHSpace` (blueprint §4). The intended
proof uses `approxMidpoints_of_ghDist_le` on a
convergent sequence and compactness to remove the additional vanishing error.
The real-valued tolerance includes the positive rational tolerances used there. -/
theorem isClosed_ghApproxMidpoints (ε : ℝ) : IsClosed (ghApproxMidpoints ε) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hpq
  change ApproxMidpoints ε q.Rep
  apply approxMidpoints_of_forall_pos_add
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hpq (δ / 3) (by positivity)
  have hXY : ghDist q.Rep (p N).Rep ≤ dist (p N) q := by
    rw [← dist_ghDist, dist_comm]
  have h := approxMidpoints_of_ghDist_le (dist (p N) q) ε hXY (hp N)
  apply ApproxMidpoints.mono' h
  have := hN N le_rfl
  linarith

/-- The GH class of a compact space lies in the approximate-midpoint class exactly when the
space has approximate midpoints: `X` and the representative of its class are isometric, and
approximate midpoints are invariant under isometry. -/
theorem mem_ghApproxMidpoints_toGHSpace
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] (ε : ℝ) :
    toGHSpace X ∈ ghApproxMidpoints ε ↔ ApproxMidpoints ε X := by
  have hclass : toGHSpace X = toGHSpace (toGHSpace X).Rep := by
    rw [GHSpace.toGHSpace_rep]
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 hclass
  exact ⟨fun h ↦ h.of_isometryEquiv e.symm, fun h ↦ h.of_isometryEquiv e⟩

/-- Countable-intersection form of `hasMidpoints_of_approx`: checking
every positive rational tolerance suffices (blueprint §4). -/
theorem hasMidpoints_of_forall_rat_approx
    {X : Type u} [MetricSpace X] [CompactSpace X]
    (h : ∀ ε : ℚ, 0 < ε → ApproxMidpoints (ε : ℝ) X) :
    HasMidpoints X := by
  apply hasMidpoints_of_approx
  intro ε hε
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
  exact ApproxMidpoints.mono' (h q (by exact_mod_cast hq)) hqε.le

end BGW.ContinuumTrees.ApproxMidpointsGH
