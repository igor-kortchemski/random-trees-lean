/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.CoveringBounds
public import Mathlib.Topology.MetricSpace.CoveringExponent

/-!
# Hausdorff-dimension bounds from covering exponents

A finite covering coefficient and a nonnegative covering exponent give an upper bound on
Hausdorff dimension. The proof uses finite minimal internal covers and the finite-cover bound
from `CoveringBounds`. Empty and finite sets provide elementary zero-exponent examples.
-/

@[expose] public section

namespace BGW.Geometry.Dimension

open scoped ENNReal NNReal Topology

/-! ## Covering-exponent bounds -/

/-- At a nonzero radius below the diameter, the closed balls centred at the finite minimal cover
have exponent-`d` covering cost at most `2 ^ d * c`. Each ball has radius `ε` and diameter at most
`2 * ε`; the bound combines that mesh with the pinned covering-number estimate. -/
private theorem minimalCover_cost_le
    {X : Type*} [EMetricSpace X]
    {A : Set X} {c : ℝ≥0∞} {d : ℝ}
    (hA : Metric.HasCoveringExponent A c d)
    (hc : c ≠ ∞) (hd : 0 ≤ d) {ε : ℝ≥0}
    (hε : ε ≠ 0) (hε_le : ε ≤ Metric.ediam A) :
    ∑ x ∈ (Metric.finite_minimalCover (ε := ε) (A := A)).toFinset,
      Metric.ediam (Metric.closedEBall x (ε : ℝ≥0∞)) ^ d ≤ 2 ^ d * c := by
  classical
  have hN : Metric.coveringNumber ε A ≠ ⊤ := hA.coveringNumber_ne_top hε hc hd
  have hcard :
      ((Metric.finite_minimalCover (ε := ε) (A := A)).toFinset.card : ℝ≥0∞) =
        (Metric.coveringNumber ε A : ℝ≥0∞) := by
    norm_cast
    rw [← (Metric.finite_minimalCover (ε := ε) (A := A)).encard_eq_coe_toFinset_card,
      Metric.encard_minimalCover hN]
  calc
    ∑ x ∈ (Metric.finite_minimalCover (ε := ε) (A := A)).toFinset,
        Metric.ediam (Metric.closedEBall x (ε : ℝ≥0∞)) ^ d
      ≤ ∑ _x ∈ (Metric.finite_minimalCover (ε := ε) (A := A)).toFinset,
          (2 * (ε : ℝ≥0∞)) ^ d := by
        gcongr with x hx
        exact Metric.ediam_closedEBall_le
    _ = (Metric.coveringNumber ε A : ℝ≥0∞) * (2 * (ε : ℝ≥0∞)) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ (c * (ε : ℝ≥0∞)⁻¹ ^ d) * (2 * (ε : ℝ≥0∞)) ^ d := by
        gcongr
        exact hA.coveringNumber_le ε hε_le
    _ = 2 ^ d * c := by
        calc
          (c * (ε : ℝ≥0∞)⁻¹ ^ d) * (2 * (ε : ℝ≥0∞)) ^ d
              = c * (ε : ℝ≥0∞)⁻¹ ^ d * (2 ^ d * (ε : ℝ≥0∞) ^ d) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hd]
          _ = 2 ^ d * c * ((ε : ℝ≥0∞)⁻¹ * ε) ^ d := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hd]
                ring
          _ = 2 ^ d * c := by
                have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε
                rw [ENNReal.inv_mul_cancel hε0 (by simp), ENNReal.one_rpow, mul_one]

/-- A finite covering coefficient and a nonnegative real covering exponent bound Hausdorff
dimension by the same exponent. The proof uses finite minimal internal covers, converts their
radius `ε` to ball diameter at most `2 * ε`, and obtains finite covering cost at most `2 ^ d * c`
before applying the finite-cover bound `dimH_le_of_finite_covering_liminf_ne_top`. -/
theorem dimH_le_of_hasCoveringExponent
    {X : Type*} [EMetricSpace X]
    {A : Set X} {c : ℝ≥0∞} {d : ℝ}
    (hA : Metric.HasCoveringExponent A c d)
    (hc : c ≠ ∞) (hd : 0 ≤ d) :
    dimH A ≤ ENNReal.ofReal d := by
  classical
  by_cases hdiam : Metric.ediam A = 0
  · rw [(Metric.ediam_eq_zero_iff.mp hdiam).dimH_zero]
    exact zero_le
  let d' : ℝ≥0 := ⟨d, hd⟩
  have hd' : (d' : ℝ) = d := rfl
  let C : ℕ → Finset X := fun n =>
    (Metric.finite_minimalCover (ε := (n : ℝ≥0)⁻¹) (A := A)).toFinset
  have hr : Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹) Filter.atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero
  have hε : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ≥0∞)⁻¹ ≤ Metric.ediam A := by
    filter_upwards [hr.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hdiam))] with n hn
    exact hn.le
  have hbound : dimH A ≤ (d' : ℝ≥0∞) := by
    apply dimH_le_of_finite_covering_liminf_ne_top
      (ι := fun n => C n) (d := d') (l := Filter.atTop)
      (r := fun n : ℕ => 2 * (n : ℝ≥0∞)⁻¹)
      (t := fun n (x : C n) => Metric.closedEBall (x : X) (n : ℝ≥0∞)⁻¹)
    · simpa using ENNReal.Tendsto.const_mul hr (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
    · filter_upwards [] with n x
      exact Metric.ediam_closedEBall_le
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hcover : Metric.IsCover (n : ℝ≥0)⁻¹ A
          (Metric.minimalCover (n : ℝ≥0)⁻¹ A) :=
        Metric.isCover_minimalCover
          (hA.coveringNumber_ne_top (inv_ne_zero hn0) hc hd)
      rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hcover
      intro z hz
      have hz' := hcover hz
      simp only [Set.mem_iUnion] at hz' ⊢
      obtain ⟨y, hy, hz'⟩ := hz'
      refine ⟨⟨y, ?_⟩, ?_⟩
      · simpa only [C, Set.Finite.mem_toFinset] using hy
      · simpa only [ENNReal.coe_inv hn0, ENNReal.coe_natCast] using hz'
    · apply ne_top_of_le_ne_top (show 2 ^ d * c ≠ ∞ by finiteness)
      apply Filter.liminf_le_of_le (by isBoundedDefault)
      intro b hb
      obtain ⟨n, hn, hbn, hn_le⟩ := (hb.and ((Filter.eventually_gt_atTop 0).and hε)).exists
      have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hbn)
      have h := minimalCover_cost_le hA hc hd (inv_ne_zero hn0)
        (by simpa only [ENNReal.coe_inv hn0, ENNReal.coe_natCast] using hn_le)
      apply hn.trans
      rw [(C n).sum_coe_sort (fun x =>
        Metric.ediam (Metric.closedEBall x (n : ℝ≥0∞)⁻¹) ^ (d' : ℝ))]
      convert h using 1
      simp only [C, ENNReal.coe_inv hn0, ENNReal.coe_natCast, hd']
  rw [ENNReal.ofReal_eq_coe_nnreal hd]
  exact hbound

/-- A finite covering coefficient at an `ℝ≥0` exponent bounds Hausdorff dimension by
the coercion of that exponent. This is the nonnegative-exponent client form of the
covering-exponent bridge. -/
theorem dimH_le_of_hasCoveringExponent_nnreal
    {X : Type*} [EMetricSpace X]
    {A : Set X} {c : ℝ≥0∞} {d : ℝ≥0}
    (hA : Metric.HasCoveringExponent A c (d : ℝ))
    (hc : c ≠ ∞) :
    dimH A ≤ (d : ℝ≥0∞) := by
  simpa using dimH_le_of_hasCoveringExponent hA hc d.coe_nonneg

/-! ## Empty, finite, and zero-exponent cases -/

/-- The empty set has covering exponent at every real exponent with coefficient zero: its
diameter is zero and all its covering numbers vanish. -/
theorem hasCoveringExponent_empty
    {X : Type*} [EMetricSpace X] (d : ℝ) :
    Metric.HasCoveringExponent (∅ : Set X) 0 d := by
  refine ⟨by simp, fun ε _ => ?_⟩
  simp

/-- A finite set of finite extended diameter has covering exponent zero with coefficient its
cardinality. The coefficient is finite, and the estimate also holds at zero radius because the zero
real power is one. -/
theorem hasCoveringExponent_finite_zero
    {X : Type*} [EMetricSpace X] {A : Set X}
    (hA : A.Finite) (hdiam : Metric.ediam A < ∞) :
    Metric.HasCoveringExponent A (A.ncard : ℝ≥0∞) 0 := by
  refine ⟨hdiam, fun ε _ => ?_⟩
  calc
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤ (A.encard : ℝ≥0∞) := by
      exact_mod_cast Metric.coveringNumber_le_encard_self A
    _ = (A.ncard : ℝ≥0∞) := by
      rw [← hA.cast_ncard_eq]
      simp
    _ = (A.ncard : ℝ≥0∞) * (ε : ℝ≥0∞)⁻¹ ^ (0 : ℝ) := by simp

/-- A set with finite covering coefficient at exponent zero has Hausdorff dimension zero. This is
the zero-exponent corollary of `dimH_le_of_hasCoveringExponent`. -/
theorem dimH_eq_zero_of_hasCoveringExponent_zero
    {X : Type*} [EMetricSpace X]
    {A : Set X} {c : ℝ≥0∞}
    (hA : Metric.HasCoveringExponent A c 0)
    (hc : c ≠ ∞) :
    dimH A = 0 := by
  apply le_antisymm _ zero_le
  simpa using dimH_le_of_hasCoveringExponent hA hc le_rfl

/-- In a metric space, the compact set `{x, y}` has Hausdorff dimension zero. The proof uses the
finite-set covering-exponent constructor and its zero-exponent corollary, including when `x = y`. -/
theorem dimH_pair_via_coveringExponent
    {X : Type*} [MetricSpace X]
    (x y : X) :
    dimH ({x, y} : Set X) = 0 := by
  apply dimH_eq_zero_of_hasCoveringExponent_zero
    (hasCoveringExponent_finite_zero ((Set.finite_singleton y).insert x)
      (by simpa only [Metric.ediam_pair] using edist_lt_top x y))
  simp

end BGW.Geometry.Dimension
