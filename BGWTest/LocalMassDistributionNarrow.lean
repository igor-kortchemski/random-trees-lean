/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.LocalMassDistribution
public import BGW.Geometry.Dimension.HausdorffBounds

/-!
# Narrow checks for local mass distribution

These examples check the outer-measure stratum interface and the concrete half-Lebesgue interval
application, with the independent interval upper bound giving equality.
-/

@[expose] public section

namespace BGW.Geometry.Dimension

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The extraction theorem applies to an arbitrary set, without a measurability hypothesis. -/
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {d : ℝ≥0} {s : Set X}
    (hbound : ∀ᵐ x ∂μ.restrict s, ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r ≤ ε →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ))
    (hμ : 0 < μ s) :
    ∃ (ε : ℝ) (t : Set X), 0 < ε ∧ t ⊆ s ∧ 0 < μ t ∧
      ∀ u : Set X, Metric.ediam u ≤ ENNReal.ofReal ε →
        μ.restrict t u ≤ Metric.ediam u ^ (d : ℝ) :=
  exists_pos_measure_stratum_restrict_le_ediam_rpow hbound hμ

private theorem half_volume_closedBall (x r : ℝ) (_hr : 0 < r) :
    ((2 : ℝ≥0∞)⁻¹ • volume) (Metric.closedBall x r) = ENNReal.ofReal r := by
  rw [Measure.smul_apply, Real.volume_closedBall, smul_eq_mul,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)

private theorem half_volume_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < ((2 : ℝ≥0∞)⁻¹ • volume) (Icc a b) := by
  rw [Measure.smul_apply, Real.volume_Icc, smul_eq_mul]
  exact ENNReal.mul_pos (by simp) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

private theorem one_le_dimH_Icc_half_volume {a b : ℝ} (hab : a < b) :
    (1 : ℝ≥0∞) ≤ dimH (Icc a b) := by
  apply le_dimH_of_ae_small_closedBall_mass_bound
    (μ := (2 : ℝ≥0∞)⁻¹ • volume) (d := 1) (s := Icc a b)
  · apply Eventually.of_forall
    intro x
    refine ⟨1, zero_lt_one, fun r hr _ => ?_⟩
    rw [half_volume_closedBall x r hr]
    simp
  · exact half_volume_Icc_pos hab

/-- Half Lebesgue measure supplies the lower bound, and the existing interval bound supplies
the upper bound. -/
example {a b : ℝ} (hab : a < b) : dimH (Icc a b) = 1 :=
  le_antisymm (dimH_Icc hab).le (one_le_dimH_Icc_half_volume hab)

end BGW.Geometry.Dimension
