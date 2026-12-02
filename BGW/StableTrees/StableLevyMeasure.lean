/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Stable.Power

/-!
# The stable Lévy jump measure

This module defines the positive-jump intensity used by the stable Lévy triple and by
predictable compensation. It identifies truncation by restriction, computes tail masses,
proves σ-finiteness, and shows that the measure is supported on positive jumps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BGW.StableTrees

/-- The stable Lévy measure on positive jumps. Outside `1 < θ < 2`, the totalized density is junk
and can be nonzero; all stable-law probability statements in this module assume that range. On
that range, `levyConst_eq` gives the displayed normalization, and restriction to
`Ioi (truncLevel n)` has the same density as `levyPowTrunc θ n` by `coe_levyPowTrunc`. -/
noncomputable def stableLevyMeasure (θ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun x => ENNReal.ofReal (BGW.Probability.Stable.levyConst θ * x ^ (-1 - θ)))

/-- Restricting the stable Lévy intensity above the `n`-th truncation level gives exactly the
existing finite measure `levyPowTrunc θ n`. -/
theorem stableLevyMeasure_restrict_truncLevel {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (n : ℕ) :
    (stableLevyMeasure θ).restrict (Ioi (BGW.Probability.Stable.truncLevel n)) =
      (BGW.Probability.Stable.levyPowTrunc θ n : Measure ℝ) := by
  rw [stableLevyMeasure, BGW.Probability.Stable.coe_levyPowTrunc hθ,
    restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict_of_subset]
  exact Ioi_subset_Ioi (by unfold BGW.Probability.Stable.truncLevel; positivity)

/-- On the stable range, the total intensity above a positive mark cutoff `u` is
`c_θ u^(-θ)/θ`. -/
theorem stableLevyMeasure_Ioi {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    stableLevyMeasure θ (Ioi u) =
      ENNReal.ofReal (BGW.Probability.Stable.levyConst θ * u ^ (-θ) / θ) := by
  have hc := BGW.Probability.Stable.levyConst_pos hθ.1 hθ.2
  have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
  rw [stableLevyMeasure, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict_of_subset hsub]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt (by linarith [hθ.1]) hu).const_mul _) ?_,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [hθ.1]) hu]
  · congr 1
    ring_nf
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact mul_nonneg hc.le (Real.rpow_nonneg (hu.trans hx).le _)

/-- The stable Lévy measure is σ-finite for every parameter, with no global instance installed. -/
theorem sigmaFinite_stableLevyMeasure (θ : ℝ) : SigmaFinite (stableLevyMeasure θ) := by
  unfold stableLevyMeasure
  infer_instance

/-- The stable Lévy measure assigns zero mass to nonpositive marks. -/
theorem stableLevyMeasure_Iic_zero (θ : ℝ) : stableLevyMeasure θ (Iic 0) = 0 := by
  apply withDensity_absolutelyContinuous _
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
  simp


end BGW.StableTrees
