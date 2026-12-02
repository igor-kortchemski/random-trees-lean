/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.DensityPositive
public import BGW.StableTrees.KendallAdapter

/-! # Strict positivity of the Gamma factor in Kendall's identity

The stable density positivity theorem is re-exported from `Scalar.DensityPositive`.
-/

@[expose] public section

namespace BGW.StableTrees

/-- Strict positivity of the Gamma factor: `Γ_a(x) > 0` for `a < 1`, `x > 0`; with
`continuousOn_gammaA` and `gammaA_nonneg` this completes the item. -/
theorem gammaA_pos {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    0 < gammaA θ a x := by
  have ht : 0 < 1 - a := sub_pos.mpr ha
  unfold gammaA qKernel stableDensityAt
  exact div_pos (mul_pos (by linarith [hθ.1])
    (mul_pos (div_pos hx ht)
      (mul_pos (Real.rpow_pos_of_pos ht _) (stableDensity_pos hθ _))))
    (sizeTailKernel_pos hθ ht hx)

end BGW.StableTrees
