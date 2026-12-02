/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.StableKernel.Power
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Fréchet CDF of the largest jump of a stable process

The limit CDF `u ↦ exp(u^(-θ) / Γ(1 - θ))` (for `u > 0`, and `0` for `u ≤ 0`) of the normalized
second maximum degree in [Kortchemski2015NongenericTrees], with its elementary properties. It is
shared by the non-generic fluctuation and attached-forest results.
-/

@[expose] public section

namespace BGW.LocallyFinite

open Filter
open scoped Topology

noncomputable section

/-- The limit CDF of the normalized second maximum in
[Kortchemski2015NongenericTrees], `thmintro:1`(ii): `exp(u^(-θ) / Γ(1 - θ))` for `u > 0`, and
`0` for `u ≤ 0`, its continuous extension at zero. See `nongeneric_secondMaxDegree_frechet`;
its stable-process identification is checked privately. Junk value outside `1 < θ < 2`. -/
def stableMaxJumpCDF (θ u : ℝ) : ℝ :=
  if 0 < u then Real.exp (u ^ (-θ) / Real.Gamma (1 - θ)) else 0

/-- The Fréchet CDF on the positive half-line. -/
@[simp] theorem stableMaxJumpCDF_of_pos {θ u : ℝ} (hu : 0 < u) :
    stableMaxJumpCDF θ u = Real.exp (u ^ (-θ) / Real.Gamma (1 - θ)) := by
  simp [stableMaxJumpCDF, hu]

/-- The Fréchet CDF vanishes on the nonpositive half-line, in particular at zero. -/
@[simp] theorem stableMaxJumpCDF_of_nonpos {θ u : ℝ} (hu : u ≤ 0) :
    stableMaxJumpCDF θ u = 0 := by
  simp [stableMaxJumpCDF, hu]

/-- For `1 < θ < 2` the value at zero is the continuous extension of the source formula:
`exp(u^(-θ) / Γ(1 - θ)) → 0` as `u → 0⁺`, since `Γ(1 - θ) < 0`. -/
theorem tendsto_stableMaxJumpCDF_zero {θ : ℝ} (h1 : 1 < θ) (h2 : θ < 2) :
    Tendsto (stableMaxJumpCDF θ) (𝓝[>] 0) (𝓝 0) := by
  have hGpos := BGW.Analysis.StableKernel.Gamma_neg_pos h1 h2
  have hG : Real.Gamma (1 - θ) = -θ * Real.Gamma (-θ) := by
    have h := Real.Gamma_add_one (s := -θ) (by linarith)
    convert h using 1
    ring
  have hGneg : Real.Gamma (1 - θ) < 0 := by rw [hG]; nlinarith
  have hp := tendsto_rpow_neg_nhdsGT_zero (show -θ < 0 by linarith)
  have hd : Tendsto (fun u : ℝ => u ^ (-θ) / Real.Gamma (1 - θ)) (𝓝[>] 0) atBot := by
    have hh := (tendsto_const_mul_atBot_of_neg (inv_neg''.2 hGneg)).2 hp
    simpa only [div_eq_mul_inv, mul_comm] using hh
  apply Tendsto.congr' ?_ (Real.tendsto_exp_atBot.comp hd)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (stableMaxJumpCDF_of_pos hu).symm

/-- For `1 < θ < 2` the Fréchet CDF is continuous on `ℝ`, so convergence at every real `u` is
convergence in distribution. -/
theorem continuous_stableMaxJumpCDF {θ : ℝ} (h1 : 1 < θ) (h2 : θ < 2) :
    Continuous (stableMaxJumpCDF θ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hc : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x := continuousAt_const
    apply hc.congr
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (stableMaxJumpCDF_of_nonpos hy.le).symm
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · apply Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (stableMaxJumpCDF_of_nonpos le_rfl).trans (stableMaxJumpCDF_of_nonpos hy).symm
    · change Tendsto (stableMaxJumpCDF θ) (𝓝[Set.Ici 0] 0) (𝓝 (stableMaxJumpCDF θ 0))
      rw [stableMaxJumpCDF_of_nonpos le_rfl]
      have hs : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
        ext y
        simp only [Set.mem_Ici, Set.mem_insert_iff, Set.mem_Ioi]
        constructor
        · intro hy
          rcases lt_or_eq_of_le hy with h | h
          · exact Or.inr h
          · exact Or.inl h.symm
        · rintro (rfl | hy)
          · exact le_rfl
          · exact hy.le
      rw [hs, nhdsWithin_insert]
      exact Filter.Tendsto.sup
        (by simpa using (tendsto_pure_nhds (stableMaxJumpCDF θ) (0 : ℝ)))
        (tendsto_stableMaxJumpCDF_zero h1 h2)
  · have hc : ContinuousAt (fun u : ℝ => Real.exp (u ^ (-θ) / Real.Gamma (1 - θ))) x :=
      Real.continuous_exp.continuousAt.comp
        ((Real.continuousAt_rpow_const x (-θ) (Or.inl hx.ne')).div_const _)
    apply hc.congr
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (stableMaxJumpCDF_of_pos hy).symm

end

end BGW.LocallyFinite
