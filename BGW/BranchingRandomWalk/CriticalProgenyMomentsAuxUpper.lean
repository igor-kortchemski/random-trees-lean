/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBounds

/-!
# Upper-exit expectation for the critical binary walk
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

local notation "R" => sharedShiftCriticalBinaryLawAux

private def upperWeight (L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * (z - L))) * upperBoundary L z

private theorem measurable_upperWeight (L : ℝ) : Measurable (upperWeight L) :=
  (by fun_prop : Measurable (fun z =>
    ENNReal.ofReal (Real.exp (ρ * (z - L))))).mul (measurable_upperBoundary L)

private theorem upperWeight_ge_one {L z : ℝ} (hz : z ∈ Ioi L) : 1 ≤ upperWeight L z := by
  change L < z at hz
  have hz' : z ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hz
  have he : 1 ≤ Real.exp (ρ * (z - L)) :=
    Real.one_le_exp (mul_nonneg rho_pos.le (sub_nonneg.mpr hz.le))
  unfold upperWeight upperBoundary
  rw [ite_eq_right hz', ite_eq_left hz, mul_one, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal he

private theorem upperWeight_step {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, upperWeight L (z + u) ∂intensity R) ≤ upperWeight L z := by
  have he (u : ℝ) : (z + u) - L = (z - L) + u := by ring
  have hm : Measurable (fun u => upperBoundary L (z + u)) :=
    (measurable_upperBoundary L).comp (measurable_const.add measurable_id)
  simp only [upperWeight, he]
  rw [lintegral_tilted_step (z - L) hm, lintegral_upperBoundary hz]
  simp only [upperBoundary, ite_eq_left hz, le_refl]

private theorem upperWeight_le {L x : ℝ} (hx : x ∈ Icc 0 L) (hLρ : 1 ≤ ρ * L) :
    upperWeight L x ≤ ENNReal.ofReal ((1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L)) := by
  have haρ : ρ ≤ a := by rw [a_eq]; linarith [rho_lt_half]
  have hL : 0 < L := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos rho_pos.le hh]
  have hprofile : upperProfile L x ≤ (1 + ρ * x) / (ρ * L) := by
    unfold upperProfile
    have hρL := mul_pos rho_pos hL
    have ha := a_pos
    have hx0 := hx.1
    apply (div_le_div_iff₀ (by positivity) hρL).2
    calc
      (1 + a * x) * (ρ * L) = (ρ * (1 + a * x)) * L := by ring
      _ ≤ (a * (1 + ρ * x)) * L :=
        mul_le_mul_of_nonneg_right (by nlinarith only [haρ]) hL.le
      _ ≤ (1 + ρ * x) * (2 + a * L) := by
        have := mul_nonneg rho_pos.le hx0
        nlinarith
  simp only [upperWeight, upperBoundary, ite_eq_left hx]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (1 + ρ * x), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hprofile (Real.exp_nonneg _)

private theorem upper_exit_bound {L x : ℝ} (hx : x ∈ Icc 0 L) (hLρ : 1 ≤ ρ * L)
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount (Icc 0 L) (Ioi L) (fun _ _ _ => True) n p.1 p.2)) :
    (∫⁻ ω, ∑' n, ((testedGeneration ω
      (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) n).card : ℝ≥0∞) ∂P) ≤
      ENNReal.ofReal ((1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L)) := by
  refine le_trans ?_ (upperWeight_le hx hLρ)
  refine lintegral_tsum_exit_le (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ?_ ?_
  · intro n
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    change Measurable (fun ω : ReproductionField =>
      exitCount (Icc 0 L) (Ioi L) (fun _ _ _ => True) n x ω)
    simpa only [Function.comp_def] using (hm n).comp hmx
  · intro n
    have hd : Disjoint (Icc 0 L) (Ioi L) :=
      disjoint_left.mpr fun _ hz hz' => not_lt_of_ge hz.2 hz'
    exact lintegral_exitCount_unmarked_le hd hm (measurable_upperWeight L)
      (fun _ hz => upperWeight_ge_one hz) (fun _ hz => upperWeight_step hz) n x


end BGW.BranchingRandomWalk.CriticalProgenyMoments
