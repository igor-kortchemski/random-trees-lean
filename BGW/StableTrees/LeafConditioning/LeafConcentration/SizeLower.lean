/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.StableTrees.LeafConditioning.StableAnalysis.Consequences
import BGW.Analysis.RegularVariation.Bridges
import BGW.StableTrees.Scalar.ForestBounds

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafConcentration.SizeLower.lean`.

# Leaf concentration: polynomial lower bound for the size mass
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafConcentration.SizeLower

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.Attraction BGW.Analysis.RegularVariation
open BGW.Analysis.RegularVariation.SlowVariation
open scoped Topology

/-- Polynomial size-mass lower bound without the aperiodicity assumption.
The restriction to positive-mass sizes is necessary for periodic offspring laws. -/
theorem sizeProb_poly_lower_of_admissible {μ : PMF ℕ} {θ : ℝ} (_hc : IsCritical μ) (_hne : μ 1 ≠ 1)
    (hDA : ∃ b, StableDomain μ θ b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 →
      (n : ℝ) ^ (-(1 / θ + 2)) ≤ (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
  obtain ⟨a, ha⟩ := hDA
  obtain ⟨c, C, hc, _hC, hb⟩ := Scalar.tree_size_asymp ha
  have hslow : SlowlyVarying (fun x : ℝ => |a ⌊x⌋₊ / x ^ (1 / θ)|) := by
    intro c hc
    simpa only [← abs_div, abs_one] using ((Scalar.slowlyVarying ha) c hc).abs
  have hs := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
    (continuous_abs.measurable.comp (measurable_floor_ratio a (1 / θ)))
    (fun _ _ => abs_nonneg _) hslow (ε := 1) zero_lt_one
  have hs' : Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) *
      (a n / (n : ℝ) ^ (1 / θ))) atTop (𝓝 0) := by
    apply (hs.comp tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Nat.floor_natCast]
    rw [abs_of_nonneg (div_nonneg (ha.pos n hn).le (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
  have hsmall := hs'.eventually
    (eventually_lt_nhds (show 0 < c by positivity))
  have hev : ∀ᶠ n : ℕ in atTop,
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → (n : ℝ) ^ (-(1 / θ + 2)) ≤
      (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hs hn1 hadm
    have hn := (hb n hn1 hadm).1
    have hnpos' : 0 < (n : ℝ) * a n :=
      mul_pos (by exact_mod_cast hn1) (ha.pos n hn1)
    have hlo : c ≤ (n : ℝ) * a n *
        (bienaymeLaw μ.toMeasure).real (sizeEvent n) :=
      by simpa only [mul_comm] using (div_le_iff₀ hnpos').1 hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have heq : (n : ℝ) * a n * (n : ℝ) ^ (-(1 / θ + 2)) =
        (n : ℝ) ^ (-1 : ℝ) * (a n / (n : ℝ) ^ (1 / θ)) := by
      calc
        (n : ℝ) * a n * (n : ℝ) ^ (-(1 / θ + 2)) =
            a n * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / θ + 2))) := by
          rw [Real.rpow_one]; ring
        _ = a n * (n : ℝ) ^ (1 + -(1 / θ + 2)) := by rw [Real.rpow_add hnpos]
        _ = a n * (n : ℝ) ^ (-1 + -(1 / θ)) := by congr 2; ring
        _ = (n : ℝ) ^ (-1 : ℝ) * (a n / (n : ℝ) ^ (1 / θ)) := by
          rw [Real.rpow_add hnpos]
          simp only [Real.rpow_neg hnpos.le, div_eq_mul_inv]
          ring
    apply (mul_le_mul_iff_right₀ (mul_pos hnpos (ha.pos n hn1))).1
    rw [heq]
    exact hs.le.trans hlo
  exact eventually_atTop.1 hev

/-- The local limit constant dominates the extra inverse power eventually. -/
theorem sizeProb_poly_lower {μ : PMF ℕ} {θ : ℝ} (_hc : IsCritical μ) (_hne : μ 1 ≠ 1)
    (hap : Aperiodic μ) (hDA : ∃ b, StableDomain μ θ b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (-(1 / θ + 2)) ≤ (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
  obtain ⟨a, ha⟩ := hDA
  obtain ⟨N, hN⟩ := sizeProb_poly_lower_of_admissible _hc _hne ⟨a, ha⟩
  obtain ⟨M, hM⟩ := sizeProb_ne_zero_eventually ha hap
  exact ⟨max N M, fun n hn => hN n ((le_max_left _ _).trans hn)
    (hM n ((le_max_right _ _).trans hn))⟩

end BGW.StableTrees.LeafConditioning.LeafConcentration.SizeLower
