/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxTail

/-!
# Markov's inequality at the logarithmic barrier
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

private theorem one_le_tsum_natCast_of_ne_zero {f : ℕ → ℕ}
    (h : (∑' n, (f n : ℝ≥0∞)) ≠ 0) : 1 ≤ ∑' n, (f n : ℝ≥0∞) := by
  obtain ⟨n, hn⟩ := not_forall.mp (mt ENNReal.tsum_eq_zero.mpr h)
  have hn' : f n ≠ 0 := by intro h; exact hn (by simp [h])
  exact (show (1 : ℝ≥0∞) ≤ f n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn').trans
    (ENNReal.le_tsum (f := fun k => (f k : ℝ≥0∞)) n)

private theorem measure_ge_le_of_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ≥0∞}
    (hf : Measurable f) {B t : ℝ} (ht : 0 < t)
    (hB : (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal B) :
    μ {ω | ENNReal.ofReal t ≤ f ω} ≤ ENNReal.ofReal (B / t) := by
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr ht))) (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm]
  exact (mul_meas_ge_le_lintegral hf _).trans hB

private theorem tail_le_from_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ → Ω → ℝ≥0∞) (H B G : ℝ → ℝ → Ω → ℝ≥0∞)
    (hmH : ∀ L x, Measurable (H L x)) (hmB : ∀ L x, Measurable (B L x))
    (hmG : ∀ L x, Measurable (G L x))
    (hH₁ : ∀ L x ω, H L x ω ≠ 0 → 1 ≤ H L x ω)
    (hcmp : ∀ L x, ∀ᵐ ω ∂μ, H L x ω = 0 → T x ω ≤ G L x ω + B L x ω)
    {C₁ C₂ C₃ c : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) (h₃ : 0 < C₃) (hc : 0 < c)
    (hH : ∀ L x : ℝ, 1 ≤ ρ * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, H L x ω ∂μ) ≤
        ENNReal.ofReal (C₁ * (1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L)))
    (hB : ∀ L x : ℝ, 1 ≤ ρ * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, B L x ω ∂μ) ≤ ENNReal.ofReal (C₂ * ((1 + ρ * x) *
        Real.exp (ρ * x) / (ρ * L) ^ 2 + Real.exp (ρ * x - c * (ρ * L)))))
    (hG : ∀ L x : ℝ, 1 ≤ ρ * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, G L x ω ^ 2 ∂μ) ≤
        ENNReal.ofReal (C₃ * (1 + ρ * x) * Real.exp (ρ * x + ρ * L) / (ρ * L) ^ 3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      μ {ω | (n : ℝ≥0∞) < T x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2)) := by
  let C := 1 + C₁ + C₂ * (2 * (1 + 4 / c ^ 2)) + C₃ * (4 * Real.exp 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x hx n hn => ?_⟩
  let W := (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hgoal : C * W = C * (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2) := by
    unfold W
    ring
  rw [← hgoal]
  let L := tailLevel n
  by_cases hxL : x ≤ L
  · have hnat : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn2 : 0 < (n : ℝ) / 2 := div_pos hnat (by norm_num)
    let t := ENNReal.ofReal ((n : ℝ) / 2)
    let AH := {ω | (1 : ℝ≥0∞) ≤ H L x ω}
    let AB := {ω | t ≤ B L x ω}
    let AG := {ω | t ≤ G L x ω}
    have hsum : t + t = (n : ℝ≥0∞) := by
      dsimp [t]
      rw [← ENNReal.ofReal_add hn2.le hn2.le,
        show (n : ℝ) / 2 + n / 2 = n by ring, ENNReal.ofReal_natCast]
    have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | (n : ℝ≥0∞) < T x ω} → ω ∈ AH ∪ (AB ∪ AG) := by
      filter_upwards [hcmp L x] with ω hω ht
      by_contra hh
      simp only [Set.mem_union, not_or, AH, AB, AG, Set.mem_ofPred_eq, not_le] at hh
      have hz : H L x ω = 0 := by
        by_contra hz
        exact not_le_of_gt hh.1 (hH₁ L x ω hz)
      exact (not_lt_of_ge ((hω hz).trans ((add_le_add hh.2.2.le hh.2.1.le).trans_eq hsum))) ht
    have hL : 1 ≤ ρ * L := one_le_tailLevel_mul hn
    obtain ⟨htermH, htermB, htermG⟩ := tail_bound_terms hx hn hc
    have hHA : μ AH ≤ ENNReal.ofReal (C₁ * W) := by
      refine (by simpa [AH] using mul_meas_ge_le_lintegral (hmH L x) 1 :
        μ AH ≤ ∫⁻ ω, H L x ω ∂μ).trans ((hH L x hL hx hxL).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      simpa only [show ρ * (x - L) = ρ * x - ρ * L by ring, L, W, mul_assoc,
        mul_div_assoc] using mul_le_mul_of_nonneg_left htermH h₁.le
    have hBA : μ AB ≤ ENNReal.ofReal (C₂ * (2 * (1 + 4 / c ^ 2)) * W) := by
      refine (measure_ge_le_of_lintegral (hmB L x) hn2 (hB L x hL hx hxL)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [mul_div_assoc, mul_assoc C₂]
      exact mul_le_mul_of_nonneg_left htermB h₂.le
    have hGA : μ AG ≤ ENNReal.ofReal (C₃ * (4 * Real.exp 1) * W) := by
      refine (measure_mono (show AG ⊆ {ω | ENNReal.ofReal (((n : ℝ) / 2) ^ 2) ≤
          G L x ω ^ 2} from fun ω hω => ?_)).trans ?_
      · rw [ENNReal.ofReal_pow hn2.le]
        exact pow_le_pow_left' (show t ≤ G L x ω from hω) 2
      · refine (measure_ge_le_of_lintegral ((hmG L x).pow_const 2)
          (sq_pos_of_pos hn2) (hG L x hL hx hxL)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        simpa only [L, W, mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left htermG h₃.le
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hHA ((measure_union_le _ _).trans (add_le_add hBA hGA))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    linarith
  · have hμ : μ {ω | (n : ℝ≥0∞) < T x ω} ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    refine hμ.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    refine (one_le_tail_bound_of_level_lt hn (lt_of_not_ge hxL)).trans ?_
    have h : 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ C₂ * (2 * (1 + 4 / c ^ 2)) by positivity,
      show 0 ≤ C₃ * (4 * Real.exp 1) by positivity]
    exact le_mul_of_one_le_left hW h

end BGW.BranchingRandomWalk.CriticalProgenyMoments
