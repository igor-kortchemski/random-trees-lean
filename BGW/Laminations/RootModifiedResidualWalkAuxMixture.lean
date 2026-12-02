/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Integral estimate for a mixture over countably many sizes
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology

noncomputable section

namespace BGW.Laminations.RootModifiedResidualWalk

private theorem abs_integral_le_of_fiber_bounds {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (M : X → ℕ) (hM : Measurable M)
    (g : X → ℝ) (hg : Integrable g P) (C : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (K : ℕ)
    (hC : ∀ x, ‖g x‖ ≤ C)
    (hK : ∀ m, K ≤ m → P {x | M x = m} ≠ 0 →
      ‖∫ x, g x ∂P[|{x | M x = m}]‖ ≤ ε) :
    ‖∫ x, g x ∂P‖ ≤ ε + C * (P {x | M x < K}).toReal := by
  let S : ℕ → Set X := fun m => {x | M x = m}
  let G : Set X := {x | K ≤ M x}
  have hS (m : ℕ) : MeasurableSet (S m) := hM (measurableSet_singleton m)
  have hG : MeasurableSet G := hM (MeasurableSet.of_discrete : MeasurableSet (Ici K))
  have hUnion : (⋃ m : Ici K, S m) = G := by
    ext x
    simp only [S, G, mem_iUnion, mem_ofPred_eq, Subtype.exists, mem_Ici]
    exact ⟨fun ⟨m, hm, hx⟩ => hx ▸ hm, fun hx => ⟨M x, hx, rfl⟩⟩
  have hdisj : Pairwise (Disjoint on (fun m : Ici K => S m)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext (hi.symm.trans hj))
  have hnorm := hasSum_integral_iUnion (μ := P) (f := g)
    (fun m : Ici K => hS m) hdisj hg.integrableOn
  have hmass : HasSum (fun m : Ici K => (P (S m)).toReal) (P G).toReal := by
    have hsum := hasSum_integral_iUnion (μ := P) (f := fun _ : X => (1 : ℝ))
      (fun m : Ici K => hS m) hdisj (integrable_const 1).integrableOn
    simpa [hUnion, integral_const, measureReal_def] using hsum
  have hterm (m : Ici K) : ‖∫ x in S m, g x ∂P‖ ≤ ε * (P (S m)).toReal := by
    by_cases hm : P (S m) = 0
    · rw [Measure.restrict_eq_zero.mpr hm]
      simp [hm]
    · have hcond := hK m m.2 hm
      have hreal := (ENNReal.toReal_pos hm (measure_ne_top P _))
      change ‖∫ x, g x ∂P[|S m]‖ ≤ ε at hcond
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hreal,
        mul_comm, ← div_eq_mul_inv, div_le_iff₀ hreal] at hcond
      exact hcond
  have hgood : ‖∫ x in G, g x ∂P‖ ≤ ε := by
    rw [← hUnion, ← hnorm.tsum_eq]
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
        (hmass.summable.mul_left ε)
    · refine (Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
          (hmass.summable.mul_left ε)) (hmass.summable.mul_left ε)).trans ?_
      rw [tsum_mul_left, hmass.tsum_eq]
      exact mul_le_of_le_one_right hε (by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := G)))
  have hbad : ‖∫ x in Gᶜ, g x ∂P‖ ≤ C * (P {x | M x < K}).toReal := by
    have he : Gᶜ = {x | M x < K} := by ext x; simp [G]
    rw [← he]
    exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top P _)
      (ae_of_all _ hC)
  rw [← integral_add_compl hG hg]
  exact (norm_add_le _ _).trans (add_le_add hgood hbad)

end BGW.Laminations.RootModifiedResidualWalk
