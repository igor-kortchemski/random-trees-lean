/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.Dissection.Law
import BGW.StableTrees.OffspringMean
import BGW.StableTrees.CriticalSupport
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.GeneralA.Asymptotic
import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The conditioning mass on admissible polygon sizes

The finite-variance leaf local limit supplies a polynomial lower bound on the exact
leaf mass. Its lattice restriction follows from positivity of the conditioning event.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning
open scoped ENNReal Topology

namespace BGW.Combinatorics.Dissection.RandomThresholdAux

private theorem leafNormalizer_pos (μ : PMF ℕ)
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) : 0 < leafOnlyNormalizer μ n := by
  apply (leafOnlyNormalizer_pos_iff_dissection μ (hc.apply_zero_ne_zero hne) hn).2
  rwa [← clockwiseDissectionNormalizer_eq]

private theorem integrable_step_sq_of_exp (μ : PMF ℕ)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) := by
  obtain ⟨t, ht, hexp⟩ := hexp
  have hX : Integrable (fun k : ℕ => ((k : ℝ) - 1) ^ 2) μ.toMeasure := by
    apply integrable_pow_of_integrable_exp_mul (X := fun k : ℕ => (k : ℝ) - 1) ht.ne' _ _ 2
    · convert hexp.const_mul (Real.exp (-t)) using 1
      funext k
      rw [← Real.exp_add]
      congr 1
      ring
    · apply (integrable_const (Real.exp t)).mono' (measurable_of_countable _).aestronglyMeasurable
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [stepLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  simpa only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hX

private theorem eventually_leafNormalizer_lower (μ : PMF ℕ)
    (hc : IsCritical μ) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      0 < leafOnlyNormalizer μ n →
        d ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (leafOnlyNormalizer μ n).toReal := by
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  have hvar := integrable_step_sq_of_exp μ hexp
  have hDA := Scalar.stableDomain_of_finiteVariance hc hne (memLp_offspring_of_integrable_sq hvar)
  let g := arithFactor μ {0}
  have hg : 0 < g := GeneralA.Arithmetic.arithFactor_pos hc hne {0}
  have hσ := DomainCriterion.variance_pos_of_integrable_sq
    (stableDomain_isStableAttracted hDA) (integrable_stepLaw hc) hvar
  let L : ℝ := (g : ℝ) * Real.sqrt (2 * (μ 0).toReal) /
    (2 * Real.sqrt (Probability.RandomWalk.variance (stepLaw μ)) * Real.sqrt Real.pi)
  have h0 : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hlim := (GeneralA.Asymptotic.thm81_finiteVariance_leaves hc hne hvar).2
  have he : ∀ᶠ j : ℕ in atTop,
      L / 2 < ((g * j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * leafProb μ (g * j + 1) :=
    hlim.eventually (lt_mem_nhds (by linarith : L / 2 < L))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp he
  refine ⟨L / 2, half_pos hL, eventually_atTop.mpr ⟨g * J + 1, ?_⟩⟩
  intro n hn hpos
  have hn1 : 1 ≤ n := by omega
  have hprob : leafProb μ n = (leafOnlyNormalizer μ n).toReal := by
    exact congrArg ENNReal.toReal (bienaymeLaw_leafCountEvent μ hμ1 n)
  have hdvd : g ∣ n - 1 := by
    by_contra hd
    have hz := LeafMass.Arithmetic.leafProb_eq_zero_of_not_dvd hc hne hd
    rw [Nat.sub_add_cancel hn1, hprob] at hz
    exact (ENNReal.toReal_pos hpos.ne' (leafOnlyNormalizer_ne_top μ n)).ne' hz
  obtain ⟨j, hj⟩ := hdvd
  have hnj : n = g * j + 1 := by omega
  have hjJ : J ≤ j := by
    by_contra! hh
    have hlt := Nat.mul_lt_mul_of_pos_left hh hg
    omega
  have hh := (hJ j hjJ).le
  rw [← hnj, hprob] at hh
  exact hh

end BGW.Combinatorics.Dissection.RandomThresholdAux
