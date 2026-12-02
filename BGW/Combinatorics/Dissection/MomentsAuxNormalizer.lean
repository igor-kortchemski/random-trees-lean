/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MarkedConditioning.LeafOnly
public import BGW.StableTrees.OffspringMean
import BGW.StableTrees.CriticalSupport
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.GeneralA.Asymptotic
import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Uniform lower bounds for the admissible leaf normalizer

The finite-variance leaf local limit gives the estimate along every sufficiently
large admissible residue class. Positivity treats the finitely many remaining
admissible sizes.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning

namespace BGW.Combinatorics.Dissection.MomentsAuxNormalizer

/-- Exponential moments give a finite second moment for the centred offspring step. -/
theorem integrable_step_sq_of_exp (μ : PMF ℕ)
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
    · apply (integrable_const (Real.exp t)).mono'
        (measurable_of_countable _).aestronglyMeasurable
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
  have hDA := Scalar.stableDomain_of_finiteVariance hc hne
    (memLp_offspring_of_integrable_sq hvar)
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

/-- Uniform inverse-polynomial lower bound at every positive admissible leaf count. -/
theorem uniform_leafNormalizer_lower (μ : PMF ℕ)
    (hc : IsCritical μ) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 0 < leafOnlyNormalizer μ n →
      d ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (leafOnlyNormalizer μ n).toReal := by
  obtain ⟨d, hd, he⟩ := eventually_leafNormalizer_lower μ hc hμ1 hexp
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let V : ℕ → ℝ := fun n => if 0 < leafOnlyNormalizer μ n then
    (n : ℝ) ^ (3 / 2 : ℝ) * (leafOnlyNormalizer μ n).toReal else 1
  have hV (n : ℕ) : 0 < V n := by
    dsimp [V]
    split_ifs with h
    · obtain ⟨t, _⟩ := (leafOnlyNormalizer_pos_iff μ n).mp h
      have hn : 0 < n := by
        cases n with
        | zero =>
          have hsize := BGW.PlaneTree.size_add_one_le_two_mul_degreeCount_zero t.1 t.2.2
          rw [t.2.1] at hsize
          omega
        | succ n => exact Nat.succ_pos n
      exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
        (ENNReal.toReal_pos h.ne' (leafOnlyNormalizer_ne_top μ n))
    · norm_num
  let m := (Finset.range (N + 1)).inf' ⟨0, by simp⟩ V
  have hm : 0 < m := by
    dsimp [m]
    exact (Finset.lt_inf'_iff _).2 fun n _ => hV n
  refine ⟨min d m, lt_min hd hm, fun n hpos => ?_⟩
  by_cases hn : N ≤ n
  · exact (min_le_left _ _).trans (hN n hn hpos)
  · have hnm : m ≤ V n := by
      dsimp [m]
      exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    exact (min_le_right _ _).trans (by simpa only [V, hpos, ↓reduceIte] using hnm)

end BGW.Combinatorics.Dissection.MomentsAuxNormalizer
