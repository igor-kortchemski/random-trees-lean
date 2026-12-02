/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.Extinction
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Real

/-!
# Survival probabilities for general offspring laws

For any offspring probability mass function, this module defines the real generating function and
the probability of survival to a given generation, and proves their basic recursion, bounds and
monotonicity. The public names in `BGW.StableTrees.Survival` are compatibility names retained for
existing stable-tree clients; this module is their sole physical home.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace BGW.StableTrees.Survival

/-- The real offspring generating function `g(s) = ∑ μ(k) s^k`. Unlike the clamped `pgfReal`,
this directly evaluates a real series and does not clamp negative arguments. The `tsum` default is
zero when that series is nonsummable; on `[0,1]` the series converges. -/
noncomputable def realGF (μ : PMF ℕ) (s : ℝ) : ℝ := ∑' k : ℕ, (μ k).toReal * s ^ k

/-- Survival to generation `k`: the BGW tree has a vertex at depth `≥ k`, i.e. generation `k`
is nonempty.  `survivalProb μ 0 = 1`. -/
noncomputable def survivalProb (μ : PMF ℕ) (k : ℕ) : ℝ :=
  (BGW.LocallyFinite.bienaymeLaw μ.toMeasure).real (BGW.LocallyFinite.extinctBy k)ᶜ

private theorem realGF_eq_toReal_offspringGF (μ : PMF ℕ) {s : ℝ} (hs : 0 ≤ s) :
    realGF μ s = (BGW.offspringGF μ.toMeasure (ENNReal.ofReal s)).toReal := by
  rw [BGW.offspringGF, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs]
    rw [PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)]
  · intro k
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- Survival in terms of the iterated generating function. -/
theorem survivalProb_eq_one_sub_iterate (μ : PMF ℕ) (k : ℕ) :
    survivalProb μ k = 1 - ((BGW.offspringGF μ.toMeasure)^[k] 0).toReal := by
  rw [survivalProb, probReal_compl_eq_one_sub
    (BGW.LocallyFinite.measurableSet_extinctBy k)]
  change 1 - ((BGW.LocallyFinite.bienaymeLaw μ.toMeasure)
    (BGW.LocallyFinite.extinctBy k)).toReal = _
  rw [BGW.LocallyFinite.bienaymeLaw_extinctBy]

/-- Survival to generation zero has probability one. -/
theorem survivalProb_zero (μ : PMF ℕ) : survivalProb μ 0 = 1 := by
  rw [survivalProb_eq_one_sub_iterate]
  simp

private theorem iterate_offspringGF_le_one (μ : PMF ℕ) (k : ℕ) :
    (BGW.offspringGF μ.toMeasure)^[k] 0 ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (BGW.offspringGF_mono _ ih).trans_eq (BGW.offspringGF_one _)

/-- The survival recursion `s(k+1) = 1 - g(1 - s(k))`. -/
theorem survivalProb_succ (μ : PMF ℕ) (k : ℕ) :
    survivalProb μ (k + 1) = 1 - realGF μ (1 - survivalProb μ k) := by
  rw [survivalProb_eq_one_sub_iterate μ (k + 1), survivalProb_eq_one_sub_iterate μ k,
    Function.iterate_succ_apply', sub_sub_cancel,
    realGF_eq_toReal_offspringGF μ ENNReal.toReal_nonneg]
  have hq : (BGW.offspringGF μ.toMeasure)^[k] 0 ≤ 1 := iterate_offspringGF_le_one μ k
  have hqtop : (BGW.offspringGF μ.toMeasure)^[k] 0 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hq
  rw [ENNReal.ofReal_toReal hqtop]

/-- Every survival probability lies between zero and one. -/
theorem survivalProb_mem_Icc (μ : PMF ℕ) (k : ℕ) :
    survivalProb μ k ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Survival probabilities are nonincreasing in the generation. -/
theorem antitone_survivalProb (μ : PMF ℕ) : Antitone (survivalProb μ) := by
  intro m n hmn
  exact measureReal_mono (Set.compl_subset_compl.mpr (BGW.LocallyFinite.monotone_extinctBy hmn))

end BGW.StableTrees.Survival
