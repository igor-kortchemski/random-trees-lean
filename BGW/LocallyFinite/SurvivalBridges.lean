/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ForestHeight
public import BGW.LocallyFinite.Generation
import BGW.LocallyFinite.GenerationLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Survival events, generating functions, and mean bounds

This module relates the explicit survival event to the height tail, identifies the
extended offspring mean with its point-mass series, and proves positivity and the exponential
first-moment bound. It also connects the generic real generating function to its PMF form.
Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/BienaymeSurvival.lean`.
`SubcriticalCauchy/BienaymeSurvivalRatio.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.LocallyFinite

/-- Having height at least `n`, including generation zero at the root. -/
def survivalEvent (n : ℕ) : Set Tree := {T | 0 < generationSize T n}

/-- The survival event is exactly the complement of extinction before generation `n`. -/
theorem survivalEvent_eq_compl_extinctBy (n : ℕ) : survivalEvent n = (extinctBy n)ᶜ := by
  ext T
  simp only [survivalEvent, Set.mem_ofPred_eq, Set.mem_compl_iff,
    ← generationSize_eq_zero_iff, Nat.pos_iff_ne_zero]

/-- Non-extinction by a finite generation is measurable. -/
theorem measurableSet_survivalEvent (n : ℕ) : MeasurableSet (survivalEvent n) := by
  rw [survivalEvent_eq_compl_extinctBy]
  exact (measurableSet_extinctBy n).compl

/-- The offspring mean as an extended nonnegative expectation; infinite means are retained.
This is the single generic mean used by the subcritical analysis and its PMF specialization. -/
noncomputable def offspringMean (μ : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ

/-- The extended PMF mean is its point-mass series, including the infinite-mean case. -/
theorem offspringMean_toMeasure (μ : PMF ℕ) :
    offspringMean μ.toMeasure = ∑' k : ℕ, (k : ℝ≥0∞) * μ k := by
  rw [offspringMean, lintegral_countable']
  apply tsum_congr
  intro k
  rw [PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)]

/-- Real-valued offspring PGF, evaluated through `ENNReal.ofReal`. It is meaningful on `[0,1]`.
Negative arguments are clamped to zero, and a divergent extended-real series gives zero through
`ENNReal.toReal ⊤`. -/
noncomputable def pgfReal (μ : Measure ℕ) (s : ℝ) : ℝ :=
  (BGW.offspringGF μ (ENNReal.ofReal s)).toReal

/-- On nonnegative arguments, the real PGF is the offspring mass series. -/
theorem pgfReal_eq_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ] (s : ℝ) (hs : 0 ≤ s) :
    pgfReal μ s = ∑' k : ℕ, (μ {k}).toReal * s ^ k := by
  rw [pgfReal, BGW.offspringGF, ENNReal.tsum_toReal_eq (fun k =>
    ENNReal.mul_ne_top (measure_ne_top μ {k})
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs]

/-- On `[0,1]`, the offspring mass series is summable. -/
theorem summable_pgfReal (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable (fun k : ℕ => (μ {k}).toReal * s ^ k) := by
  have hle : BGW.offspringGF μ (ENNReal.ofReal s) ≤ 1 := by
    calc
      _ ≤ BGW.offspringGF μ 1 := BGW.offspringGF_mono μ
        (by simpa using ENNReal.ofReal_le_ofReal hs1)
      _ = 1 := BGW.offspringGF_one μ
  have h := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  simpa only [BGW.offspringGF, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs0] using h

/-- The height tail is the constructed Bienaymé measure of the explicit survival event. -/
theorem heightTail_eq_measure_survivalEvent (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    heightTail μ n = bienaymeLaw μ (survivalEvent n) := by
  rw [heightTail, survivalEvent_eq_compl_extinctBy]

private theorem heightTail_eq_one_sub (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    heightTail μ n = 1 - bienaymeLaw μ (extinctBy n) := by
  rw [heightTail, measure_compl (measurableSet_extinctBy n) (measure_ne_top _ _), measure_univ]

/-- The exact branching/PGF recursion for the unique extended-real height tail. -/
theorem heightTail_succ (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    heightTail μ (n + 1) = 1 - BGW.offspringGF μ (1 - heightTail μ n) := by
  rw [heightTail_eq_one_sub, bienaymeLaw_extinctBy_succ, one_sub_heightTail]

/-- The real height-tail recursion, using the generic real PGF. Together with
`realGF_eq_pgfReal`, this agrees with `survivalProb_succ` after PMF specialization. -/
theorem heightTail_toReal_succ (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (heightTail μ (n + 1)).toReal = 1 - pgfReal μ (1 - (heightTail μ n).toReal) := by
  have hsub : ENNReal.ofReal (1 - (heightTail μ n).toReal) = 1 - heightTail μ n := by
    rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le (heightTail_le_one μ n)
      ENNReal.one_ne_top, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hgf : BGW.offspringGF μ (1 - heightTail μ n) ≤ 1 := by
    calc
      _ ≤ BGW.offspringGF μ 1 := BGW.offspringGF_mono μ tsub_le_self
      _ = 1 := BGW.offspringGF_one μ
  rw [heightTail_succ, ENNReal.toReal_sub_of_le hgf ENNReal.one_ne_top,
    ENNReal.toReal_one, pgfReal, hsub]

/-- Positive mean supplies some positive offspring size of positive mass. -/
theorem exists_pos_offspring (μ : Measure ℕ) (hm : 0 < offspringMean μ) :
    ∃ k : ℕ, 0 < k ∧ 0 < μ {k} := by
  by_contra h
  push Not at h
  have hz : offspringMean μ = 0 := by
    rw [offspringMean, lintegral_countable']
    apply ENNReal.tsum_eq_zero.mpr
    intro k
    cases k with
    | zero => simp
    | succ k => simp [le_antisymm (h _ (Nat.succ_pos k)) bot_le]
  exact hm.ne' hz

/-- Positive mean makes every finite generation reachable with positive probability, even when
the mean is infinite. -/
theorem heightTail_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 0 < offspringMean μ) (n : ℕ) : 0 < heightTail μ n := by
  obtain ⟨k, hk, hμk⟩ := exists_pos_offspring μ hm
  induction n with
  | zero => simp [heightTail_zero]
  | succ n ih =>
    rw [heightTail_succ]
    apply tsub_pos_of_lt
    calc
      BGW.offspringGF μ (1 - heightTail μ n) < ∑' j : ℕ, μ {j} * 1 := by
        apply ENNReal.tsum_lt_tsum (i := k)
        · exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
            simpa only [BGW.offspringGF] using
              (BGW.offspringGF_mono μ tsub_le_self).trans_eq (BGW.offspringGF_one μ))
        · intro j
          exact mul_le_mul_right (pow_le_one₀ bot_le tsub_le_self) _
        · apply (ENNReal.mul_lt_mul_iff_right hμk.ne' (measure_ne_top _ _)).mpr
          exact pow_lt_one₀ bot_le (ENNReal.sub_lt_self ENNReal.one_ne_top
            (by simp) ih.ne') hk.ne'
      _ = 1 := by simp [BGW.tsum_measure_singleton]

/-- The real height tail is strictly positive at every finite generation for positive mean. -/
theorem heightTail_toReal_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 0 < offspringMean μ) (n : ℕ) : 0 < (heightTail μ n).toReal :=
  ENNReal.toReal_pos (heightTail_pos μ hm n).ne' (measure_ne_top _ _)

/-- The mean is the real offspring mass series `∑ k μ{k} k`; this is the series-form
bridge for the offspring mean. -/
theorem offspringMean_eq_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (offspringMean μ).toReal = ∑' k : ℕ, (μ {k}).toReal * (k : ℝ) := by
  rw [offspringMean, lintegral_countable', ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
  · intro k
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top _ _)

/-- The mean series is summable whenever the extended mean is finite. -/
theorem summable_offspringMean (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ ≠ ∞) : Summable (fun k : ℕ => (μ {k}).toReal * (k : ℝ)) := by
  rw [offspringMean, lintegral_countable'] at hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm] using
    ENNReal.summable_toReal hm

/-- PMF form of the mean-series bridge, with no singleton-measure coercion left for consumers. -/
theorem offspringMean_pmf_eq_tsum (μ : PMF ℕ) :
    (offspringMean μ.toMeasure).toReal = ∑' k : ℕ, (μ k).toReal * (k : ℝ) := by
  rw [offspringMean_eq_tsum]
  apply tsum_congr
  intro k
  rw [PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)]

/-- The mean is a uniform exponential upper bound for the extended height tail. This is the
actual-law Markov bound, valid without subcriticality or a finite-mean hypothesis. -/
theorem survival_le_mean_pow (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    heightTail μ n ≤ offspringMean μ ^ n := by
  have hmeas : Measurable (fun T : Tree => (generationSize T n : ℝ≥0∞)) :=
    (measurable_of_countable _).comp (measurable_generationSize n)
  have h := meas_le_lintegral₀ (μ := bienaymeLaw μ) hmeas.aemeasurable
    (s := survivalEvent n) (fun T hT => by
      have hp : 1 ≤ generationSize T n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hT)
      exact_mod_cast hp)
  simpa only [heightTail_eq_measure_survivalEvent, offspringMean,
    lintegral_generationSize] using h

end BGW.LocallyFinite

namespace BGW.StableTrees.Survival

/-- The PMF real generating function agrees with the generic measure-based real PGF on nonnegative
arguments; there is only one real PGF on their common domain. -/
theorem realGF_eq_pgfReal (μ : PMF ℕ) {s : ℝ} (hs : 0 ≤ s) :
    realGF μ s = BGW.LocallyFinite.pgfReal μ.toMeasure s := by
  rw [realGF, BGW.LocallyFinite.pgfReal, BGW.offspringGF, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs,
      PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)]
  · intro k
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end BGW.StableTrees.Survival
