/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.RealWalkRecurrence

/-! Narrow consumer of real-walk recurrence. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.Probability.RealWalk

#check @ae_partialSum_unbounded

/-- Recurrence composes with the zero-to-one-step partial sums used by clients. -/
example (ν : ProbabilityMeasure ℝ)
    (hmem : MemLp id 2 (ν : Measure ℝ))
    (hmean : (∫ x, x ∂(ν : Measure ℝ)) = 0)
    (hnondeg : variance id (ν : Measure ℝ) ≠ 0) :
    ∀ᵐ ω ∂(iidLaw ν : Measure (ℕ → ℝ)),
      (∀ c : ℝ, ∃ n : ℕ, partialSum ω n < c) ∧
        (∀ c : ℝ, ∃ n : ℕ, c < partialSum ω n) := by
  exact ae_partialSum_unbounded ν hmem hmean hnondeg

/-- A deterministic zero law does not satisfy the nondegeneracy premise. -/
example : variance id (Measure.dirac (0 : ℝ)) = 0 := by simp

private def twoPointMeasure (p q : ℝ≥0∞) (u v : ℝ) : Measure ℝ :=
  p • Measure.dirac u + q • Measure.dirac v

private def twoPointLaw (p q : ℝ≥0∞) (u v : ℝ) (h : p + q = 1) :
    ProbabilityMeasure ℝ :=
  ⟨twoPointMeasure p q u v, ⟨by simpa [twoPointMeasure, Measure.add_apply] using h⟩⟩

private theorem memLp_twoPointMeasure (p q : ℝ≥0∞) (u v : ℝ)
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    MemLp id 2 (twoPointMeasure p q u v) :=
  ((memLp_dirac (by simp)).smul_measure hp).add_measure
    ((memLp_dirac (by simp)).smul_measure hq)

private theorem integral_twoPointMeasure (p q : ℝ≥0∞) (u v : ℝ)
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂twoPointMeasure p q u v = p.toReal * f u + q.toReal * f v := by
  have hi (z : ℝ) : Integrable f (Measure.dirac z) := integrable_dirac (by simp)
  rw [twoPointMeasure, integral_add_measure ((hi u).smul_measure hp) ((hi v).smul_measure hq),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    integral_dirac' _ _ hf.stronglyMeasurable]
  simp only [smul_eq_mul]

private theorem twoPoint_recurrence (p q : ℝ≥0∞) (u v : ℝ) (h : p + q = 1)
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hmean : p.toReal * u + q.toReal * v = 0)
    (hvar : p.toReal * u ^ 2 + q.toReal * v ^ 2 ≠ 0) :
    ∀ᵐ ω ∂(iidLaw (twoPointLaw p q u v h) : Measure (ℕ → ℝ)),
      ∀ c d : ℝ, (∃ m : ℕ, partialSum ω m < c) ∧ (∃ n : ℕ, d < partialSum ω n) := by
  let ν := twoPointLaw p q u v h
  have hm : ∫ x, x ∂(ν : Measure ℝ) = 0 := by
    change ∫ x, id x ∂twoPointMeasure p q u v = 0
    rwa [integral_twoPointMeasure p q u v hp hq measurable_id]
  have hv : variance id (ν : Measure ℝ) ≠ 0 := by
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable hm]
    change (∫ x, x ^ 2 ∂twoPointMeasure p q u v) ≠ 0
    rwa [integral_twoPointMeasure p q u v hp hq (by fun_prop)]
  filter_upwards [ae_partialSum_unbounded ν (memLp_twoPointMeasure p q u v hp hq) hm hv]
    with ω hω
  exact fun c d => ⟨hω.1 c, hω.2 d⟩

private theorem rademacher_mass : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top).mp
  norm_num [ENNReal.toReal_add, ENNReal.div_ne_top, ENNReal.toReal_div]

private theorem asymmetric_mass : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top).mp
  norm_num [ENNReal.toReal_add, ENNReal.div_ne_top, ENNReal.toReal_div]

example :
    ∀ᵐ ω ∂(iidLaw (twoPointLaw (1 / 2) (1 / 2) (-1) 1 rademacher_mass) :
        Measure (ℕ → ℝ)),
      ∀ c d : ℝ, (∃ m : ℕ, partialSum ω m < c) ∧ (∃ n : ℕ, d < partialSum ω n) :=
  twoPoint_recurrence (1 / 2) (1 / 2) (-1) 1 rademacher_mass
    (by finiteness) (by finiteness) (by norm_num [ENNReal.toReal_div])
    (by norm_num [ENNReal.toReal_div])

example :
    ∀ᵐ ω ∂(iidLaw (twoPointLaw (2 / 3) (1 / 3) (-1) 2 asymmetric_mass) :
        Measure (ℕ → ℝ)),
      ∀ c d : ℝ, (∃ m : ℕ, partialSum ω m < c) ∧ (∃ n : ℕ, d < partialSum ω n) :=
  twoPoint_recurrence (2 / 3) (1 / 3) (-1) 2 asymmetric_mass
    (by finiteness) (by finiteness) (by norm_num [ENNReal.toReal_div])
    (by norm_num [ENNReal.toReal_div])

end BGW.Probability.RealWalk
