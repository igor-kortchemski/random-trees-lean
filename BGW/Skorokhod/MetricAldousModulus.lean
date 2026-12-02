/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.AldousCriterionBasic
public import BGW.Skorokhod.Tightness
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import all BGW.Skorokhod.MetricAldousModulusAux

/-!
# Aldous's modulus criterion for metric-valued càdlàg paths

Aldous's stopping-time condition gives an eventual outer-measure bound on
Billingsley's càdlàg modulus for laws on `D T E`, with `E` a separable metric space.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace BGW.Skorokhod

/-- **Aldous's modulus criterion in a separable metric space (sufficiency).**
If all capped stopping-time increments of the laws `μ n` satisfy the Aldous convergence condition
along a common adapted filtration, then for every `ε, η > 0` there is `δ ∈ (0, T)` such that,
eventually in `n`, the outer measure of `{p | ε < cadlagModulus p δ}` is at most
`ENNReal.ofReal η`.

The modulus uses half-open partition blocks and excludes the terminal value. The condition
`0 < δ < T` makes the one-block partition admissible, so the empty-partition convention is not
used. Reference: the modulus estimate in the proof of [Billingsley1999], Theorem 16.10. -/
theorem metric_aldous_modulus
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (D T E))
    (𝓕 : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (D T E)))
    (hadapted : ∀ t, Measurable[𝓕 t] (fun p : D T E => p t))
    (hAldous : ∀ τ : ℕ → D T E → Set.Icc (0 : ℝ) T,
      (∀ n, BGW.Skorokhod.IsStopTime 𝓕 (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ ε > 0, Tendsto
        (fun n => (μ n : Measure (D T E))
          {p | ε ≤ dist
            (p (Set.projIcc 0 T hT.le ((τ n p : ℝ) + h n))) (p (τ n p))})
        atTop (𝓝 0)) :
    ∀ ε > 0, ∀ η > 0, ∃ δ > 0, δ < T ∧ ∀ᶠ n in atTop,
      (μ n : Measure (D T E)) {p | ε < cadlagModulus p δ} ≤ ENNReal.ofReal η := by
  intro ε hε η hη
  obtain ⟨δ, hδ, hδT, N, hbound⟩ :=
    MetricAldousModulusAux.metric_aldous_modulus_aux hT
      (fun n => (μ n : Measure (D T E))) (fun _ => 𝓕) (fun _ => id)
      (fun _ => measurable_id) (fun _ => hadapted) hAldous
      (show 0 < ε / 4 by positivity) (show 0 < η / 16 by positivity)
  have heps : 4 * (ε / 4) = ε := by ring
  have hscale : 16 * ENNReal.ofReal (η / 16) = ENNReal.ofReal η := by
    calc
      16 * ENNReal.ofReal (η / 16) = ENNReal.ofReal (16 * (η / 16)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
        norm_num
      _ = ENNReal.ofReal η := by congr 1; ring
  refine ⟨δ, hδ, hδT, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [id_eq, heps, hscale] using hbound n hn

end BGW.Skorokhod
