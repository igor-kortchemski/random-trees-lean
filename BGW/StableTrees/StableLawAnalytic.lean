/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableLaw
public import BGW.Probability.Stable.Power

/-!
# Analytic identification of the stable law

The normalized Laplace transform identifies `stableLaw θ`, and the centered truncated
compound-Poisson laws converge to it for `1 < θ < 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory FourierTransform

namespace BGW.StableTrees

open BGW.Probability BGW.Probability.Stable

/-- Adapter to `eq_stableLaw_of_laplace` using the exponential-integrability conjunction supplied
by the compound-Poisson construction. The proof uses only the Laplace equalities; the integrability
conjuncts are available from that construction and are not needed by this forwarding proof. -/
theorem stableLaw_eq_of_laplace {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) {Q : ProbabilityMeasure ℝ}
    (hQ : ∀ s : ℝ, 0 < s →
      Integrable (fun x : ℝ => Real.exp (-s * x))
          (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) =
          Real.exp (s ^ θ)) :
    stableLaw θ = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  exact (eq_stableLaw_of_laplace hθ (fun s hs => (hQ s hs).2)).symm

/-- The centered truncated compound-Poisson laws converge weakly to the
stable law for every index strictly between one and two. -/
theorem tendsto_compoundPoissonShift_levyPow_stableLaw {θ : ℝ}
    (hθ₁ : 1 < θ) (hθ₂ : θ < 2) :
    Tendsto
      (fun n : ℕ =>
        compoundPoissonShift
          (levyPowTrunc θ n) (levyPowShift θ n))
      atTop (𝓝 (stableLaw θ)) := by
  obtain ⟨Q, hlim, hQ⟩ := exists_tendsto_compoundPoissonShift_levyPow hθ₁ hθ₂
  rw [stableLaw_eq_of_laplace ⟨hθ₁, hθ₂.le⟩ hQ]
  exact hlim

end BGW.StableTrees
