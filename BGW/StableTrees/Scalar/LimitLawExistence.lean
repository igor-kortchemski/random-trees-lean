/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Stable.Power
public import BGW.StableTrees.Scalar.LimitLaw

/-!
# Existence of a law with the stable characteristic function

The analytic compound-Poisson construction, together with the Gaussian endpoint, gives a
probability law with the required Laplace transform. Analytic continuation identifies its
characteristic function with `stableCF`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.StableTrees.Scalar

noncomputable section

/-- For every `1 < θ ≤ 2` there is a probability law with
`E e^{-sX} = e^{s^θ}` (`s > 0`) whose characteristic function is `stableCF θ`. -/
theorem exists_charFun_eq_stableCF {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∃ Q : ProbabilityMeasure ℝ,
      (∀ s : ℝ, 0 < s →
        Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ θ)) ∧
      ∀ t : ℝ, charFun (Q : Measure ℝ) t = stableCF θ t := by
  obtain ⟨Q, hQ⟩ := BGW.Probability.Stable.exists_laplace_eq_exp_rpow hθ
  refine ⟨Q, hQ, fun t => charFun_eq_stableCF (by linarith [hθ.1]) ?_ t⟩
  exact fun s hs => (hQ s hs).2

end
end BGW.StableTrees.Scalar
