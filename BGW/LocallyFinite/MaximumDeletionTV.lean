/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.DeletedResidual
public import BGW.LocallyFinite.MaximumDeletion

/-!
# Total variation for ordered maximum deletion

The centered real residual estimate transfers to ordered first-maximum deletion on integer
bridges through the measure-transport identity for `alSwapDrop`. Translation after forming the
increment law is identified with the corresponding centered real law at zero translation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace BGW.LocallyFinite

open BGW.Probability.WordStatistics
open BGW.StableTrees.IndexOne
open BGW.Analysis.RegularVariation

/-- Translation after forming the increment law is the corresponding centered real law. -/
theorem translatedStepLaw_incrementLaw (μ : Measure ℕ) (γ : ℝ) :
    translatedStepLaw (incrementLaw μ) γ = centeredIncrementLaw μ γ := by
  unfold translatedStepLaw centeredIncrementLaw incrementLaw
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext k
  simp only [Function.comp_apply]
  push_cast
  ring

/-- Ordered first-maximum deletion on a mean-zero index-one bridge gives the full ordered
residual TV limit of Proposition 4.1 (`prop:dTV1`) in [KortchemskiRichier2020], without
rotation invariance or a size-conditioned tree corollary. At size one the residual is the
singleton empty vector. The supplied `h26` at tolerance below one gives eventual non-null
conditioning on the centre window before transport to ordered deletion. -/
theorem cauchyBridge_deletedMaximum_tv
    {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hν : IsIndexOneStepLaw (incrementLaw μ))
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => (incrementLaw μ).real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      (incrementLaw μ).real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    (hmean : (∫ z, (z : ℝ) ∂incrementLaw μ) = 0) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, n ≠ 0 →
      tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) ≤ τ := by
  intro τ hτ
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hreal := indexOne_deletedResidual_tv hν hpos hLmeas hLsv hlocal ha hmean τ hτ
  filter_upwards [hreal] with n hn hn0
  specialize hn hn0
  rw [translatedStepLaw_incrementLaw] at hn
  have heq := alSwapDrop_orderedDeleted_tvDist_eq μ 0 hn0
  simp only [zero_mul, zero_sub] at heq
  rw [heq] at hn
  exact hn

end BGW.LocallyFinite
