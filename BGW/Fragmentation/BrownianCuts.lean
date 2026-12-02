/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CodedTreeCuts
public import BGW.ContinuumTrees.VervaatBridge

/-!
# Cut laws sampled from the constructed Brownian tree

The constructed rooted `T_(2e)` law is first pushed forward by measurable root forgetting.
`brownianSampledStickLaw` then mixes `sampledStickLaw` over the resulting unrooted measured
trees, equivalently by binding the rooted law against the sampled-stick law of the forgotten
root. Repetitions and zero-length sticks are retained.

At each time horizon, `brownianSkeletonCutLaw` mixes the canonical global skeleton cut laws
over these Brownian sampled sticks. Its finite-prefix law is the same mixture of the restricted
canonical laws. These statements concern only the constructed `T_(2e)` tree: no numerical CRT
normalization or identification with a classical Brownian excursion is asserted.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation

open BGW.ContinuumTrees.RealTree BGW.Fragmentation.FiniteCuts BGW.Probability
open BGW.MetricMeasure

/-! ## C. The constructed Brownian `T_(2e)` application, local-only -/

/-- The infinite stick law obtained by mixing over the unrooted constructed
`T_(2e)` law, keeping repetitions and zero sticks. -/
noncomputable def brownianSampledStickLaw : Measure (ℕ → ℝ) :=
  (ContinuumTrees.VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace.{0}).bind
    (fun T => (sampledStickLaw (RootedMeasuredGHSpace.forgetRoot T) : Measure (ℕ → ℝ)))

/-- The sampled-stick law of the constructed Brownian `T_(2e)` tree is a
probability measure. Root forgetting and quotient stick sampling are measurable. -/
theorem isProbabilityMeasure_brownianSampledStickLaw :
    IsProbabilityMeasure brownianSampledStickLaw := by
  apply MeasureTheory.isProbabilityMeasure_bind
    ((measurable_sampledStickLaw.comp RootedMeasuredGHSpace.measurable_forgetRoot).aemeasurable)
  exact Filter.Eventually.of_forall (fun T =>
    inferInstanceAs (IsProbabilityMeasure
      (sampledStickLaw (RootedMeasuredGHSpace.forgetRoot T) : Measure (ℕ → ℝ))))

/-- Brownian sampled sticks can equivalently be obtained by first pushing the
constructed rooted tree law forward by root forgetting, then mixing the quotient
stick law. This concerns the constructed `T_(2e)`, not the classical CRT. -/
theorem brownianSampledStickLaw_eq :
    brownianSampledStickLaw =
      ((ContinuumTrees.VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot :
        ProbabilityMeasure MeasuredGHSpace.{0}) : Measure MeasuredGHSpace.{0}).bind
        (fun T => (sampledStickLaw T : Measure (ℕ → ℝ))) := by
  symm
  exact Measure.bind_map RootedMeasuredGHSpace.measurable_forgetRoot.aemeasurable
    measurable_sampledStickLaw.aemeasurable

/-- The global skeleton cut law mixed over sampled sticks of the constructed
Brownian `T_(2e)` tree. -/
noncomputable def brownianSkeletonCutLaw (T : ℝ≥0) :
    Measure (Measure (ℝ≥0 × (ℕ × ℝ))) :=
  mixedSkeletonCutLaw T brownianSampledStickLaw

/-- The finite-prefix cut law of the constructed Brownian `T_(2e)` application
is the corresponding mixture of restricted canonical global laws. -/
theorem brownianSkeletonCutLaw_prefix (T : ℝ≥0) (n : ℕ) :
    (brownianSkeletonCutLaw T).map (fun ξ => ξ.restrict (stickExhaustionPrefix n)) =
      brownianSampledStickLaw.bind (fun ℓ => (stickExhaustionCutLaw T ℓ).map
        (fun ξ => ξ.restrict (stickExhaustionPrefix n))) := by
  exact mixedSkeletonCutLaw_prefix T brownianSampledStickLaw n

end BGW.Fragmentation
