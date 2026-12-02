/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.SizeLocalLimitGeneral
import BGW.StableTrees.Scalar.FiniteVariance

/-!
# Finite-variance size-conditioned Kesten convergence

The finite-variance stable-domain witness specializes the general fixed-truncation cylinder
limit to offspring laws with finite second moment.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees
open scoped ENNReal Topology

namespace BGW.Spine

open BGW.StableTrees.Attraction
open BGW.StableTrees.Scalar

/-- The finite-variance specialization of `tendsto_cond_sizeEvent_truncate_of_stableDomain`.
The witness `stableDomain_of_finiteVariance` supplies the full hypothesis at index `2`.
Criticality supplies both mean guards via `isCritical_iff_offspringMean_eq_one`. -/
theorem tendsto_cond_sizeEvent_truncate_of_finiteVariance
    {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hfinite : MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ m, bienaymeLaw μ.toMeasure (sizeEvent (q m)) ≠ 0)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (k : ℕ) (t : PlaneTree) :
    Tendsto (fun m =>
      (bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]
        {T : LocallyFinite.Tree | truncate k T = t}) atTop
      (𝓝 (treeLaw μ.toMeasure hm0 hmfin
        {T : LocallyFinite.Tree | truncate k T = t})) := by
  exact tendsto_cond_sizeEvent_truncate_of_stableDomain
    (stableDomain_of_finiteVariance hc hne hfinite) hq hadm hm0 hmfin k t

end BGW.Spine

end
