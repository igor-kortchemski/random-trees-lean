/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompoundPoisson.Basic

import all BGW.Probability.KeyRenewalAuxMeasure
import all BGW.Probability.KeyRenewalAuxMesh
import all BGW.Probability.KeyRenewalAuxBlackwell


/-!
# The non-lattice key renewal theorem

Renewal measures and direct Riemann integrability.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal MeasureTheory

namespace BGW.Probability

/-- The natural-number multiples of `h`, including zero; `scaledNats 0 = {0}`. -/
def scaledNats (h : ℝ) : Set ℝ :=
  Set.range (fun n : ℕ => (n : ℝ) * h)

/-- A real measure is non-lattice when, for every `h > 0`, the grid `h ℕ = scaledNats h` of
natural-number multiples misses positive mass. For laws carried by `(0, ∞)` this agrees with the
usual renewal non-lattice condition (no grid `h ℤ` carries all the mass); on arbitrary real
measures it is weaker, e.g. `dirac (-1)` satisfies it. -/
def IsNonLattice (ν : Measure ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → 0 < ν (scaledNats h)ᶜ

/-- The renewal measure sums the existing right-recursive `convPow` powers, including the
zeroth power `dirac 0`.

For a non-`SFinite` step measure, the product-measure fallback makes every positive power zero,
so the sum is `dirac 0`; the probability hypothesis of `keyRenewal` excludes this fallback.
Outside strictly positive concentration, `renewalMeasure (Measure.dirac 0) {0} = ⊤`. -/
noncomputable def renewalMeasure (ν : Measure ℝ) : Measure ℝ :=
  Measure.sum (convPow ν)

/-- Public API: isolate the zeroth summand, exposing the atom at zero and the positive-order
convolution powers. -/
theorem renewalMeasure_eq_dirac_add_sum (ν : Measure ℝ) :
    renewalMeasure ν = Measure.dirac 0 +
      Measure.sum (fun n : ℕ => convPow ν (n + 1)) := by
  ext s hs
  simp only [renewalMeasure, Measure.sum_apply _ hs, Measure.add_apply]
  exact tsum_eq_zero_add' ENNReal.summable

/-- The upper mesh sum of `fun x => max (f x) 0` on the nonnegative half-line.
It returns zero for `h ≤ 0`. -/
noncomputable def upperMeshSum (f : ℝ → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal h * ∑' k : ℕ,
    ⨆ x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h), ENNReal.ofReal (f x)

/-- The lower mesh sum of `fun x => max (f x) 0` on the nonnegative half-line.
It returns zero for `h ≤ 0`. -/
noncomputable def lowerMeshSum (f : ℝ → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal h * ∑' k : ℕ,
    ⨅ x ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h), ENNReal.ofReal (f x)

/-- Direct Riemann integrability on the nonnegative half-line of the positive part of `f`:
finite upper mesh sums and convergence of both sums to a common finite limit as the positive
mesh tends to zero.

The body tests `fun x => max (f x) 0`, so, for example, `f ≡ -1` passes with zero sums.
This predicate is intended for nonnegative inputs; `keyRenewal` retains that separately as
`hfnonneg` as a separate hypothesis. -/
def DirectlyRiemannIntegrable (f : ℝ → ℝ) : Prop :=
  ∃ l : ℝ,
    (∀ h : ℝ, 0 < h → upperMeshSum f h ≠ ⊤) ∧
      Tendsto (fun h : ℝ => (upperMeshSum f h).toReal) (𝓝[Ioi 0] 0) (𝓝 l) ∧
        Tendsto (fun h : ℝ => (lowerMeshSum f h).toReal) (𝓝[Ioi 0] 0) (𝓝 l)

/-- The non-lattice key renewal theorem, for a real nonnegative directly Riemann-integrable
function supported on the nonnegative half-line ([Jagers1975], Theorem 5.2.6, as invoked in
[Nerman1981], proof of Proposition 2.2).

Although redundant with the probability, concentration and first-moment hypotheses, `hm` is
retained as an explicit hypothesis. -/
theorem keyRenewal (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hconcentrated : ν (Ioi 0)ᶜ = 0) (hnonlattice : IsNonLattice ν)
    (hintegrable : Integrable id ν) (hm : 0 < ∫ u, u ∂ν)
    (f : ℝ → ℝ) (hfmeasurable : Measurable f) (hfnonneg : ∀ x, 0 ≤ f x)
    (hfnegative : ∀ x < 0, f x = 0) (hfDRI : DirectlyRiemannIntegrable f) :
    Tendsto (fun t : ℝ => ∫ u, f (t - u) ∂renewalMeasure ν) atTop
      (𝓝 ((∫ u, u ∂ν)⁻¹ * ∫ x in Ioi 0, f x)) := by
  obtain ⟨l, hfin, hupper, hlower⟩ := hfDRI
  refine KeyRenewalAuxMesh.tendsto_integral_shift_of_interval_limits
    (renewalMeasure ν) _ ?_ ?_ f hfmeasurable hfnonneg hfnegative l hfin hupper hlower
  · intro a _
    refine ⟨renewalMeasure ν (Icc 0 a), ?_, KeyRenewalAuxMeasure.sum_convPow_Ioc_le ν
      hconcentrated a⟩
    exact ne_top_of_le_ne_top (KeyRenewalAuxMeasure.sum_convPow_Iic_lt_top ν
      hconcentrated a).ne (measure_mono Icc_subset_Iic_self)
  · exact KeyRenewalAuxBlackwell.blackwell ν hconcentrated hnonlattice hintegrable hm

end BGW.Probability
