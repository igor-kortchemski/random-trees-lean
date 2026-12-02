/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreePrefix
public import BGW.StableTrees.DiscreteForestPrefixMass

/-!
# Exact marked-to-tail prefix densities

The marked conditional mass of a surviving deterministic prefix factors into its degree weight
and the remaining forest mass. This gives the atomwise Radon--Nikodym weight against the
inclusive total-size-tail tree law.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open scoped ENNReal NNReal Topology BigOperators Classical

noncomputable section

/-- Real remaining finite-forest mass after a surviving deterministic prefix. The excess-mark
guard returns zero. Outside that intended domain the value is totalized: `prefixStack` uses
`Int.toNat`, natural residual subtraction is truncated, and at stack zero the mass is one
exactly when `prefixMarks A a = n`, otherwise zero. -/
noncomputable def prefixRemainingMass (μ : PMF ℕ) (A : Set ℕ) (n : ℕ) (a : List ℕ) : ℝ :=
  if prefixMarks A a ≤ n then
    (forestLaw μ (prefixStack a)
      (markedForestEvent A (prefixStack a) (n - prefixMarks A a))).toReal else 0

/-- Admissibility makes the real marked conditioning mass positive. -/
theorem markedMass_pos {μ : PMF ℕ} {A : Set ℕ} {n : ℕ}
    (hn : ZetaAAdmissible μ A n) :
    0 < (bienaymeLaw μ.toMeasure).real (zetaAEvent A n) := by
  exact ENNReal.toReal_pos hn (measure_ne_top _ _)

/-- The marked conditional mass of a surviving deterministic prefix factors into its degree
weight and the remaining forest mass. -/
theorem zetaATreeLaw_prefixCylinder_real (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (a : List ℕ) (n : ℕ) (hn : ZetaAAdmissible μ A n)
    (hs : IsSurvivingPrefix a) :
    (zetaATreeLaw μ A n).toMeasure.real (prefixCylinder a.length a) =
      degreeWeight μ a * prefixRemainingMass μ A n a /
        (bienaymeLaw μ.toMeasure).real (zetaAEvent A n) := by
  rw [coe_zetaATreeLaw hn, measureReal_def,
    cond_apply' (measurableSet_prefixCylinder _ _), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((bienaymeLaw μ.toMeasure).real (zetaAEvent A n))⁻¹ *
    (bienaymeLaw μ.toMeasure).real (zetaAEvent A n ∩ prefixCylinder a.length a) = _
  rw [zetaAEvent_prefixCylinder_real μ hc hne A a n hs]
  change _ * (degreeWeight μ a * prefixRemainingMass μ A n a) = _
  ring

/-- Real RN weight from the inclusive total-size-tail tree law to marked conditioning on a
surviving prefix. Its atomwise RN interpretation is on the domain of `markedPrefixDensity_eq`.
Outside it, natural subtraction is truncated, `prefixRemainingMass` is totalized, and real
division by zero is zero. -/
noncomputable def markedPrefixDensity (μ : PMF ℕ) (A : Set ℕ) (n r : ℕ)
    (a : List ℕ) : ℝ :=
  forestTail μ 1 r / (bienaymeLaw μ.toMeasure).real (zetaAEvent A n) *
    (prefixRemainingMass μ A n a / forestTail μ (prefixStack a) (r - a.length))

/-- Exact marked-prefix mass is `markedPrefixDensity` times the corresponding total-tail prefix
mass. The positivity premise `hG` is derivable from a surviving prefix and critical nondegeneracy;
it is retained for API parity with the exact-tail supplier. The premise `har` is also retained. -/
theorem markedPrefixDensity_eq (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (a : List ℕ) (n r : ℕ) (hn : ZetaAAdmissible μ A n)
    (har : a.length < r) (hs : IsSurvivingPrefix a)
    (hG : 0 < forestTail μ (prefixStack a) (r - a.length)) :
    (zetaATreeLaw μ A n).toMeasure.real (prefixCylinder a.length a) =
      markedPrefixDensity μ A n r a *
        (tailTreeLaw μ r).toMeasure.real (prefixCylinder a.length a) := by
  have hG1 := forestTail_pos μ hc hne r
  have hn0 := (markedMass_pos hn).ne'
  rw [zetaATreeLaw_prefixCylinder_real μ hc hne A a n hn hs,
    tailPrefixMass μ hc hne rfl har hs hG1, markedPrefixDensity]
  field_simp [hn0, hG.ne', hG1.ne']

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
