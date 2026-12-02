/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.ContourTransport
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMirror

/-!
# Contour convergence under arbitrary marked conditioning

The generic size-divergence, mirror-invariance and stopped-pair engines specialized to marked
Galton–Watson trees.
-/

@[expose] public section
namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Topology

/-- Vanishing global contour/height error under marked conditioning. `_hfc` is the source's
infinite-variance qualification of [Kortchemski2012], Theorem 8.1, retained for fidelity
and forwarded to `tendsto_zetaATreeLaw_sizePair` for size concentration. -/
@[nolint unusedArguments]
theorem tendsto_zetaATreeLaw_global_contour_error {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ}
    {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (_hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {τ | ε < ExactContour.contourHeightError B (treeSize τ) 1 τ}) atTop (𝓝 0) := by
  exact tendsto_global_contour_error_of_sizePair hc hne hB _
    (eventually_ae_le_treeSize hqtop hq) (fun k => map_mirror_zetaATreeLaw μ A (q k))
    (fun a ha => tendsto_zetaATreeLaw_sizePair hc hne _hfc hB ha hqtop hq) hε

/-- Whole-interval joint contour/height limit under marked conditioning. `_hfc` is the source's
infinite-variance qualification of [Kortchemski2012], Theorem 8.1, retained for fidelity
and forwarded to `tendsto_zetaATreeLaw_sizePair` for size concentration. -/
@[nolint unusedArguments]
theorem tendsto_zetaATreeLaw_contourHeight {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (_hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map (fun τ => (codingTriple B τ).2)) atTop
      (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  exact tendsto_contourHeight_of_sizePair hc hne hB _
    (eventually_ae_le_treeSize hqtop hq) (fun k => map_mirror_zetaATreeLaw μ A (q k))
    (fun a ha => tendsto_zetaATreeLaw_sizePair hc hne _hfc hB ha hqtop hq)

end BGW.StableTrees.LeafConditioning.GeneralAFunctional
