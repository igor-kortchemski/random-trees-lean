/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
public import BGW.StableTrees.JointExcursion
public import BGW.StableTrees.RealAttractionInteger
import BGW.StableTrees.LeafConditioning.ContourTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMirror
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMain
import BGW.StableTrees.LeafConditioning.Coding.Norming

/-!
# General marked-count coding triple

For an offspring law in a stable domain of attraction, the rescaled Łukasiewicz, contour, and
height paths of a BGW tree conditioned on an admissible number of marked vertices converge jointly
to the stable excursion together with its height, the height occurring twice in the limiting
triple. The tree size and its norming are random, and the infinite-variance statement retains the
source's finite/cofinite qualification on the set of marks.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Topology

/-- **Theorem 8.1(II), joint coding triple ([Kortchemski2012]).**
Along every diverging sequence of admissible marked
counts, the Łukasiewicz path, contour, and height at their common random tree size converge jointly
to `(X, H, H)`. This covers the printed aperiodic case and its periodic extension along admissible
counts. In infinite variance, the source's finite/cofinite qualification `hfc` is used in
`tendsto_zetaATreeLaw_sizePair` and `tendsto_zetaATreeLaw_rescaledLuka`. `treeSize` is `0` for an
infinite tree and `zetaATreeLaw` is the Dirac-leaf law at inadmissible counts; both are excluded
here by `hqtop` and `hq`. No `A.Nonempty` hypothesis is needed: `hq` at `q k ≥ 1` forces
`μ A > 0`. -/
theorem tendsto_zetaATreeLaw_codingTriple {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  apply tendsto_codingTriple_of_sizePair hc hne hB
    (fun k => zetaATreeLaw μ A (q k)) (eventually_ae_le_treeSize hqtop hq)
    (fun k => map_mirror_zetaATreeLaw μ A (q k))
  · intro a ha
    exact tendsto_zetaATreeLaw_sizePair hc hne hfc hB ha hqtop hq
  · simpa only [codingTriple] using
      (tendsto_zetaATreeLaw_rescaledLuka hc hne hfc hB hqtop hq)

/-- **Theorem 8.1(II) with the canonical norming ([Kortchemski2012]).**
A stable-domain witness gives the
same joint coding-triple limit using the canonical stable norming
`norming (stepLaw μ) θ`. This covers the printed aperiodic case and its periodic extension along
admissible counts. The finite/cofinite hypothesis `hfc` is unchanged from the arbitrary-norming
theorem. `treeSize` is `0` for an infinite tree and `zetaATreeLaw` is the Dirac-leaf law at
inadmissible counts; both are excluded here by `hqtop` and `hq`. No `A.Nonempty` hypothesis is
needed: `hq` at `q k ≥ 1` forces `μ A > 0`. -/
theorem tendsto_zetaATreeLaw_codingTriple_canonical {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hDA : ∃ a, StableDomain μ θ a)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map
      (codingTriple (norming (stepLaw μ) θ))) atTop (𝓝 (excTripleLaw θ)) := by
  exact tendsto_zetaATreeLaw_codingTriple hc hne hfc
    (Coding.Norming.isRealStableAttracted_norming hc hne hDA) hqtop hq

end BGW.StableTrees.LeafConditioning.GeneralAFunctional

end
