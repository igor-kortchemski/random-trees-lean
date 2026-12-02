/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.JointLattice
public import BGW.StableTrees.RealAttractionInteger

/-!
# Joint coding convergence under leaf conditioning

The rescaled Łukasiewicz, contour and height paths converge jointly along diverging
admissible leaf counts, without the aperiodicity assumption.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal NNReal Topology

/-- Joint convergence of the coding paths under leaf conditioning, periodic offspring laws allowed:
for a critical offspring law `μ` with `μ 1 ≠ 1` whose step law is attracted, with real norming `B`,
to the `θ`-stable law (`θ = 2` allowed), and admissible leaf counts `q k → ∞`, the law of the
coding triple `(W_{⌊ζ t⌋} / B_ζ, (B_ζ / ζ) C_{2ζt}, (B_ζ / ζ) H_{ζt})` (`codingTriple B`, at the
random size `ζ`) of a tree conditioned to have `q k` leaves converges to `excTripleLaw θ`. -/
theorem tendsto_leafCodingTriple {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  exact LeafLimitsGeneral.JointLattice.tendsto_leafCodingTriple_general hc hne hB hqtop hq

end BGW.StableTrees.LeafConditioning
