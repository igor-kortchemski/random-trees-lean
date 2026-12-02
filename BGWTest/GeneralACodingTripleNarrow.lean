/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.DiscreteForestTreeLaws
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.Main

/-!
# Narrow test for general marked-count coding triples

Leaf-only and full-mark specializations, canonical norming, and the random-size coordinates.
-/

namespace BGWTest.GeneralACodingTripleNarrow

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.DiscreteForest
open scoped ENNReal NNReal Topology

/-- Leaf-only admissible sequences instantiate the general marked-count theorem. -/
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  have hq' : ∀ k, ZetaAAdmissible μ {0} (q k) := fun k =>
    (zetaAAdmissible_singleton_zero μ (q k)).2 (hq k)
  have h := tendsto_zetaATreeLaw_codingTriple (A := {0}) hc hne
    (fun _ => Or.inl (Set.finite_singleton 0)) hB hqtop hq'
  simpa only [zetaATreeLaw_singleton_zero] using h

/-- Full-mark admissible sequences instantiate exact-size conditioning. -/
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ)) := by
  have hq' : ∀ k, ZetaAAdmissible μ Set.univ (q k) := fun k =>
    (zetaAAdmissible_iff_admissible hc hne (by simp) (q k)).2 (hq k)
  have h := tendsto_zetaATreeLaw_codingTriple (A := Set.univ) hc hne
    (fun _ => Or.inr (by simp)) hB hqtop hq'
  have hlaw : ∀ k, zetaATreeLaw μ Set.univ (q k) = exactTreeLaw μ (q k) :=
    fun _ => full_marks_law_eq hc hne (by simp)
  simpa only [hlaw] using h

/-- The canonical wrapper accepts an arbitrary admissible mark sequence. -/
example {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) → A.Finite ∨ Aᶜ.Finite)
    (hDA : ∃ a, StableDomain μ θ a)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map
      (codingTriple (norming (stepLaw μ) θ))) atTop (𝓝 (excTripleLaw θ)) := by
  exact tendsto_zetaATreeLaw_codingTriple_canonical hc hne hfc hDA hqtop hq

/-- Every coordinate uses the same random tree size and its random canonical argument `B_{|τ|}`. -/
example (B : ℕ → ℝ) (τ : LocallyFinite.Tree) :
    codingTriple B τ =
      (rescaledLuka (treeSize τ) (B (treeSize τ)) τ,
        rescaledContour (treeSize τ) (B (treeSize τ) / treeSize τ) τ,
        rescaledHeight (treeSize τ) (B (treeSize τ) / treeSize τ) τ) := by
  rfl

/-- The target carries one height twice; it is not a product of two independent height laws. -/
example (θ : ℝ) :
    excTripleLaw θ = (excLaw θ).map (fun p => (p.1, p.2, p.2)) := by
  rfl

end BGWTest.GeneralACodingTripleNarrow
