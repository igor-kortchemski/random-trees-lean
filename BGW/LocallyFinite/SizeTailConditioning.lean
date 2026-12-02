/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SizeConditioning
public import BGW.Tree.LocallyFinite
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ConditionalProbability

/-!
# BGW trees conditioned on having at least a given size

The inclusive size-tail event contains infinite trees and finite trees with at least the requested
number of vertices. The conditioned law uses ordinary conditional probability when the event is
nonnull and the Dirac leaf otherwise. Finite complete trees show that positive mass at zero and at
a positive degree make every size tail nonnull.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

namespace BGW.StableTrees.Attraction

/-- Trees that are infinite or have at least `n` vertices. -/
def sizeGeEvent (n : ℕ) : Set BGW.LocallyFinite.Tree :=
  {T | ¬ BGW.LocallyFinite.FiniteVertices T ∨ n ≤ {u | BGW.LocallyFinite.Present T u}.ncard}

end BGW.StableTrees.Attraction

namespace BGW.StableTrees.DiscreteForest

/-- The inclusive size-tail event, containing infinite trees, is measurable. -/
theorem measurableSet_sizeGeEvent (n : ℕ) : MeasurableSet (Attraction.sizeGeEvent n) := by
  have heq : Attraction.sizeGeEvent n = (⋃ k : Fin n, BGW.LocallyFinite.sizeEvent k)ᶜ := by
    ext T
    change (¬BGW.LocallyFinite.FiniteVertices T ∨
      n ≤ {u | BGW.LocallyFinite.Present T u}.ncard) ↔
      T ∉ ⋃ k : Fin n, BGW.LocallyFinite.sizeEvent k
    simp only [mem_iUnion, BGW.LocallyFinite.sizeEvent, mem_ofPred_eq, not_exists]
    constructor
    · rintro (hinf | hn) k hk
      · exact hinf hk.1
      · have hkn := k.isLt
        omega
    · intro h
      by_cases hf : BGW.LocallyFinite.FiniteVertices T
      · right
        by_contra hn
        let k : Fin n := ⟨{u | BGW.LocallyFinite.Present T u}.ncard, by omega⟩
        exact h k ⟨hf, rfl⟩
      · exact Or.inl hf
  rw [heq]
  exact (MeasurableSet.iUnion fun k : Fin n => BGW.LocallyFinite.measurableSet_sizeEvent k).compl

/-- On a finite tree, the inclusive tail event is the ordinary size inequality. -/
theorem toLocallyFinite_mem_sizeGe (t : BGW.PlaneTree) (n : ℕ) :
    t.toLocallyFinite ∈ Attraction.sizeGeEvent n ↔ n ≤ t.size := by
  change (¬BGW.LocallyFinite.FiniteVertices t.toLocallyFinite ∨
    n ≤ {u | BGW.LocallyFinite.Present t.toLocallyFinite u}.ncard) ↔ _
  rw [BGW.LocallyFinite.ncard_present_toLocallyFinite]
  exact or_iff_right (not_not_intro t.finiteVertices_toLocallyFinite)

/-- The BGW law conditioned on size `≥ n`; the event includes all infinite trees.
The Dirac law at the leaf is used when the conditioning event has mass zero. -/
noncomputable def tailTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure BGW.LocallyFinite.Tree :=
  if h : BGW.LocallyFinite.bienaymeLaw μ.toMeasure (Attraction.sizeGeEvent n) ≠ 0 then
    ⟨(BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|Attraction.sizeGeEvent n],
      cond_isProbabilityMeasure h⟩
  else ⟨Measure.dirac BGW.LocallyFinite.leaf, inferInstance⟩

/-- With positive tail mass, `tailTreeLaw` is exactly the conditional BGW measure. -/
theorem tailTreeLaw_toMeasure (μ : PMF ℕ) (n : ℕ)
    (h : BGW.LocallyFinite.bienaymeLaw μ.toMeasure (Attraction.sizeGeEvent n) ≠ 0) :
    (tailTreeLaw μ n).toMeasure =
      (BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|Attraction.sizeGeEvent n] := by
  have heq : tailTreeLaw μ n =
      (⟨(BGW.LocallyFinite.bienaymeLaw μ.toMeasure)[|Attraction.sizeGeEvent n],
        cond_isProbabilityMeasure h⟩ : ProbabilityMeasure BGW.LocallyFinite.Tree) :=
    dite_eq_left h
  exact congrArg ProbabilityMeasure.toMeasure heq

private def completeTree (j : ℕ) : ℕ → PlaneTree
  | 0 => PlaneTree.node []
  | n + 1 => PlaneTree.node (List.replicate j (completeTree j n))

private theorem size_completeTree (j n : ℕ) (hj : 1 ≤ j) : n ≤ (completeTree j n).size := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs : (completeTree j (n + 1)).size = 1 + j * (completeTree j n).size := by
      simp [completeTree, PlaneTree.size_node]
    rw [hs]
    nlinarith

private theorem weight_completeTree (μ : PMF ℕ) (j n : ℕ) (h0 : μ 0 ≠ 0)
    (hj : μ j ≠ 0) : PlaneTree.weight μ (completeTree j n) ≠ 0 := by
  induction n with
  | zero => simpa [completeTree, PlaneTree.weight_node] using h0
  | succ n ih =>
    simp only [completeTree, PlaneTree.weight_node, List.length_replicate,
      List.map_replicate, List.prod_replicate]
    exact mul_ne_zero hj (pow_ne_zero _ ih)

end BGW.StableTrees.DiscreteForest

namespace BGW.LocallyFinite

/-- Positive mass at zero and at some degree at least one gives every size tail positive BGW mass.
Finite complete trees prove this without criticality, unbounded support, or infinite-tree mass. -/
theorem bienaymeLaw_sizeGeEvent_ne_zero_of_exists_pos_degree (μ : PMF ℕ)
    (hzero : μ 0 ≠ 0) (hj : ∃ j : ℕ, 1 ≤ j ∧ μ j ≠ 0) (n : ℕ) :
    bienaymeLaw μ.toMeasure (StableTrees.Attraction.sizeGeEvent n) ≠ 0 := by
  obtain ⟨j, hj, hμj⟩ := hj
  let t := StableTrees.DiscreteForest.completeTree j n
  have hsize : n ≤ t.size := StableTrees.DiscreteForest.size_completeTree j n hj
  have hw : PlaneTree.weight μ t ≠ 0 :=
    StableTrees.DiscreteForest.weight_completeTree μ j n hzero hμj
  have hatom : bienaymeLaw μ.toMeasure {t.toLocallyFinite} ≠ 0 := by
    rw [bienaymeLaw_toLocallyFinite]
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hw
  apply ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hatom) (measure_mono ?_))
  intro τ hτ
  obtain rfl := Set.mem_singleton_iff.mp hτ
  exact Or.inr (by rwa [ncard_present_toLocallyFinite])

end BGW.LocallyFinite
