/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.DiscreteForestBlockLaw
public import BGW.StableTrees.PathTailCoding

/-!
# Stopped first excursions and BGW tree coding

The first block of the discrete offspring walk determines both the integer excursion through
its first hit of `-1` and its `ℕ∞`-valued hitting time. Under a critical nondegenerate
offspring law, `first_block_law` therefore identifies the joint law with the Łukasiewicz path
and size of one BGW tree. The two marginal laws follow by projection.

The law statements use the measurable structure `⊤` on `List ℤ`, installed here as a
`local instance`. A client using these statements declares the same local instance; the two
structures are definitionally equal. `BGWTest/FirstExcursionNarrow` exercises this recipe. No global
or scoped replacement instance is needed.
-/

@[expose] public section

namespace BGW.StableTrees.DiscreteForest

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
open BGW.StableTrees
open BGW.Probability.RealWalk

/-- Integer paths and their pairs with `ℕ∞` use the discrete measurable structure in this
packaging module. -/
local instance : MeasurableSpace (List ℤ) := ⊤

local instance : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩

/-- The integer offspring walk through its first hit of `-1`, including both endpoints when that
hit exists. Returns `[0]` when no hit exists, following the totalized natural-number `ladderTime`
convention. -/
noncomputable def firstExcursionPath (ω : ℕ → ℕ) : List ℤ :=
  (List.range (BGW.StableTrees.DiscreteForest.ladderTime ω 1 + 1)).map
    (BGW.StableTrees.DiscreteForest.walk ω)

/-- The Łukasiewicz path of a locally finite tree, obtained from all initial partial sums of
its DFS increment list. Infinite trees use the existing empty-increment fallback. -/
noncomputable def treeLukasiewiczPath (τ : BGW.LocallyFinite.Tree) : List ℤ :=
  (List.range ((PathTail.treeIncrements τ).length + 1)).map
    (fun k => ((PathTail.treeIncrements τ).take k).sum)

/-- The first weak hitting time of `-1` by the real walk with offspring-minus-one increments;
`⊤` denotes no hit. On finite-ladder paths this equals the discrete `ladderTime ω 1`. -/
noncomputable def firstExcursionTime (ω : ℕ → ℕ) : ℕ∞ :=
  walkHitTime 1 (PathTail.realForestIncrements ω)

private theorem treeIncrements_toLocallyFinite (t : PlaneTree) :
    PathTail.treeIncrements t.toLocallyFinite = t.increments := by
  rw [PathTail.treeIncrements, dite_eq_left t.finiteVertices_toLocallyFinite]
  change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).increments = _
  rw [Equiv.symm_apply_apply]

private theorem measurable_treeIncrements : Measurable PathTail.treeIncrements := by
  apply measurable_to_countable'
  intro a
  have heq : PathTail.treeIncrements ⁻¹' {a} =
      PlaneTree.toLocallyFinite '' {t | t.increments = a} ∪
        if a = [] then {τ | BGW.LocallyFinite.FiniteVertices τ}ᶜ else ∅ := by
    ext τ
    by_cases hτ : BGW.LocallyFinite.FiniteVertices τ
    · obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
      simp [treeIncrements_toLocallyFinite, t.finiteVertices_toLocallyFinite,
        PlaneTree.toLocallyFinite_injective.eq_iff]
    · have himage : τ ∉ PlaneTree.toLocallyFinite '' {t | t.increments = a} := by
        rintro ⟨t, _, rfl⟩
        exact hτ t.finiteVertices_toLocallyFinite
      simp only [mem_preimage, mem_singleton_iff, PathTail.treeIncrements,
        dite_eq_right hτ, mem_union, himage, false_or]
      by_cases ha : a = [] <;> simp [ha, hτ]
  rw [heq]
  apply ((Set.to_countable _).image _).measurableSet.union
  split_ifs
  · exact BGW.LocallyFinite.measurableSet_finiteVertices.compl
  · exact MeasurableSet.empty

private theorem measurable_treeLukasiewiczPath : Measurable treeLukasiewiczPath := by
  exact (measurable_of_countable (fun a : List ℤ =>
    (List.range (a.length + 1)).map (fun k => (a.take k).sum))).comp
      measurable_treeIncrements

private theorem measurable_treeIncrementLength :
    Measurable (fun τ => ((PathTail.treeIncrements τ).length : ℕ∞)) := by
  exact (measurable_of_countable (fun n : ℕ => (n : ℕ∞))).comp
    ((measurable_of_countable (fun a : List ℤ => a.length)).comp
      measurable_treeIncrements)

private theorem measurable_walkPath (n : ℕ) :
    Measurable (fun ω : ℕ → ℕ => (List.range n).map (walk ω)) := by
  have heq : (fun ω : ℕ → ℕ => (List.range n).map (walk ω)) =
      (fun a : Fin n → ℤ => List.ofFn a) ∘ (fun ω i => walk ω i.val) := by
    funext ω
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  rw [heq]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_walk i.val)

private theorem measurable_firstExcursionPath : Measurable firstExcursionPath := by
  let f : (ℕ → ℕ) × ℕ → List ℤ := fun p =>
    (List.range (p.2 + 1)).map (walk p.1)
  have hf : Measurable f := measurable_from_prod_countable_left fun n =>
    measurable_walkPath (n + 1)
  exact hf.comp (measurable_id.prodMk (measurable_ladderTime 1))

private theorem measurable_firstExcursionTime : Measurable firstExcursionTime := by
  have hi : Measurable PathTail.realForestIncrements := by
    unfold PathTail.realForestIncrements
    fun_prop
  exact (measurable_walkHitTime 1).comp hi

/-- The joint stopped-path observation is measurable for the discrete path structure. -/
theorem measurable_firstExcursionPair :
    Measurable (fun ω => (firstExcursionPath ω, firstExcursionTime ω)) :=
  measurable_firstExcursionPath.prodMk measurable_firstExcursionTime

/-- The joint Łukasiewicz-path and size observation is measurable. -/
theorem measurable_treePair : Measurable (fun τ => (treeLukasiewiczPath τ,
    ((PathTail.treeIncrements τ).length : ℕ∞))) :=
  measurable_treeLukasiewiczPath.prodMk measurable_treeIncrementLength

private theorem sum_map_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem firstExcursionPath_eq_block {ω : ℕ → ℕ} (hω : LadderFinite ω) :
    firstExcursionPath ω = treeLukasiewiczPath (blockLF ω 0) := by
  have hsize : (PathTail.treeIncrements (blockLF ω 0)).length = ladderTime ω 1 := by
    rw [blockLF, treeIncrements_toLocallyFinite, PlaneTree.length_increments,
      first_block_size hω]
  rw [firstExcursionPath, treeLukasiewiczPath, hsize]
  apply List.map_congr_left
  intro k hk
  have hkle : k ≤ ladderTime ω 1 := Nat.le_of_lt_succ (List.mem_range.mp hk)
  rw [blockLF, treeIncrements_toLocallyFinite]
  change walk ω k = ((blockTree ω 0).increments.take k).sum
  rw [PlaneTree.increments, degrees_blockTree hω]
  simp only [blockDegrees, ladderTime_zero, Nat.sub_zero, zero_add,
    ← List.map_take, List.take_range, min_eq_left hkle, List.map_map,
    Function.comp_def, walk]
  exact (sum_map_range (fun i => (ω i : ℤ) - 1) k).symm

private theorem firstExcursionTime_eq_block {ω : ℕ → ℕ} (hω : LadderFinite ω) :
    firstExcursionTime ω = ((PathTail.treeIncrements (blockLF ω 0)).length : ℕ∞) := by
  rw [firstExcursionTime, PathTail.hitTime_eq hω, blockLF,
    treeIncrements_toLocallyFinite, PlaneTree.length_increments, first_block_size hω]

/-- Under a critical nondegenerate offspring law, the joint law of the stopped integer path
and its `ℕ∞`-valued first hitting time equals the joint law of one BGW tree's Łukasiewicz
path and total size. The time coordinate on the tree side is the increment-list length cast
to `ℕ∞`. The statement uses the measurable structure `⊤` on `List ℤ`, declared here as a
`local instance`; a client must declare the same local instance. -/
theorem firstExcursion_law (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ((offspringSeqLaw μ).toMeasure).map
        (fun ω => (firstExcursionPath ω, firstExcursionTime ω)) =
      (BGW.LocallyFinite.bienaymeLaw μ.toMeasure).map
        (fun τ => (treeLukasiewiczPath τ,
          ((PathTail.treeIncrements τ).length : ℕ∞))) := by
  have hae : (fun ω => (firstExcursionPath ω, firstExcursionTime ω)) =ᵐ[
      (offspringSeqLaw μ).toMeasure]
      (fun ω => (treeLukasiewiczPath (blockLF ω 0),
        ((PathTail.treeIncrements (blockLF ω 0)).length : ℕ∞))) := by
    filter_upwards [ae_ladderFinite μ hc hne] with ω hω
    rw [firstExcursionPath_eq_block hω, firstExcursionTime_eq_block hω]
  rw [Measure.map_congr hae, ← first_block_law μ hc hne,
    Measure.map_map measurable_treePair measurable_blockLF.eval]
  rfl

/-- The law of `(W₀, …, W_{ζ₁})` is the law of the Łukasiewicz path of one BGW tree. This is
the path marginal of `firstExcursion_law`. The statement uses the measurable structure `⊤` on
`List ℤ`, declared here as a `local instance`; a client must declare the same local instance. -/
theorem firstExcursionPath_law (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ((offspringSeqLaw μ).toMeasure).map firstExcursionPath =
      (BGW.LocallyFinite.bienaymeLaw μ.toMeasure).map treeLukasiewiczPath := by
  have h := congrArg (fun M : Measure (List ℤ × ℕ∞) => M.map Prod.fst)
    (firstExcursion_law μ hc hne)
  rwa [Measure.map_map measurable_fst measurable_firstExcursionPair,
    Measure.map_map measurable_fst measurable_treePair] at h

/-- The first hitting time of `-1` has the same `ℕ∞`-valued law as the increment-list length of
one BGW tree. This length equals total progeny on finite trees and is `0` on infinite trees.
Infinite trees and no-hit paths are null under the critical/nondegenerate hypotheses. -/
theorem firstExcursionTime_law (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ((offspringSeqLaw μ).toMeasure).map firstExcursionTime =
      (BGW.LocallyFinite.bienaymeLaw μ.toMeasure).map
        (fun τ => ((PathTail.treeIncrements τ).length : ℕ∞)) := by
  have h := congrArg (fun M : Measure (List ℤ × ℕ∞) => M.map Prod.snd)
    (firstExcursion_law μ hc hne)
  rwa [Measure.map_map measurable_snd measurable_firstExcursionPair,
    Measure.map_map measurable_snd measurable_treePair] at h

end BGW.StableTrees.DiscreteForest
