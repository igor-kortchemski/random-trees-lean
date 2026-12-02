/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkCyclic
public import BGW.StableTrees.DiscreteForestPrefixCoding

/-!
# Mark counts on deterministic exploration prefixes

This module counts marks on finite prefixes, transports completion kernels to Bienaymé forests,
and proves deterministic-prefix mass factorizations.

Provenance: `BGWLeaves/GeneralAFunctional/TreePrefix.lean` in donor
`invariance-principles-galton-watson-leaves` at revision
`0f3642f00d79fe45b87d6dae021868696f9c00f3`; mathematical source [Kortchemski2012], §8.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open scoped ENNReal BigOperators Classical

noncomputable section

/-- Count entries of a finite degree word lying in `A`, without a surviving-prefix assumption. -/
-- Ported from donor revision `0f3642f`, `BGWLeaves/GeneralAFunctional/TreePrefix.lean`.
noncomputable def prefixMarks (A : Set ℕ) (a : List ℕ) : ℕ :=
  a.countP (fun d => decide (d ∈ A))

@[simp] theorem prefixMarks_nil (A : Set ℕ) : prefixMarks A [] = 0 := by
  rfl

/-- Prefix marks are additive under concatenation. -/
theorem prefixMarks_append (A : Set ℕ) (a b : List ℕ) :
    prefixMarks A (a ++ b) = prefixMarks A a + prefixMarks A b := by
  simp [prefixMarks, List.countP_append]

/-- The prefix mark count agrees with the walk's count on its first `k` entries. -/
theorem prefixMarks_seqPrefix (A : Set ℕ) (ω : ℕ → ℕ) (k : ℕ) :
    prefixMarks A (seqPrefix k ω) = walkACount A ω k := by
  induction k with
  | zero => simp [prefixMarks, seqPrefix, walkACount]
  | succ k ih =>
      rw [walkACount_succ, ← ih]
      simp [prefixMarks, seqPrefix, List.range_succ, List.countP_append]

/-- Count marks up to completion of the first `j` ladder trees. A missing ladder hit gives the
junk value `0`; at `j = 0`, zero is the genuine count on the empty prefix. -/
-- Ported from donor revision `0f3642f`, `BGWLeaves/GeneralAFunctional/TreePrefix.lean`.
noncomputable def completionMarks (A : Set ℕ) (j : ℕ) (ω : ℕ → ℕ) : ℕ :=
  prefixMarks A (seqPrefix (DiscreteForest.ladderTime ω j) ω)

/-- The completion count is the walk's mark count stopped at the ladder time. -/
theorem completionMarks_eq_walkACount (A : Set ℕ) (j : ℕ) (ω : ℕ → ℕ) :
    completionMarks A j ω = walkACount A ω (DiscreteForest.ladderTime ω j) := by
  exact prefixMarks_seqPrefix A ω _

/-- The ladder-completion mark count is measurable. -/
theorem measurable_completionMarks (A : Set ℕ) (j : ℕ) :
    Measurable (completionMarks A j) := by
  have he : completionMarks A j =
      fun ω => walkACount A ω (DiscreteForest.ladderTime ω j) := by
    funext ω
    exact completionMarks_eq_walkACount A j ω
  rw [he]
  have hprod : Measurable (fun p : (ℕ → ℕ) × ℕ => walkACount A p.1 p.2) :=
    measurable_from_prod_countable_left (measurable_walkACount A)
  exact hprod.comp (measurable_id.prodMk (measurable_ladderTime j))

/-- The ladder completion count is the sum of the counts on its decoded trees. -/
theorem completionMarks_eq_sum {ω : ℕ → ℕ} (hω : LadderFinite ω)
    (A : Set ℕ) (j : ℕ) :
    completionMarks A j ω = ∑ i : Fin j, treeACount A (blockTree ω i) := by
  rw [completionMarks, ← degrees_blockPrefix hω]
  simp only [blockPrefix, PlaneForest.degrees, List.map_ofFn]
  simp only [prefixMarks, List.countP_flatten, List.map_ofFn, List.sum_ofFn,
    GeneralA.Marked.treeACount, PlaneTree.treeACount, Function.comp_def]

/-- A surviving prefix lies strictly before the end of the first tree. -/
private theorem prefix_lt_ladderTime {ω : ℕ → ℕ} (hω : LadderFinite ω)
    {a : List ℕ} (ha : seqPrefix a.length ω = a) (hs : IsSurvivingPrefix a) :
    a.length < DiscreteForest.ladderTime ω 1 := by
  by_contra h
  have hle : DiscreteForest.ladderTime ω 1 ≤ a.length := by omega
  have hp := hs (DiscreteForest.ladderTime ω 1) hle
  change 0 ≤ prefixWalk (a.take (DiscreteForest.ladderTime ω 1)) at hp
  rw [← ha, take_seqPrefix _ _ _ hle, prefixWalk_seqPrefix, walk_ladderTime hω] at hp
  omega

/-- First passage of the remaining forest after a surviving deterministic prefix. -/
private theorem ladderTime_shift_prefix {ω : ℕ → ℕ} (hω : LadderFinite ω)
    {a : List ℕ} (ha : seqPrefix a.length ω = a) (hs : IsSurvivingPrefix a) :
    DiscreteForest.ladderTime (DiscreteForest.shiftSeq a.length ω) (prefixStack a) =
      DiscreteForest.ladderTime ω 1 - a.length := by
  have hlt := prefix_lt_ladderTime hω ha hs
  have hh := (prefix_ladder_iff_forestHit hω rfl hlt hs).mp ⟨ha, rfl⟩
  change sInf {k | walk (DiscreteForest.shiftSeq a.length ω) k =
    -(prefixStack a : ℤ)} = _
  apply le_antisymm (Nat.sInf_le hh.2.1)
  by_contra hn
  change ¬ DiscreteForest.ladderTime ω 1 - a.length ≤
    DiscreteForest.ladderTime (DiscreteForest.shiftSeq a.length ω) (prefixStack a) at hn
  have hle : DiscreteForest.ladderTime (DiscreteForest.shiftSeq a.length ω) (prefixStack a) ≤
      DiscreteForest.ladderTime ω 1 - a.length := Nat.sInf_le hh.2.1
  have he := Nat.sInf_mem
    (s := {k | walk (DiscreteForest.shiftSeq a.length ω) k = -(prefixStack a : ℤ)})
    ⟨_, hh.2.1⟩
  change walk (DiscreteForest.shiftSeq a.length ω)
    (DiscreteForest.ladderTime (DiscreteForest.shiftSeq a.length ω) (prefixStack a)) = _ at he
  have hp := hh.2.2
    (DiscreteForest.ladderTime (DiscreteForest.shiftSeq a.length ω) (prefixStack a)) (by omega)
  rw [he] at hp
  omega

/-- Marks split additively at a surviving deterministic prefix. -/
theorem completionMarks_split {ω : ℕ → ℕ} (hω : LadderFinite ω)
    (A : Set ℕ) {a : List ℕ} (ha : seqPrefix a.length ω = a)
    (hs : IsSurvivingPrefix a) :
    completionMarks A 1 ω = prefixMarks A a +
      completionMarks A (prefixStack a) (DiscreteForest.shiftSeq a.length ω) := by
  have hlt := prefix_lt_ladderTime hω ha hs
  unfold completionMarks
  rw [ladderTime_shift_prefix hω ha hs]
  conv_lhs => rw [show DiscreteForest.ladderTime ω 1 =
    a.length + (DiscreteForest.ladderTime ω 1 - a.length) by omega,
    seqPrefix_add, prefixMarks_append, ha]

/-- The `A`-marked completion kernel in the iid exploration representation. Missing ladder hits
contribute their totalized zero counts. This is an unnormalized mass, not a conditional law. Its
forest interpretation uses `completionMass_eq_forest`, hypotheses included; at `j = 0`, the masses
are `1` at `n = 0` and `0` otherwise. -/
-- Ported from donor revision `0f3642f`, `BGWLeaves/GeneralAFunctional/TreePrefix.lean`.
noncomputable def completionMass (μ : PMF ℕ) (A : Set ℕ) (j n : ℕ) : ℝ≥0∞ :=
  (offspringSeqLaw μ).toMeasure {ω | completionMarks A j ω = n}

/-- Deterministic-prefix factorization, with the impossible-count convention explicit. -/
theorem completion_prefix_mass (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (a : List ℕ) (n : ℕ) (hs : IsSurvivingPrefix a) :
    (offspringSeqLaw μ).toMeasure
        {ω | seqPrefix a.length ω = a ∧ completionMarks A 1 ω = n} =
      (a.map μ).prod * if prefixMarks A a ≤ n then
        completionMass μ A (prefixStack a) (n - prefixMarks A a) else 0 := by
  by_cases hkn : prefixMarks A a ≤ n
  · have heq : {ω | seqPrefix a.length ω = a ∧ completionMarks A 1 ω = n} =ᵐ[
        (offspringSeqLaw μ).toMeasure]
        {ω | seqPrefix a.length ω = a} ∩ DiscreteForest.shiftSeq a.length ⁻¹'
          {ω | completionMarks A (prefixStack a) ω = n - prefixMarks A a} := by
      filter_upwards [ae_ladderFinite μ hc hne] with ω hω
      apply propext
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨ha, hn⟩
        have he := completionMarks_split hω A (a := a) ha hs
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, hn⟩
        have he := completionMarks_split hω A (a := a) ha hs
        exact ⟨ha, by omega⟩
    rw [ite_eq_left hkn, measure_congr heq, seqPrefix_inter_shift_mass μ a
      (measurableSet_eq_fun (measurable_completionMarks A _) measurable_const)]
    rfl
  · rw [ite_eq_right hkn, mul_zero]
    have heq : {ω | seqPrefix a.length ω = a ∧ completionMarks A 1 ω = n} =ᵐ[
        (offspringSeqLaw μ).toMeasure] ∅ := by
      filter_upwards [ae_ladderFinite μ hc hne] with ω hω
      apply propext
      constructor
      · rintro ⟨ha, hn⟩
        have he := completionMarks_split hω A (a := a) ha hs
        simp only [mem_empty_iff_false]
        omega
      · simp
    rw [measure_congr heq, measure_empty]

/-- Finite forests with a specified total mark count. At `j = 0`, the unique empty forest
belongs exactly when `n = 0`. -/
-- Ported from donor revision `0f3642f`, `BGWLeaves/GeneralAFunctional/TreePrefix.lean`.
def markedForestEvent (A : Set ℕ) (j n : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  {F | (∀ i, FiniteVertices (F i)) ∧ ∑ i, zetaA A (F i) = (n : ℕ∞)}

/-- The marked forest event is the image of the finite plane-forest count event. -/
theorem markedForestEvent_eq_image (A : Set ℕ) (j n : ℕ) :
    markedForestEvent A j n =
      (fun ts : Fin j → PlaneTree => fun i => (ts i).toLocallyFinite) ''
        {ts | ∑ i, treeACount A (ts i) = n} := by
  ext F
  constructor
  · rintro ⟨hF, hn⟩
    choose ts hts using fun i => (exists_toLocallyFinite_iff (F i)).mpr (hF i)
    refine ⟨ts, ?_, funext hts⟩
    have he : ∑ i, zetaA A (F i) = ((∑ i, treeACount A (ts i) : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hts i, zetaA_toLocallyFinite]
    rw [he] at hn
    exact ENat.natCast_inj.mp hn
  · rintro ⟨ts, hn, rfl⟩
    refine ⟨fun i => (ts i).finiteVertices_toLocallyFinite, ?_⟩
    simp_rw [zetaA_toLocallyFinite]
    rw [← Nat.cast_sum, hn]

/-- The marked forest event is measurable. -/
theorem measurableSet_markedForestEvent (A : Set ℕ) (j n : ℕ) :
    MeasurableSet (markedForestEvent A j n) := by
  rw [markedForestEvent_eq_image]
  exact ((Set.to_countable _).image _).measurableSet

/-- Finite initial ladder blocks have the product BGW law. -/
private theorem initial_blocks_law (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) (j : ℕ) :
    (offspringSeqLaw μ).toMeasure.map (fun ω (i : Fin j) => blockLF ω i) =
      Measure.pi (fun _ : Fin j => bienaymeLaw μ.toMeasure) := by
  have h := congrArg (fun M : Measure (ℕ → LocallyFinite.Tree) =>
    M.map (fun F (i : Fin j) => F i)) (blockTrees_law μ hc hne)
  rw [Measure.map_map (by fun_prop) measurable_blockLF,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi] at h
  exact h

/-- The exploration completion kernel is the marked-count law of a BGW forest. -/
theorem completionMass_eq_forest (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (j n : ℕ) :
    completionMass μ A j n = forestLaw μ j (markedForestEvent A j n) := by
  unfold forestLaw
  rw [← initial_blocks_law μ hc hne j,
    Measure.map_apply (Measurable.of_eval fun i => measurable_blockLF.eval)
      (measurableSet_markedForestEvent A j n)]
  apply measure_congr
  filter_upwards [ae_ladderFinite μ hc hne] with ω hω
  apply propext
  change completionMarks A j ω = n ↔
    (∀ i : Fin j, FiniteVertices (blockLF ω i)) ∧
      ∑ i : Fin j, zetaA A (blockLF ω i) = (n : ℕ∞)
  have hf : ∀ i : Fin j, FiniteVertices (blockLF ω i) :=
    fun i => (blockTree ω i).finiteVertices_toLocallyFinite
  rw [and_iff_right hf]
  simp only [blockLF, zetaA_toLocallyFinite, ← Nat.cast_sum,
    ENat.natCast_inj, completionMarks_eq_sum hω]

/-- Tree realization of the completion mark count of the first block. -/
theorem zetaA_first_block {ω : ℕ → ℕ} (hω : LadderFinite ω) (A : Set ℕ) :
    zetaA A (blockLF ω 0) = (completionMarks A 1 ω : ℕ∞) := by
  rw [completionMarks_eq_sum hω]
  simp [blockLF, zetaA_toLocallyFinite]

/-- The mark-count mass on a surviving deterministic prefix. -/
theorem zetaAEvent_prefixCylinder_mass (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (a : List ℕ) (n : ℕ) (hs : IsSurvivingPrefix a) :
    bienaymeLaw μ.toMeasure (zetaAEvent A n ∩ prefixCylinder a.length a) =
      (a.map μ).prod * if prefixMarks A a ≤ n then
        forestLaw μ (prefixStack a)
          (markedForestEvent A (prefixStack a) (n - prefixMarks A a)) else 0 := by
  rw [← completionMass_eq_forest μ hc hne,
    ← completion_prefix_mass μ hc hne A a n hs,
    ← first_block_law μ hc hne,
    Measure.map_apply measurable_blockLF.eval
      ((measurableSet_zetaAEvent A n).inter (measurableSet_prefixCylinder _ _)),
    zetaAEvent_eq_finiteVertices]
  apply measure_congr
  filter_upwards [ae_ladderFinite μ hc hne] with ω hω
  apply propext
  change ((FiniteVertices (blockLF ω 0) ∧ zetaA A (blockLF ω 0) = (n : ℕ∞)) ∧
    FiniteVertices (blockLF ω 0) ∧ treePrefix a.length (blockLF ω 0) = a) ↔ _
  have hf := (blockTree ω 0).finiteVertices_toLocallyFinite
  rw [zetaA_first_block hω, ENat.natCast_inj]
  constructor
  · rintro ⟨⟨_, hn⟩, _, hp⟩
    have hlen : a.length ≤ DiscreteForest.ladderTime ω 1 := by
      have hl := congrArg List.length hp
      rw [blockLF, treePrefix_toLocallyFinite, List.length_take,
        PlaneTree.length_degrees, first_block_size hω] at hl
      omega
    rw [treePrefix_first_block hω _ hlen] at hp
    exact ⟨hp, hn⟩
  · rintro ⟨ha, hn⟩
    refine ⟨⟨hf, hn⟩, hf, ?_⟩
    rw [treePrefix_first_block hω _ (prefix_lt_ladderTime hω ha hs).le]
    exact ha

/-- Real-valued prefix completion identity for use in prefix densities. -/
theorem zetaAEvent_prefixCylinder_real (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (a : List ℕ) (n : ℕ) (hs : IsSurvivingPrefix a) :
    (bienaymeLaw μ.toMeasure).real (zetaAEvent A n ∩ prefixCylinder a.length a) =
      degreeWeight μ a * if prefixMarks A a ≤ n then
        (forestLaw μ (prefixStack a)
          (markedForestEvent A (prefixStack a) (n - prefixMarks A a))).toReal else 0 := by
  rw [measureReal_def, zetaAEvent_prefixCylinder_mass μ hc hne A a n hs, ENNReal.toReal_mul]
  split_ifs <;> rfl

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
