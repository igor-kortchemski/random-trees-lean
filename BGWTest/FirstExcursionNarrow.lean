/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.DiscreteForestFirstExcursion

/-!
# Narrow checks for stopped first excursions

The marginal interfaces are obtained by projection of the joint first-excursion law. For the
critical binary offspring law, the joint atoms of the one-vertex tree and of the root with
two leaf children are computed through their finite offspring prefixes.
-/

@[expose] public section

namespace BGW.StableTrees.DiscreteForest

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open BGW.StableTrees

local instance : MeasurableSpace (List ℤ) := ⊤

local instance : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩

private noncomputable def criticalBinary : PMF ℕ :=
  PMF.ofFinset (fun n => if n = 0 ∨ n = 2 then (1 / 2 : ℝ≥0∞) else 0) {0, 2}
    (by
      norm_num
      exact ENNReal.inv_two_add_inv_two) (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

private theorem criticalBinary_isCritical : IsCritical criticalBinary := by
  unfold IsCritical
  rw [tsum_eq_sum (s := {0, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by intro h; subst b; simp at hb
    have hb2 : b ≠ 2 := by intro h; subst b; simp at hb
    simp [criticalBinary, hb0, hb2])]
  norm_num [criticalBinary]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem criticalBinary_nondegenerate : criticalBinary 1 ≠ 1 := by
  norm_num [criticalBinary]

example :
    ((offspringSeqLaw criticalBinary).toMeasure).map firstExcursionPath =
      (BGW.LocallyFinite.bienaymeLaw criticalBinary.toMeasure).map treeLukasiewiczPath := by
  exact firstExcursionPath_law criticalBinary criticalBinary_isCritical
    criticalBinary_nondegenerate

example :
    ((offspringSeqLaw criticalBinary).toMeasure).map firstExcursionTime =
      (BGW.LocallyFinite.bienaymeLaw criticalBinary.toMeasure).map
        (fun τ => ((PathTail.treeIncrements τ).length : ℕ∞)) := by
  exact firstExcursionTime_law criticalBinary criticalBinary_isCritical
    criticalBinary_nondegenerate

example : ((offspringSeqLaw criticalBinary).toMeasure).map
    (fun ω => (firstExcursionPath ω, firstExcursionTime ω)) {([0, -1], 1)} = 1 / 2 := by
  rw [Measure.map_apply measurable_firstExcursionPair (measurableSet_singleton _)]
  have hevent : (fun ω => (firstExcursionPath ω, firstExcursionTime ω)) ⁻¹'
      {([0, -1], 1)} =ᵐ[(offspringSeqLaw criticalBinary).toMeasure]
      {ω | seqPrefix 1 ω = [0]} := by
    filter_upwards [ae_ladderFinite criticalBinary criticalBinary_isCritical
      criticalBinary_nondegenerate] with ω hω
    apply propext
    constructor
    · intro h
      change (firstExcursionPath ω, firstExcursionTime ω) = ([0, -1], 1) at h
      have ht := congrArg Prod.snd h
      rw [firstExcursionTime, PathTail.hitTime_eq hω] at ht
      change (ladderTime ω 1 : ℕ∞) = 1 at ht
      have hL : ladderTime ω 1 = 1 := by exact_mod_cast ht
      have hw := walk_ladderTime hω 1
      rw [hL] at hw
      have hzero : ω 0 = 0 := by
        simp [walk] at hw
        omega
      simp [seqPrefix, hzero]
    · intro hpre
      have hzero : ω 0 = 0 := by
        have h := congrArg (fun a : List ℕ => a[0]?) hpre
        simpa [seqPrefix] using h
      have hL : ladderTime ω 1 = 1 := by
        have h := ladderTime_of_forest_prefix ω [PlaneTree.node []]
          (by simpa [PlaneForest.size, PlaneTree.size] using hpre)
        simpa [PlaneForest.size, PlaneTree.size] using h
      change (firstExcursionPath ω, firstExcursionTime ω) = ([0, -1], 1)
      apply Prod.ext
      · simp [firstExcursionPath, hL, List.range_succ, walk, hzero]
      · simp [firstExcursionTime, PathTail.hitTime_eq hω, hL]
  rw [measure_congr hevent]
  simpa [criticalBinary] using seqPrefix_mass criticalBinary [0]

example : ((offspringSeqLaw criticalBinary).toMeasure).map
    (fun ω => (firstExcursionPath ω, firstExcursionTime ω))
    {([0, 1, 0, -1], 3)} = 1 / 8 := by
  rw [Measure.map_apply measurable_firstExcursionPair (measurableSet_singleton _)]
  have hevent : (fun ω => (firstExcursionPath ω, firstExcursionTime ω)) ⁻¹'
      {([0, 1, 0, -1], 3)} =ᵐ[(offspringSeqLaw criticalBinary).toMeasure]
      {ω | seqPrefix 3 ω = [2, 0, 0]} := by
    filter_upwards [ae_ladderFinite criticalBinary criticalBinary_isCritical
      criticalBinary_nondegenerate] with ω hω
    apply propext
    constructor
    · intro h
      change (firstExcursionPath ω, firstExcursionTime ω) = ([0, 1, 0, -1], 3) at h
      have ht := congrArg Prod.snd h
      rw [firstExcursionTime, PathTail.hitTime_eq hω] at ht
      change (ladderTime ω 1 : ℕ∞) = 3 at ht
      have hL : ladderTime ω 1 = 3 := by exact_mod_cast ht
      have hp := congrArg Prod.fst h
      have hw1 : walk ω 1 = 1 := by
        have hv := congrArg (fun a : List ℤ => a[1]?) hp
        simpa [firstExcursionPath, hL] using hv
      have hw2 : walk ω 2 = 0 := by
        have hv := congrArg (fun a : List ℤ => a[2]?) hp
        simpa [firstExcursionPath, hL] using hv
      have hw3 : walk ω 3 = -1 := by
        have hv := congrArg (fun a : List ℤ => a[3]?) hp
        simpa [firstExcursionPath, hL] using hv
      have hzero : ω 0 = 2 := by simp [walk] at hw1; omega
      have hone : ω 1 = 0 := by
        simp [walk, Finset.sum_range_succ] at hw1 hw2
        omega
      have htwo : ω 2 = 0 := by
        simp [walk, Finset.sum_range_succ] at hw2 hw3
        omega
      simp [seqPrefix, List.range_succ, hzero, hone, htwo]
    · intro hpre
      have hzero : ω 0 = 2 := by
        have h := congrArg (fun a : List ℕ => a[0]?) hpre
        simpa [seqPrefix] using h
      have hone : ω 1 = 0 := by
        have h := congrArg (fun a : List ℕ => a[1]?) hpre
        simpa [seqPrefix] using h
      have htwo : ω 2 = 0 := by
        have h := congrArg (fun a : List ℕ => a[2]?) hpre
        simpa [seqPrefix] using h
      have hL : ladderTime ω 1 = 3 := by
        have h := ladderTime_of_forest_prefix ω
          [PlaneTree.node [PlaneTree.node [], PlaneTree.node []]]
          (by simpa [PlaneForest.size, PlaneTree.size] using hpre)
        simpa [PlaneForest.size, PlaneTree.size] using h
      change (firstExcursionPath ω, firstExcursionTime ω) = ([0, 1, 0, -1], 3)
      apply Prod.ext
      · simp [firstExcursionPath, hL, List.range_succ, walk, Finset.sum_range_succ,
          hzero, hone, htwo]
      · simp [firstExcursionTime, PathTail.hitTime_eq hω, hL]
  rw [measure_congr hevent]
  rw [show {ω | seqPrefix 3 ω = [2, 0, 0]} =
    {ω | seqPrefix [2, 0, 0].length ω = [2, 0, 0]} by rfl, seqPrefix_mass]
  norm_num [criticalBinary]
  calc
    2⁻¹ * (2⁻¹ * 2⁻¹) = (2⁻¹ : ℝ≥0∞) ^ 3 := by ring
    _ = (2 ^ 3 : ℝ≥0∞)⁻¹ := by rw [ENNReal.inv_pow]
    _ = 8⁻¹ := by norm_num

end BGW.StableTrees.DiscreteForest
