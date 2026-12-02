/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkStopped
public import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockLocal
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeLocal
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ChiBlock

import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan
import BGW.StableTrees.LeafConditioning.LeafMass.YLaw
import BGW.StableTrees.Attraction.TransformConvergence

/-!
# Arbitrary-mark stopped-walk local limit

This module defines the signed stopped kernel, identifies its zero-count and leaf special cases,
expresses it through the block walk, and proves the uniform local limit theorem.
-/

/-
Proofs adapted from the formalization accompanying [Kortchemski2012], Lemmas 6.10--6.11.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.DiscreteForest
open BGW.StableTrees.LeafConditioning BGW.StableTrees.LeafConditioning.GeneralA
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.StableTrees.LeafConditioning.GeneralA.Regroup
open BGW.Probability BGW.Probability.RandomWalk
open scoped ENNReal NNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The block-walk lattice local limit retains the one-step endpoint shift. -/
private theorem block_local_shifted {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} (hc : IsCritical μ)
    (hDA : ∃ a, StableDomain μ θ a) (hA : μ.toMeasure A ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℤ,
      |markScale μ A θ n *
          intWalkProb (blockStep μ A) n (-1 - j) -
        (if (arithFactor μ A : ℤ) ∣ (n : ℤ) - 1 - j then
          (arithFactor μ A : ℝ) * Scalar.stableDensity θ
            ((-1 - (j : ℝ)) /
              markScale μ A θ n) else 0)| ≤ ε := by
  have hne := hDA.choose_spec.nondegenerate
  obtain ⟨hprob, hi, hm⟩ := GeneralAInf.BlockStable.blockStep_firstMoment hc hA
  let := hprob
  change mean (blockStep μ A) = 0 at hm
  have hattr := GeneralAInf.BlockStable.blockStep_isStableAttracted hc hne hDA hA
  have hattr' : IsStableAttracted (blockStep μ A) θ (mean (blockStep μ A))
      (fun n : ℕ => markScale μ A θ n) := by
    simpa only [hm, markScale] using hattr
  obtain ⟨hs, hr⟩ := MarkedSpan.blockLaw_span hc hne hA
  have hmono : Monotone (fun n : ℕ => markScale μ A θ n) := by
    simpa only [markScale] using
      GeneralAInf.BlockStable.monotone_norming_floor hc hne hDA hA
  obtain ⟨N, hN⟩ := LeafMass.YLaw.llt_lattice_abstract (blockStep μ A) hi hs (-1) hr hmono
    hattr' hε
  refine ⟨max N 1, fun n hn j => ?_⟩
  have he : -1 - j - (n : ℤ) * (-1) = (n : ℤ) - 1 - j := by ring
  simpa only [he, hm, mul_zero, sub_zero, Int.cast_sub, Int.cast_neg, Int.cast_one] using
    hN n (le_trans (le_max_left _ _) hn) (-1 - j)

/-- The signed block-walk local limit is uniform over every integer endpoint. -/
private theorem block_local_signed {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} (hc : IsCritical μ)
    (hDA : ∃ a, StableDomain μ θ a) (hA : μ.toMeasure A ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℤ,
      |markScale μ A θ n *
          intWalkProb (blockStep μ A) n (-1 - j) -
        (if (arithFactor μ A : ℤ) ∣ (n : ℤ) - 1 - j then
          (arithFactor μ A : ℝ) * Scalar.stableDensity θ
            (-((j : ℝ) / markScale μ A θ n)) else 0)| ≤ ε := by
  have hne := hDA.choose_spec.nondegenerate
  obtain ⟨b, hb⟩ := hDA
  let g : ℝ := arithFactor μ A
  have hg : 0 < g := by dsimp [g]; exact_mod_cast GeneralA.Arithmetic.arithFactor_pos hc hne A
  obtain ⟨δ, hδ, hd⟩ := (Metric.uniformContinuous_iff.1
    (Scalar.uniformContinuous_stableDensity hb.alpha_mem)) (ε / (2 * g)) (by positivity)
  obtain ⟨N, hN⟩ := block_local_shifted hc ⟨b, hb⟩ hA (half_pos hε)
  have htop := markScale_atTop hc hne ⟨b, hb⟩ hA
  have hi : Tendsto (fun n : ℕ => 1 / markScale μ A θ n)
      atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop htop
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hi.eventually (eventually_lt_nhds hδ)).and
    (htop.eventually (eventually_gt_atTop 0)))
  refine ⟨max N M, fun n hn j => ?_⟩
  obtain ⟨hsmall, hpos⟩ := hM n (le_trans (le_max_right _ _) hn)
  have h := hN n (le_trans (le_max_left _ _) hn) j
  by_cases hr : (arithFactor μ A : ℤ) ∣ (n : ℤ) - 1 - j
  · rw [ite_eq_left hr] at h ⊢
    have harg : dist ((-1 - (j : ℝ)) / markScale μ A θ n)
        (-((j : ℝ) / markScale μ A θ n)) < δ := by
      rw [Real.dist_eq, show (-1 - (j : ℝ)) / markScale μ A θ n -
        (-((j : ℝ) / markScale μ A θ n)) =
          -(1 / markScale μ A θ n) by ring, abs_neg,
        abs_of_pos (one_div_pos.mpr hpos)]
      exact hsmall
    have hp := hd harg
    rw [Real.dist_eq] at hp
    have hmul := mul_lt_mul_of_pos_left hp hg
    have he : g * (ε / (2 * g)) = ε / 2 := by field_simp
    rw [he] at hmul
    have hh := abs_sub_le (markScale μ A θ n * intWalkProb (blockStep μ A) n (-1 - j))
      (g * Scalar.stableDensity θ ((-1 - (j : ℝ)) / markScale μ A θ n))
      (g * Scalar.stableDensity θ (-((j : ℝ) / markScale μ A θ n)))
    rw [← mul_sub, abs_mul, abs_of_pos hg] at hh
    linarith
  · simpa only [ite_eq_right hr] using h.trans (half_le_self hε.le)

/-- The stopped-walk kernel at signed starting index `j`, with stopping endpoint `-1 - j`.
At count zero it is one exactly at `j = -1` and zero otherwise. At null mark mass and every
positive count it vanishes at every `j`. -/
def chiA (μ : PMF ℕ) (A : Set ℕ) (n : ℕ) (j : ℤ) : ℝ≥0∞ :=
  iidWalk μ (aStopEvent A n (-1 - j))

/-- At count zero, the stopped kernel is the Dirac value at starting index `-1`. -/
theorem chiA_zero_count (μ : PMF ℕ) (A : Set ℕ) (j : ℤ) :
    chiA μ A 0 j = if j = -1 then 1 else 0 := by
  have he (z : ℤ) : aStopEvent A 0 z = if z = 0 then Set.univ else ∅ := by
    split_ifs with hz
    · subst z
      ext ω
      simp only [aStopEvent, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      exact ⟨0, by simp [IsAMarkTime, walkACount], by simp [walkSum]⟩
    · ext ω
      simp only [aStopEvent, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
      rintro ⟨k, hk, hs⟩
      have hk0 : k = 0 := by
        by_contra hk0
        have := hk.2 0 (Nat.pos_of_ne_zero hk0)
        omega
      subst k
      exact hz (by simpa [walkSum] using hs.symm)
  rw [chiA, he]
  by_cases hj : j = -1
  · simp [hj]
  · have hend : -1 - j ≠ 0 := by omega
    simp [hj, hend]

/-- Marking exactly the leaves recovers the leaf stopped-walk kernel. -/
theorem chiA_singleton_zero (μ : PMF ℕ) (n : ℕ) (j : ℤ) :
    chiA μ {0} n j = BGW.StableTrees.LeafConditioning.chi μ n j := by
  cases n with
  | zero =>
      rw [chiA_zero_count]
      have ht (ω : ℕ → ℕ) : walkLeafTime ω 0 = 0 := by
        apply le_antisymm
        · exact iInf_le_of_le 0 (iInf_le_of_le (by simp [walkLeafCount]) (by simp))
        · exact bot_le
      by_cases hj : j = -1
      · subst j
        simp [BGW.StableTrees.LeafConditioning.chi,
          BGW.StableTrees.LeafConditioning.walkStopEvent,
          BGW.StableTrees.LeafConditioning.walkStopPos, ht, walkSum]
      · have hend : (0 : ℤ) ≠ -1 - j := by omega
        simp [BGW.StableTrees.LeafConditioning.chi,
          BGW.StableTrees.LeafConditioning.walkStopEvent,
          BGW.StableTrees.LeafConditioning.walkStopPos, ht, walkSum, hj, hend]
  | succ n =>
      change iidWalk μ (aStopEvent {0} (n + 1) (-1 - j)) = _
      rw [aStopEvent_mass,
        BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ChiBlock.chi_eq_blockWalk μ
          (Nat.succ_pos n)]

/-- At every mark count, the stopped kernel is exactly a block-walk atom. -/
theorem chiA_eq_blockWalk (μ : PMF ℕ) (A : Set ℕ) {n : ℕ} (j : ℤ) :
    chiA μ A n j = intWalk (blockStep μ A) n {-1 - j} := by
  cases n with
  | zero =>
      rw [chiA_zero_count]
      change (if j = -1 then 1 else 0) = Measure.dirac 0 {-1 - j}
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases hj : j = -1
      · subst j
        norm_num
      · have hmem : (0 : ℤ) ∉ ({-1 - j} : Set ℤ) := by
          simp only [Set.mem_singleton_iff]
          omega
        simp [hj, hmem]
  | succ n => exact aStopEvent_mass μ A n (-1 - j)

/-- The original stopped walk satisfies the signed lattice local limit uniformly in all integer
endpoints, including the arithmetic indicator and span factor. This is the signed arbitrary-mark
form of [Kortchemski2012], Lemma 6.11. -/
theorem chiA_local_signed {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} (hc : IsCritical μ)
    (hDA : ∃ a, StableDomain μ θ a) (hA : μ.toMeasure A ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℤ,
      |markScale μ A θ n * (chiA μ A n j).toReal -
        (if (arithFactor μ A : ℤ) ∣ (n : ℤ) - 1 - j then
          (arithFactor μ A : ℝ) * Scalar.stableDensity θ
            (-((j : ℝ) / markScale μ A θ n)) else 0)| ≤ ε := by
  obtain ⟨N, hN⟩ := block_local_signed hc hDA hA hε
  refine ⟨N, fun n hn j => ?_⟩
  rw [chiA_eq_blockWalk]
  exact hN n hn j

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
