/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferMassAux
import BGW.Multitype.TwoType.BorelOffspringRows
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# White-rooted [FerayKortchemski2018] packet laws

The first coordinate is a white offspring draw. Given that draw, the second
coordinate is the sum of the black offspring draws. Exponentially weighted
bridge sums give joint domination of both packet coordinates.
-/

open Filter MeasureTheory ProbabilityTheory
open BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators BGW.Multitype.TwoType

namespace BGW.Multitype.TwoType.LongCycleFactorization

private def exchange (w : VertexType → ℕ → ℝ≥0) (c : VertexType) : ℕ → ℝ≥0 :=
  w (if c = .even then .odd else .even)

private noncomputable def packetMass (w : VertexType → ℕ → ℝ≥0)
    (z : ℕ × ℕ) : ℝ≥0 :=
  twoCoordinateStepWeight (exchange w) z

private theorem packetMass_eq (w : VertexType → ℕ → ℝ≥0) (z : ℕ × ℕ) :
    packetMass w z = w .odd z.1 * normalizer (w .even) z.1 z.2 := rfl

private noncomputable def packetPMF (w : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1) : PMF (ℕ × ℕ) := by
  refine ⟨fun z => (packetMass w z : ℝ≥0∞), ENNReal.summable.hasSum_iff.mpr ?_⟩
  rw [ENNReal.tsum_prod']
  simp only [packetMass_eq, ENNReal.coe_mul, ENNReal.tsum_mul_left,
    tsum_normalizer_eq_one _ (hprob .even), mul_one, hprob .odd]

private theorem packetPMF_apply (w : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1) (z : ℕ × ℕ) :
    packetPMF w hprob z = (packetMass w z : ℝ≥0∞) := rfl

private theorem packet_mean (w : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1) :
    (∑' z : ℕ × ℕ, (packetMass w z : ℝ) * (z.2 : ℝ)) =
      (∑' k : ℕ, (k : ℝ) * w .odd k) * ∑' k : ℕ, (k : ℝ) * w .even k := by
  have h :
      (∑' z : ℕ × ℕ, (packetMass w z : ℝ≥0∞) * (z.2 : ℝ≥0∞)) =
      ∑' d : ℕ, (d : ℝ≥0∞) * reducedOffspring (exchange w) d := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    apply tsum_congr
    intro d
    rw [reducedOffspring, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    rw [packetMass_eq, ENNReal.coe_mul]
    change (w .odd a : ℝ≥0∞) * (normalizer (w .even) a d : ℝ≥0∞) * d =
      d * ((w .odd a : ℝ≥0∞) * (normalizer (w .even) a d : ℝ≥0∞))
    exact mul_comm _ _
  have hprob' (c : VertexType) : (∑' k, (exchange w c k : ℝ≥0∞)) = 1 := by
    cases c
    · exact hprob .odd
    · exact hprob .even
  rw [tsum_mul_reducedOffspring (exchange w) hprob'] at h
  have he := congrArg ENNReal.toReal h
  have h₁ (c : VertexType) :
      (∑' k : ℕ, (k : ℝ≥0∞) * exchange w c k).toReal =
        ∑' k : ℕ, (k : ℝ) * exchange w c k := by
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (by finiteness) ENNReal.coe_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  rw [ENNReal.toReal_mul, h₁, h₁, ENNReal.tsum_toReal_eq
    (f := fun z : ℕ × ℕ => (packetMass w z : ℝ≥0∞) * (z.2 : ℝ≥0∞))
    (fun _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (by finiteness))] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at he
  exact he

private noncomputable def expWeight (t : ℝ) (k : ℕ) : ℝ≥0 :=
  ⟨Real.exp (t * (k : ℝ)), Real.exp_nonneg _⟩

private theorem exp_normalizer_sum (v : ℕ → ℝ≥0) (a : ℕ) (t : ℝ) :
    (∑' b, (expWeight t b : ℝ≥0∞) * (normalizer v a b : ℝ≥0∞)) =
      (∑' k, (expWeight t k : ℝ≥0∞) * (v k : ℝ≥0∞)) ^ a := by
  rw [tsum_mul_normalizer, ← tsum_pi_prod]
  apply tsum_congr
  intro x
  rw [Finset.prod_mul_distrib, ← ENNReal.ofNNReal_finsetProd]
  congr 1
  rw [← ENNReal.ofNNReal_finsetProd]
  apply ENNReal.coe_inj.mpr
  apply Subtype.ext
  change Real.exp (t * ((∑ i, x i : ℕ) : ℝ)) =
    ((∏ i, expWeight t (x i) : ℝ≥0) : ℝ)
  rw [NNReal.coe_prod]
  change Real.exp (t * ((∑ i, x i : ℕ) : ℝ)) = ∏ i, Real.exp (t * (x i : ℝ))
  rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]

private theorem exp_difference_le (x : ℝ) :
    Real.exp x ≤ 1 + x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

private theorem row_exp_bound (w : ℕ → ℝ≥0) (M r t : ℝ)
    (hM : 0 < M) (hr : 0 < r) (ht : 0 ≤ t) (htr : t ≤ r / 2)
    (hprob : (∑' k, (w k : ℝ≥0∞)) = 1)
    (henv : ∀ k : ℕ, (w k : ℝ) ≤ M * Real.exp (-r * k)) :
    (∑' k, (expWeight t k : ℝ≥0∞) * (w k : ℝ≥0∞)) ≤
      ENNReal.ofReal (1 + t * (M * ∑' k : ℕ, (k : ℝ) * Real.exp (-(r / 2) * k))) := by
  have hsW : Summable (fun k => (w k : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by rw [hprob]; simp)
  have hW : (∑' k, (w k : ℝ)) = 1 := by
    have h := congrArg ENNReal.toReal hprob
    simpa only [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top),
      ENNReal.toReal_one, ENNReal.coe_toReal] using h
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 1 (half_pos hr)
  simp only [pow_one] at hs
  let g := fun k : ℕ => (w k : ℝ) + (t * M) * ((k : ℝ) * Real.exp (-(r / 2) * k))
  have hg : Summable g := hsW.add (hs.mul_left _)
  have hg0 (k : ℕ) : 0 ≤ g k := by unfold g; positivity
  have hsumg : ∑' k, g k = 1 + t * (M * ∑' k : ℕ, (k : ℝ) * Real.exp (-(r / 2) * k)) := by
    unfold g
    rw [hsW.tsum_add (hs.mul_left _), tsum_mul_left, hW, mul_assoc]
  rw [← hsumg, ENNReal.ofReal_tsum_of_nonneg hg0 hg]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (t * k) * (w k : ℝ) ≤ g k
  calc
    _ ≤ (1 + (t * k) * Real.exp (t * k)) * (w k : ℝ) :=
      mul_le_mul_of_nonneg_right (exp_difference_le _) (w k).coe_nonneg
    _ = (w k : ℝ) + (t * k) * (Real.exp (t * k) * (w k : ℝ)) := by ring
    _ ≤ (w k : ℝ) + (t * k) * (M * Real.exp (-(r / 2) * k)) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ Real.exp (t * k) * (M * Real.exp (-r * k)) :=
          mul_le_mul_of_nonneg_left (henv k) (Real.exp_pos _).le
        _ = M * Real.exp ((t - r) * k) := by
          rw [show (t - r) * (k : ℝ) = t * k + -r * k by ring, Real.exp_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)))
          hM.le
    _ = g k := by unfold g; ring

private theorem packet_envelope (w : ℕ → VertexType → ℕ → ℝ≥0) (M r : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hprob : ∀ j c, (∑' k, (w j c k : ℝ≥0∞)) = 1)
    (henv : ∀ j c k, (w j c k : ℝ) ≤ M * Real.exp (-r * k)) :
    ∃ t : ℝ, 0 < t ∧ ∀ j z, (packetMass (w j) z : ℝ) ≤
      M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2) := by
  let C := M * ∑' k : ℕ, (k : ℝ) * Real.exp (-(r / 2) * k)
  have hC : 0 ≤ C := mul_nonneg hM.le (tsum_nonneg fun _ => by positivity)
  let t := min (r / 2) ((r / 2) / (C + 1))
  have ht : 0 < t := lt_min (half_pos hr) (by positivity)
  have htr : t ≤ r / 2 := min_le_left _ _
  have htC : t * C ≤ r / 2 := by
    have h := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp (min_le_right
      (r / 2) ((r / 2) / (C + 1)))
    dsimp [t]
    linarith
  refine ⟨t, ht, fun j z => ?_⟩
  rcases z with ⟨a, b⟩
  have hb : (expWeight t b : ℝ≥0∞) * (normalizer (w j .even) a b : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((r / 2) * a)) := by
    refine (ENNReal.le_tsum (f := fun k => (expWeight t k : ℝ≥0∞) *
      (normalizer (w j .even) a k : ℝ≥0∞)) b).trans ?_
    rw [exp_normalizer_sum]
    have hs := row_exp_bound (w j .even) M r t hM hr ht.le htr (hprob j .even)
      (henv j .even)
    apply (pow_le_pow_left' hs a).trans
    have hE : 1 + t * C ≤ Real.exp (r / 2) := by
      linarith [Real.add_one_le_exp (r / 2)]
    refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hE) a).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hbR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal
    (Real.exp_pos _).le] at hbR
  change Real.exp (t * b) * (normalizer (w j .even) a b : ℝ) ≤
    Real.exp ((r / 2) * a) at hbR
  rw [packetMass_eq, NNReal.coe_mul]
  change (w j .odd a : ℝ) * (normalizer (w j .even) a b : ℝ) ≤
    M * Real.exp (-(r / 2) * a) * Real.exp (-t * b)
  calc
    _ ≤ (M * Real.exp (-r * a)) * (Real.exp ((r / 2) * a) / Real.exp (t * b)) := by
      gcongr
      · exact henv j .odd a
      · exact (le_div_iff₀ (Real.exp_pos _)).2 (by linarith)
    _ = _ := by
      rw [← Real.exp_sub, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring

end BGW.Multitype.TwoType.LongCycleFactorization
