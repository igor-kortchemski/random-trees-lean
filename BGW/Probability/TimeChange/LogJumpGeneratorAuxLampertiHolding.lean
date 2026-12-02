/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssembly
import all BGW.Probability.TimeChange.LampertiAssemblyAuxIntegral
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRates

/-!
# Raw holding times of a coupled Lamperti path

Up to first absorption, the integral of the stopped rate reaches each successive Poisson
arrival at the corresponding sum of rescaled gaps.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange.LogJumpApproximationLampertiHolding

open Lamperti

private theorem raw_arrival_level {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M n : ℕ}
    (C : LampertiCoupling Ω P a n) (ω : Ω) (hn : 1 ≤ n)
    (hpos : ∀ j, 1 ≤ j → 0 < a j) (z : ℕ → ℝ) (hgood : z ∈ goodGaps)
    (hz : ∀ t : ℝ, (expCount z t : ℝ) = C.clock ω t) :
    ∀ k : ℕ, (k : WithTop ℕ) ≤ chainHit M (C.chain ω) → ∀ u : ℝ≥0,
      arrivals z k ≤ a n * lampertiCappedIntegral a M n (C.logPath M ω) u ↔
        (∑ j ∈ Finset.range k, z j / a (C.chain ω j)) ≤ (u : ℝ) := by
  let τ := chainHit M (C.chain ω)
  let L := C.logPath M ω
  let b := stoppedLampertiRate a M
  let r (t : ℝ) := b ⌊(n : ℝ) * Real.exp (L.1 t.toNNReal)⌋₊
  let c (t : ℝ) := ∫ v in 0..t, r v
  have han : 0 < a n := hpos n hn
  have hnonneg (j : ℕ) : 0 ≤ b j := by
    by_cases hj : M < j
    · rw [show b j = a j from stoppedLampertiRate_of_lt hj]
      exact (hpos j (by omega)).le
    · rw [show b j = 0 from stoppedLampertiRate_of_le (le_of_not_gt hj)]
  have hint (s t : ℝ) : IntervalIntegrable r volume s t :=
    ((locallyIntegrable_floor_exp L n b).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hcap (t : ℝ) (ht : 0 ≤ t) :
      c t = a n * lampertiCappedIntegral a M n L t.toNNReal := by
    rw [show c t = _ from intervalIntegral.integral_of_le ht, lampertiCappedIntegral,
      Real.coe_toNNReal _ ht, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v _
    exact (mul_div_cancel₀ _ han.ne').symm
  have hmono : Monotone c := by
    intro u v huv
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u v)
    exact (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall huv fun _ => hnonneg _)).trans_eq h
  have hlive {k : ℕ} (hk : (k : WithTop ℕ) < τ) : M < C.chain ω k :=
    lt_of_not_ge (notMem_of_lt_hittingAfter hk (Nat.zero_le _))
  have hr (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (hlo : arrivals z k ≤ c t)
      (hhi : c t < arrivals z (k + 1)) (hk : (k : WithTop ℕ) < τ) :
      r t = a (C.chain ω k) := by
    have hc := expCount_arrival z hlo hhi
    have he := C.cappedIntegral_rate_clock M ω hn t.toNNReal
    dsimp only at he
    rw [← hcap t ht, ← hz, hc, Nat.floor_natCast] at he
    rw [show stoppedState M k (C.chain ω) = C.chain ω k from stoppedProcess_eq_of_le hk.le,
      stoppedLampertiRate_of_lt (hlive hk)] at he
    exact he
  have hlevels := integrated_rate_arrival
    (intervalIntegral.continuous_primitive hint 0) hmono intervalIntegral.integral_same
    (arrivals_strictMono z) (arrivals_zero z)
    (fun s t _ _ => (intervalIntegral.integral_add_adjacent_intervals
      (hint 0 s) (hint s t)).symm)
    hr (fun j hj => hpos (C.chain ω j) (by have := hlive hj; omega))
  intro k hk u
  obtain ⟨s, _, _, hfirst, hsum⟩ := hlevels k hk
  have he : s = ∑ j ∈ Finset.range k, z j / a (C.chain ω j) := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp [arrivals, RealWalk.partialSum, regularGaps, ite_eq_left hgood, Finset.sum_range_succ]
  have hu := hfirst u u.2
  change arrivals z k ≤ c u ↔ s ≤ (u : ℝ) at hu
  have hcu : c (u : ℝ) = a n * lampertiCappedIntegral a M n L u := by
    simpa only [Real.toNNReal_coe] using hcap (u : ℝ) u.2
  constructor
  · intro h
    exact he ▸ (hu.mp (h.trans_eq hcu.symm))
  · intro h
    exact (hu.mpr (he.symm ▸ h)).trans_eq hcu

end BGW.Probability.TimeChange.LogJumpApproximationLampertiHolding
