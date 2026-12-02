/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxCap
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapLaw
import all BGW.Probability.TimeChange.LampertiAssemblyAuxClockBounds
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRemainders
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-!
# Matching the two cap representations

The finite product cap agrees with the integrated-rate cap on a trajectory that absorbs by
the index cutoff. A high sampled state beyond the cap witnesses a crossing of the restarted
chain.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

open AbsorbedConvergenceAux

private theorem productCap_agrees {a : ℕ → ℝ} {M n q k : ℕ}
    (p : (ℕ → ℕ) × (ℕ → ℝ)) (hk : chainHit M p.1 = (k : WithTop ℕ)) (hq : k ≤ q)
    (han : 0 < a n) (ha : ∀ j, M < j → 0 < a j)
    (r : ℝ → ℝ) (cap : ℝ≥0 → ℝ)
    (hr₀ : ∀ u, 0 ≤ r u) (hint : ∀ u v, IntervalIntegrable r volume u v)
    (hcap : ∀ u : ℝ, 0 ≤ u → (∫ v in 0..u, r v) = a n * cap u.toNNReal)
    (hr : ∀ (j : ℕ) u, 0 ≤ u → expCount p.2 (a n * cap u.toNNReal) = j →
      (j : WithTop ℕ) < chainHit M p.1 → r u = a (p.1 j))
    (hle : ∀ u, cap u ≤ arrivals p.2 k / a n) (T : ℝ≥0) :
    cap T = productCap a M q n T p ∧
      capIndex a M q T p = expCount p.2 (a n * cap T) := by
  let c (u : ℝ) := ∫ v in 0..u, r v
  have hbound (u : ℝ) (hu : 0 ≤ u) : c u ≤ arrivals p.2 k := by
    have he : c u = a n * cap u.toNNReal := hcap u hu
    rw [he, mul_comm, ← le_div_iff₀ han]
    exact hle _
  have he : capCountTime a M q T p = c T := by
    refine capCountTime_eq_of_integrated_rate ha p hk hq (r := r) (c := c)
      (intervalIntegral.continuous_primitive hint 0) ?_ intervalIntegral.integral_same ?_ ?_
      hbound T
    · intro u v huv
      have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u v)
      exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall huv hr₀)).trans_eq h
    · exact fun u v _ _ => (intervalIntegral.integral_add_adjacent_intervals
        (hint 0 u) (hint u v)).symm
    · intro j u hu hj hjk
      exact hr j u hu (expCount_arrival p.2 (hcap u hu ▸ hj.1) (hcap u hu ▸ hj.2)) hjk
  have hcapT : c T = a n * cap (T : ℝ).toNNReal := hcap (T : ℝ) T.2
  rw [Real.toNNReal_coe] at hcapT
  have hEq : cap T = productCap a M q n T p := by
    unfold productCap positiveScale
    rw [ite_eq_left han, he, hcapT, mul_div_cancel_left₀ _ han.ne']
  refine ⟨hEq, ?_⟩
  rw [hEq, ← show positiveScale (a n) = a n from ite_eq_left han, capIndex_count ha]

private theorem postCap_crosses_of_index (x : ℕ → ℕ) {M n k i : ℕ}
    (hn : 0 < (n : ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hM : (M : ℝ) / n ≤ ε) (hki : k ≤ i)
    (hlarge : ε < (x (stoppedIndex M i x) : ℝ) / n) :
    ((k : WithTop ℕ) < chainHit M x) ∧
      highBeforeLow chainCoord M (chainHighLevel ε n) (fun l => x (k + l)) := by
  let j := stoppedIndex M i x
  let τ := chainHit M x
  have hjτ : (j : WithTop ℕ) ≤ τ :=
    (coe_stoppedIndex M i x).trans_le (min_le_right _ _)
  have hlt : (j : WithTop ℕ) < τ := by
    refine lt_of_le_of_ne hjτ ?_
    intro he
    have hmem := hittingAfter_mem_set_of_ne_top (he.symm.trans_ne WithTop.coe_ne_top)
    change x τ.untopA ≤ M at hmem
    rw [← he] at hmem
    change x j ≤ M at hmem
    exact hlarge.not_ge ((div_le_div_of_nonneg_right (by exact_mod_cast hmem) hn.le).trans hM)
  have hji : j = i := by
    apply WithTop.coe_injective
    exact ((min_eq_iff.mp (coe_stoppedIndex M i x).symm).resolve_right
      (fun h => hlt.ne h.1.symm)).1.symm
  have hkj : k ≤ j := hji ▸ hki
  have hklt : (k : WithTop ℕ) < τ := (WithTop.coe_le_coe.mpr hkj).trans_lt hlt
  have hhigh : chainHighLevel ε n ≤ x j := by
    have hp := (lt_div_iff₀ hn).mp hlarge
    refine max_le ?_ (Nat.ceil_le.mpr hp.le)
    by_contra! h
    have h0 : x j = 0 := by omega
    rw [h0, Nat.cast_zero] at hp
    exact hp.not_ge (mul_nonneg hε.le hn.le)
  refine ⟨hklt, (chain_crossing_iff M _ _).mpr ⟨j - k, ?_, ?_⟩⟩
  · simpa only [Nat.add_sub_of_le hkj] using hhigh
  · have hs := hittingAfter_shift_of_notMem chainCoord (Iic M) k x
      (fun l hl => notMem_of_lt_hittingAfter
        ((WithTop.coe_lt_coe.mpr hl).trans hklt) (Nat.zero_le l))
    change τ = _ at hs
    have hjk : (j : WithTop ℕ) = (j - k : ℕ) + (k : WithTop ℕ) := by
      exact_mod_cast (Nat.sub_add_cancel hkj).symm
    rw [hs, hjk] at hlt
    exact (WithTop.add_lt_add_iff_right WithTop.coe_ne_top).mp hlt

end BGW.Probability.TimeChange.Lamperti
