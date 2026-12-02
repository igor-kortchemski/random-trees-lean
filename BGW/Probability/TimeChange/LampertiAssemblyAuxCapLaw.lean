/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxCap
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRestart
import all BGW.Probability.TimeChange.LampertiAssemblyAuxIntegral
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.FosterLifetime
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson

/-!
# Identification of the product raw cap

An integrated stopped rate with simple unit arrivals is determined by the chain prefix and
the arrival gaps up to the cap. This lets the product restart estimate apply to the original
integrated rate.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

private theorem capCountTime_eq_of_integrated_rate {a : ℕ → ℝ} {M q h : ℕ}
    (ha : ∀ j, M < j → 0 < a j) (p : (ℕ → ℕ) × (ℕ → ℝ))
    (hh : chainHit M p.1 = (h : WithTop ℕ)) (hq : h ≤ q)
    {c r : ℝ → ℝ} (hc : Continuous c) (hm : Monotone c) (hc₀ : c 0 = 0)
    (hadd : ∀ s t, 0 ≤ s → s ≤ t → c t = c s + ∫ v in s..t, r v)
    (hr : ∀ j t, 0 ≤ t → c t ∈ Ico (arrivals p.2 j) (arrivals p.2 (j + 1)) →
      (j : WithTop ℕ) < chainHit M p.1 → r t = a (p.1 j))
    (hle : ∀ t ≥ 0, c t ≤ arrivals p.2 h) (T : ℝ≥0) :
    capCountTime a M q T p = c T := by
  let A := arrivals p.2
  let S := prefixRawTime a p.1 (regularGaps p.2)
  let j := capIndex a M q T p
  have hlive {k : ℕ} (hk : (k : WithTop ℕ) < chainHit M p.1) : M < p.1 k :=
    lt_of_not_ge (notMem_of_lt_hittingAfter hk (Nat.zero_le _))
  have hra := integrated_rate_arrival hc hm hc₀ (arrivals_strictMono p.2)
    (arrivals_zero p.2) hadd (fun k u hu h₁ h₂ hk => hr k u hu ⟨h₁, h₂⟩ hk)
    (fun _ hk => ha _ (hlive hk))
  have hlevel (k : ℕ) (hk : (k : WithTop ℕ) ≤ chainHit M p.1) :
      c (S k) = A k ∧ ∀ u ≥ 0, A k ≤ c u ↔ S k ≤ u := by
    obtain ⟨s, _, he, hfirst, hsum⟩ := hra k hk
    have hs : s = S k := by
      rw [hsum]
      apply Finset.sum_congr rfl
      intro l hl
      have hlt := (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hl)).trans_le hk
      have hla : 0 < a (p.1 l) := ha _ (hlive hlt)
      rw [ite_eq_left hla]
      congr 1
      change (∑ b ∈ Finset.range (l + 1), regularGaps p.2 b) -
        (∑ b ∈ Finset.range l, regularGaps p.2 b) = _
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hs] at he hfirst
    exact ⟨he, hfirst⟩
  have hjh := capIndex_le_hit a M q T p
  have hSj : S j ≤ T := prefixRawTime_at_capIndex a M q T p
  have hS₀ : 0 ≤ S j := by
    have hs0 : S 0 = 0 := by simp [S, prefixRawTime]
    exact hs0 ▸ (prefixRawTime_strictMono a p.1 (regularGaps_good p.2).1).monotone
      (Nat.zero_le j)
  have hAj := hlevel j hjh
  by_cases hj : (j : WithTop ℕ) = chainHit M p.1
  · have hj' : j = h := WithTop.coe_injective (hj.trans hh)
    have hmem := hittingAfter_mem_set_of_ne_top (hj.symm.trans_ne WithTop.coe_ne_top)
    change p.1 (chainHit M p.1).untopA ≤ M at hmem
    rw [← hj, show ((j : WithTop ℕ).untopA) = j from rfl] at hmem
    change A j + (if j < q ∧ M < p.1 j then _ else 0) = c T
    rw [ite_eq_right (fun hn => hn.2.not_ge hmem), add_zero]
    exact ((hAj.2 T T.2).mpr hSj).antisymm (hj' ▸ hle _ T.2)
  · have hjlt := lt_of_le_of_ne hjh hj
    have hjq : j < q := (WithTop.coe_lt_coe.mp (hjlt.trans_eq hh)).trans_le hq
    have ht := rawCap_lt_next rfl hjq hjlt
    have hnext := hlevel (j + 1) (by
      rw [hh] at hjlt ⊢
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hjlt)))
    have hI : (∫ u in S j..(T : ℝ), r u) = ((T : ℝ) - S j) * a (p.1 j) := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hSj] at hu
      have hu₀ := hS₀.trans hu.1
      exact hr j u hu₀ ⟨(hAj.2 u hu₀).mpr hu.1,
        lt_of_not_ge fun hh => (hu.2.trans_lt ht).not_ge ((hnext.2 u hu₀).mp hh)⟩ hjlt
    change A j + (if j < q ∧ M < p.1 j then _ else 0) = c T
    rw [ite_eq_left ⟨hjq, hlive hjlt⟩, hadd _ _ hS₀ hSj, hI, hAj.1]

private theorem ae_canonical_absorption_ne_top {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {M : ℕ} {β C₂ : ℝ} (hβ : 0 < β)
    (hmoment : ∀ i, M < i →
      (∫⁻ ω, chainAbsorption M ω ^ β ∂canonicalChainMeasure P i) ≤
        ENNReal.ofReal (C₂ * a i ^ β)) (i : ℕ) :
    ∀ᵐ x ∂canonicalChainMeasure P i, chainAbsorption M x ≠ ⊤ := by
  by_cases hi : M < i
  · exact ae_extendedAbsorptionTime_ne_top_of_lintegral_rpow_ne_top
      (measurable_chainAbsorption M).aemeasurable hβ
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmoment i hi))
  · filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with x hx
    have hmem : x 0 ∈ Iic M := by simpa [hx] using le_of_not_gt hi
    exact (extendedAbsorptionTime_eq_zero_of_mem hmem).trans_ne ENNReal.zero_ne_top

private theorem measureReal_absorption_tail_le {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {M : ℕ} {β C₂ : ℝ} (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i →
      (∫⁻ ω, chainAbsorption M ω ^ β ∂canonicalChainMeasure P i) ≤
        ENNReal.ofReal (C₂ * a i ^ β)) {i : ℕ} (hi : 0 < a i) {t : ℝ} (ht : 0 < t) :
    (canonicalChainMeasure P i).real {x | ENNReal.ofReal (t * a i) < chainAbsorption M x} ≤
      C₂ / t ^ β := by
  by_cases hMi : M < i
  · have h := hmoment i hMi
    have hbound := measureReal_lt_lintegral_rpow_div
      (measurable_chainAbsorption M).aemeasurable hβ (mul_pos ht hi)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    refine hbound.trans ((div_le_div_of_nonneg_right hle (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow ht.le hi.le]
    exact mul_div_mul_right _ _ (Real.rpow_pos_of_pos hi _).ne'
  · have hn := ae_apply_zero_canonicalChainMeasure P i
    refine (measureReal_mono_ae (t := (∅ : Set (ℕ → ℕ))) ?_).trans ?_
    · filter_upwards [hn] with x hx hxt
      have hmem : x 0 ∈ Iic M := by simpa [hx] using le_of_not_gt hMi
      have hzero : chainAbsorption M x = 0 := extendedAbsorptionTime_eq_zero_of_mem hmem
      rw [hzero] at hxt
      exact not_lt_zero hxt
    · rw [measureReal_empty]
      positivity

end BGW.Probability.TimeChange.Lamperti
