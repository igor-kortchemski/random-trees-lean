/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxDecomposition
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxExitTail
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxLowerExit

/-!
# Assembly of the fixed-start leaf tail

The sandwich at the end of the proof of Theorem 2(i) of [AidekonHuZindy2013], in original
positions: at the barrier `L_{n,A}`, `#𝓛[0] = Z[0, L] + M_L`; the exit-subtree term `M_L` carries
the limit and the lower exits `Z[0, L]` are negligible once `A` is large. The derivative-martingale
tail of [Buraczewski2009], Theorem 1.2, is an explicit hypothesis.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Theorem 2(i) of [AidekonHuZindy2013] for critical `d`-ary first strict lower exits, with the
derivative-martingale tail `s P(D > s) → 1 / ρ` ([Buraczewski2009], Theorem 1.2) as an explicit
hypothesis. The probability is the unfolded `criticalFirstNegativeTailStart x n`, so that the
fixed-start home can import this module. -/
private theorem daryLeafTail_assembly (d : ℕ) (hd : 2 ≤ d)
    (htail : Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal)
      atTop (𝓝 ((((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) * Real.exp (sharedShiftCriticalTilt d * x))))
          := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd) with hP
  set W := (((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) * Real.exp (sharedShiftCriticalTilt d * x))
          with hWdef
  have hW : 0 ≤ W := by
    rw [hWdef]
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    have hsqrt : 0 ≤ Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := Real.sqrt_nonneg _
    have ha : 0 < 1 - sharedShiftCriticalTilt d :=
      (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
    positivity
  have hnorm (n : ℕ) : 0 ≤ (n : ℝ) * Real.log n ^ 2 := by positivity
  rw [tendsto_order]
  constructor
  · -- lower bound: `#𝓛[0] ≥ M_L`
    intro a ha
    obtain ⟨A₀, hA₀⟩ := criticalDaryExitSubtreeTail_lower d hd htail hx (c := 1) one_pos
      (ε := (W - a) / 2) (by linarith)
    filter_upwards [hA₀ A₀ le_rfl, (tendsto_criticalDaryAhzBarrier d hd A₀).eventually_ge_atTop
      0] with n hn hL
    have hsub : {ω | ENNReal.ofReal (1 * n) < exitSubtreeProgeny (criticalDaryAhzBarrier d n
      A₀) x ω} ⊆
        {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, one_mul, ENNReal.ofReal_natCast] at hω ⊢
      rw [firstNegativeProgeny_eq_lowerExitProgeny_add_exitSubtreeProgeny hL]
      exact hω.trans_le le_add_self
    have hmono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (μ := P) hsub)
    calc a < W / 1 - (W - a) / 2 := by rw [div_one]; linarith
      _ ≤ _ := hn
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (hnorm n)
  · -- upper bound: `#𝓛[0] = Z[0, L] + M_L`
    intro b hb
    set δ := b - W with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    set η : ℝ := min (1 / 2) (δ / (8 * (W + 1))) with hηdef
    have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
    have hηhalf : η ≤ 1 / 2 := min_le_left _ _
    have hηδ : η ≤ δ / (8 * (W + 1)) := min_le_right _ _
    have h1η : 0 < 1 - η := by linarith
    have hWη : W / (1 - η) ≤ W + δ / 4 := by
      rw [div_le_iff₀ h1η]
      have h8 : 8 * (W + 1) * η ≤ δ := by
        rwa [le_div_iff₀ (by positivity), mul_comm] at hηδ
      nlinarith
    obtain ⟨A₁, hA₁⟩ := criticalDaryExitSubtreeTail_upper d hd htail hx h1η (ε := δ / 4) (by
      positivity)
    obtain ⟨A₂, hA₂⟩ := eventually_criticalDaryLowerExitTail_le d hd hx hηpos (ε := δ / 4) (by
      positivity)
    set A := max A₁ A₂
    filter_upwards [hA₁ A (le_max_left _ _), hA₂ A (le_max_right _ _),
      (tendsto_criticalDaryAhzBarrier d hd A).eventually_ge_atTop 0] with n h1 h2 hL
    set S₁ := {ω | ENNReal.ofReal ((1 - η) * n) < exitSubtreeProgeny (criticalDaryAhzBarrier d
      n A) x ω}
    set S₂ := {ω | ENNReal.ofReal (η * n) < lowerExitProgeny (criticalDaryAhzBarrier d n A) x ω}
    have hsub : {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω} ⊆ S₁ ∪ S₂ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [firstNegativeProgeny_eq_lowerExitProgeny_add_exitSubtreeProgeny hL] at hω
      by_contra hnot
      simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hsum : lowerExitProgeny (criticalDaryAhzBarrier d n A) x ω + exitSubtreeProgeny
        (criticalDaryAhzBarrier d n A) x ω
          ≤ (n : ℝ≥0∞) := by
        calc _ ≤ ENNReal.ofReal (η * n) + ENNReal.ofReal ((1 - η) * n) :=
              add_le_add hnot.2 hnot.1
          _ = (n : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast]
              congr 1
              ring
      exact absurd hω (not_lt.mpr hsum)
    have hunion : (P {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal ≤
        (P S₁).toReal + (P S₂).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
    calc (n * Real.log n ^ 2) * (P {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal
        ≤ (n * Real.log n ^ 2) * ((P S₁).toReal + (P S₂).toReal) :=
          mul_le_mul_of_nonneg_left hunion (hnorm n)
      _ = (n * Real.log n ^ 2) * (P S₁).toReal + (n * Real.log n ^ 2) * (P S₂).toReal :=
          mul_add _ _ _
      _ ≤ (W / (1 - η) + δ / 4) + δ / 4 := add_le_add h1 h2
      _ < b := by linarith

end BGW.BranchingRandomWalk
