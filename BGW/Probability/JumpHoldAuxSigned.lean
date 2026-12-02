/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.JumpHoldAuxWindow
import all BGW.Probability.JumpHoldAuxCount
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute jump bounds and signed compensation
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace BGW.Probability.JumpHold

local instance {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    (x : E) : IsProbabilityMeasure (holdingSourceLaw κ x) := by
  have : ∀ n, IsMarkovKernel (lastStateKernel κ n) := by
    intro n
    unfold lastStateKernel
    infer_instance
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  unfold holdingSourceLaw
  infer_instance

private theorem lintegral_absMarks_lt_top {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x c : E)
    (q : E → ℝ≥0∞) (hq : Measurable q) (hqf : ∀ z, q z ≠ ⊤) (hc : q c = 0)
    {u : ℝ} (hu : 0 ≤ u) {I : Set ℝ} (hI : I ⊆ Icc 0 u) (D : Set (HoldingSource E))
    {V : E → ℝ≥0∞} (hV : Measurable V) (hV₁ : ∀ z, V z ≤ 1)
    {C K : ℝ≥0} (hcap : ∀ z, q z * V z ≤ C)
    {g : E × E → ℝ≥0∞} (hg : ∀ z y, g (z, y) ≤ K * (V z + V y)) :
    (∫⁻ w, ∑' n, markedHoldingJump q I D g n w ∂holdingSourceLaw κ x) < ⊤ := by
  classical
  let Q := holdingSourceLaw κ x
  let J := holdingTimes q
  let count (V' : E × E → ℝ≥0∞) (n : ℕ) (w : HoldingSource E) :=
    if J w (n + 1) ≤ ENNReal.ofReal u then V' (w.1 n, w.1 (n + 1)) else 0
  have he (V' : E × E → ℝ≥0∞) (n : ℕ) (w : HoldingSource E) :
      markedHoldingJump q (Icc 0 u) univ V' n w = count V' n w := by
    have hj (h : J w (n + 1) ≠ ⊤) :=
      ENNReal.le_ofReal_iff_toReal_le h hu
    by_cases ht : J w (n + 1) = ⊤
    · simp [markedHoldingJump, count, J, ht]
    · simp [markedHoldingJump, count, J, ht, ENNReal.toReal_nonneg, ← hj ht]
  let v₀ (p : E × E) := V p.1
  let v₁ (p : E × E) := V p.2
  have hm₀ (n : ℕ) : Measurable (count v₀ n) := by
    rw [show count v₀ n = _ from funext fun w => (he v₀ n w).symm]
    exact measurable_markedHoldingJump hq measurableSet_Icc MeasurableSet.univ
      (hV.comp measurable_fst) n
  have hdep : (∫⁻ w, ∑' n, count v₀ n w ∂Q) < ⊤ := by
    simp_rw [← he]
    rw [lintegral_windowMarks_eq κ x c q hq hqf hc (I := Icc 0 u) (D := univ)
      (g := v₀) measurableSet_Icc
      (fun _ hr => hr.1) MeasurableSet.univ (fun n =>
        ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ _ _ _ => by simp⟩)
      (hV.comp measurable_fst)]
    calc
      _ ≤ ∫⁻ _ : HoldingSource E, (C : ℝ≥0∞) * volume (Icc 0 u) ∂Q := by
        apply lintegral_mono
        intro w
        rw [← setLIntegral_const]
        apply lintegral_mono
        intro t
        simpa only [mem_univ, ite_true, v₀, lintegral_const, measure_univ, mul_one]
          using hcap (holdingValue c q w t)
      _ < ⊤ := by
        simp [Real.volume_Icc, ENNReal.mul_lt_top]
  have hbound (w : HoldingSource E) :
      (∑' n, markedHoldingJump q I D g n w) ≤
        (K : ℝ≥0∞) * ((∑' n, count v₀ n w) + ((∑' n, count v₀ n w) + 1)) := by
    have ha : (∑' n, count v₁ n w) ≤ (∑' n, count v₀ n w) + 1 :=
      tsum_arrivals_le_departures
        (fun _ _ h hn => (monotone_holdingTimes q w (Nat.succ_le_succ h)).trans hn)
        (fun n => V (w.1 n)) (fun n => hV₁ (w.1 n))
    calc
      _ ≤ ∑' n, (K : ℝ≥0∞) * (count v₀ n w + count v₁ n w) := by
        apply ENNReal.tsum_le_tsum
        intro n
        by_cases hj : w ∈ D ∧ holdingTimes q w (n + 1) ≠ ⊤ ∧
            (holdingTimes q w (n + 1)).toReal ∈ I
        · rw [markedHoldingJump, ite_eq_left hj]
          have hle := (ENNReal.le_ofReal_iff_toReal_le hj.2.1 hu).mpr (hI hj.2.2).2
          simpa [count, J, hle, v₀, v₁] using hg (w.1 n) (w.1 (n + 1))
        · simp [markedHoldingJump, hj]
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        gcongr
  refine (lintegral_mono hbound).trans_lt ?_
  let d (w : HoldingSource E) := ∑' n, count v₀ n w
  have hm : Measurable d := Measurable.tsum hm₀
  have hm' : Measurable (fun w => d w + 1) := hm.add measurable_const
  have hm'' : Measurable (fun w => d w + (d w + 1)) := hm.add hm'
  change (∫⁻ w, (K : ℝ≥0∞) * (d w + (d w + 1)) ∂Q) < ⊤
  rw [lintegral_const_mul _ hm'', lintegral_add_right d hm',
    lintegral_add_right d measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.mpr ⟨hdep, ENNReal.add_lt_top.mpr ⟨hdep, ENNReal.one_lt_top⟩⟩)

private theorem toReal_pos_sub_neg (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  rcases le_total 0 r with h | h
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_ofReal (neg_nonneg.mpr h)]
    simp

open scoped Classical in
private theorem integral_windowMarks_eq {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x c : E)
    (q : E → ℝ≥0∞) (hq : Measurable q) (hqf : ∀ z, q z ≠ ⊤) (hc : q c = 0)
    {I : Set ℝ} (hI : MeasurableSet I) (hI₀ : I ⊆ Ici 0)
    {D : Set (HoldingSource E)} (hD : MeasurableSet D)
    (htrace : ∀ n, ∃ C : Set (HoldingPrefix E n), MeasurableSet C ∧
      ∀ᵐ w ∂holdingSourceLaw κ x, ∀ t ∈ I,
        ENNReal.ofReal t ≤ holdingTimes q w (n + 1) → (w ∈ D ↔ holdingPrefix n w ∈ C))
    {g : E × E → ℝ} (hg : Measurable g) (hrow : ∀ z, Integrable (fun y => g (z, y)) (κ z))
    (habs : (∫⁻ w, ∑' n, markedHoldingJump q I D (fun p => ‖g p‖ₑ) n w
      ∂holdingSourceLaw κ x) < ⊤)
    {Δ : HoldingSource E → ℝ}
    (hΔ : ∀ᵐ w ∂holdingSourceLaw κ x,
      Tendsto (fun N => ∑ n ∈ Finset.range N, markedHoldingJump q I D g n w)
        atTop (𝓝 (Δ w))) :
    (∫ w, Δ w ∂holdingSourceLaw κ x) =
      ∫ w, ∫ t in I, (if w ∈ D then (q (holdingValue c q w t)).toReal *
        (∫ y, g (holdingValue c q w t, y) ∂κ (holdingValue c q w t)) else 0) ∂volume
        ∂holdingSourceLaw κ x := by
  classical
  let Q := holdingSourceLaw κ x
  let ν := volume.restrict I
  let pos (a : E × E) := ENNReal.ofReal (g a)
  let neg (a : E × E) := ENNReal.ofReal (-g a)
  let S (a : E × E → ℝ≥0∞) (w : HoldingSource E) := ∑' n, markedHoldingJump q I D a n w
  let L (a : E × E → ℝ≥0∞) (p : HoldingSource E × ℝ) :=
    if p.1 ∈ D then q (holdingValue c q p.1 p.2) *
      (∫⁻ y, a (holdingValue c q p.1 p.2, y) ∂κ (holdingValue c q p.1 p.2)) else 0
  have hp : Measurable pos := hg.ennreal_ofReal
  have hn : Measurable neg := hg.neg.ennreal_ofReal
  have hS {a : E × E → ℝ≥0∞} (ha : Measurable a) : Measurable (S a) :=
    Measurable.tsum fun n => measurable_markedHoldingJump hq hI hD ha n
  have hL {a : E × E → ℝ≥0∞} (ha : Measurable a) : Measurable (L a) :=
    ((hq.mul ha.lintegral_kernel_prod_right').comp (measurable_holdingValue c hq)).ite
      (measurable_fst hD) measurable_const
  have hfin {a : E × E → ℝ≥0∞} (ha : ∀ p, a p ≤ ‖g p‖ₑ) :
      (∫⁻ w, S a w ∂Q) < ⊤ := by
    refine (lintegral_mono fun w => ENNReal.tsum_le_tsum fun n => ?_).trans_lt habs
    by_cases h : w ∈ D ∧ holdingTimes q w (n + 1) ≠ ⊤ ∧
        (holdingTimes q w (n + 1)).toReal ∈ I
    · simpa [markedHoldingJump, h] using ha (w.1 n, w.1 (n + 1))
    · simp [markedHoldingJump, h]
  have hpf : (∫⁻ w, S pos w ∂Q) < ⊤ := hfin fun p => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hnf : (∫⁻ w, S neg w ∂Q) < ⊤ := hfin fun p => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hEq {a : E × E → ℝ≥0∞} (ha : Measurable a) :
      (∫⁻ w, S a w ∂Q) = ∫⁻ p, L a p ∂Q.prod ν := by
    rw [lintegral_prod _ (hL ha).aemeasurable]
    exact lintegral_windowMarks_eq κ x c q hq hqf hc hI hI₀ hD htrace ha
  have hSp := ae_lt_top (hS hp) hpf.ne
  have hSn := ae_lt_top (hS hn) hnf.ne
  have hdecomp : Δ =ᵐ[Q] fun w => (S pos w).toReal - (S neg w).toReal := by
    filter_upwards [hΔ, hSp, hSn] with w hd hwp hwn
    have hsum := ((ENNReal.hasSum_toReal hwp.ne).sub
      (ENNReal.hasSum_toReal hwn.ne)).tendsto_sum_nat
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hwp.ne),
      ← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hwn.ne)] at hsum
    refine tendsto_nhds_unique hd (hsum.congr fun N => Finset.sum_congr rfl fun n _ => ?_)
    by_cases h : w ∈ D ∧ holdingTimes q w (n + 1) ≠ ⊤ ∧
        (holdingTimes q w (n + 1)).toReal ∈ I
    · simp only [markedHoldingJump, ite_eq_left h, pos, neg, toReal_pos_sub_neg]
    · simp [markedHoldingJump, h]
  have hLp : (∫⁻ p, L pos p ∂Q.prod ν) < ⊤ := (hEq hp) ▸ hpf
  have hLn : (∫⁻ p, L neg p ∂Q.prod ν) < ⊤ := (hEq hn) ▸ hnf
  have hval (p : HoldingSource E × ℝ) :
      (L pos p).toReal - (L neg p).toReal =
        if p.1 ∈ D then (q (holdingValue c q p.1 p.2)).toReal *
          (∫ y, g (holdingValue c q p.1 p.2, y) ∂κ (holdingValue c q p.1 p.2)) else 0 := by
    by_cases h : p.1 ∈ D
    · simp only [L, h, ite_true, ENNReal.toReal_mul, ← mul_sub_left_distrib]
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hrow _)]
    · simp [L, h]
  rw [integral_congr_ae hdecomp, integral_sub
    (integrable_toReal_of_lintegral_ne_top (hS hp).aemeasurable hpf.ne)
    (integrable_toReal_of_lintegral_ne_top (hS hn).aemeasurable hnf.ne),
    integral_toReal (hS hp).aemeasurable hSp, integral_toReal (hS hn).aemeasurable hSn,
    hEq hp, hEq hn]
  have hpi := integrable_toReal_of_lintegral_ne_top (hL hp).aemeasurable hLp.ne
  have hni := integrable_toReal_of_lintegral_ne_top (hL hn).aemeasurable hLn.ne
  rw [← integral_toReal (hL hp).aemeasurable (ae_lt_top (hL hp) hLp.ne),
    ← integral_toReal (hL hn).aemeasurable (ae_lt_top (hL hn) hLn.ne), ← integral_sub hpi hni]
  refine (integral_prod (fun p => (L pos p).toReal - (L neg p).toReal) (hpi.sub hni)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun w =>
    integral_congr_ae (ae_of_all _ fun t => hval (w, t)))

end BGW.Probability.JumpHold
