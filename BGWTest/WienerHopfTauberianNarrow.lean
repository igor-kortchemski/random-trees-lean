/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Analysis.RegularVariation.GeneratingTauberian
import BGW.Probability.RandomWalk.WienerHopf
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Wiener–Hopf and Tauberian composition test

The tests include deterministic and symmetric walks and a conditional composition of the
public interfaces. The unconditional critical log-tail fixture, Berger's estimate and the
conversion of `h n / n` to `L(|b_n|)/|b_n|` belong to the LadderTimes test.
-/

open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical

private theorem generatingOnes (x : ℝ) :
    (∑' n : ℕ, (1 : ℝ) * generatingBase x ^ n) = max 1 x := by
  rw [← inv_one_sub_generatingBase x]
  simpa using (hasSum_geometric_of_lt_one (generatingBase_mem_Ico x).1
    (generatingBase_mem_Ico x).2).tsum_eq

private theorem rv_max_one : IsRegVaryAtTop (fun x : ℝ => max 1 x) 1 := by
  intro c hc
  rw [Real.rpow_one]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (max 1 c⁻¹)] with x hx
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
  have hcx : 1 ≤ c * x := by
    have := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hx) hc
    simpa [hc.ne'] using this.le
  rw [max_eq_right hx1.le, max_eq_right hcx]
  exact (mul_div_cancel_right₀ _ (zero_lt_one.trans hx1).ne').symm

example : generatingBase 2 = 1 / 2 := by norm_num [generatingBase]
example : generatingBase (1 / 2) = 0 := generatingBase_of_le_one (by norm_num)
example : generatingBase 0 = 0 := generatingBase_of_le_one zero_le_one
example : generatingBase (-3) = 0 := generatingBase_of_le_one (by norm_num)
example : (1 - generatingBase 2)⁻¹ = 2 := by
  rw [inv_one_sub_generatingBase]
  norm_num
example : (1 - generatingBase (1 / 2))⁻¹ = 1 := by
  rw [inv_one_sub_generatingBase]
  norm_num

example (x : ℝ) : expLogSeries (fun _ => 0) x = 1 := by simp [expLogSeries]

private theorem logSeriesOnes {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) * s ^ (n + 1)) = -Real.log (1 - s) := by
  calc
    _ = ∑' n : ℕ, s ^ (n + 1) / ((n : ℝ) + 1) := by
      apply tsum_congr
      intro n
      ring
    _ = _ := (Real.hasSum_pow_div_log_of_abs_lt_one
      (x := s) (by simpa [abs_of_nonneg hs.1] using hs.2)).tsum_eq

example (x : ℝ) : expLogSeries (fun _ => 1) x = max 1 x := by
  rw [expLogSeries, logSeriesOnes (generatingBase_mem_Ico x), Real.exp_neg,
    Real.exp_log (sub_pos.mpr (generatingBase_mem_Ico x).2), inv_one_sub_generatingBase]

private theorem expLogSeries_half (x : ℝ) :
    expLogSeries (fun _ => 1 / 2) x = (max 1 x) ^ (1 / 2 : ℝ) := by
  have he : (∑' n : ℕ, (1 / 2 : ℝ) / ((n : ℝ) + 1) * generatingBase x ^ (n + 1)) =
      (1 / 2) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) * generatingBase x ^ (n + 1) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  rw [expLogSeries, he, logSeriesOnes (generatingBase_mem_Ico x)]
  rw [← inv_one_sub_generatingBase x, Real.rpow_def_of_pos
    (inv_pos.mpr (sub_pos.mpr (generatingBase_mem_Ico x).2)), Real.log_inv]
  congr 1
  ring

example : ¬ SlowlyVarying (expLogSeries (fun _ => 1 / 2)) := by
  intro h
  have ht := h 4 (by norm_num)
  have he : ∀ᶠ x : ℝ in atTop, expLogSeries (fun _ => 1 / 2) (4 * x) /
      expLogSeries (fun _ => 1 / 2) x = 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 := zero_lt_one.trans_le hx
    have h4x : 1 ≤ 4 * x := by linarith
    rw [expLogSeries_half, expLogSeries_half, max_eq_right hx, max_eq_right h4x,
      Real.mul_rpow (by norm_num) hx0.le,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx0 _).ne', ← Real.sqrt_eq_rpow]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he' : Tendsto (fun x : ℝ => expLogSeries (fun _ => 1 / 2) (4 * x) /
      expLogSeries (fun _ => 1 / 2) x) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with x hx
    exact hx.symm
  have := tendsto_nhds_unique ht he'
  norm_num at this

example : KaramataTransforms.cumulative (seriesMeasure (fun _ => 1)) (5 / 2) = 3 := by
  rw [cumulative_seriesMeasure (a := fun _ => 1) (x := 5 / 2)
    (fun _ => zero_le_one) (by norm_num)]
  have h : ⌊(5 / 2 : ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  simp [h]

example : KaramataTransforms.laplace (seriesMeasure (fun _ => 1)) 1 =
    (1 - Real.exp (-1))⁻¹ := by
  rw [laplace_seriesMeasure (a := fun _ => 1) (fun _ => zero_le_one)]
  calc
    _ = ∑' n : ℕ, Real.exp (-1) ^ n := by
      apply tsum_congr
      intro n
      rw [one_mul, ← Real.exp_nat_mul, mul_comm]
    _ = _ := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).tsum_eq

example : Tendsto (fun n : ℕ => (∑ _ ∈ Finset.range (n + 1), (1 : ℝ)) /
    (max 1 (n : ℝ) / Real.Gamma (1 + 1))) atTop (𝓝 1) := by
  simpa only [generatingOnes] using tendsto_sum_range_div_generating
    (a := fun _ => 1) (fun _ => zero_le_one) (by simpa only [generatingOnes] using rv_max_one)

example : Tendsto (fun n : ℕ => (n : ℝ) / max 1 (n : ℝ)) atTop (𝓝 1) := by
  simpa only [generatingOnes, mul_one, Real.Gamma_one, div_one] using
    tendsto_natCast_mul_div_generating_of_antitone (b := fun _ => 1)
      (fun _ => zero_le_one) (fun _ _ _ => le_rfl) one_pos
      (by simpa only [generatingOnes] using rv_max_one)

example : Tendsto (fun x : ℝ => max 1 x / x) atTop (𝓝 1) := by
  simpa only [generatingOnes, mul_one] using
    tendsto_generating_div_mul_of_slowlyVarying (c := fun _ => 1) (h := fun _ => 1)
      measurable_const (fun _ _ => zero_le_one)
      (fun _ _ => by simp) (by simp)

private theorem walkPath_const (z : ℤ) (n : ℕ) :
    walkPath (fun _ => z) n = (n : ℤ) * z := by simp [walkPath]

private theorem dirac_pos_survival (n : ℕ) :
    survivalTail (Measure.dirac (1 : ℤ)) (n + 1) = 1 := by
  rw [survivalTail, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => (1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_survivalTail _)]
  have h : ∀ k < n + 1, 0 ≤ walkPath (fun _ => (1 : ℤ)) k := by
    intro k _
    rw [walkPath_const]
    positivity
  rw [Set.indicator_apply]
  change (if ∀ k < n + 1, 0 ≤ walkPath (fun _ => (1 : ℤ)) k then
    (1 : ℝ≥0∞) else 0).toReal = 1
  rw [ite_eq_left h, ENNReal.toReal_one]

private theorem dirac_neg_negative (n : ℕ) : weakLadderTail (Measure.dirac (-1 : ℤ)) n = 1 := by
  rw [weakLadderTail, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => (-1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_weakLadderTail _)]
  have h : ∀ k < n, walkPath (fun _ => (-1 : ℤ)) (k + 1) < 0 := by
    intro k _
    rw [walkPath_const]
    exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
  rw [Set.indicator_apply]
  change (if ∀ k < n, walkPath (fun _ => (-1 : ℤ)) (k + 1) < 0 then
    (1 : ℝ≥0∞) else 0).toReal = 1
  rw [ite_eq_left h, ENNReal.toReal_one]

example (n : ℕ) : weakLadderTail (Measure.dirac (1 : ℤ)) (n + 1) = 0 := by
  rw [weakLadderTail, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => (1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_weakLadderTail _)]
  have h : ¬ (∀ k < n + 1, walkPath (fun _ => (1 : ℤ)) (k + 1) < 0) := by
    intro h
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp [walkPath_const] at h0
  rw [Set.indicator_apply]
  change (if ∀ k < n + 1, walkPath (fun _ => (1 : ℤ)) (k + 1) < 0 then
    (1 : ℝ≥0∞) else 0).toReal = 0
  rw [ite_eq_right h, ENNReal.toReal_zero]

example (n : ℕ) : survivalTail (Measure.dirac (-1 : ℤ)) (n + 2) = 0 := by
  rw [survivalTail, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => (-1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_survivalTail _)]
  have h : ¬ (∀ k < n + 2, 0 ≤ walkPath (fun _ => (-1 : ℤ)) k) := by
    intro h
    have h1 := h 1 (by omega)
    simp [walkPath_const] at h1
  rw [Set.indicator_apply]
  change (if ∀ k < n + 2, 0 ≤ walkPath (fun _ => (-1 : ℤ)) k then
    (1 : ℝ≥0∞) else 0).toReal = 0
  rw [ite_eq_right h, ENNReal.toReal_zero]

private theorem dirac_sumTail (z : ℤ) (n : ℕ) :
    sumTail (Measure.dirac z) (n + 1) = if 0 ≤ z then 1 else 0 := by
  have hm : MeasurableSet {ω : ℕ → ℤ | 0 ≤ ∑ i ∈ Finset.range (n + 1), ω i} :=
    measurableSet_le measurable_const (measurable_walkPath (n + 1))
  rw [sumTail_eq_infinitePi, measureReal_def, Measure.infinitePi_dirac (fun _ : ℕ => z),
    Measure.dirac_apply' _ hm]
  have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
  rw [Set.indicator_apply]
  change (if 0 ≤ walkPath (fun _ => z) (n + 1) then (1 : ℝ≥0∞) else 0).toReal =
    if 0 ≤ z then 1 else 0
  rw [walkPath_const]
  simp only [mul_nonneg_iff_of_pos_left hpos]
  split_ifs <;> simp

example (z : ℤ) : weakLadderTail (Measure.dirac z) 0 = 1 := weakLadderTail_zero _
example (z : ℤ) : survivalTail (Measure.dirac z) 1 = 1 := survivalTail_one _

private theorem half_mem : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

example : HasSum (fun n : ℕ => survivalTail (Measure.dirac (1 : ℤ)) (n + 1) *
    (1 / 2 : ℝ) ^ n) 2 := by
  have h := entranceGenerating_eq_exp (Measure.dirac (1 : ℤ)) half_mem
  simp only [dirac_sumTail, zero_le_one, ite_true, logSeriesOnes half_mem, Real.exp_neg,
    Real.exp_log (sub_pos.mpr half_mem.2)] at h
  norm_num at h
  exact h

example : HasSum (fun n : ℕ => weakLadderTail (Measure.dirac (1 : ℤ)) n *
    (1 / 2 : ℝ) ^ n) 1 := by
  have h := weakLadderGenerating_eq (Measure.dirac (1 : ℤ)) half_mem
  simp only [dirac_sumTail, zero_le_one, ite_true, logSeriesOnes half_mem, neg_neg,
    Real.exp_log (sub_pos.mpr half_mem.2)] at h
  norm_num at h
  exact h

example : HasSum (fun n : ℕ => survivalTail (Measure.dirac (-1 : ℤ)) (n + 1) *
    (1 / 2 : ℝ) ^ n) 1 := by
  simpa [dirac_sumTail] using entranceGenerating_eq_exp (Measure.dirac (-1 : ℤ)) half_mem

example : HasSum (fun n : ℕ => weakLadderTail (Measure.dirac (-1 : ℤ)) n *
    (1 / 2 : ℝ) ^ n) 2 := by
  have h := weakLadderGenerating_eq (Measure.dirac (-1 : ℤ)) half_mem
  norm_num [dirac_sumTail] at h
  exact h

example :
    ∑ p ∈ Finset.antidiagonal 3, survivalTail (Measure.dirac (1 : ℤ)) (p.1 + 1) *
      weakLadderTail (Measure.dirac (1 : ℤ)) p.2 = 1 := wienerHopf_product _ _

example :
    ∑ p ∈ Finset.antidiagonal 3, survivalTail (Measure.dirac (-1 : ℤ)) (p.1 + 1) *
      weakLadderTail (Measure.dirac (-1 : ℤ)) p.2 = 1 := wienerHopf_product _ _

private noncomputable def symmetricLaw : Measure ℤ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)

private instance : IsProbabilityMeasure symmetricLaw where
  measure_univ := by simp [symmetricLaw, ENNReal.inv_two_add_inv_two]

private theorem symmetric_pair_apply (S : Set (ℤ × ℤ)) :
    (Measure.infinitePi fun _ : ℕ => symmetricLaw) ((fun ω => (ω 0, ω 1)) ⁻¹' S) =
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ *
        ((if (1, 1) ∈ S then 1 else 0) + (if (1, -1) ∈ S then 1 else 0) +
         (if (-1, 1) ∈ S then 1 else 0) + (if (-1, -1) ∈ S then 1 else 0)) := by
  let μ := Measure.infinitePi fun _ : ℕ => symmetricLaw
  have hi : IndepFun (fun ω : ℕ → ℤ => ω 0) (fun ω => ω 1) μ :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => symmetricLaw) (X := fun _ z => z)
      (by fun_prop)).indepFun (by decide)
  have hm := hi.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at hm
  rw [← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete, hm]
  simp only [symmetricLaw, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
  ring

private theorem symmetric_survival_one : survivalTail symmetricLaw 2 = 1 / 2 := by
  have he : {ω : ℕ → ℤ | ∀ k < 2, 0 ≤ ∑ i ∈ Finset.range k, ω i} =
      (fun ω => (ω 0, ω 1)) ⁻¹' {p : ℤ × ℤ | 0 ≤ p.1} := by
    ext ω
    constructor
    · intro h
      simpa using h 1 (by decide)
    · intro h k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp
      · simpa using h
  rw [survivalTail, measureReal_def, he, symmetric_pair_apply]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

example : sumTail symmetricLaw 1 = 1 / 2 := by
  have he : {ω : ℕ → ℤ | 0 ≤ ∑ i ∈ Finset.range 1, ω i} =
      (fun ω => (ω 0, ω 1)) ⁻¹' {p : ℤ × ℤ | 0 ≤ p.1} := by
    ext ω
    simp
  rw [sumTail_eq_infinitePi, measureReal_def, he, symmetric_pair_apply]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem symmetric_negative_one : weakLadderTail symmetricLaw 1 = 1 / 2 := by
  have he : {ω : ℕ → ℤ | ∀ k < 1, walkPath ω (k + 1) < 0} =
      (fun ω => (ω 0, ω 1)) ⁻¹' {p : ℤ × ℤ | p.1 < 0} := by
    ext ω
    simp [walkPath]
  rw [weakLadderTail, measureReal_def, he, symmetric_pair_apply]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem symmetric_survival_two : survivalTail symmetricLaw 3 = 1 / 2 := by
  have he : {ω : ℕ → ℤ | ∀ k < 3, 0 ≤ ∑ i ∈ Finset.range k, ω i} =
      (fun ω => (ω 0, ω 1)) ⁻¹' {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.1 + p.2} := by
    ext ω
    constructor
    · intro h
      exact ⟨by simpa using h 1 (by decide),
        by simpa [Finset.sum_range_succ] using h 2 (by decide)⟩
    · rintro ⟨h₁, h₂⟩ k hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · simp
      · simpa using h₁
      · simpa [Finset.sum_range_succ] using h₂
  rw [survivalTail, measureReal_def, he, symmetric_pair_apply]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem symmetric_negative_two : weakLadderTail symmetricLaw 2 = 1 / 4 := by
  have he : {ω : ℕ → ℤ | ∀ k < 2, walkPath ω (k + 1) < 0} =
      (fun ω => (ω 0, ω 1)) ⁻¹' {p : ℤ × ℤ | p.1 < 0 ∧ p.1 + p.2 < 0} := by
    ext ω
    constructor
    · intro h
      exact ⟨by simpa [walkPath] using h 0 (by decide),
        by simpa [walkPath, Finset.sum_range_succ] using h 1 (by decide)⟩
    · rintro ⟨h₁, h₂⟩ k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simpa [walkPath] using h₁
      · simpa [walkPath, Finset.sum_range_succ] using h₂
  rw [weakLadderTail, measureReal_def, he, symmetric_pair_apply]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem symmetric_sumTail_two : sumTail symmetricLaw 2 = 3 / 4 := by
  have he : {ω : ℕ → ℤ | 0 ≤ ∑ i ∈ Finset.range 2, ω i} =
      (fun ω => (ω 0, ω 1)) ⁻¹' {p : ℤ × ℤ | 0 ≤ p.1 + p.2} := by
    ext ω
    simp [Finset.sum_range_succ]
  rw [sumTail_eq_infinitePi, measureReal_def, he, symmetric_pair_apply]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

example : (1 : ℝ) * (1 / 2) + (1 / 2) * 1 = 1 := by
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    symmetric_survival_one, symmetric_negative_one] using wienerHopf_product symmetricLaw 1

example : (1 : ℝ) * (1 / 4) + (1 / 2) * (1 / 2) + (1 / 2) * 1 = 1 := by
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    symmetric_survival_one, symmetric_negative_one,
    symmetric_survival_two, symmetric_negative_two] using wienerHopf_product symmetricLaw 2

private theorem sumTail_nonneg_test (ν : Measure ℤ) (n : ℕ) : 0 ≤ sumTail ν n :=
  measureReal_nonneg

private theorem sumTail_bounded_test (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    BddAbove (range (sumTail ν)) := by
  refine ⟨1, fun _ hy => ?_⟩
  obtain ⟨n, rfl⟩ := hy
  rw [sumTail_eq_infinitePi]
  exact measureReal_le_one

example (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    let Λ := expLogSeries (sumTail ν)
    Monotone Λ ∧ (∀ x, 0 < Λ x) ∧ ∀ x ≤ 1, Λ x = 1 :=
  ⟨monotone_expLogSeries (fun k => sumTail_nonneg_test ν (k + 1)) (sumTail_bounded_test ν),
    expLogSeries_pos _, fun _ hx => expLogSeries_of_le_one _ hx⟩

example (ν : Measure ℤ) [IsProbabilityMeasure ν] (h : ℝ → ℝ) (hm : Measurable h)
    (hnn : ∀ x, 0 < x → 0 ≤ h x) (hh : SlowlyVarying h) (hh0 : Tendsto h atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ => sumTail ν n / h n) atTop (𝓝 1)) :
    let Λ := expLogSeries (sumTail ν)
    SlowlyVarying Λ ∧
      Tendsto (fun n : ℕ => survivalTail ν (n + 1) / (h n * Λ n / n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => weakLadderTail ν n * Λ n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), survivalTail ν (k + 1)) / Λ n)
        atTop (𝓝 1) := by
  let Λ := expLogSeries (sumTail ν)
  let A (n : ℕ) := survivalTail ν (n + 1)
  let B (n : ℕ) := weakLadderTail ν n
  have hc0 : Tendsto (sumTail ν) atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ => sumTail ν n / h n * h n) atTop (𝓝 0) by
      simpa using hc.mul (hh0.comp tendsto_natCast_atTop_atTop)).congr'
    filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with n hn
    have hne : h n ≠ 0 := fun he => by simp [he] at hn
    exact div_mul_cancel₀ _ hne
  have hΛ : SlowlyVarying Λ :=
    slowlyVarying_expLogSeries (hc0.comp (tendsto_add_atTop_nat 1)).cesaro
  have hA (x : ℝ) : (∑' n : ℕ, A n * generatingBase x ^ n) = Λ x :=
    (entranceGenerating_eq_exp ν (generatingBase_mem_Ico x)).tsum_eq
  have hB (x : ℝ) : (∑' n : ℕ, B n * generatingBase x ^ n) = max 1 x / Λ x := by
    rw [(weakLadderGenerating_eq ν (generatingBase_mem_Ico x)).tsum_eq,
      inv_one_sub_generatingBase, Real.exp_neg]
    rfl
  have hrvB : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, B n * generatingBase x ^ n) 1 := by
    intro t ht
    simp_rw [hB]
    have hp : Tendsto (fun x : ℝ => (max 1 (t * x) / max 1 x) / (Λ (t * x) / Λ x))
        atTop (𝓝 (t ^ (1 : ℝ) / 1)) := (rv_max_one t ht).div (hΛ t ht) one_ne_zero
    rw [div_one] at hp
    apply hp.congr'
    exact Eventually.of_forall fun _ => div_div_div_comm _ _ _ _
  refine ⟨hΛ, ?_, ?_, ?_⟩
  · have hg := tendsto_natCast_mul_div_expLogSeries_of_antitone
      (a := A) (c := sumTail ν) (fun _ => measureReal_nonneg)
      (fun _ _ hab => antitone_survivalTail ν (Nat.succ_le_succ hab))
      (fun s hs => (entranceGenerating_eq_exp ν hs).tsum_eq) hm hnn hh hh0 hc
    change Tendsto (fun n : ℕ => A n / (h n * Λ n / n)) atTop (𝓝 1)
    convert hg using 1
    ext n
    rw [div_div_eq_mul_div, mul_comm (A n)]
  · have hg := tendsto_natCast_mul_div_generating_of_antitone
      (b := B) (fun _ => measureReal_nonneg) (antitone_weakLadderTail ν) one_pos hrvB
    simp only [hB, Real.Gamma_one, div_one] at hg
    apply hg.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [max_eq_right hn']
    field_simp [(expLogSeries_pos (sumTail ν) n).ne', (zero_lt_one.trans_le hn').ne']
    ring
  · have hrvA : IsRegVaryAtTop (fun x : ℝ => ∑' n : ℕ, A n * generatingBase x ^ n) 0 := by
      simp_rw [hA]
      exact (slowlyVarying_iff_isRegVaryAtTop_zero Λ).mp hΛ
    simpa only [hA, add_zero, Real.Gamma_one, div_one] using
      tendsto_sum_range_div_generating (a := A) (fun _ => measureReal_nonneg) hrvA
