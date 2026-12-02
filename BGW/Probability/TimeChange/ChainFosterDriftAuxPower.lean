/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs
public import BGW.Analysis.RegularVariation.Defs
import BGW.Analysis.RegularVariation.Potter

/-! The one-step power estimate for the [BertoinKortchemski2016] stopped chain. -/

open MeasureTheory ProbabilityTheory

namespace BGW.Probability.TimeChange.FosterEstimates

/-- Identify the whole-line logarithmic drift with the normalized state-power drift. -/
public theorem integral_log_drift_eq_rpow (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    {j : ℕ} {β₀ : ℝ} (hj : 0 < j) (hP0 : P j {0} = 0)
    (hint : Integrable (fun k : ℕ => (k : ℝ) ^ β₀) (P j)) :
    (∫ y, (Real.exp (β₀ * y) - 1) ∂(P j).map (fun k : ℕ => Real.log k - Real.log j)) =
      (∫ k, (k : ℝ) ^ β₀ ∂P j) / (j : ℝ) ^ β₀ - 1 := by
  have hmap : Measurable (fun k : ℕ => Real.log k - Real.log j) :=
    (Real.measurable_log.comp (measurable_of_countable _)).sub measurable_const
  have hpow (k : ℕ) (hk : k ≠ 0) : Real.exp (β₀ * (Real.log k - Real.log j)) =
      (k : ℝ) ^ β₀ / (j : ℝ) ^ β₀ := by
    rw [mul_sub, Real.exp_sub,
      Real.rpow_def_of_pos (show 0 < (k : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hk),
      Real.rpow_def_of_pos (show 0 < (j : ℝ) by exact_mod_cast hj)]
    congr 1 <;> ring_nf
  have hne : ∀ᵐ k ∂P j, k ≠ 0 := by
    rw [ae_iff]
    simpa using hP0
  have hEq : (fun k : ℕ => Real.exp (β₀ * (Real.log k - Real.log j)) - 1) =ᵐ[P j]
      (fun k : ℕ => (k : ℝ) ^ β₀ / (j : ℝ) ^ β₀ - 1) := by
    filter_upwards [hne] with k hk
    rw [hpow k hk]
  rw [integral_map hmap.aemeasurable
    (by fun_prop : AEMeasurable (fun y : ℝ => Real.exp (β₀ * y) - 1)
      ((P j).map (fun k : ℕ => Real.log k - Real.log j))).aestronglyMeasurable]
  rw [integral_congr_ae hEq, integral_sub (hint.div_const ((j : ℝ) ^ β₀)) (integrable_const 1)]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    mul_one, integral_div]

/-- Rewrite the exponential logarithmic drift as a one-step power inequality. -/
public theorem integral_rpow_le_of_log_drift (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    {j : ℕ} {a β₀ : ℝ} (hj : 0 < j) (haj : 0 < a) (hP0 : P j {0} = 0)
    (hint : Integrable (fun k : ℕ => (k : ℝ) ^ β₀) (P j))
    (hdr : a * ∫ y, (Real.exp (β₀ * y) - 1)
      ∂(P j).map (fun k : ℕ => Real.log k - Real.log j) ≤ 0) :
    ∫ k, (k : ℝ) ^ β₀ ∂P j ≤ (j : ℝ) ^ β₀ := by
  rw [integral_log_drift_eq_rpow P hj hP0 hint] at hdr
  have hjpow : 0 < (j : ℝ) ^ β₀ := Real.rpow_pos_of_pos (by exact_mod_cast hj) _
  have hmain := nonpos_of_mul_nonpos_right hdr haj
  exact (div_le_one hjpow).mp (sub_nonpos.mp hmain)

/-- An interior rate-power moment follows from a higher state-power moment. -/
public theorem integrable_scale_power {a : ℕ → ℝ} {γ b β : ℝ}
    (hrv : BGW.Analysis.RegularVariation.RegularlyVaryingSeq γ a)
    (ha : ∀ n, 0 ≤ a n) (hpos : ∀ n, 1 ≤ n → 0 < a n) (hmono : Monotone a)
    (hγ : 0 < γ) (hb : γ < b) (hbβ : b < β)
    {μ : Measure ℕ} (hzero : μ {0} = 0)
    (hm : Integrable (fun k : ℕ => (k : ℝ) ^ β) μ) :
    Integrable (fun k => a k ^ (b / γ)) μ := by
  let p := b / γ
  have hp : 0 < p := div_pos (hγ.trans hb) hγ
  have hγp : γ * p = b := by dsimp [p]; field_simp
  let δ := (β - b) / (2 * p)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hbβ) (by positivity)
  have hpδ : (γ + δ) * p ≤ β := by
    have hδp : δ * p = (β - b) / 2 := by dsimp [δ]; field_simp
    rw [add_mul, hγp, hδp]
    linarith
  obtain ⟨C, hC, hpot⟩ := BGW.Analysis.RegularVariation.RegularlyVaryingSeq.exists_potter_global
    hrv hmono hpos hγ.le hδ
  let D := (C * a 1) ^ p
  have hD : 0 ≤ D := Real.rpow_nonneg (mul_nonneg hC.le (ha 1)) _
  have hbound (k : ℕ) (hk : 0 < k) : a k ^ p ≤ D * (k : ℝ) ^ β := by
    cases k with
    | zero => omega
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hk' : (1 : ℝ) ≤ (↑(k + 1) : ℝ) := by exact_mod_cast hk
      have hpw : a (k + 1) ≤ (C * a 1) * ((k + 1 : ℕ) : ℝ) ^ (γ + δ) := by
        simpa only [Nat.cast_one, div_one, mul_right_comm] using (hpot 1 (k + 1) le_rfl hk).1
      calc
        _ ≤ ((C * a 1) * ((k + 1 : ℕ) : ℝ) ^ (γ + δ)) ^ p :=
          Real.rpow_le_rpow (ha _) hpw hp.le
        _ = (C * a 1) ^ p * ((k + 1 : ℕ) : ℝ) ^ ((γ + δ) * p) := by
          rw [Real.mul_rpow (mul_nonneg hC.le (ha 1)) (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]
        _ ≤ D * ((k + 1 : ℕ) : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk' hpδ) hD
  refine (hm.const_mul D).mono' (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with k hk
  change ‖a k ^ p‖ ≤ D * (k : ℝ) ^ β
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha k) p)]
  exact hbound k (Nat.pos_of_ne_zero hk)

end BGW.Probability.TimeChange.FosterEstimates
