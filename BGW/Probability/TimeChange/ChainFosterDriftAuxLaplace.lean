/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Compact ratio tests and bounds for the compensated Laplace integrand of
[BertoinKortchemski2016]. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BGW.Probability.TimeChange.FosterEstimates

private noncomputable def cap (n : ℕ) (z : ℝ≥0∞) : ℝ :=
  (min z (ENNReal.ofReal (Real.exp 2 + n))).toReal

private theorem continuous_cap (n : ℕ) : Continuous (cap n) := by
  exact ENNReal.continuousOn_toReal.comp_continuous (continuous_id.min continuous_const)
    fun z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right z _)

private theorem cap_exp (n : ℕ) (y : ℝ) :
    cap n (ENNReal.ofReal (Real.exp y)) = min (Real.exp y) (Real.exp 2 + n) := by
  unfold cap
  rw [← ENNReal.ofReal_min, ENNReal.toReal_ofReal]
  exact le_min (Real.exp_nonneg _) (by positivity)

private noncomputable def cutoff (u : ℝ) : ℝ :=
  min 1 (max 0 ((u - Real.exp 1) / (Real.exp 2 - Real.exp 1)))

private theorem cutoff_nonneg (u : ℝ) : 0 ≤ cutoff u := by
  exact le_min zero_le_one (le_max_left _ _)

private theorem cutoff_zero {u : ℝ} (hu : u ≤ Real.exp 1) : cutoff u = 0 := by
  have hd : 0 ≤ Real.exp 2 - Real.exp 1 :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
  simp [cutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hd)]

private theorem cutoff_one {u : ℝ} (hu : Real.exp 2 ≤ u) : cutoff u = 1 := by
  have hd : 0 < Real.exp 2 - Real.exp 1 :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  exact min_eq_left ((one_le_div hd).mpr (by linarith) |>.trans (le_max_right _ _))

/-- Truncated exponential times a continuous cutoff vanishing below log level one. -/
public noncomputable def tailTest (β : ℝ) (n : ℕ) (z : ℝ≥0∞) : ℝ :=
  cap n z ^ β * cutoff (cap n z)

/-- The truncated tail test is continuous across the truncated endpoint. -/
public theorem continuous_tailTest {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Continuous (tailTest β n) := by
  have hc := continuous_cap n
  have hcut : Continuous cutoff := by unfold cutoff; fun_prop
  exact ((Real.continuous_rpow_const hβ).comp hc).mul (hcut.comp hc)

/-- The tail test vanishes at ratios of at most `exp 1`. -/
public theorem tailTest_zero {β : ℝ} {n : ℕ} {z : ℝ≥0∞}
    (hz : z ≤ ENNReal.ofReal (Real.exp 1)) : tailTest β n z = 0 := by
  have hz' : cap n z ≤ Real.exp 1 := by
    rw [← ENNReal.toReal_ofReal (Real.exp_nonneg 1)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans hz)
  simp [tailTest, cutoff_zero hz']

/-- Each tail test is nonnegative. -/
public theorem tailTest_nonneg (β : ℝ) (n : ℕ) (z : ℝ≥0∞) : 0 ≤ tailTest β n z :=
  mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (cutoff_nonneg _)

/-- At finite log jumps the test is bounded above by the exponential. -/
public theorem tailTest_exp_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (y : ℝ) :
    tailTest β n (ENNReal.ofReal (Real.exp y)) ≤ Real.exp (β * y) := by
  rw [tailTest, mul_comm β y, Real.exp_mul, cap_exp]
  calc
    _ ≤ min (Real.exp y) (Real.exp 2 + n) ^ β * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by
      rw [mul_one]
      exact Real.rpow_le_rpow (by positivity) (min_le_left _ _) hβ

/-- Each test is bounded on the entire compact ratio line. -/
public theorem tailTest_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (z : ℝ≥0∞) :
    tailTest β n z ≤ (Real.exp 2 + n) ^ β := by
  have hcap : cap n z ≤ Real.exp 2 + n := by
    rw [← ENNReal.toReal_ofReal (show 0 ≤ Real.exp 2 + (n : ℝ) by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
  calc
    tailTest β n z ≤ cap n z ^ β * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    _ ≤ _ := by
      rw [mul_one]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg hcap hβ

/-- On log levels at least two, each fixed exponential is reached by all large enough tests. -/
public theorem eventually_tailTest_eq (β : ℝ) {y : ℝ} (hy : 2 ≤ y) :
    ∀ᶠ n : ℕ in atTop, tailTest β n (ENNReal.ofReal (Real.exp y)) = Real.exp (β * y) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp y)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : Real.exp y ≤ Real.exp 2 + (n : ℝ) :=
    hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_left (Real.exp_nonneg _)))
  rw [tailTest, cap_exp, min_eq_left hle, cutoff_one (Real.exp_le_exp.mpr hy), mul_one,
    ← Real.exp_mul, mul_comm]

/-- On a lower half-line the compensated exponential is dominated by the Lévy weight. -/
public theorem integrableOn_compensated_exp_low {μ : Measure ℝ} {β : ℝ} (hβ : 0 < β)
    (hμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) μ) :
    IntegrableOn (fun y => Real.exp (β * y) - 1 -
      (Icc (-1 : ℝ) 1).indicator (fun z => β * z) y) (Iic 2) μ := by
  let δ : ℝ := min 1 β⁻¹
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr hβ)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let B : ℝ := Real.exp (β * 2) + 1 + β
  let C : ℝ := B / δ ^ 2 + β ^ 2
  apply (hμ.integrableOn.const_mul C).mono'
    (((by fun_prop : Measurable (fun y : ℝ => Real.exp (β * y) - 1)).sub
      ((measurable_const.mul measurable_id).indicator measurableSet_Icc)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  change ‖Real.exp (β * y) - 1 -
    (Icc (-1 : ℝ) 1).indicator (fun z => β * z) y‖ ≤ C * min 1 (y ^ 2)
  by_cases hyδ : |y| ≤ δ
  · have hy1 := hyδ.trans hδ1
    have hyI : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy1
    have hsq : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    have hnorm : ‖β * y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ.le]
      calc
        β * |y| ≤ β * β⁻¹ :=
          mul_le_mul_of_nonneg_left (hyδ.trans (min_le_right _ _)) hβ.le
        _ = 1 := mul_inv_cancel₀ hβ.ne'
    rw [indicator_of_mem hyI, min_eq_right hsq]
    refine (Real.norm_exp_sub_one_sub_id_le hnorm).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ.le, mul_pow, sq_abs]
    have hC : β ^ 2 ≤ C := le_add_of_nonneg_left (by dsimp [B]; positivity)
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg y)
  · have hsq : δ ^ 2 ≤ min 1 (y ^ 2) := by
      refine le_min ?_ ?_ <;> nlinarith [sq_abs y, abs_nonneg y, lt_of_not_ge hyδ]
    have hsmall : |(Icc (-1 : ℝ) 1).indicator (fun z => β * z) y| ≤ β := by
      by_cases hyI : y ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hyI, abs_mul, abs_of_nonneg hβ.le]
        simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hyI) hβ.le
      · simpa [indicator_of_notMem hyI] using hβ.le
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hβ.le)
    have hn : ‖Real.exp (β * y) - 1 -
        (Icc (-1 : ℝ) 1).indicator (fun z => β * z) y‖ ≤ B := by
      rw [abs_le] at hsmall
      rw [Real.norm_eq_abs, abs_le]
      dsimp [B]
      constructor <;> linarith [Real.exp_nonneg (β * y), hsmall.1, hsmall.2]
    apply hn.trans
    have hB : B ≤ (B / δ ^ 2) * min 1 (y ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
      exact mul_le_mul_of_nonneg_left hsq (by dsimp [B]; positivity)
    exact hB.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg β))
      (le_min zero_le_one (sq_nonneg y)))

end BGW.Probability.TimeChange.FosterEstimates
