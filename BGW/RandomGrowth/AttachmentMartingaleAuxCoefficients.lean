/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.AttachmentMartingaleAuxUpper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Primitives for the triangular attachment coefficients

A forcing term with a strictly negative exponent gap is integrated using a negative tail.
At gap zero the primitive is a forward sum.
-/

public section

namespace BGW.RandomGrowth.AttachmentMartingale

open Filter Set MeasureTheory
open scoped BigOperators

private theorem rpow_tail {d : ℝ} (hd : d < 0) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (d - 1)) ≤
      (1 + (-d)⁻¹) * (n : ℝ) ^ d := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hd' : d - 1 < -1 := by linarith
  have hsum := (summable_nat_add_iff n).mpr (Real.summable_nat_rpow.mpr hd')
  have hanti : AntitoneOn (fun x : ℝ => x ^ (d - 1)) (Ici (n : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (hn₀.trans_le hx) hxy (by linarith)
  have hint := hanti.tsum_comp_add_le_integral n (integrableOn_Ioi_rpow_of_lt hd' hn₀)
    (fun x hx => Real.rpow_nonneg (hn₀.trans (mem_Ioi.mp hx)).le _)
  rw [integral_Ioi_rpow_of_lt hd' hn₀, sub_add_cancel] at hint
  have hfirst : (n : ℝ) ^ (d - 1) ≤ (n : ℝ) ^ d :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  calc
    _ = (n : ℝ) ^ (d - 1) + ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) ^ (d - 1) := by
      simpa only [Nat.add_comm n, Nat.zero_add, Nat.add_right_comm] using hsum.tsum_eq_zero_add
    _ ≤ (n : ℝ) ^ d + (-(n : ℝ) ^ d) / d := add_le_add hfirst hint
    _ = _ := by ring

private theorem log_ratio_power {d γ : ℝ} (hd : d < 0) (hγ : 0 ≤ γ) :
    ∃ K > 0, ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ γ ≤ K * x ^ (-d / 2) := by
  let ε := -d / (2 * (γ + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hd) (by positivity)
  refine ⟨(1 + ε⁻¹) ^ γ, Real.rpow_pos_of_pos (by positivity) _, fun x hx => ?_⟩
  have hx₀ := zero_lt_one.trans_le hx
  have hlog := Real.log_le_rpow_div hx₀.le hε
  have h₁ := Real.one_le_rpow hx hε.le
  have h₂ : 1 + Real.log x ≤ (1 + ε⁻¹) * x ^ ε := by
    rw [div_eq_mul_inv] at hlog
    linarith
  calc
    _ ≤ ((1 + ε⁻¹) * x ^ ε) ^ γ :=
      Real.rpow_le_rpow (by linarith [Real.log_nonneg hx]) h₂ hγ
    _ = (1 + ε⁻¹) ^ γ * x ^ (ε * γ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx₀.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (γ + 1))]
      nlinarith

private theorem log_power_tail {f : ℕ → ℝ} {d C γ : ℝ}
    (hd : d < 0) (hC : 0 < C) (hγ : 0 ≤ γ)
    (hf : ∀ᶠ j in atTop, |f j| ≤ C * Real.log j ^ γ * (j : ℝ) ^ (d - 1)) :
    Summable (fun j => |f j|) ∧
      ∃ B > 0, ∀ᶠ n in atTop, |∑' k : ℕ, f (n + k)| ≤
        B * Real.log n ^ γ * (n : ℝ) ^ d := by
  obtain ⟨K, hK, hr⟩ := log_ratio_power hd hγ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.and eventually_one_le_log_nat)
  have hN' : 1 ≤ max N 2 := by omega
  have hlocal (n : ℕ) (hn : max N 2 ≤ n) (k : ℕ) :
      |f (n + k)| ≤
        (C * K * Real.log n ^ γ * (n : ℝ) ^ (d / 2)) *
          ((n + k : ℕ) : ℝ) ^ (d / 2 - 1) := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnlog := (hN n (by omega)).2
    have hj₀ : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + k by omega)
    let x : ℝ := ((n + k : ℕ) : ℝ) / n
    have hx : 1 ≤ x := (le_div_iff₀ hn₀).mpr (by
      rw [one_mul]
      exact_mod_cast (Nat.le_add_right n k))
    have hxlog := Real.log_nonneg hx
    have hxid : Real.log ((n + k : ℕ) : ℝ) = Real.log n + Real.log x := by
      rw [show x = ((n + k : ℕ) : ℝ) / n from rfl, Real.log_div hj₀.ne' hn₀.ne']
      ring
    have hlog : Real.log ((n + k : ℕ) : ℝ) ≤ Real.log n * (1 + Real.log x) := by
      rw [hxid]
      nlinarith [mul_nonneg (sub_nonneg.mpr hnlog) hxlog]
    have hp := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + k by omega)))
      hlog hγ
    rw [Real.mul_rpow (by linarith) (by positivity)] at hp
    have hlog' := hp.trans (mul_le_mul_of_nonneg_left (hr x hx)
      (Real.rpow_nonneg (by linarith) _))
    calc
      _ ≤ C * Real.log ((n + k : ℕ) : ℝ) ^ γ * ((n + k : ℕ) : ℝ) ^ (d - 1) :=
        (hN (n + k) (by omega)).1
      _ ≤ C * (Real.log n ^ γ * (K * x ^ (-d / 2))) *
          ((n + k : ℕ) : ℝ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hC.le) (by positivity)
      _ = _ := by
        dsimp [x]
        rw [Real.div_rpow hj₀.le hn₀.le, div_eq_mul_inv, ← Real.rpow_neg hn₀.le,
          show -(-d / 2) = d / 2 by ring]
        rw [show d / 2 - 1 = -d / 2 + (d - 1) by ring, Real.rpow_add hj₀]
        ring
  have hp : ∀ n : ℕ, Summable (fun k : ℕ => ((n + k : ℕ) : ℝ) ^ (d / 2 - 1)) := by
    intro n
    simpa only [Nat.add_comm n] using
      (summable_nat_add_iff n).mpr (Real.summable_nat_rpow.mpr (by linarith) :
        Summable (fun k : ℕ => (k : ℝ) ^ (d / 2 - 1)))
  have hs : Summable (fun j => |f j|) := by
    rw [← summable_nat_add_iff (max N 2)]
    have h := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hlocal (max N 2) le_rfl)
      ((hp (max N 2)).mul_left _)
    simpa only [Nat.add_comm (max N 2)] using h
  have hd₂ : 0 < -(d / 2) := by linarith
  refine ⟨hs, C * K * (1 + (-(d / 2))⁻¹), by positivity, eventually_atTop.mpr ⟨max N 2, ?_⟩⟩
  intro n hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnlog := (hN n (by omega)).2
  have haem : Summable (fun k : ℕ => |f (n + k)|) := by
    simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hs
  let A := C * K * Real.log n ^ γ * (n : ℝ) ^ (d / 2)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hK.le)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hn₀.le _)
  calc
    _ ≤ ∑' k : ℕ, |f (n + k)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun k : ℕ => f (n + k)) (by simpa only [Real.norm_eq_abs] using haem)
    _ ≤ ∑' k : ℕ, A * ((n + k : ℕ) : ℝ) ^ (d / 2 - 1) :=
      haem.tsum_le_tsum (hlocal n hn) ((hp n).mul_left _)
    _ ≤ A * ((1 + (-(d / 2))⁻¹) * (n : ℝ) ^ (d / 2)) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (rpow_tail (by linarith) (hN'.trans hn)) hA
    _ = _ := by
      have he : (n : ℝ) ^ d = (n : ℝ) ^ (d / 2) * (n : ℝ) ^ (d / 2) := by
        rw [← Real.rpow_add hn₀, show d / 2 + d / 2 = d by ring]
      rw [he]
      dsimp [A]
      ring

/-- A seed-independent primitive for a triangular forcing term with exponent gap `d`.
For `d < 0`, a nonsummable tail has zero `tsum`, so the primitive is zero. At `d = 0`,
the forward sum is empty, hence zero, for `n ≤ 2`. -/
noncomputable def coefficientPrimitive (d : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if d < 0 then -(∑' k : ℕ, f (n + k)) else ∑ j ∈ Finset.Ico 2 n, f j

/-- The tail and forward choices have the same first difference and their respective power
bounds, up to a logarithm. -/
theorem coefficientPrimitive_spec {d : ℝ} (hd : d ≤ 0) {f : ℕ → ℝ}
    (hf : ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ n in atTop,
      |f n| ≤ C * Real.log n ^ γ * (n : ℝ) ^ (d - 1)) :
    (∀ (n : ℕ), 2 ≤ n → coefficientPrimitive d f (n + 1) - coefficientPrimitive d f n = f n) ∧
      ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ n in atTop,
        |coefficientPrimitive d f n| ≤ C * Real.log n ^ γ * (n : ℝ) ^ d := by
  obtain ⟨C, hC, γ, hγ, hf⟩ := hf
  rcases hd.lt_or_eq with hd | rfl
  · obtain ⟨hs, B, hB, htail⟩ := log_power_tail hd hC hγ hf
    refine ⟨fun n _ => ?_, B, hB, γ, hγ, ?_⟩
    · have hs' : Summable (fun k : ℕ => f (n + k)) := by
        apply Summable.of_norm
        simpa only [Real.norm_eq_abs, Nat.add_comm n] using (summable_nat_add_iff n).mpr hs
      have h := hs'.tsum_eq_zero_add
      simp only [coefficientPrimitive, ite_eq_left hd]
      simp only [Nat.add_zero] at h
      have he : (∑' k : ℕ, f (n + (k + 1))) = ∑' k : ℕ, f (n + 1 + k) :=
        tsum_congr (fun k => congrArg f (by omega))
      rw [he] at h
      linarith
    · simpa only [coefficientPrimitive, ite_eq_left hd, abs_neg] using htail
  · refine ⟨fun n hn => ?_, ?_⟩
    · simp [coefficientPrimitive, Finset.sum_Ico_succ_top hn f]
    · simp only [coefficientPrimitive, lt_self_iff_false, ite_false,
        Real.rpow_zero, mul_one]
      exact forward_log_bound hC hγ (by simpa only [zero_sub] using hf)

/-- A logarithmic factor preserves summability for a power of exponent less than minus one. -/
theorem summable_of_log_power {f : ℕ → ℝ} {p C γ : ℝ}
    (hp : p < -1) (hC : 0 < C) (hγ : 0 ≤ γ)
    (hf : ∀ᶠ j in atTop, |f j| ≤ C * Real.log j ^ γ * (j : ℝ) ^ p) :
    Summable f := by
  have hh := log_power_tail (d := p + 1) (by linarith) hC hγ
    (by simpa only [add_sub_cancel_right] using hf)
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using hh.1

end BGW.RandomGrowth.AttachmentMartingale
