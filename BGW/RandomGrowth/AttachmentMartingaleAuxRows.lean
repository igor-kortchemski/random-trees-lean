/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.AttachmentMartingaleAuxCoefficients
import BGW.RandomGrowth.AttachmentMartingaleAuxUpper

/-!
# Power estimates for triangular attachment rows

The integrating factor is a ratio of diagonal normalizations. Its first difference
has one extra inverse power of time.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingale

open Filter
open scoped BigOperators

/-- An eventual absolute bound by a power of time times a power of its logarithm. -/
def PowerLogBound (f : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ n in atTop,
    |f n| ≤ C * Real.log n ^ γ * (n : ℝ) ^ p

private theorem eventually_two_le : ∀ᶠ n : ℕ in atTop, 2 ≤ n :=
  eventually_ge_atTop 2

/-- A power bound is a power-logarithm bound with logarithmic exponent zero. -/
theorem PowerLogBound.of_bound {f : ℕ → ℝ} {p C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n in atTop, |f n| ≤ C * (n : ℝ) ^ p) : PowerLogBound f p :=
  ⟨C, hC, 0, le_rfl, by simpa only [Real.rpow_zero, mul_one] using h⟩

/-- An eventual equality preserves a power-logarithm bound. -/
theorem PowerLogBound.congr {f g : ℕ → ℝ} {p : ℝ}
    (hf : PowerLogBound f p) (hfg : f =ᶠ[atTop] g) : PowerLogBound g p := by
  obtain ⟨C, hC, γ, hγ, h⟩ := hf
  exact ⟨C, hC, γ, hγ, by filter_upwards [h, hfg] with n hn he; rwa [← he]⟩

/-- The zero sequence satisfies any power-logarithm bound. -/
theorem PowerLogBound.zero (p : ℝ) : PowerLogBound (fun _ => 0) p := by
  apply PowerLogBound.of_bound one_pos
  exact Eventually.of_forall fun n => by simp [Real.rpow_nonneg (Nat.cast_nonneg n)]

/-- Products add the power exponents. -/
theorem PowerLogBound.mul {f g : ℕ → ℝ} {p q : ℝ}
    (hf : PowerLogBound f p) (hg : PowerLogBound g q) :
    PowerLogBound (fun n => f n * g n) (p + q) := by
  obtain ⟨A, hA, a, ha, hf⟩ := hf
  obtain ⟨B, hB, b, hb, hg⟩ := hg
  refine ⟨A * B, mul_pos hA hB, a + b, add_nonneg ha hb, ?_⟩
  filter_upwards [hf, hg, eventually_one_le_log_nat, eventually_two_le] with n hf hg hnlog hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [abs_mul, Real.rpow_add (zero_lt_one.trans_le hnlog), Real.rpow_add hn₀]
  calc
    _ ≤ (A * Real.log n ^ a * (n : ℝ) ^ p) * (B * Real.log n ^ b * (n : ℝ) ^ q) :=
      mul_le_mul hf hg (abs_nonneg _) (le_trans (abs_nonneg _) hf)
    _ = _ := by ring

/-- Adding two sequences preserves a common power bound up to logarithms. -/
theorem PowerLogBound.add {f g : ℕ → ℝ} {p : ℝ}
    (hf : PowerLogBound f p) (hg : PowerLogBound g p) :
    PowerLogBound (fun n => f n + g n) p := by
  obtain ⟨A, hA, a, ha, hf⟩ := hf
  obtain ⟨B, hB, b, _, hg⟩ := hg
  refine ⟨A + B, add_pos hA hB, max a b, ha.trans (le_max_left _ _), ?_⟩
  filter_upwards [hf, hg, eventually_one_le_log_nat] with n hf hg hn
  have lift (C : ℝ) (hC : 0 ≤ C) (d : ℝ) (hd : d ≤ max a b) :
      C * Real.log n ^ d * (n : ℝ) ^ p ≤ C * Real.log n ^ max a b * (n : ℝ) ^ p :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hd) hC) (by positivity)
  rw [add_mul, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (hf.trans (lift A hA.le a (le_max_left _ _)))
      (hg.trans (lift B hB.le b (le_max_right _ _))))

/-- Differences preserve a common power bound up to logarithms. -/
theorem PowerLogBound.sub {f g : ℕ → ℝ} {p : ℝ}
    (hf : PowerLogBound f p) (hg : PowerLogBound g p) :
    PowerLogBound (fun n => f n - g n) p := by
  have hg' : PowerLogBound (fun n => -g n) p := by
    simpa only [PowerLogBound, abs_neg] using hg
  simpa only [sub_eq_add_neg] using hf.add hg'

/-- Finite sums preserve a common power bound up to logarithms. -/
theorem PowerLogBound.sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) {p : ℝ}
    (hf : ∀ i ∈ s, PowerLogBound (f i) p) :
    PowerLogBound (fun n => ∑ i ∈ s, f i n) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PowerLogBound.zero p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The unit time shift preserves logarithmic growth. -/
theorem PowerLogBound.shift {f : ℕ → ℝ} (hf : PowerLogBound f 0) :
    PowerLogBound (fun n => f (n + 1)) 0 := by
  obtain ⟨C, hC, γ, hγ, hf⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  refine ⟨C * 2 ^ γ, by positivity, γ, hγ, ?_⟩
  filter_upwards [eventually_one_le_log_nat, eventually_ge_atTop (max N 2)] with n hlog hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hlog' : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log n := by
    rw [Nat.cast_succ, two_mul, ← Real.log_mul hn₀.ne' hn₀.ne']
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hp := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (Nat.succ_pos n) :
    (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))
    hlog' hγ
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith)] at hp
  simp only [Real.rpow_zero, mul_one] at hN ⊢
  rw [mul_assoc]
  exact (hN _ (by omega)).trans (mul_le_mul_of_nonneg_left hp hC.le)

private theorem ratio_bounds {α β : ℕ → ℝ} {p q A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hα : ∀ (n : ℕ), 2 ≤ n → 0 < α n ∧ A * (n : ℝ) ^ (-p) ≤ α n)
    (hβ : ∀ (n : ℕ), 2 ≤ n → 0 < β n ∧ β n ≤ B * (n : ℝ) ^ (-q)) :
    PowerLogBound (fun n => β n / α n) (p - q) := by
  apply PowerLogBound.of_bound (div_pos hB hA)
  filter_upwards [eventually_two_le] with n hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨ha, hlo⟩ := hα n hn
  obtain ⟨hb, hhi⟩ := hβ n hn
  rw [abs_of_pos (div_pos hb ha)]
  calc
    β n / α n ≤ (B * (n : ℝ) ^ (-q)) / (A * (n : ℝ) ^ (-p)) :=
      div_le_div₀ (hb.le.trans hhi) hhi (by positivity) hlo
    _ = _ := by
      rw [show p - q = -q + p by ring, Real.rpow_add hn₀, Real.rpow_neg hn₀.le]
      field_simp [(Real.rpow_pos_of_pos hn₀ p).ne']
      rw [← Real.rpow_add hn₀, neg_add_cancel, Real.rpow_zero]

/-- For a nonpositive gap, solve a scalar triangular row equation with a bounded coefficient
and a first difference of inverse-time order, up to logarithms. -/
theorem exists_bounded_coefficient (α β f : ℕ → ℝ) {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p)
    (hpos : ∀ (n : ℕ), 2 ≤ n → 0 < α n ∧ 0 < β n)
    (hα : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (n : ℕ), 2 ≤ n →
      A * (n : ℝ) ^ (-p) ≤ α n ∧ α n ≤ B * (n : ℝ) ^ (-p))
    (hβ : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (n : ℕ), 2 ≤ n →
      A * (n : ℝ) ^ (-q) ≤ β n ∧ β n ≤ B * (n : ℝ) ^ (-q))
    (hstepα : ∀ (n : ℕ), 2 ≤ n → α (n + 1) * (1 + p / ((n : ℝ) - 1)) = α n)
    (hstepβ : ∀ (n : ℕ), 2 ≤ n → β (n + 1) * (1 + q / ((n : ℝ) - 1)) = β n)
    (hf : PowerLogBound f (-1)) :
    ∃ b : ℕ → ℝ, PowerLogBound b 0 ∧
      PowerLogBound (fun n => b (n + 1) - b n) (-1) ∧
      ∀ (n : ℕ), 2 ≤ n → α (n + 1) / β (n + 1) * b (n + 1) -
        α n / β n * b n = α n / β n * f n := by
  obtain ⟨A, B, hA, hB, hα⟩ := hα
  obtain ⟨D, E, hD, hE, hβ⟩ := hβ
  let r (n : ℕ) := β n / α n
  let g (n : ℕ) := α n / β n * f n
  have hr : PowerLogBound r (p - q) :=
    ratio_bounds hA hE (fun n hn => ⟨(hpos n hn).1, (hα n hn).1⟩)
      (fun n hn => ⟨(hpos n hn).2, (hβ n hn).2⟩)
  have hri : PowerLogBound (fun n => α n / β n) (q - p) :=
    ratio_bounds hD hB (fun n hn => ⟨(hpos n hn).2, (hβ n hn).1⟩)
      (fun n hn => ⟨(hpos n hn).1, (hα n hn).2⟩)
  have hg : PowerLogBound g (q - p - 1) := hri.mul hf
  obtain ⟨hprim, hbound⟩ := coefficientPrimitive_spec (sub_nonpos.mpr hqp) hg
  let b (n : ℕ) := r n * coefficientPrimitive (q - p) g n
  have hb : PowerLogBound b 0 := by
    rw [← show (p - q) + (q - p) = (0 : ℝ) by ring]
    exact hr.mul hbound
  have hident (n : ℕ) (hn : 2 ≤ n) : α n / β n * b n = coefficientPrimitive (q - p) g n := by
    have ⟨ha, hb⟩ := hpos n hn
    dsimp [b, r]
    field_simp [ha.ne', hb.ne']
  have hdiff (n : ℕ) (hn : 2 ≤ n) :
      α (n + 1) / β (n + 1) * b (n + 1) - α n / β n * b n = g n := by
    rw [hident _ (by omega), hident _ hn]
    exact hprim n hn
  have hratio (n : ℕ) (hn : 2 ≤ n) :
      (1 + (p - q) / ((n : ℝ) - 1 + q)) * (α (n + 1) / β (n + 1)) = α n / β n := by
    have hn₁ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnsub : 0 < (n : ℝ) - 1 := by linarith
    have hden : 0 < (n : ℝ) - 1 + q := by linarith
    have ha := hstepα n hn
    have hb := hstepβ n hn
    conv_rhs => rw [← ha, ← hb]
    field_simp [(hpos (n + 1) (by omega)).2.ne', hnsub.ne', hden.ne']
    ring
  let δ (n : ℕ) := (p - q) / ((n : ℝ) - 1 + q)
  have hδ : PowerLogBound δ (-1) := by
    apply PowerLogBound.of_bound (show 0 < 1 + (p - q) by linarith)
    filter_upwards [eventually_two_le] with n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hden : (n : ℝ) ≤ (n : ℝ) - 1 + q := by linarith
    rw [Real.rpow_neg_one, show δ n = (p - q) / ((n : ℝ) - 1 + q) from rfl,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hqp) (hn₀.le.trans hden)), ← div_eq_mul_inv]
    exact div_le_div₀ (by linarith) (by linarith) hn₀ hden
  have hone : PowerLogBound (fun _ => (1 : ℝ)) 0 := by
    apply PowerLogBound.of_bound one_pos
    simp
  have hunit : PowerLogBound (fun n => 1 + δ n) 0 := by
    obtain ⟨C, hC, γ, hγ, hδ'⟩ := hδ
    apply hone.add
    refine ⟨C, hC, γ, hγ, ?_⟩
    filter_upwards [hδ', eventually_one_le_log_nat, eventually_two_le] with n h hlog hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
      (mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hlog) _)))
  refine ⟨b, hb, ?_, hdiff⟩
  have h₁ : PowerLogBound (fun n => δ n * b n) (-1) := by
    simpa only [add_zero] using hδ.mul hb
  have h₂ : PowerLogBound (fun n => (1 + δ n) * f n) (-1) := by
    simpa only [zero_add] using hunit.mul hf
  have h := h₁.add h₂
  exact h.congr (by
    filter_upwards [eventually_two_le] with n hn
    have hh := hdiff n hn
    change _ - _ = (α n / β n) * f n at hh
    rw [← hratio n hn] at hh
    have hrat : α (n + 1) / β (n + 1) ≠ 0 :=
      div_ne_zero (hpos _ (by omega)).1.ne' (hpos _ (by omega)).2.ne'
    apply mul_left_cancel₀ hrat
    dsimp [δ]
    linear_combination -hh)

/-- Increasing the exponent preserves a power-logarithm bound. -/
theorem PowerLogBound.weaken {f : ℕ → ℝ} {p q : ℝ}
    (hf : PowerLogBound f p) (hpq : p ≤ q) : PowerLogBound f q := by
  obtain ⟨C, hC, γ, hγ, h⟩ := hf
  refine ⟨C, hC, γ, hγ, ?_⟩
  filter_upwards [h, eventually_one_le_log_nat, eventually_two_le] with n hn hlog hn₂
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact hn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hpq)
    (mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hlog) _)))

/-- A nonnegative sequence bounded by another inherits its power-logarithm bound. -/
theorem PowerLogBound.of_nonneg_le {f g : ℕ → ℝ} {p : ℝ}
    (hg : PowerLogBound g p) (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) :
    PowerLogBound f p := by
  obtain ⟨C, hC, γ, hγ, hg⟩ := hg
  refine ⟨C, hC, γ, hγ, ?_⟩
  filter_upwards [h, hg] with n hn hg
  rw [abs_of_nonneg hn.1]
  exact hn.2.trans ((le_abs_self _).trans hg)

/-- Constants have exponent zero. -/
theorem PowerLogBound.const (k : ℝ) : PowerLogBound (fun _ => k) 0 := by
  have hk : 0 < |k| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  apply PowerLogBound.of_bound hk
  exact Eventually.of_forall (fun n => by rw [Real.rpow_zero, mul_one]; linarith)

/-- The reciprocal of the total degree has exponent minus one. -/
theorem inverse_totalDegree_bound : PowerLogBound (fun n => (2 * (n : ℝ) - 2)⁻¹) (-1) := by
  apply PowerLogBound.of_bound one_pos
  filter_upwards [eventually_two_le] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) ≤ 2 * (n : ℝ) - 2 := by linarith
  have hpos : (0 : ℝ) < n := by linarith
  rw [abs_of_pos (inv_pos.mpr (hpos.trans_le h)), Real.rpow_neg_one, one_mul]
  exact inv_anti₀ hpos h

/-- Allowing negative powers of the logarithm gives the same eventual bounds. -/
theorem powerLogBound_iff {f : ℕ → ℝ} {p : ℝ} :
    PowerLogBound f p ↔ ∃ C > 0, ∃ γ : ℝ, ∀ᶠ n in atTop,
      |f n| ≤ C * Real.log n ^ γ * |(n : ℝ) ^ p| := by
  constructor
  · rintro ⟨C, hC, γ, _, h⟩
    exact ⟨C, hC, γ, h.mono (fun n hn => by
      simpa only [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)] using hn)⟩
  · rintro ⟨C, hC, γ, h⟩
    refine ⟨C, hC, max 0 γ, le_max_left _ _, ?_⟩
    filter_upwards [h, eventually_one_le_log_nat] with n hn hlog
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _))
        hC.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- A power-logarithm bound below exponent minus one is summable. -/
theorem PowerLogBound.summable {f : ℕ → ℝ} {p : ℝ}
    (hf : PowerLogBound f p) (hp : p < -1) : Summable f := by
  obtain ⟨C, hC, γ, hγ, h⟩ := hf
  exact summable_of_log_power hp hC hγ h

end BGW.RandomGrowth.AttachmentMartingale
