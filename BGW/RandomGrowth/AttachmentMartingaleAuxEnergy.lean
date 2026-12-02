/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Square increments of attachment martingales

A martingale increment is orthogonal to any square-integrable past prediction.
Its energy can therefore be bounded using any such prediction of the next value.
-/

public section

namespace BGW.RandomGrowth.AttachmentMartingale

open MeasureTheory Filter
open scoped ENNReal NNReal

private theorem integral_mul_eq_zero {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : StronglyMeasurable[m] g)
    (hfg : Integrable (g * f) μ) (hzero : μ[f | m] =ᵐ[μ] 0) :
    (∫ ω, g ω * f ω ∂μ) = 0 := by
  change (∫ ω, (g * f) ω ∂μ) = 0
  rw [← integral_condExp hm]
  have he : μ[g * f | m] =ᵐ[μ] 0 := by
    apply (condExp_mul_of_stronglyMeasurable_left hg hfg hf).trans
    filter_upwards [hzero] with ω hω
    simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae he, integral_zero']

/-- The square error of a past prediction splits into martingale increment energy and
the prediction's square error at the preceding time. -/
theorem martingale_prediction_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ ‹MeasurableSpace Ω›} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F μ) (n : ℕ) (h₀ : MemLp (M n) 2 μ) (h₁ : MemLp (M (n + 1)) 2 μ)
    (g : Ω → ℝ) (hg : MemLp g 2 μ) (hmg : StronglyMeasurable[F n] g) :
    (∫ ω, (M (n + 1) ω - g ω) ^ 2 ∂μ) =
      (∫ ω, (M (n + 1) ω - M n ω) ^ 2 ∂μ) + ∫ ω, (M n ω - g ω) ^ 2 ∂μ := by
  let a := M (n + 1) - M n
  let b := M n - g
  have hai := (hM.integrable (n + 1)).sub (hM.integrable n)
  have ha : MemLp a 2 μ := h₁.sub h₀
  have hb : MemLp b 2 μ := h₀.sub hg
  have hab : Integrable (b * a) μ := hb.integrable_mul ha
  have hzero : μ[a | F n] =ᵐ[μ] 0 := by
    refine (condExp_sub (hM.integrable (n + 1)) (hM.integrable n) _).trans ?_
    have hself := condExp_of_stronglyMeasurable (F.le n) (hM.1 n) (hM.integrable n)
    filter_upwards [hM.2 n (n + 1) (Nat.le_succ n)] with ω hω
    simp only [Pi.sub_apply, hω, hself, sub_self, Pi.zero_apply]
  have horth := integral_mul_eq_zero (F.le n) hai ((hM.1 n).sub hmg) hab hzero
  calc
    _ = ∫ ω, (a ω ^ 2 + b ω ^ 2) + 2 * (b ω * a ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp only [a, b, Pi.sub_apply]
      ring
    _ = _ := by
      have hcross : Integrable (fun ω => 2 * (b ω * a ω)) μ := hab.const_mul 2
      have hsum : Integrable (fun ω => a ω ^ 2 + b ω ^ 2) μ :=
        ha.integrable_sq.add hb.integrable_sq
      rw [integral_add hsum hcross, integral_add ha.integrable_sq hb.integrable_sq,
        integral_const_mul, horth, mul_zero, add_zero]
      rfl

/-- Summable square increments give a uniform bound on the martingale's second moment. -/
theorem martingale_secondMoment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ ‹MeasurableSpace Ω›} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F μ) (hmem : ∀ n, MemLp (M n) 2 μ)
    (hinc : Summable (fun n => ∫ ω, (M (n + 1) ω - M n ω) ^ 2 ∂μ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (∫ ω, M n ω ^ 2 ∂μ) ≤ C := by
  let e (n : ℕ) := ∫ ω, (M (n + 1) ω - M n ω) ^ 2 ∂μ
  let u (n : ℕ) := ∫ ω, M n ω ^ 2 ∂μ
  have he (n : ℕ) : 0 ≤ e n := integral_nonneg (fun _ => sq_nonneg _)
  have hu (n : ℕ) : 0 ≤ u n := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨u 0 + ∑' k, e k, add_nonneg (hu 0) (tsum_nonneg he), fun n => ?_⟩
  have hsum (n : ℕ) : u n = u 0 + ∑ i ∈ Finset.range n, e i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj := martingale_prediction_energy hM n (hmem n) (hmem (n + 1)) 0
        MemLp.zero stronglyMeasurable_zero
      have hs : u (n + 1) = e n + u n := by
        simpa only [Pi.zero_apply, sub_zero] using hj
      rw [Finset.sum_range_succ, hs, ih]
      ring
  change u n ≤ u 0 + ∑' k, e k
  rw [hsum n]
  exact add_le_add_right (hinc.sum_le_tsum _ (fun i _ => he i)) _

/-- Convert a uniform second moment bound into a uniform extended L² seminorm bound. -/
theorem eLpNorm_two_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (hmem : ∀ n, MemLp (M n) 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, (∫ ω, M n ω ^ 2 ∂μ) ≤ C) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (M n) 2 μ ≤ (R : ℝ≥0∞) := by
  let R : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩
  refine ⟨R, fun n => (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp ?_⟩
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (hmem n).aestronglyMeasurable
  have hf (ω : Ω) : ‖M n ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (M n ω ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have he : eLpNorm (M n) 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, M n ω ^ 2 ∂μ) := by
    convert hpow using 1
    · norm_num
    · rw [ofReal_integral_eq_lintegral_ofReal (hmem n).integrable_sq
        (Eventually.of_forall (fun ω => sq_nonneg (M n ω)))]
      norm_num
      exact lintegral_congr (fun ω => by simpa only [ENNReal.rpow_two] using (hf ω).symm)
  have hR : (R : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal C := by
    have hR' : (R : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt C) :=
      (ENNReal.ofReal_coe_nnreal (p := R)).symm
    rw [hR', ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hC]
  rw [he, hR]
  exact ENNReal.ofReal_le_ofReal (h n)

end BGW.RandomGrowth.AttachmentMartingale
