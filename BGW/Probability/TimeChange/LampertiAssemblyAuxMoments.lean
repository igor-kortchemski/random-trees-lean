/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Second moment of the centered Poisson law

The two factorial moments give the centered square integral used for the clock deviation bound.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace BGW.Probability.TimeChange.Lamperti

private theorem poisson_centered_square (r : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal ((x - (r : ℝ)) ^ 2) ∂Po(ℝ, r) = r := by
  let w (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial
  have hsum : HasSum w 1 := hasSum_one_poissonMeasure r
  have hrec (n : ℕ) : w (n + 1) * (n + 1 : ℕ) = (r : ℝ) * w n := by
    simp only [w, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
  have hfirst : HasSum (fun n => w n * (n : ℝ)) (r : ℝ) := by
    have ht : HasSum (fun n : ℕ => w (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
      simpa only [hrec, mul_one] using hsum.mul_left (r : ℝ)
    simpa only [Nat.cast_zero, mul_zero, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ)) ht
  have hfalling : HasSum (fun n => w n * (n : ℝ) * ((n : ℝ) - 1)) ((r : ℝ) ^ 2) := by
    have heq (n : ℕ) :
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) =
          (r : ℝ) * (w n * (n : ℝ)) := by
      rw [hrec, Nat.cast_succ, add_sub_cancel_right, mul_assoc]
    have ht : HasSum (fun n : ℕ =>
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) ((r : ℝ) ^ 2) := by
      simpa only [heq, pow_two] using hfirst.mul_left (r : ℝ)
    simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ) * ((n : ℝ) - 1)) ht
  have hcenter : HasSum (fun n => w n * ((n : ℝ) - (r : ℝ)) ^ 2) (r : ℝ) := by
    convert (hfalling.add (hfirst.mul_left (1 - 2 * (r : ℝ)))).add
      (hsum.mul_left ((r : ℝ) ^ 2)) using 1
    · ext n
      ring
    · ring
  let f (x : ℝ) : ℝ := (x - (r : ℝ)) ^ 2
  have hf : Measurable f := by fun_prop
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  have hint : Integrable f Po(ℝ, r) := by
    rw [integrable_map_measure hf.aestronglyMeasurable hcast.aemeasurable,
      integrable_poissonMeasure_iff]
    simpa only [Function.comp_apply, f, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (_ : ℝ)), w] using hcenter.summable
  change ∫⁻ x, ENNReal.ofReal (f x) ∂Po(ℝ, r) = r
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => sq_nonneg (x - (r : ℝ))),
    integral_map hcast.aemeasurable hf.aestronglyMeasurable, integral_poissonMeasure]
  change ENNReal.ofReal (∑' n, w n * ((n : ℝ) - (r : ℝ)) ^ 2) = r
  rw [hcenter.tsum_eq, ENNReal.ofReal_coe_nnreal]

private theorem poisson_centered_deviation_le (r : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Po(ℝ, r).real {x | ε < |x - (r : ℝ)|} ≤ (r : ℝ) / ε ^ 2 := by
  let sq (x : ℝ) := ENNReal.ofReal ((x - (r : ℝ)) ^ 2)
  have hm : Measurable sq := by fun_prop
  have hsub : {x | ε < |x - (r : ℝ)|} ⊆ {x | ENNReal.ofReal (ε ^ 2) ≤ sq x} := by
    intro x hx
    change ε < |x - (r : ℝ)| at hx
    change ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((x - (r : ℝ)) ^ 2)
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_abs (x - (r : ℝ)), abs_nonneg (x - (r : ℝ))]
  apply (measureReal_mono hsub).trans
  have h := meas_ge_le_lintegral_div (μ := Po(ℝ, r)) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne' ENNReal.ofReal_ne_top
  change Po(ℝ, r) {x | ENNReal.ofReal (ε ^ 2) ≤ sq x} ≤ _ at h
  rw [show (∫⁻ x, sq x ∂Po(ℝ, r)) = r from poisson_centered_square r] at h
  have hdiv : (r : ℝ≥0∞) / ENNReal.ofReal (ε ^ 2) =
      ENNReal.ofReal ((r : ℝ) / ε ^ 2) := by
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε), ENNReal.ofReal_coe_nnreal]
  rw [hdiv] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ (r : ℝ) from r.2) (sq_nonneg ε))] at hreal
  exact hreal

private theorem tendsto_measureReal_clock_uniform_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : (n : ℕ) → ProbabilityMeasure (Ω n)) {N : (n : ℕ) → Ω n → ℝ → ℝ}
    (hmono : ∀ n ω, Monotone (N n ω))
    (hdev : ∀ n {t ε : ℝ}, 0 ≤ t → 0 < ε →
      (ν n : Measure (Ω n)).real {ω | ε < |N n ω t - t|} ≤ t / ε ^ 2)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (R ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (ν n : Measure (Ω n)).real
      {ω | ∃ t ∈ Icc 0 R, ε < |N n ω (a n * t) / a n - t|}) atTop (𝓝 0) := by
  let d := ε / 4
  have hd : 0 < d := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (R / d)
  let g (k : ℕ) : ℝ := d * k
  have hg (k : ℕ) : 0 ≤ g k := by unfold g; positivity
  let b := (m + 2 : ℕ) * (g (m + 1) / (ε / 2) ^ 2)
  have hb : Tendsto (fun n => b / a n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp ha).const_mul b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [ha.eventually_gt_atTop 0] with n han
  let F (ω : Ω n) (t : ℝ) := N n ω (a n * t) / a n
  have hF (ω : Ω n) : Monotone (F ω) := fun x y hxy =>
    div_le_div_of_nonneg_right (hmono n ω
      (mul_le_mul_of_nonneg_left hxy han.le)) han.le
  let E (k : Fin (m + 2)) := {ω | ε / 2 < |F ω (g k) - g k|}
  have hsub : {ω | ∃ t ∈ Icc 0 R, ε < |F ω t - t|} ⊆ ⋃ k, E k := by
    rintro ω ⟨t, ht, hbad⟩
    by_contra hgood
    simp only [mem_iUnion, not_exists] at hgood
    let k := ⌊t / d⌋₊
    have hk : k ≤ m := Nat.floor_le_of_le
      ((div_le_div_of_nonneg_right ht.2 hd.le).trans hm)
    let i : Fin (m + 2) := ⟨k, by omega⟩
    let j : Fin (m + 2) := ⟨k + 1, by omega⟩
    have hkt : g k ≤ t := by
      have h := Nat.floor_le (div_nonneg ht.1 hd.le)
      simpa only [g, mul_comm d] using (le_div_iff₀ hd).mp h
    have htj : t < g (k + 1) := by
      have h : t / d < ((k + 1 : ℕ) : ℝ) :=
        (Nat.floor_lt (div_nonneg ht.1 hd.le)).mp (Nat.lt_succ_self k)
      simpa only [g, mul_comm d] using (div_lt_iff₀ hd).mp h
    have hstep : g (k + 1) = g k + d := by simp [g, mul_add]
    have hi : |F ω (g k) - g k| ≤ ε / 2 := le_of_not_gt (hgood i)
    have hj : |F ω (g (k + 1)) - g (k + 1)| ≤ ε / 2 := le_of_not_gt (hgood j)
    have hleft := hF ω hkt
    have hright := hF ω htj.le
    rw [abs_le] at hi hj
    apply hbad.not_ge
    rw [abs_le]
    dsimp [d] at *
    constructor <;> linarith
  calc
    _ ≤ ∑ k : Fin (m + 2), (ν n : Measure (Ω n)).real (E k) :=
      (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le E)
    _ ≤ ∑ _k : Fin (m + 2), g (m + 1) / (ε / 2) ^ 2 / a n := by
      apply Finset.sum_le_sum
      intro k _
      have he : E k = {ω | a n * (ε / 2) < |N n ω (a n * g k) - a n * g k|} := by
        ext ω
        change (ε / 2 < |N n ω (a n * g k) / a n - g k|) ↔
          a n * (ε / 2) < |N n ω (a n * g k) - a n * g k|
        have heq : N n ω (a n * g k) / a n - g k =
            (N n ω (a n * g k) - a n * g k) / a n := by
          rw [sub_div, mul_div_cancel_left₀ _ han.ne']
        rw [heq, abs_div, abs_of_pos han, lt_div_iff₀ han, mul_comm (ε / 2)]
      rw [he]
      refine (hdev n
        (mul_nonneg han.le (hg k)) (mul_pos han (half_pos hε))).trans ?_
      rw [mul_pow, show a n * g k / (a n ^ 2 * (ε / 2) ^ 2) =
        g k / (ε / 2) ^ 2 / a n by field_simp]
      gcongr
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hd.le
    _ = b / a n := by simp [b, div_eq_mul_inv, mul_assoc]

end BGW.Probability.TimeChange.Lamperti
