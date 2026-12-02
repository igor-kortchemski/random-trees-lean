/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLT

import BGW.Skorokhod.Restrict

/-!
# Endpoint-density ratios of moving bridges from the uniform lattice LLT

Under the uniform triangular Gaussian local limit theorem, the residual/full endpoint ratios
`movingPrefixDensity` converge along convergent Skorokhod path sequences to the standard Gaussian
prefix density, and they are eventually bounded on each strict prefix.

## Main statements

* `tendsto_sqrt_mul_sumMeasureZ`: the LLT along step counts `k_n ~ c n` and convergent centered
  lattice points.
* `tendsto_movingPrefixDensity_of_LLT`, `exists_movingPrefixDensity_bound_of_LLT`: ratio
  convergence and the eventual uniform ratio bound, conditional on the uniform LLT.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod

/-- The Gaussian density is jointly continuous at a positive variance. -/
theorem tendsto_normalDensity {α : Type*} {l : Filter α} {v x : α → ℝ} {v₀ x₀ : ℝ}
    (hv₀ : 0 < v₀) (hv : Tendsto v l (𝓝 v₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => normalDensity (v i) (x i)) l (𝓝 (normalDensity v₀ x₀)) := by
  unfold normalDensity
  apply Tendsto.div
  · exact (((hx.pow 2).neg).div (hv.const_mul 2) (by positivity)).rexp
  · exact (hv.const_mul (2 * Real.pi)).sqrt
  · exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- The Gaussian density is positive at a positive variance. -/
theorem normalDensity_pos {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < normalDensity v x := by
  unfold normalDensity
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

/-- At a nonnegative variance the Gaussian density is bounded by its central value. -/
theorem normalDensity_le {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    normalDensity v x ≤ 1 / Real.sqrt (2 * Real.pi * v) := by
  unfold normalDensity
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
  positivity

/-- Spatial scaling of the Gaussian density: `φ_{σ²v}(σx) = φ_v(x)/σ`. -/
theorem normalDensity_mul_sq {σ : ℝ} (hσ : 0 < σ) (v x : ℝ) :
    normalDensity (σ ^ 2 * v) (σ * x) = normalDensity v x / σ := by
  unfold normalDensity
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hexp : -(σ * x) ^ 2 / (2 * (σ ^ 2 * v)) = -x ^ 2 / (2 * v) := by
    rw [show -(σ * x) ^ 2 = σ ^ 2 * (-x ^ 2) by ring,
      show 2 * (σ ^ 2 * v) = σ ^ 2 * (2 * v) by ring, mul_div_mul_left _ _ hσ2]
  have hsqrt : Real.sqrt (2 * Real.pi * (σ ^ 2 * v)) = σ * Real.sqrt (2 * Real.pi * v) := by
    rw [show 2 * Real.pi * (σ ^ 2 * v) = σ ^ 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hexp, hsqrt, div_div, mul_comm σ]

/-- Square-root norming for a positive standard deviation. -/
theorem bulkNorm_eq_mul_sqrt {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    bulkNorm σ n = σ * Real.sqrt n := by
  rw [bulkNorm, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hσ.le, mul_comm]

/-- **LLT along moving step counts.** Along step counts with `k_n/n → c > 0` and centered rescaled
lattice points converging to `w`, the uniform lattice LLT identifies the limit of the rescaled point
masses. -/
theorem tendsto_sqrt_mul_sumMeasureZ {ν : ℕ → PMF ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hLLT : UniformTriangularGaussianLLT ν σ) {k : ℕ → ℕ} {z : ℕ → ℤ} {c w : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c))
    (hz : Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / Real.sqrt n) atTop
      (𝓝 w)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (sumMeasureZ (ν n) (k n) {z n}).toReal) atTop
      (𝓝 (normalDensity (σ ^ 2 * c) w)) := by
  have hφ : Tendsto (fun n => normalDensity (σ ^ 2 * (k n : ℝ) / n)
      (((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / Real.sqrt n)) atTop
      (𝓝 (normalDensity (σ ^ 2 * c) w)) := by
    apply tendsto_normalDensity (by positivity) _ hz
    simpa only [mul_div_assoc] using hk.const_mul (σ ^ 2)
  have herr : Tendsto (fun n => triangularLLTError ν σ n (k n) (z n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hwin : ∀ᶠ n in atTop, (k n : ℝ) / n ∈ Icc (c / 2) (c + 1) :=
      hk.eventually (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [hLLT (δ := c / 2) (T := c + 1) (by positivity) (by linarith) ε hε, hwin,
      eventually_gt_atTop 0] with n hn hw hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    rw [Real.dist_eq, sub_zero]
    exact hn (k n) ((le_div_iff₀ hnR).mp hw.1) ((div_le_iff₀ hnR).mp hw.2) (z n)
  have h := herr.add hφ
  rw [zero_add] at h
  refine h.congr fun n => ?_
  simp only [triangularLLTError]
  ring

private theorem floor_mul_le_self {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) (n : ℕ) :
    ⌊(a : ℝ) * n⌋₊ ≤ n := by
  apply Nat.floor_le_of_le
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n, a.coe_nonneg]

/-- The number of remaining steps after a prefix `[0,a]` is between `(1-a)n` and `n`. -/
private theorem remaining_bounds {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) (n : ℕ) :
    (1 - (a : ℝ)) * n ≤ ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) ∧
      ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) ≤ 1 * n := by
  rw [Nat.cast_sub (floor_mul_le_self ha n)]
  have hf := Nat.floor_le (mul_nonneg a.coe_nonneg (Nat.cast_nonneg (α := ℝ) n))
  have hf0 : (0 : ℝ) ≤ ⌊(a : ℝ) * n⌋₊ := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- The proportion of remaining steps converges to `1-a`. -/
private theorem tendsto_remaining_div {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n : ℕ => ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (1 - (a : ℝ))) := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
  have hfloor :
      Tendsto (fun n : ℕ => (⌊(a : ℝ) * n⌋₊ : ℝ) / n) atTop (𝓝 (a : ℝ)) := by
    have ht := (tendsto_nat_floor_div_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha0)).mul_const (a : ℝ)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp [ha0.ne']
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hfloor
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (floor_mul_le_self ha1 n)]
  field_simp

/-- The full endpoint masses, rescaled by `√n`, converge to the Gaussian endpoint density. -/
private theorem tendsto_fullEndpoint {ν : ℕ → PMF ℕ} {m : ℕ → ℕ} {σ lambda : ℝ}
    (hσ : 0 < σ) (hLLT : UniformTriangularGaussianLLT ν σ)
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (ν n)) / Real.sqrt (n : ℝ))
      atTop (𝓝 lambda)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (sumMeasureZ (ν n) n {(m n : ℤ)}).toReal) atTop
      (𝓝 (normalDensity (σ ^ 2 * 1) (σ * (lambda / σ)))) := by
  apply tendsto_sqrt_mul_sumMeasureZ hσ hLLT (k := fun n => n) one_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    exact (div_self hnR).symm
  · rw [mul_div_cancel₀ _ hσ.ne']
    simpa only [Int.cast_natCast] using hend

/-- **Endpoint-density-ratio convergence from the uniform LLT.** -/
private theorem tendsto_residualEndpoint_scaled {ν : ℕ → PMF ℕ} {m : ℕ → ℕ}
    {σ lambda : ℝ} (hσ : 0 < σ) (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hmean : Tendsto (fun n => stepMean (ν n) / s n) atTop (𝓝 0))
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (ν n)) / s n)
      atTop (𝓝 lambda))
    {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) {e : ℕ → ℝ} {e₀ : ℝ} (he : Tendsto e atTop (𝓝 e₀)) :
    Tendsto (fun n => ((((m n : ℤ) - round (e n * (σ * s n) + (m n : ℝ) * (a : ℝ)) : ℤ) :
        ℝ) - ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) * stepMean (ν n)) / s n) atTop
      (𝓝 (σ * (lambda / σ * (1 - (a : ℝ)) - e₀))) := by
  let u : ℕ → ℝ := fun n => e n * (σ * s n) + (m n : ℝ) * (a : ℝ)
  let R : ℕ → ℝ := fun n => (round (u n) : ℝ) - u n
  let F : ℕ → ℝ := fun n => (⌊(a : ℝ) * n⌋₊ : ℝ) - (a : ℝ) * n
  have hspos : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hs.eventually_ge_atTop 1] with n hn
    linarith
  have hinv : Tendsto (fun n : ℕ => (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hF (n : ℕ) : |F n| ≤ 1 := by
    have h1 := Nat.floor_le (mul_nonneg a.coe_nonneg (Nat.cast_nonneg (α := ℝ) n))
    have h2 := Nat.lt_floor_add_one ((a : ℝ) * n)
    rw [abs_le]
    constructor <;> dsimp only [F] <;> linarith
  have hR (n : ℕ) : |R n| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round (u n)
  have hmean' : Tendsto (fun n => |stepMean (ν n)| * |(s n)⁻¹|) atTop (𝓝 0) := by
    simpa only [abs_div, abs_inv, abs_mul, abs_zero, div_eq_mul_inv] using hmean.abs
  have h2 : Tendsto (fun n => F n * stepMean (ν n) * (s n)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => |stepMean (ν n)| * |(s n)⁻¹|)
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) (hF n)
    · exact hmean'
  have h4 : Tendsto (fun n => R n * (s n)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => 1 / 2 * |(s n)⁻¹|)
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      gcongr
      exact hR n
    · simpa using hinv.abs.const_mul (1 / 2 : ℝ)
  have hlim := (((hend.const_mul (1 - (a : ℝ))).add h2).sub (he.const_mul σ)).sub h4
  have heq : σ * (lambda / σ * (1 - (a : ℝ)) - e₀) =
      (1 - (a : ℝ)) * lambda + 0 - σ * e₀ - 0 := by
    field_simp [hσ.ne']
    ring
  rw [heq]
  refine hlim.congr' ?_
  filter_upwards [hspos] with n hn
  have hs0 : s n ≠ 0 := hn.ne'
  have hround : ((round (u n) : ℤ) : ℝ) = u n + R n := by dsimp only [R]; ring
  have hfl : ((⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) = (a : ℝ) * n + F n := by dsimp only [F]; ring
  rw [Nat.cast_sub (floor_mul_le_self ha n)]
  push_cast
  rw [hround, hfl]
  dsimp only [u]
  field_simp
  ring

/-- The rescaled centered residual endpoint converges along a convergent prefix path sequence. -/
private theorem tendsto_residualEndpoint {ν : ℕ → PMF ℕ} {m : ℕ → ℕ} {σ lambda L : ℝ}
    (hσ : 0 < σ) (hmean : Tendsto (fun n => stepMean (ν n)) atTop (𝓝 L))
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (ν n)) / Real.sqrt (n : ℝ))
      atTop (𝓝 lambda))
    {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) {e : ℕ → ℝ} {e₀ : ℝ} (he : Tendsto e atTop (𝓝 e₀)) :
    Tendsto (fun n => ((((m n : ℤ) - round (e n * bulkNorm σ n + (m n : ℝ) * (a : ℝ)) : ℤ) :
        ℝ) - ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) * stepMean (ν n)) / Real.sqrt n) atTop
      (𝓝 (σ * (lambda / σ * (1 - (a : ℝ)) - e₀))) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmean0 : Tendsto (fun n => stepMean (ν n) / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hmean.mul hinv
  have h := tendsto_residualEndpoint_scaled hσ (fun n => Real.sqrt n)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hmean0 hend ha he
  simpa only [← bulkNorm_eq_mul_sqrt hσ] using h

/-- Endpoint-density-ratio convergence from scaled full and residual local limits. -/
theorem tendsto_movingPrefixDensity_of_scaledLLT {ν : ℕ → PMF ℕ} {m : ℕ → ℕ}
    {σ lambda d : ℝ} (hσ : 0 < σ) (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hmean : Tendsto (fun n => stepMean (ν n) / s n) atTop (𝓝 0))
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (ν n)) / s n)
      atTop (𝓝 lambda))
    (hden : Tendsto (fun n => s n * (sumMeasureZ (ν n) n {(m n : ℤ)}).toReal)
      atTop (𝓝 d)) (hd : d ≠ 0)
    (hres : ∀ {k : ℕ → ℕ} {z : ℕ → ℤ} {c w : ℝ}, 0 < c →
      Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c) →
      Tendsto (fun n => ((z n : ℝ) - (k n : ℝ) * stepMean (ν n)) / s n) atTop (𝓝 w) →
      Tendsto (fun n => s n * (sumMeasureZ (ν n) (k n) {z n}).toReal) atTop
        (𝓝 (normalDensity (σ ^ 2 * c) w)))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => movingPrefixDensity ν m (fun n => σ * s n) n a (x n)) atTop
      (𝓝 (normalDensity (σ ^ 2 * (1 - (a : ℝ)))
        (σ * (lambda / σ * (1 - (a : ℝ)) - endValue a y)) / d)) := by
  have ha1 : (a : ℝ) < 1 := by exact_mod_cast ha.2
  have he : Tendsto (fun n => endValue a (x n)) atTop (𝓝 (endValue a y)) :=
    ((lipschitzWith_one_eval_right (E := ℝ) a.coe_nonneg).continuous.tendsto y).comp hx
  have hnum := hres (k := fun n => n - ⌊(a : ℝ) * n⌋₊)
    (z := fun n => (m n : ℤ) - round (endValue a (x n) * (σ * s n) + (m n : ℝ) * (a : ℝ)))
    (by linarith) (tendsto_remaining_div ha)
    (tendsto_residualEndpoint_scaled hσ s hs hmean hend ha1.le he)
  refine (hnum.div hden hd).congr' ?_
  filter_upwards [hs.eventually_ge_atTop 1] with n hn
  have hs0 : s n ≠ 0 := by linarith
  simp only [movingPrefixDensity, Pi.div_apply]
  rw [mul_div_mul_left _ _ hs0]

/-- **Endpoint-density-ratio convergence from the uniform LLT.** -/
theorem tendsto_movingPrefixDensity_of_LLT {ν : ℕ → PMF ℕ} {m : ℕ → ℕ} {σ lambda L : ℝ}
    (hσ : 0 < σ) (hLLT : UniformTriangularGaussianLLT ν σ)
    (hmean : Tendsto (fun n => stepMean (ν n)) atTop (𝓝 L))
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (ν n)) / Real.sqrt (n : ℝ))
      atTop (𝓝 lambda))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => movingPrefixDensity ν m (bulkNorm σ) n a (x n))
      atTop (𝓝 (gaussianPrefixDensity 1 (lambda / σ) a y)) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmean0 : Tendsto (fun n => stepMean (ν n) / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hmean.mul hinv
  have h := tendsto_movingPrefixDensity_of_scaledLLT (ν := ν) (m := m) (lambda := lambda)
    hσ (fun n => Real.sqrt n) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hmean0 hend (tendsto_fullEndpoint (m := m) hσ hLLT hend)
    (normalDensity_pos (by positivity) _).ne'
    (fun hc hk hz => tendsto_sqrt_mul_sumMeasureZ hσ hLLT hc hk hz) ha hx
  rw [show (fun n : ℕ => σ * Real.sqrt n) = bulkNorm σ from
    funext fun n => (bulkNorm_eq_mul_sqrt hσ n).symm]
    at h
  rw [normalDensity_mul_sq hσ, normalDensity_mul_sq hσ, div_div_div_cancel_right₀ hσ.ne'] at h
  simpa only [gaussianPrefixDensity, one_pow, one_mul] using h

/-- **Eventual uniform ratio bound from scaled local-limit ingredients.** A positive scaled
denominator limit and a uniform residual-atom bound give an eventual two-sided bound on
`movingPrefixDensity`. The ratio estimate holds for arbitrary `a : ℝ≥0`; it describes bridge
densities on strict prefixes `0 < a < 1`. -/
theorem exists_movingPrefixDensity_bound_of_scaledLLT {ν : ℕ → PMF ℕ} {m : ℕ → ℕ}
    (B s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 0 < s n) {d : ℝ} (hd : 0 < d)
    (hden : Tendsto (fun n => s n * (sumMeasureZ (ν n) n {(m n : ℤ)}).toReal)
      atTop (𝓝 d))
    {a : ℝ≥0}
    (hres : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z : ℤ,
      s n * (sumMeasureZ (ν n) (n - ⌊(a : ℝ) * n⌋₊) {z}).toReal ≤ M) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : D (a : ℝ) ℝ,
      0 ≤ movingPrefixDensity ν m B n a x ∧ movingPrefixDensity ν m B n a x ≤ C := by
  obtain ⟨M, hM⟩ := hres
  refine ⟨max M 0 / (d / 2), ?_⟩
  filter_upwards [hden.eventually (lt_mem_nhds (half_lt_self hd)), hs, hM]
    with n hdn hsn hMn x
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  simp only [movingPrefixDensity]
  rw [← mul_div_mul_left _ _ hsn.ne']
  exact div_le_div₀ (le_max_right M 0) ((hMn _).trans (le_max_left M 0))
    (half_pos hd) hdn.le

/-- **Eventual uniform ratio bound from the uniform LLT** on each fixed strict prefix. -/
theorem exists_movingPrefixDensity_bound_of_LLT {ν : ℕ → PMF ℕ} {m : ℕ → ℕ} {σ lambda : ℝ}
    (hσ : 0 < σ) (hLLT : UniformTriangularGaussianLLT ν σ)
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (ν n)) / Real.sqrt (n : ℝ))
      atTop (𝓝 lambda))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : D (a : ℝ) ℝ,
      0 ≤ movingPrefixDensity ν m (bulkNorm σ) n a x ∧
        movingPrefixDensity ν m (bulkNorm σ) n a x ≤ C := by
  have ha1 : (a : ℝ) < 1 := by exact_mod_cast ha.2
  have hδ : 0 < 1 - (a : ℝ) := by linarith
  set d := normalDensity (σ ^ 2 * 1) (σ * (lambda / σ)) with hd_def
  have hd : 0 < d := normalDensity_pos (by positivity) _
  have hden := tendsto_fullEndpoint (m := m) hσ hLLT hend
  refine exists_movingPrefixDensity_bound_of_scaledLLT (bulkNorm σ) (fun n => Real.sqrt n) ?_
    hd hden ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.sqrt_pos.mpr (by exact_mod_cast hn)
  · refine ⟨1 / Real.sqrt (2 * Real.pi * (σ ^ 2 * (1 - (a : ℝ)))) + 1, ?_⟩
    filter_upwards [hLLT hδ (by linarith [a.coe_nonneg] : 1 - (a : ℝ) ≤ 1) 1 one_pos,
      eventually_ge_atTop 1] with n hn hn1 z
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hkb := remaining_bounds ha1.le n
    have herr := hn (n - ⌊(a : ℝ) * n⌋₊) hkb.1 hkb.2 z
    have hv : σ ^ 2 * (1 - (a : ℝ)) ≤
        σ ^ 2 * ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) / n := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg σ)
      rw [le_div_iff₀ hnR]
      exact hkb.1
    have hφ := normalDensity_le
      (v := σ ^ 2 * ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) / n) (by positivity)
      (((z : ℝ) - ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) * stepMean (ν n)) / Real.sqrt n)
    have hmono : 1 / Real.sqrt (2 * Real.pi *
        (σ ^ 2 * ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) / n)) ≤
        1 / Real.sqrt (2 * Real.pi * (σ ^ 2 * (1 - (a : ℝ)))) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    unfold triangularLLTError at herr
    have habs := (abs_lt.mp herr).2
    linarith

end BGW.Probability.BridgeConvergence
