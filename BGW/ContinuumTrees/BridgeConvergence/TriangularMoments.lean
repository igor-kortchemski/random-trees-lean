/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularCLTAux
public import BGW.ContinuumTrees.BridgeConvergence.TriangularTightnessBase
public import BGW.Probability.BridgeConvergence.TiltedA2
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moments of exponentially tilted triangular rows

For a natural-valued law with an exponential-moment neighborhood and tilts tending to zero, the
first three moments of the tilted rows converge to those of the base law (dominated convergence for
series). The centered real rows therefore satisfy uniform second and third moment bounds and have
variances converging to the base variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Nat

namespace BGW.Probability.BridgeConvergence

/-- The law of `X - stepMean ν` for a natural-valued step `X` with law `ν`, as a real law.

`stepMean ν` is the totalized series `∑' k, k ν(k)`, which is `0` when this series is not
summable; `centeredRealLaw ν` is then the law of `X` itself, not a centered law. It is genuinely
mean-centered when `ν` has a finite first moment, in particular under the finite third moment
assumed by the results below. -/
noncomputable def centeredRealLaw (ν : PMF ℕ) : ProbabilityMeasure ℝ :=
  ⟨ν.toMeasure.map (fun k : ℕ => (k : ℝ) - stepMean ν), inferInstance⟩

private theorem integrable_pmf_nat (ν : PMF ℕ) (f : ℕ → ℝ)
    (h : Summable (fun k => (ν k).toReal * ‖f k‖)) : Integrable f ν.toMeasure := by
  have hi := integrable_sum_dirac (x := fun k : ℕ => k) (c := fun k => ν k)
    (fun k => PMF.apply_ne_top ν k) h
  rw [← Measure.sum_smul_dirac ν.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

private theorem summable_pmf_toReal (ν : PMF ℕ) : Summable (fun k => (ν k).toReal) :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private theorem tsum_pmf_toReal (ν : PMF ℕ) : ∑' k, (ν k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top ν k), PMF.tsum_coe,
    ENNReal.toReal_one]

private theorem natCast_pow_le (k j : ℕ) (hj : j ≤ 3) : (k : ℝ) ^ j ≤ 1 + (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num
    · simp [zero_pow hj0.ne']
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := pow_le_pow_right₀ hk1 hj
    linarith

private theorem summable_pow_of_summable_cube (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) (j : ℕ) (hj : j ≤ 3) :
    Summable (fun k : ℕ => (k : ℝ) ^ j * (ν k).toReal) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    _ ((summable_pmf_toReal ν).add h3)
  intro k
  have := natCast_pow_le k j hj
  have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- The mean series of a natural-valued law is nonnegative (also in the totalized case). -/
theorem stepMean_nonneg (ν : PMF ℕ) : 0 ≤ stepMean ν :=
  tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg

private theorem integral_centeredRealLaw (ν : PMF ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (h : Summable (fun k : ℕ => (ν k).toReal * ‖g ((k : ℝ) - stepMean ν)‖)) :
    ∫ x, g x ∂(centeredRealLaw ν : Measure ℝ) =
      ∑' k : ℕ, (ν k).toReal * g ((k : ℝ) - stepMean ν) := by
  change ∫ x, g x ∂(ν.toMeasure.map (fun k : ℕ => (k : ℝ) - stepMean ν)) = _
  rw [integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable,
    ν.integral_eq_tsum _ (integrable_pmf_nat ν _ h)]
  simp only [smul_eq_mul]

private theorem abs_sub_cube_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    |x - m| ^ 3 ≤ 4 * (x ^ 3 + m ^ 3) := by
  have h1 : |x - m| ≤ x + m := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : |x - m| ^ 3 ≤ (x + m) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  nlinarith [sq_nonneg (x - m), mul_nonneg (add_nonneg hx hm) (sq_nonneg (x - m))]

/-- Summability of the centered third absolute moment. -/
private theorem summable_centered_cube (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    Summable (fun k : ℕ => (ν k).toReal * ‖|(k : ℝ) - stepMean ν| ^ 3‖) := by
  have hm := stepMean_nonneg ν
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    _ ((h3.mul_left 4).add ((summable_pmf_toReal ν).mul_left (4 * stepMean ν ^ 3)))
  intro k
  have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
  have hb := abs_sub_cube_le (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

private theorem integral_centeredRealLaw_id (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    ∫ x, x ∂(centeredRealLaw ν : Measure ℝ) = 0 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pow_of_summable_cube ν h3 1 (by norm_num)
  simp only [pow_one] at h1
  rw [integral_centeredRealLaw ν (g := fun x => x) measurable_id']
  · have hexp : (fun k : ℕ => (ν k).toReal * ((k : ℝ) - stepMean ν)) =
        fun k : ℕ => (k : ℝ) * (ν k).toReal - stepMean ν * (ν k).toReal := by
      funext k; ring
    rw [hexp, Summable.tsum_sub h1 (h0.mul_left _), tsum_mul_left, tsum_pmf_toReal]
    simp only [stepMean]
    ring
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      _ (h1.add (h0.mul_left (stepMean ν)))
    intro k
    have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs]
    have hb : |(k : ℝ) - stepMean ν| ≤ k + stepMean ν := by
      rw [abs_le]; constructor <;> linarith [stepMean_nonneg ν, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith

private theorem integral_centeredRealLaw_sq (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    ∫ x, x ^ 2 ∂(centeredRealLaw ν : Measure ℝ) =
      ∑' k : ℕ, (k : ℝ) ^ 2 * (ν k).toReal - stepMean ν ^ 2 := by
  have h0 := summable_pmf_toReal ν
  have h1 := summable_pow_of_summable_cube ν h3 1 (by norm_num)
  have h2 := summable_pow_of_summable_cube ν h3 2 (by norm_num)
  simp only [pow_one] at h1
  set m := stepMean ν with hm
  rw [integral_centeredRealLaw ν (g := fun x => x ^ 2) (measurable_id'.pow_const 2)]
  · have hexp : (fun k : ℕ => (ν k).toReal * ((k : ℝ) - m) ^ 2) =
        fun k : ℕ => ((k : ℝ) ^ 2 * (ν k).toReal - 2 * m * ((k : ℝ) * (ν k).toReal)) +
          m ^ 2 * (ν k).toReal := by
      funext k; ring
    rw [hexp, Summable.tsum_add (h2.sub (h1.mul_left _)) (h0.mul_left _),
      Summable.tsum_sub h2 (h1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_pmf_toReal]
    rw [show (∑' k : ℕ, (k : ℝ) * (ν k).toReal) = m from rfl]
    ring
  · apply Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      _ (((h2.add (h1.mul_left (2 * m))).add (h0.mul_left (m ^ 2))))
    intro k
    have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm0 : 0 ≤ m := stepMean_nonneg ν
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hν (mul_nonneg hk hm0)]

private theorem integral_centeredRealLaw_abs_cube_le (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    ∫ x, |x| ^ 3 ∂(centeredRealLaw ν : Measure ℝ) ≤
      4 * (∑' k : ℕ, (k : ℝ) ^ 3 * (ν k).toReal + stepMean ν ^ 3) := by
  have h0 := summable_pmf_toReal ν
  have hm := stepMean_nonneg ν
  rw [integral_centeredRealLaw ν (continuous_abs.measurable.pow_const 3)
    (summable_centered_cube ν h3)]
  calc
    ∑' k : ℕ, (ν k).toReal * |(k : ℝ) - stepMean ν| ^ 3 ≤
        ∑' k : ℕ, (4 * ((k : ℝ) ^ 3 * (ν k).toReal) + 4 * stepMean ν ^ 3 * (ν k).toReal) := by
      apply Summable.tsum_le_tsum _ (by simpa [Real.norm_eq_abs] using summable_centered_cube ν h3)
        ((h3.mul_left 4).add (h0.mul_left _))
      intro k
      have hν : 0 ≤ (ν k).toReal := ENNReal.toReal_nonneg
      have hb := abs_sub_cube_le (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hm
      nlinarith
    _ = 4 * (∑' k : ℕ, (k : ℝ) ^ 3 * (ν k).toReal + stepMean ν ^ 3) := by
      rw [Summable.tsum_add (h3.mul_left 4) (h0.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_pmf_toReal]
      ring

private theorem memLp_centeredRealLaw (ν : PMF ℕ)
    (h3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν k).toReal)) :
    MemLp id 3 (centeredRealLaw ν : Measure ℝ) := by
  have hint : Integrable (fun x : ℝ => ‖id x‖ ^ ((3 : ℝ≥0∞).toReal))
      (centeredRealLaw ν : Measure ℝ) := by
    change Integrable _ (ν.toMeasure.map (fun k : ℕ => (k : ℝ) - stepMean ν))
    rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    apply integrable_pmf_nat
    simpa [Function.comp_def, Real.norm_eq_abs] using summable_centered_cube ν h3
  exact (integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)).1 hint

/-! ## Tilted moment series -/

/-- Exponentially weighted `j`-th moment series `∑' k, k ^ j e^{θ k} μ(k)` of `μ` at tilt `θ`.

This is a totalized `tsum`: it is `0` when the series is not summable. The results below use it
only at tilts where summability holds. -/
noncomputable def tiltMoment (μ : PMF ℕ) (j : ℕ) (θ : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ j * (Real.exp (θ * k) * (μ k).toReal)

private theorem tiltTerm_le {η θ : ℝ} (hη : 0 < η) (hθ : |θ| ≤ η / 2) (μ : PMF ℕ) (j k : ℕ) :
    (k : ℝ) ^ j * (Real.exp (θ * k) * (μ k).toReal) ≤
      (j ! * (2 / η) ^ j) * (Real.exp (η * k) * (μ k).toReal) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hμk : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
  have hpow : (k : ℝ) ^ j ≤ j ! * (2 / η) ^ j * Real.exp (η * k / 2) := by
    have h := Real.pow_div_factorial_le_exp (x := η * k / 2) (by positivity) j
    have hfac : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    rw [div_le_iff₀ hfac] at h
    calc
      (k : ℝ) ^ j = (2 / η) ^ j * (η * k / 2) ^ j := by
        rw [← mul_pow]; congr 1; field_simp
      _ ≤ (2 / η) ^ j * (Real.exp (η * k / 2) * j !) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = j ! * (2 / η) ^ j * Real.exp (η * k / 2) := by ring
  have hexp : Real.exp (θ * k) ≤ Real.exp (η * k / 2) := by
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp hθ).2
    nlinarith
  calc
    (k : ℝ) ^ j * (Real.exp (θ * k) * (μ k).toReal) ≤
        (j ! * (2 / η) ^ j * Real.exp (η * k / 2)) * (Real.exp (η * k / 2) * (μ k).toReal) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_right hexp hμk) (by positivity) (by positivity)
    _ = (j ! * (2 / η) ^ j) * (Real.exp (η * k / 2 + η * k / 2) * (μ k).toReal) := by
      rw [Real.exp_add]
      ring
    _ = (j ! * (2 / η) ^ j) * (Real.exp (η * k) * (μ k).toReal) := by
      rw [add_halves]

private theorem summable_tiltTerm {η θ : ℝ} (hη : 0 < η) (hθ : |θ| ≤ η / 2) (μ : PMF ℕ)
    (hμη : Summable (fun k : ℕ => Real.exp (η * k) * (μ k).toReal)) (j : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ j * (Real.exp (θ * k) * (μ k).toReal)) :=
  Summable.of_nonneg_of_le (fun k => by positivity) (tiltTerm_le hη hθ μ j)
    (hμη.mul_left _)

private theorem tendsto_tiltMoment {η : ℝ} (hη : 0 < η) (μ : PMF ℕ)
    (hμη : Summable (fun k : ℕ => Real.exp (η * k) * (μ k).toReal))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => tiltMoment μ j (θ n)) atTop
      (𝓝 (∑' k : ℕ, (k : ℝ) ^ j * (μ k).toReal)) := by
  have hsmall : ∀ᶠ n in atTop, |θ n| ≤ η / 2 := by
    have h := hθ.abs
    simp only [abs_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n (k : ℕ) => (k : ℝ) ^ j * (Real.exp (θ n * k) * (μ k).toReal))
    (g := fun k : ℕ => (k : ℝ) ^ j * (Real.exp (0 * k) * (μ k).toReal))
    (bound := fun k : ℕ => (j ! * (2 / η) ^ j) * (Real.exp (η * k) * (μ k).toReal))
    (hμη.mul_left _) (fun k => by
      apply Tendsto.const_mul
      apply Tendsto.mul_const
      exact (Real.continuous_exp.tendsto _).comp (hθ.mul_const _))
    (by
      filter_upwards [hsmall] with n hn k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact tiltTerm_le hη hn μ j k)
  simpa [tiltMoment] using hlim

/-- Values of the tilted law. -/
private theorem tiltedStepLaw_toReal (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (k : ℕ) :
    (tiltedStepLaw μ θ hθ k).toReal =
      Real.exp (θ * k) * (μ k).toReal / tiltMoment μ 0 θ := by
  have hw (i : ℕ) : ((exponentialWeights μ θ i : ℝ≥0) : ℝ) =
      Real.exp (θ * i) * (μ i).toReal := by
    simp only [exponentialWeights, WeightedBridge.tilt, one_mul, NNReal.coe_mul,
      stepWeights]
    rw [mul_comm θ, Real.exp_nat_mul]
    rfl
  have hsum : Summable (exponentialWeights μ θ) := by
    rw [← NNReal.summable_coe]
    exact hθ.congr fun i => (hw i).symm
  rw [tiltedStepLaw, WeightedBridge.normalizedStepLaw_apply, ENNReal.toReal_div,
    WeightedBridge.stepTotalMass, ← ENNReal.coe_tsum hsum, ENNReal.coe_toReal,
    ENNReal.coe_toReal, NNReal.coe_tsum, hw]
  simp only [tiltMoment, pow_zero, one_mul, hw]

private theorem tiltMoment_zero_pos (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) :
    0 < tiltMoment μ 0 θ := by
  obtain ⟨k, hk⟩ : ∃ k, μ k ≠ 0 := by
    by_contra h
    push Not at h
    have hone := μ.tsum_coe
    simp [h] at hone
  have hpos : 0 < Real.exp (θ * k) * (μ k).toReal :=
    mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hk (PMF.apply_ne_top μ k))
  simp only [tiltMoment, pow_zero, one_mul]
  exact hθ.tsum_pos (fun i => by positivity) k hpos

/-- Moment series of a tilted law in terms of the tilted moment series. -/
theorem tsum_pow_tiltedStepLaw (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (μ k).toReal)) (j : ℕ) :
    ∑' k : ℕ, (k : ℝ) ^ j * (tiltedStepLaw μ θ hθ k).toReal =
      tiltMoment μ j θ / tiltMoment μ 0 θ := by
  simp only [tiltedStepLaw_toReal, mul_div_assoc', tiltMoment]
  rw [tsum_div_const]

private theorem tiltMoment_zero_zero (μ : PMF ℕ) : tiltMoment μ 0 0 = 1 := by
  simp only [tiltMoment, pow_zero, one_mul, zero_mul, Real.exp_zero]
  exact tsum_pmf_toReal μ

/-- Moment convergence of the tilted rows: the `j`-th moment series converge to those of the
base law, and the third moment series are eventually finite. -/
private theorem tendsto_tsum_pow_movingStepLaw (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)) (j : ℕ) :
    Tendsto (fun n => ∑' k : ℕ, (k : ℝ) ^ j * (movingStepLaw μ θ hθsum n k).toReal) atTop
      (𝓝 (∑' k : ℕ, (k : ℝ) ^ j * (μ k).toReal)) := by
  obtain ⟨η, hη, hμ⟩ := hμexp
  have hμη := hμ η ⟨by linarith, le_rfl⟩
  have hnum := tendsto_tiltMoment hη μ hμη hθ j
  have hden := tendsto_tiltMoment hη μ hμη hθ 0
  have hden1 : (∑' k : ℕ, (k : ℝ) ^ 0 * (μ k).toReal) = 1 := by
    simpa using tsum_pmf_toReal μ
  rw [hden1] at hden
  have h := hnum.div hden one_ne_zero
  rw [div_one] at h
  refine h.congr fun n => ?_
  exact (tsum_pow_tiltedStepLaw μ (θ n) (hθsum n) j).symm

private theorem eventually_summable_cube_movingStepLaw (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)) :
    ∀ᶠ n in atTop,
      Summable (fun k : ℕ => (k : ℝ) ^ 3 * (movingStepLaw μ θ hθsum n k).toReal) := by
  obtain ⟨η, hη, hμ⟩ := hμexp
  have hμη := hμ η ⟨by linarith, le_rfl⟩
  have hsmall : ∀ᶠ n in atTop, |θ n| ≤ η / 2 := by
    have h := hθ.abs
    simp only [abs_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn
  have hs := (summable_tiltTerm hη hn μ hμη 3).div_const (tiltMoment μ 0 (θ n))
  refine hs.congr fun k => ?_
  change (k : ℝ) ^ 3 * (Real.exp (θ n * k) * (μ k).toReal) / tiltMoment μ 0 (θ n) =
    (k : ℝ) ^ 3 * (tiltedStepLaw μ (θ n) (hθsum n) k).toReal
  rw [tiltedStepLaw_toReal]
  ring

/-- **Moment convergence of the tilted rows.** Under an exponential-moment neighborhood of `μ` and
tilts `θ n → 0`, the means of the tilted laws converge to the mean of `μ`. -/
theorem tendsto_stepMean_movingStepLaw (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal)) :
    Tendsto (fun n => stepMean (movingStepLaw μ θ hθsum n)) atTop (𝓝 (stepMean μ)) := by
  simpa [stepMean] using tendsto_tsum_pow_movingStepLaw μ θ hμexp hθ hθsum 1

/-! ## The centered triangular rows -/

/-- The centered real rows of the tilted laws, after a finite modification, satisfy the hypotheses
of the triangular central limit theorem and of triangular tightness. -/
theorem exists_centered_tilted_rows (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ : ℝ} (hvar : stepVariance μ = σ ^ 2) :
    ∃ (ρ : ℕ → ProbabilityMeasure ℝ) (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧
      TriangularThirdMomentBound ρ M ∧ TriangularSecondMomentBound ρ C ∧
      Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 (σ ^ 2)) ∧
      ∀ᶠ n in atTop, ρ n = centeredRealLaw (movingStepLaw μ θ hθsum n) := by
  let ν := movingStepLaw μ θ hθsum
  have hmean := tendsto_stepMean_movingStepLaw μ θ hμexp hθ hθsum
  have h2 := tendsto_tsum_pow_movingStepLaw μ θ hμexp hθ hθsum 2
  have h3 := tendsto_tsum_pow_movingStepLaw μ θ hμexp hθ hθsum 3
  have hsum3 := eventually_summable_cube_movingStepLaw μ θ hμexp hθ hθsum
  let L3 : ℝ := 4 * (∑' k : ℕ, (k : ℝ) ^ 3 * (μ k).toReal + stepMean μ ^ 3)
  have hL3 : Tendsto (fun n => 4 * (∑' k : ℕ, (k : ℝ) ^ 3 * (ν n k).toReal +
      stepMean (ν n) ^ 3)) atTop (𝓝 L3) :=
    (h3.add (hmean.pow 3)).const_mul 4
  have hL2 : Tendsto (fun n => ∑' k : ℕ, (k : ℝ) ^ 2 * (ν n k).toReal - stepMean (ν n) ^ 2)
      atTop (𝓝 (σ ^ 2)) := by
    rw [← hvar]
    exact h2.sub (hmean.pow 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsum3.and ((hL3.eventually (gt_mem_nhds
    (lt_add_one L3))).and (hL2.eventually (gt_mem_nhds (lt_add_one (σ ^ 2))))))
  obtain ⟨η, hη, hμ⟩ := hμexp
  have hμ3 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal) := by
    have h := summable_tiltTerm hη (θ := 0) (by simp; positivity) μ
      (hμ η ⟨by linarith, le_rfl⟩) 3
    simpa using h
  let ν' : ℕ → PMF ℕ := fun n => if N ≤ n then ν n else μ
  have hν' (n : ℕ) : Summable (fun k : ℕ => (k : ℝ) ^ 3 * (ν' n k).toReal) ∧
      4 * (∑' k : ℕ, (k : ℝ) ^ 3 * (ν' n k).toReal + stepMean (ν' n) ^ 3) ≤ L3 + 1 ∧
      ∑' k : ℕ, (k : ℝ) ^ 2 * (ν' n k).toReal - stepMean (ν' n) ^ 2 ≤ σ ^ 2 + 1 := by
    by_cases hn : N ≤ n
    · simp only [ν', hn, ↓reduceIte]
      obtain ⟨ha, hb, hc⟩ := hN n hn
      exact ⟨ha, hb.le, hc.le⟩
    · simp only [ν', hn, ↓reduceIte]
      refine ⟨hμ3, by linarith, ?_⟩
      have h := hvar
      unfold stepVariance stepSecondMoment at h
      linarith
  have hL3nonneg : 0 ≤ L3 := by
    have h1 : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 3 * (μ k).toReal :=
      tsum_nonneg fun k => mul_nonneg (by positivity) ENNReal.toReal_nonneg
    have h2 := stepMean_nonneg μ
    positivity
  refine ⟨fun n => centeredRealLaw (ν' n), L3 + 1, σ ^ 2 + 1, by linarith, by positivity,
    fun n => ⟨memLp_centeredRealLaw _ (hν' n).1, integral_centeredRealLaw_id _ (hν' n).1,
      (integral_centeredRealLaw_abs_cube_le _ (hν' n).1).trans (hν' n).2.1⟩,
    fun n => ⟨(memLp_centeredRealLaw _ (hν' n).1).mono_exponent (by norm_num),
      integral_centeredRealLaw_id _ (hν' n).1,
      (integral_centeredRealLaw_sq _ (hν' n).1).trans_le (hν' n).2.2⟩, ?_, ?_⟩
  · apply hL2.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [ν', hn, ↓reduceIte]
    exact (integral_centeredRealLaw_sq _ (hN n hn).1).symm
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp only [ν', hn, ↓reduceIte]
    rfl

end BGW.Probability.BridgeConvergence
