/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.OneStep
public import BGW.StableTrees.IndexOne.Kernel
public import BGW.StableTrees.Attraction.TransformConvergence
public import BGW.Probability.LaplaceContinuity
public import BGW.Probability.RandomWalk.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The index-one limit of the normalized integer walk

Proves the product representation and probability-mass property of the integer walk, convergence
of its normalized Laplace transforms, and weak convergence after the deterministic shift by
`1 - eulerMascheroniConstant`. The proof combines the one-step exponent asymptotic with
a logarithmic square-error estimate and Laplace continuity.

Adapted from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), module
`SubcriticalCauchy/LateProofs/StableLimit.lean`, with `truncatedIncrementMean_tendsto` from
`SubcriticalCauchy/Centering.lean` and the generic product-sum induction from BGW's
`Scalar/WalkVector.lean`. The offspring law on `ℕ` is replaced by a step law `ν` on `ℤ`, its
increment by `(z : ℝ)`, and its centering by `truncCentering`; `IsCauchyOneLaw` is renamed
`IsStableOneLaw`. The bundled law `normalizedIncrementLaw` is the private `normalizedWalkLaw`.
The private source helpers remain private, except that the generic logarithmic estimate and the
new walk probability instance are public. `map_sum_pi_eq_intWalk` is a new generic public bridge.
In place of the source's `OneStepLaplaceLimit` and its scaling lemmas, the proof uses
`IsIndexOneStepLaw.tendsto_oneStep_laplace_exponent`,
`IsIndexOneStepLaw.tendsto_scale_atTop` and `tendsto_nat_div_scale_sq`. The exact walk transform
uses BGW's public `centeredScaledWalk_laplace` instead of reproducing the source's product
calculation. The two final theorems use the `intWalk` encoding directly.

The generic probability instance and product-walk bridge now live in
`BGW.Probability.RandomWalk.Basic`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction.TransformConvergence

noncomputable section

/-- If `uₙ → 0` and `n uₙ² → 0`, then `n (log (1 + uₙ) - uₙ) → 0`. -/
theorem tendsto_nat_mul_log_sub_of_tendsto_zero {u : ℕ → ℝ} (hu0 : Tendsto u atTop (𝓝 0))
    (hsq : Tendsto (fun n : ℕ => (n : ℝ) * u n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.log (1 + u n) - u n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (show Tendsto (fun n : ℕ => 2 * ((n : ℝ) * u n ^ 2)) atTop (𝓝 0) by
      simpa using hsq.const_mul 2)
  have hu0norm : Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by simpa using hu0.norm
  filter_upwards [hu0norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_gt_atTop (0 : ℕ)] with n hun hn
  have hu : ‖u n‖ < 1 := by
    rw [Real.norm_eq_abs] at hun ⊢
    linarith
  have hpos : 0 < 1 + u n := by
    rw [Real.norm_eq_abs] at hun
    linarith [neg_abs_le (u n)]
  have hbound := Complex.norm_log_one_add_sub_self_le
    (z := (u n : ℂ)) (by simpa using hu)
  have heq : Complex.log (1 + (u n : ℂ)) =
      ((Real.log (1 + u n) : ℝ) : ℂ) := by
    rw [show 1 + (u n : ℂ) = ((1 + u n : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log hpos.le]
  rw [heq] at hbound
  have hbound' : ‖Real.log (1 + u n) - u n‖ ≤ 2 * ‖u n‖ ^ 2 := by
    have hcomm : (1 - ‖(u n : ℂ)‖)⁻¹ / 2 ≤ 1 := by
      have hnorm : ‖(u n : ℂ)‖ < 1 / 2 := by simpa using hun
      have hpos' : 0 < 1 - ‖(u n : ℂ)‖ := by linarith
      have hi : (1 - ‖(u n : ℂ)‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hpos' two_pos]
        linarith
      linarith
    calc
      ‖Real.log (1 + u n) - u n‖ ≤
        ‖(u n : ℂ)‖ ^ 2 * (1 - ‖(u n : ℂ)‖)⁻¹ / 2 := by
        exact_mod_cast hbound
      _ = ‖u n‖ ^ 2 * ((1 - ‖(u n : ℂ)‖)⁻¹ / 2) := by simp [mul_div_assoc]
      _ ≤ ‖u n‖ ^ 2 * 1 := by
        exact mul_le_mul_of_nonneg_left hcomm (sq_nonneg _)
      _ ≤ 2 * ‖u n‖ ^ 2 := by nlinarith [sq_nonneg ‖u n‖]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc
    (n : ℝ) * ‖Real.log (1 + u n) - u n‖ ≤ (n : ℝ) * (2 * ‖u n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbound' (Nat.cast_nonneg n)
    _ = 2 * ((n : ℝ) * u n ^ 2) := by simp [Real.norm_eq_abs, sq_abs]; ring

private theorem ae_step_lower_bound {ν : Measure ℤ} (hstep : ν {z : ℤ | z < -1} = 0) :
    ∀ᵐ z : ℤ ∂ν, (-1 : ℝ) ≤ (z : ℝ) := by
  rw [ae_iff]
  have hset : {z : ℤ | ¬ (-1 : ℝ) ≤ (z : ℝ)} = {z : ℤ | z < -1} := by
    ext z
    norm_cast
    simp
  rw [hset]
  exact hstep

private theorem integrable_exp_neg_mul_step {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hstep : ν {z : ℤ | z < -1} = 0) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : ℤ => Real.exp (-r * (z : ℝ))) ν := by
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound (by fun_prop) (Real.exp r)
  filter_upwards [ae_step_lower_bound hstep] with z hz
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hr.le (show 0 ≤ (z : ℝ) + 1 by linarith)]

private theorem oneStepKernel_eq_laplace_sub_add_centering {ν : Measure ℤ}
    [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    stepLaplace ν (s / a) - 1 + (s / a) * truncMean ν a =
      ∫ z, (Real.exp (-(s / a) * (z : ℝ)) - 1 +
        (s / a) * (if |(z : ℝ)| ≤ a then (z : ℝ) else 0)) ∂ν := by
  have hexp := integrable_exp_neg_mul_step hν.skipFree (div_pos hs ha)
  have htr := integrable_truncated_step ν hν a
  have hsub : (∫ z, (Real.exp (-(s / a) * (z : ℝ)) - 1) ∂ν) =
      stepLaplace ν (s / a) - 1 := by
    rw [integral_sub hexp (integrable_const 1)]
    simp [stepLaplace]
  have hmul : (∫ z, (s / a) *
      (if |(z : ℝ)| ≤ a then (z : ℝ) else 0) ∂ν) =
      (s / a) * truncMean ν a := by
    rw [integral_const_mul, truncMean]
  rw [← hsub, ← hmul]
  exact (integral_add (hexp.sub (integrable_const 1)) (htr.const_mul (s / a))).symm

private theorem normalizedWalk_laplace {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (a : ℕ → ℝ) (n : ℕ) (s : ℝ)
    (ha : 0 < a n) (hs : 0 ≤ s) :
    (∫ x, Real.exp (-s * x) ∂((intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n))) =
      stepLaplace ν (s / a n) ^ n * Real.exp (s * truncCentering ν a n / a n) := by
  simpa only [centeredScaledWalk_eq_map, truncCentering, mul_assoc] using
    centeredScaledWalk_laplace ν hν.skipFree (truncMean ν (a n)) (a n) s n ha hs

private theorem normalizedWalk_laplace_exp {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ} {s : ℝ}
    (hat : Tendsto a atTop atTop) (hs : 0 < s) :
    ∀ᶠ n in atTop,
      (∫ x, Real.exp (-s * x) ∂((intWalk ν n).map
          (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n))) =
        Real.exp ((n : ℝ) * Real.log (stepLaplace ν (s / a n)) +
          (n : ℝ) * ((s / a n) * truncMean ν (a n))) := by
  filter_upwards [hat.eventually_gt_atTop 0] with n han
  let L := stepLaplace ν (s / a n)
  have hLpos : 0 < L := integral_exp_pos
    (integrable_exp_neg_mul_step hν.skipFree (div_pos hs han))
  rw [normalizedWalk_laplace hν a n s han hs.le]
  change L ^ n * Real.exp (s * truncCentering ν a n / a n) = _
  calc
    L ^ n * Real.exp (s * truncCentering ν a n / a n) =
        Real.exp ((n : ℝ) * Real.log L) * Real.exp (s * truncCentering ν a n / a n) := by
      congr 1
      rw [← Real.exp_log (pow_pos hLpos n), Real.log_pow]
    _ = Real.exp ((n : ℝ) * Real.log L +
        (n : ℝ) * ((s / a n) * truncMean ν (a n))) := by
      rw [← Real.exp_add]
      congr 1
      unfold truncCentering
      ring

private theorem truncMean_tendsto {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => truncMean ν (a n)) atTop (𝓝 (∫ z, (z : ℝ) ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun z : ℤ => ‖(z : ℝ)‖)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable) hν.integrable.norm
  · intro n
    exact Eventually.of_forall (fun z => by split_ifs <;> simp)
  · exact Eventually.of_forall (fun z => by
      apply tendsto_const_nhds.congr'
      filter_upwards [ha.eventually_ge_atTop |(z : ℝ)|] with n hn
      simp [hn])

/-- Laplace transforms of the normalized integer walks converge to the shifted stable exponent. -/
theorem IsIndexOneStepLaw.tendsto_laplace_normalizedWalk {ν : Measure ℤ}
    [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-s * x) ∂((intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n)))
      atTop (𝓝 (Real.exp (s * Real.log s + (Real.eulerMascheroniConstant - 1) * s))) := by
  let L : ℕ → ℝ := fun n => stepLaplace ν (s / a n)
  let u : ℕ → ℝ := fun n => L n - 1
  let B : ℕ → ℝ := fun n => (s / a n) * truncMean ν (a n)
  let H : ℕ → ℝ := fun n => (n : ℝ) * (u n + B n)
  have hat : Tendsto a atTop atTop := hν.tendsto_scale_atTop ha
  have hH : Tendsto H atTop (𝓝 (stableKernelIntegral s)) := by
    apply (hν.tendsto_oneStep_laplace_exponent ha hs).congr'
    filter_upwards [hat.eventually_gt_atTop 0] with n han
    dsimp only [H, u, B, L]
    rw [oneStepKernel_eq_laplace_sub_add_centering hν han hs]
  have hT := truncMean_tendsto hν hat
  have hB : Tendsto B atTop (𝓝 0) := by
    have hraw := ((tendsto_const_nhds (x := s)).mul hat.inv_tendsto_atTop).mul hT
    have hraw0 : Tendsto (fun n : ℕ =>
        (s * (a n)⁻¹) * truncMean ν (a n)) atTop (𝓝 0) := by
      simpa using hraw
    apply hraw0.congr'
    filter_upwards [] with n
    dsimp only [B]
    ring
  have hHd : Tendsto (fun n : ℕ => H n / (n : ℝ)) atTop (𝓝 0) := by
    simpa using hH.div_atTop tendsto_natCast_atTop_atTop
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n : ℕ => H n / (n : ℝ) - B n) atTop (𝓝 0) := by
      simpa using hHd.sub hB
    apply hdiff.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [H]
    field_simp [hn0]
    ring
  have hBsq : Tendsto (fun n : ℕ => (n : ℝ) * B n ^ 2) atTop (𝓝 0) := by
    have hprod := (hν.tendsto_nat_div_scale_sq ha).mul ((hT.const_mul s).pow 2)
    have hprod0 : Tendsto (fun n : ℕ => ((n : ℝ) / (a n) ^ 2) *
        (s * truncMean ν (a n)) ^ 2) atTop (𝓝 0) := by
      simpa using hprod
    apply hprod0.congr'
    filter_upwards [hat.eventually_gt_atTop 0] with n han
    dsimp only [B]
    field_simp [han.ne']
  have husq : Tendsto (fun n : ℕ => (n : ℝ) * u n ^ 2) atTop (𝓝 0) := by
    have hH2 : Tendsto (fun n : ℕ => H n ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hH.pow 2).div_atTop tendsto_natCast_atTop_atTop
    have hHB : Tendsto (fun n : ℕ => 2 * (H n * B n)) atTop (𝓝 0) := by
      simpa using (hH.mul hB).const_mul 2
    have hzero : Tendsto (fun n : ℕ =>
        H n ^ 2 / (n : ℝ) - 2 * (H n * B n) + (n : ℝ) * B n ^ 2)
        atTop (𝓝 0) := by
      simpa using (hH2.sub hHB).add hBsq
    apply hzero.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [H]
    field_simp [hn0]
    ring
  have hlog := tendsto_nat_mul_log_sub_of_tendsto_zero hu0 husq
  have hexponent : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (L n) +
      (n : ℝ) * B n) atTop (𝓝 (stableKernelIntegral s)) := by
    have hadd : Tendsto (fun n : ℕ =>
        (n : ℝ) * (Real.log (1 + u n) - u n) + H n)
        atTop (𝓝 (0 + stableKernelIntegral s)) := hlog.add hH
    have hadd0 : Tendsto (fun n : ℕ =>
        (n : ℝ) * (Real.log (1 + u n) - u n) + H n)
        atTop (𝓝 (stableKernelIntegral s)) := by simpa using hadd
    apply hadd0.congr'
    filter_upwards [] with n
    have hLu : 1 + u n = L n := by dsimp only [u]; ring
    rw [hLu]
    dsimp only [H]
    ring
  rw [← stableKernelIntegral_eq hs]
  apply (hexponent.rexp).congr'
  filter_upwards [normalizedWalk_laplace_exp hν hat hs] with n hn
  exact hn.symm

private noncomputable def normalizedWalkLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(intWalk ν n).map (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n), inferInstance⟩

/-- The bounded-continuous-function form of the index-one stable limit. -/
theorem IsIndexOneStepLaw.tendsto_integral_normalizedWalk {ν : Measure ℤ}
    [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {ρ : Measure ℝ} (hρ : IsStableOneLaw ρ) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂((intWalk ν n).map
        (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n)))
      atTop (𝓝 (∫ y, f (y + (1 - Real.eulerMascheroniConstant)) ∂ρ)) := by
  let c : ℝ := 1 - Real.eulerMascheroniConstant
  let Λ : ℝ → ℝ := fun s => s * Real.log s + (Real.eulerMascheroniConstant - 1) * s
  let σ : Measure ℝ := ρ.map (fun x => x + c)
  let stableLimitStableProbability : IsProbabilityMeasure ρ := hρ.1
  let stableLimitShiftedProbability : IsProbabilityMeasure σ := by
    dsimp only [σ]
    infer_instance
  have hΛ0 : Λ 0 = 0 := by simp [Λ]
  have hΛcont : ContinuousWithinAt (fun s => Real.exp (Λ s)) (Set.Ioi 0) 0 := by
    have hc : Continuous Λ := by
      exact Real.continuous_mul_log.add (continuous_const.mul continuous_id)
    exact hc.rexp.continuousWithinAt
  have hmapρ : AEMeasurable (fun x : ℝ => x + c) ρ := by fun_prop
  have hint : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (-s * x)) σ := by
    intro t ht
    apply (integrable_map_measure (by fun_prop) hmapρ).2
    have hbase := (hρ.2 t ht).1.const_mul (Real.exp (-t * c))
    apply hbase.congr
    filter_upwards [] with x
    rw [← Real.exp_add]
    congr 1
    ring
  have hσL : ∀ s : ℝ, 0 < s → ∫ x, Real.exp (-s * x) ∂σ = Real.exp (Λ s) := by
    intro t ht
    rw [show (∫ x, Real.exp (-t * x) ∂σ) =
        ∫ x, Real.exp (-t * (x + c)) ∂ρ by
      exact integral_map hmapρ (by fun_prop)]
    calc
      (∫ x, Real.exp (-t * (x + c)) ∂ρ) =
          Real.exp (-t * c) * ∫ x, Real.exp (-t * x) ∂ρ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (-t * c) * Real.exp (t * Real.log t) := by
        have hbase : (∫ x, Real.exp (-t * x) ∂ρ) = Real.exp (t * Real.log t) := by
          simpa only [neg_mul] using (hρ.2 t ht).2
        rw [hbase]
      _ = Real.exp (Λ t) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [Λ, c]
        ring
  have hweak : Tendsto (normalizedWalkLaw ν a) atTop
      (𝓝 (⟨σ, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    apply BGW.Probability.tendsto_of_exponential_laplace_limit_of_laplace_eq Λ hΛ0 hΛcont
      (normalizedWalkLaw ν a) (fun t ht => ?_) hint hσL
    exact hν.tendsto_laplace_normalizedWalk ha ht
  have hnormInt (n : ℕ) :
      (∫ x, f x ∂((intWalk ν n).map
          (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n))) =
        ∫ y, f y ∂(normalizedWalkLaw ν a n : Measure ℝ) := by
    rfl
  have hfweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak f
  have hmain : Tendsto (fun n : ℕ => ∫ x, f x ∂((intWalk ν n).map
      (fun z : ℤ => ((z : ℝ) - truncCentering ν a n) / a n))) atTop
      (𝓝 (∫ y, f y ∂σ)) := by
    apply hfweak.congr'
    filter_upwards [] with n
    exact (hnormInt n).symm
  rw [show (∫ y, f y ∂σ) = ∫ y, f (y + c) ∂ρ by
    exact integral_map hmapρ (by fun_prop)] at hmain
  exact hmain

end
end BGW.StableTrees.IndexOne
