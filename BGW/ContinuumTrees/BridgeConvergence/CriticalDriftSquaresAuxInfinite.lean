/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxMoments
import all BGW.StableTrees.Attraction.GaussianBranchIntegratedTail
import BGW.StableTrees.Attraction.CanonicalAttraction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Variance

/-!
# Truncation estimates for infinite variance

The truncated second moment supplies both the discarded-step tail and the
centered block variance. The original squared step is never assumed integrable.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquares

open BGW.Probability.RandomWalk
open BGW.StableTrees
open BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.GaussianBranch
open BGW.Analysis.RegularVariation

private noncomputable def truncSquare (x : ℝ) (j : ℕ) : ℝ :=
  {j : ℕ | (j : ℝ) ≤ x}.indicator (fun j => (j : ℝ) ^ 2) j

private noncomputable abbrev largeProduct (ν : PMF ℕ) (k : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi fun _ : Fin k => ν.toMeasure

private noncomputable def largeBlockSum {k : ℕ} (f : ℕ → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ i, f (u i)

private theorem truncSquare_nat (μ : PMF ℕ) (x : ℝ) :
    (∫ j, truncSquare x j ∂μ.toMeasure) =
      truncSecondMoment (stepIntegerMeasure μ) x := by
  rw [truncSecondMoment, stepIntegerMeasure,
    setIntegral_map MeasurableSet.of_discrete (by fun_prop) (by fun_prop)]
  calc
    _ = ∫ j in {j : ℕ | (j : ℝ) ≤ x}, (j : ℝ) ^ 2 ∂μ.toMeasure := by
      simp only [truncSquare, integral_indicator MeasurableSet.of_discrete]
    _ = _ := by
      congr 1
      ext j
      simp [abs_of_nonneg]

private theorem truncSquare_memLp (μ : PMF ℕ) {x : ℝ} :
    MemLp (truncSquare x) 2 μ.toMeasure := by
  apply memLp_of_bounded (a := 0) (b := x ^ 2) _
    (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards with j
  constructor
  · simp [truncSquare, Set.indicator]
    positivity
  · by_cases hj : (j : ℝ) ≤ x
    · simp only [truncSquare, Set.indicator, Set.mem_ofPred_eq, hj, ite_true]
      nlinarith [sq_nonneg (x - (j : ℝ)), sq_nonneg (x + (j : ℝ))]
    · simp only [truncSquare, Set.indicator, Set.mem_ofPred_eq, hj, ite_false]
      positivity

private theorem integral_truncSquare_sq_le (μ : PMF ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ j, (truncSquare x j) ^ 2 ∂μ.toMeasure) ≤
      x ^ 2 * truncSecondMoment (stepIntegerMeasure μ) x := by
  have hf := truncSquare_memLp μ (x := x)
  calc
    (∫ j, (truncSquare x j) ^ 2 ∂μ.toMeasure) ≤
        ∫ j, x ^ 2 * truncSquare x j ∂μ.toMeasure := by
      apply integral_mono hf.integrable_sq ((hf.integrable (by norm_num)).const_mul (x ^ 2))
      intro j
      by_cases hj : (j : ℝ) ≤ x
      · simp only [truncSquare, Set.indicator, Set.mem_ofPred_eq, hj, ite_true]
        have hsquare : (j : ℝ) ^ 2 ≤ x ^ 2 :=
          (sq_le_sq₀ (Nat.cast_nonneg j) hx).2 hj
        nlinarith [mul_le_mul_of_nonneg_right hsquare (sq_nonneg (j : ℝ))]
      · simp only [truncSquare, Set.indicator, Set.mem_ofPred_eq, hj, ite_false]
        norm_num
    _ = x ^ 2 * truncSecondMoment (stepIntegerMeasure μ) x := by
      rw [integral_const_mul, truncSquare_nat]

private theorem meanAbove_nat (μ : PMF ℕ) (x : ℝ) :
    meanAbove (stepIntegerMeasure μ) x =
      ∫ j in {j : ℕ | x < (j : ℝ)}, (j : ℝ) ∂μ.toMeasure := by
  rw [meanAbove, stepIntegerMeasure,
    setIntegral_map MeasurableSet.of_discrete (by fun_prop) (by fun_prop)]
  rfl

private theorem mul_tail_le_meanAbove (μ : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ))
    {x : ℝ} :
    x * μ.toMeasure.real {j : ℕ | x < (j : ℝ)} ≤ meanAbove (stepIntegerMeasure μ) x := by
  rw [meanAbove_nat]
  have hnat := (integrable_nat_of_integer hint).restrict (s := {j : ℕ | x < (j : ℝ)})
  calc
    x * μ.toMeasure.real {j : ℕ | x < (j : ℝ)} =
        ∫ _j in {j : ℕ | x < (j : ℝ)}, x ∂μ.toMeasure := by
      simp [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ j in {j : ℕ | x < (j : ℝ)}, (j : ℝ) ∂μ.toMeasure := by
      apply setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top _ _)) hnat
      filter_upwards [ae_restrict_mem MeasurableSet.of_discrete] with j hj
      exact hj.le

private theorem discarded_real_le (μ : PMF ℕ) (x : ℝ) (k : ℕ) :
    (largeProduct μ k).real {u | ∃ i, x < (u i : ℝ)} ≤
      (k : ℝ) * μ.toMeasure.real {j : ℕ | x < (j : ℝ)} := by
  have heq : {u : Fin k → ℕ | ∃ i, x < (u i : ℝ)} =
      ⋃ i : Fin k, {u : Fin k → ℕ | x < (u i : ℝ)} := by ext u; simp
  rw [heq]
  calc
    _ ≤ ∑ i : Fin k, (largeProduct μ k).real {u : Fin k → ℕ | x < (u i : ℝ)} :=
      measureReal_iUnion_fintype_le _
    _ = ∑ _i : Fin k, μ.toMeasure.real {j : ℕ | x < (j : ℝ)} := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := (measurePreserving_eval (fun _ : Fin k => μ.toMeasure) i).measure_preimage
        (s := {j : ℕ | x < (j : ℝ)}) MeasurableSet.of_discrete.nullMeasurableSet
      exact congrArg ENNReal.toReal hi
    _ = _ := by simp

private theorem largeBlockSum_tail (ν : PMF ℕ) (f : ℕ → ℝ)
    (hf : MemLp f 2 ν.toMeasure) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    largeProduct ν k {u | ε < |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ≤
      ENNReal.ofReal ((k : ℝ) * (∫ j, (f j) ^ 2 ∂ν.toMeasure) / ε ^ 2) := by
  have hcoord (i : Fin k) :
      MemLp (fun u : Fin k → ℕ => f (u i)) 2 (largeProduct ν k) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hs : MemLp (largeBlockSum (k := k) f) 2 (largeProduct ν k) :=
    memLp_finsetSum _ (fun _ _ => hcoord _)
  have hmean : (∫ u, largeBlockSum f u ∂largeProduct ν k) =
      k * (∫ j, f j ∂ν.toMeasure) := by
    unfold largeBlockSum
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hi (i : Fin k) : (∫ u, f (u i) ∂largeProduct ν k) = ∫ j, f j ∂ν.toMeasure :=
      calc
        _ = ∫ j, f j ∂((largeProduct ν k).map (fun u => u i)) :=
          (integral_map (measurable_of_countable (fun u : Fin k → ℕ => u i)).aemeasurable
            (measurable_of_countable f).aestronglyMeasurable).symm
        _ = _ := by rw [(measurePreserving_eval (fun _ : Fin k => ν.toMeasure) i).map_eq]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : variance (largeBlockSum (k := k) f) (largeProduct ν k) ≤
      k * (∫ j, (f j) ^ 2 ∂ν.toMeasure) := by
    rw [show largeBlockSum (k := k) f = ∑ i : Fin k, fun u : Fin k → ℕ => f (u i) by
      funext u
      simp [largeBlockSum, Finset.sum_apply]]
    rw [variance_sum_pi (X := fun _ : Fin k => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (variance_le_expectation_sq hf.aestronglyMeasurable) (Nat.cast_nonneg _)
  have hC := meas_ge_le_variance_div_sq hs hε
  rw [hmean] at hC
  have hsub : {u : Fin k → ℕ | ε < |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ⊆
      {u : Fin k → ℕ | ε ≤ |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} := by
    intro u hu
    change ε < _ at hu
    change ε ≤ _
    exact hu.le
  exact (measure_mono hsub).trans
    (hC.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))

private theorem centered_truncated_real_le (μ : PMF ℕ) {x : ℝ}
    (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (largeProduct μ k).real {u | a < |largeBlockSum (truncSquare x) u -
      k * (∫ j, truncSquare x j ∂μ.toMeasure)|} ≤
      (k : ℝ) * (∫ j, (truncSquare x j) ^ 2 ∂μ.toMeasure) / a ^ 2 := by
  have h := largeBlockSum_tail μ (truncSquare x) (truncSquare_memLp μ) k ha
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤
    (k : ℝ) * (∫ j, (truncSquare x j) ^ 2 ∂μ.toMeasure) / a ^ 2)] at hreal
  exact hreal

private theorem scaled_truncMoment (μ : PMF ℕ)
    (hK : SlowlyVarying (truncSecondMoment (stepIntegerMeasure μ)))
    (hKinf : Tendsto (truncSecondMoment (stepIntegerMeasure μ)) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepIntegerMeasure μ)
      (δ * norming (stepIntegerMeasure μ) 2 n) /
      (norming (stepIntegerMeasure μ) 2 n) ^ 2) atTop (𝓝 2) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  have h := (CanonicalAttraction.gaussian_norming_moment_limit hK hKinf
    (lam := 1 / δ) (by positivity)).const_mul (δ ^ 2)
  have he : ∀ᶠ n in atTop, 0 < norming (stepIntegerMeasure μ) 2 n := by
    exact (CanonicalAttraction.gaussian_norming_tendsto_atTop hK hKinf).eventually_gt_atTop 0
  rw [show δ ^ 2 * (2 * (1 / δ) ^ 2) = 2 by field_simp [hδ.ne']] at h
  apply h.congr'
  filter_upwards [he] with n hn
  rw [show norming (stepIntegerMeasure μ) 2 n / (1 / δ) =
    δ * norming (stepIntegerMeasure μ) 2 n by field_simp [hδ.ne']]
  field_simp [hδ.ne', hn.ne']

private theorem infinite_block_tail (μ : PMF ℕ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ))
    (hK : SlowlyVarying (truncSecondMoment (stepIntegerMeasure μ)))
    (hKinf : Tendsto (truncSecondMoment (stepIntegerMeasure μ)) atTop atTop)
    {k : ℕ → ℕ} {c : ℝ}
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (Measure.pi fun _ : Fin (k n) => μ.toMeasure).real
        {u | ε < dist ((∑ i, (u i : ℝ) ^ 2) /
          (norming (stepIntegerMeasure μ) 2 n) ^ 2) (c * 2)}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure μ) := by
    unfold stepIntegerMeasure
    infer_instance
  let r := norming (stepIntegerMeasure μ) 2
  have hr : Tendsto r atTop atTop := CanonicalAttraction.gaussian_norming_tendsto_atTop hK hKinf
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  have hzero : Tendsto (fun d : ℝ => c * 2 * d ^ 2 / (ε / 2) ^ 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun d : ℝ => c * 2 * d ^ 2 / (ε / 2) ^ 2) := by fun_prop
    have h := hcont.tendsto 0
    norm_num at h
    exact h
  have hzero' : Tendsto (fun d : ℝ => c * 2 * d ^ 2 / (ε / 2) ^ 2)
      (𝓝[>] 0) (𝓝 0) := hzero.mono_left nhdsWithin_le_nhds
  have hsmall := hzero'.eventually (gt_mem_nhds (half_pos hη))
  obtain ⟨δ, hδsmall, hδ⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hx : Tendsto (fun n => δ * r n) atTop atTop := hr.const_mul_atTop hδ
  have hxpos : ∀ᶠ n in atTop, 0 < δ * r n := hx.eventually_gt_atTop 0
  have hH := scaled_truncMoment μ hK hKinf hδ
  have hmean : Tendsto (fun n => (k n : ℝ) *
      (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure) / r n ^ 2) atTop (𝓝 (c * 2)) := by
    have hprod := hk.mul hH
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [← truncSquare_nat]
    field_simp
    ring
  have hO := (meanAbove_isLittleO hint hK hKinf).comp hx
  have hG : Tendsto (fun n => (k n : ℝ) / (δ * r n) *
      meanAbove (stepIntegerMeasure μ) (δ * r n)) atTop (𝓝 0) := by
    have hprod := ((hk.mul hH).mul hO).const_mul (1 / δ ^ 2)
    rw [show 1 / δ ^ 2 * (c * 2 * 0) = 0 by ring] at hprod
    apply hprod.congr'
    filter_upwards [hrpos, eventually_ge_atTop 1,
      (hKinf.comp hx).eventually_gt_atTop 0] with n hn hn1 hKn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_def, r]
    field_simp [hδ.ne', hn.ne', hKn.ne', hn0]
    have hcancel : (k n : ℝ) * truncSecondMoment (stepIntegerMeasure μ) (δ * r n) *
        meanAbove (stepIntegerMeasure μ) (δ * r n) =
        (k n : ℝ) * meanAbove (stepIntegerMeasure μ) (δ * r n) *
          truncSecondMoment (stepIntegerMeasure μ) (δ * r n) := by ring
    rw [hcancel]
    apply (div_eq_div_iff (mul_ne_zero hn.ne' hKn.ne') hn.ne').2
    simp only [Function.comp_def, r]
    ring
  have hD : Tendsto (fun n => (largeProduct μ (k n)).real
      {u | ∃ i, δ * r n < (u i : ℝ)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
      (Eventually.of_forall fun _ => measureReal_nonneg)
    filter_upwards [hrpos, hxpos] with n hnr hnx
    apply (discarded_real_le μ (δ * r n) (k n)).trans
    have htail := mul_tail_le_meanAbove μ hint (x := δ * r n)
    have hk0 : 0 ≤ (k n : ℝ) := Nat.cast_nonneg _
    calc
      (k n : ℝ) * μ.toMeasure.real {j | δ * r n < (j : ℝ)} =
          ((k n : ℝ) / (δ * r n)) *
            ((δ * r n) * μ.toMeasure.real {j | δ * r n < (j : ℝ)}) := by
        field_simp [hδ.ne', hnr.ne', hnx.ne']
      _ ≤ (k n : ℝ) / (δ * r n) * meanAbove (stepIntegerMeasure μ) (δ * r n) := by
        gcongr
  have hR : Tendsto (fun n => ((k n : ℝ) / n) *
      ((n : ℝ) * truncSecondMoment (stepIntegerMeasure μ) (δ * r n) / r n ^ 2) *
      (δ ^ 2 / (ε / 2) ^ 2)) atTop (𝓝 (c * 2 * δ ^ 2 / (ε / 2) ^ 2)) := by
    convert (hk.mul hH).mul_const (δ ^ 2 / (ε / 2) ^ 2) using 1
    ring
  have hRsmall : ∀ᶠ n in atTop, ((k n : ℝ) / n) *
      ((n : ℝ) * truncSecondMoment (stepIntegerMeasure μ) (δ * r n) / r n ^ 2) *
      (δ ^ 2 / (ε / 2) ^ 2) < η / 2 :=
    hR.eventually (gt_mem_nhds hδsmall)
  have hDsmall : ∀ᶠ n in atTop, (largeProduct μ (k n)).real
      {u | ∃ i, δ * r n < (u i : ℝ)} < η / 2 :=
    hD.eventually (gt_mem_nhds (half_pos hη))
  have hmeanNear : ∀ᶠ n in atTop, dist ((k n : ℝ) *
      (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure) / r n ^ 2) (c * 2) < ε / 2 :=
    Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε)
  filter_upwards [hDsmall, hRsmall, hmeanNear, hrpos, hxpos,
    eventually_ge_atTop 1] with n hnD hnR hnMean hnr hnx hn1
  have hcenter : (largeProduct μ (k n)).real {u | (ε / 2) * r n ^ 2 <
      |largeBlockSum (truncSquare (δ * r n)) u -
        k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure)|} < η / 2 := by
    have hb := centered_truncated_real_le μ (x := δ * r n) (k n)
      (mul_pos (half_pos hε) (sq_pos_of_pos hnr))
    apply lt_of_le_of_lt hb
    apply lt_of_le_of_lt _ hnR
    have hm := integral_truncSquare_sq_le μ hnx.le
    calc
      (k n : ℝ) * (∫ j, (truncSquare (δ * r n) j) ^ 2 ∂μ.toMeasure) /
          ((ε / 2) * r n ^ 2) ^ 2 ≤
        (k n : ℝ) * (δ * r n) ^ 2 * truncSecondMoment (stepIntegerMeasure μ) (δ * r n) /
          ((ε / 2) * r n ^ 2) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        convert mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (k n)) using 1
        ring
      _ = (k n : ℝ) / n *
          ((n : ℝ) * truncSecondMoment (stepIntegerMeasure μ) (δ * r n) / r n ^ 2) *
          (δ ^ 2 / (ε / 2) ^ 2) := by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn1)
        field_simp [hnr.ne', hε.ne', hn0]
  have hsub : {u : Fin (k n) → ℕ | ε < dist ((∑ i, (u i : ℝ) ^ 2) / r n ^ 2) (c * 2)} ⊆
      {u | ∃ i, δ * r n < (u i : ℝ)} ∪ {u | (ε / 2) * r n ^ 2 <
        |largeBlockSum (truncSquare (δ * r n)) u -
          k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure)|} := by
    intro u hu
    change ε < dist ((∑ i, (u i : ℝ) ^ 2) / r n ^ 2) (c * 2) at hu
    by_cases hd : ∃ i, δ * r n < (u i : ℝ)
    · exact Or.inl hd
    apply Or.inr
    change (ε / 2) * r n ^ 2 < |largeBlockSum (truncSquare (δ * r n)) u -
      k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure)|
    have heq : (∑ i, (u i : ℝ) ^ 2) = largeBlockSum (truncSquare (δ * r n)) u := by
      unfold largeBlockSum truncSquare
      apply Finset.sum_congr rfl
      intro i _
      rw [Set.indicator_of_mem]
      exact le_of_not_gt fun hi => hd ⟨i, hi⟩
    rw [heq] at hu
    rw [Real.dist_eq] at hu hnMean
    by_contra hcen
    have hsmall : |largeBlockSum (truncSquare (δ * r n)) u / r n ^ 2 -
        k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure) / r n ^ 2| ≤ ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hnr),
        div_le_iff₀ (sq_pos_of_pos hnr)]
      exact le_of_not_gt hcen
    have htri := abs_add_le
      ((largeBlockSum (truncSquare (δ * r n)) u -
        k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure)) / r n ^ 2)
      (k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure) / r n ^ 2 - c * 2)
    have heqmean : (largeBlockSum (truncSquare (δ * r n)) u / r n ^ 2 - c * 2) =
        (largeBlockSum (truncSquare (δ * r n)) u -
          k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure)) / r n ^ 2 +
        (k n * (∫ j, truncSquare (δ * r n) j ∂μ.toMeasure) / r n ^ 2 - c * 2) := by
      field_simp [hnr.ne']
      ring
    rw [← sub_div] at hsmall
    rw [heqmean] at hu
    linarith
  have hbound := (measureReal_mono (μ := largeProduct μ (k n)) hsub
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  simpa only [add_halves] using hbound.trans_lt (add_lt_add hnD hcenter)

end BGW.Probability.BridgeConvergence.CriticalDriftSquares
