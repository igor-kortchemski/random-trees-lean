/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.GaussianHeight
import all BGW.Looptrees.GaussianIdentificationAuxConcentration
import all BGW.StableTrees.Attraction.GaussianBranchIntegratedTail
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.StableDomainTail
import Mathlib.Analysis.Normed.Group.Tannery
import all BGW.Spine.Trunk

/-!
# Gaussian-domain asymptotics for the trunk defect

The offspring degree cutoff gives two real-series limits. In finite variance they follow from
moment dominated convergence. In infinite variance they follow from the canonical Gaussian
norming moment limit and slow variation of the truncated second moment.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGW.Looptrees.GaussianIdentification

open BGW.Spine BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.Analysis.RegularVariation

private theorem summable_offspring_first {μ : PMF ℕ} (hμ : IsCritical μ) :
    Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) := by
  have hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) ≠ ⊤ := by rw [hμ]; exact ENNReal.one_ne_top
  have hs := ENNReal.hasSum_toReal hm
  convert hs.summable using 1
  ext k
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]

private theorem summable_offspring_second {μ : PMF ℕ}
    (hsq : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
  rw [← Measure.sum_smul_dirac μ.toMeasure] at hsq
  have hs := hsq.summable_of_dirac
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Real.norm_of_nonneg (sq_nonneg _)] at hs
  convert hs using 1
  ext k
  ring

private theorem tailFirst_tendsto_zero {μ : PMF ℕ} (hμ : IsCritical μ)
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop) :
    Tendsto (fun n => tailFirst μ (A n)) atTop (𝓝 0) := by
  have hmean := summable_offspring_first hμ
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hmean
    (f := fun n k => {k : ℕ | A n < (k : ℝ)}.indicator
      (fun k => (k : ℝ) * (μ k).toReal) k)
    (g := fun _ => 0) (bound := fun k => (k : ℝ) * (μ k).toReal) ?_ ?_
  · simpa only [tailFirst, tsum_zero] using ht
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [hA.eventually_ge_atTop (k : ℝ)] with n hn
    simp [Set.indicator_of_notMem, not_lt.mpr hn]
  · filter_upwards [] with n k
    by_cases hk : A n < (k : ℝ)
    · simp [Set.indicator_of_mem, hk, Real.norm_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)]
    · simp [Set.indicator_of_notMem, hk,
        mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg]

private theorem tailFirst_eq_integral {μ : PMF ℕ} (hμ : IsCritical μ) (A : ℝ) :
    tailFirst μ A = ∫ k in {k : ℕ | A < (k : ℝ)}, (k : ℝ) ∂μ.toMeasure := by
  rw [setIntegral_countable (fun k : ℕ => (k : ℝ)) (Set.to_countable _)
    (Attraction.integrable_offspring hμ).integrableOn]
  unfold tailFirst
  calc
    _ = ∑' k : {k : ℕ // A < (k : ℝ)}, (k.1 : ℝ) * (μ k.1).toReal :=
      (@tsum_subtype ℝ ℕ _ _ {k : ℕ | A < (k : ℝ)}
        (fun k : ℕ => (k : ℝ) * (μ k).toReal)).symm
    _ = _ := by
      apply tsum_congr
      intro k
      simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        measureReal_def, mul_comm]

/-- The second offspring moment below a degree cutoff. -/
private noncomputable def truncSecond (μ : PMF ℕ) (A : ℝ) : ℝ :=
  ∑' k : ℕ, {k : ℕ | (k : ℝ) ≤ A}.indicator
    (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k

private theorem summable_truncSecond {μ : PMF ℕ}
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)) {A : ℝ} (hA : 0 ≤ A) :
    Summable ({k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)) := by
  apply Summable.of_nonneg_of_le
    (f := fun k : ℕ => A * ((k : ℝ) * (μ k).toReal))
    (g := fun k : ℕ => {k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k) (fun k => by
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg (k : ℝ))
      ENNReal.toReal_nonneg) _) (fun k => ?_) (hmean.mul_left A)
  by_cases hk : (k : ℝ) ≤ A
  · have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hs : (k : ℝ) ^ 2 ≤ A * (k : ℝ) := by nlinarith
    calc
      {k : ℕ | (k : ℝ) ≤ A}.indicator
          (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k = (k : ℝ) ^ 2 * (μ k).toReal :=
        Set.indicator_of_mem (s := {k : ℕ | (k : ℝ) ≤ A})
          (f := fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) hk
      _ ≤ (A * (k : ℝ)) * (μ k).toReal :=
        mul_le_mul_of_nonneg_right hs ENNReal.toReal_nonneg
      _ = A * ((k : ℝ) * (μ k).toReal) := by ring
  · calc
      {k : ℕ | (k : ℝ) ≤ A}.indicator
          (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k = 0 :=
        Set.indicator_of_notMem (s := {k : ℕ | (k : ℝ) ≤ A})
          (f := fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) hk
      _ ≤ A * ((k : ℝ) * (μ k).toReal) :=
        mul_nonneg hA (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)

private theorem truncThird_nonneg (μ : PMF ℕ) (A : ℝ) : 0 ≤ truncThird μ A := by
  unfold truncThird
  apply tsum_nonneg
  intro k
  exact Set.indicator_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
    ENNReal.toReal_nonneg) _

private theorem truncThird_le_mul_second {μ : PMF ℕ} (hμ : IsCritical μ)
    {A : ℝ} (hA : 0 ≤ A) : truncThird μ A ≤ A * truncSecond μ A := by
  have hmean := summable_offspring_first hμ
  have hsecond := summable_truncSecond hmean hA
  have hmajor := hsecond.mul_left A
  have hpoint (k : ℕ) : {k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k => (k : ℝ) ^ 3 * (μ k).toReal) k ≤
      A * ({k : ℕ | (k : ℝ) ≤ A}.indicator
        (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k) := by
    by_cases hk : (k : ℝ) ≤ A
    · have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have hs : (k : ℝ) ^ 3 ≤ A * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
      calc
        {k : ℕ | (k : ℝ) ≤ A}.indicator
            (fun k => (k : ℝ) ^ 3 * (μ k).toReal) k = (k : ℝ) ^ 3 * (μ k).toReal :=
          Set.indicator_of_mem (s := {k : ℕ | (k : ℝ) ≤ A})
            (f := fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal) hk
        _ ≤ (A * (k : ℝ) ^ 2) * (μ k).toReal :=
          mul_le_mul_of_nonneg_right hs ENNReal.toReal_nonneg
        _ = A * ({k : ℕ | (k : ℝ) ≤ A}.indicator
          (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k) := by
          rw [Set.indicator_of_mem (s := {k : ℕ | (k : ℝ) ≤ A}) hk]
          ring
    · calc
        {k : ℕ | (k : ℝ) ≤ A}.indicator
            (fun k => (k : ℝ) ^ 3 * (μ k).toReal) k = 0 :=
          Set.indicator_of_notMem (s := {k : ℕ | (k : ℝ) ≤ A})
            (f := fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal) hk
        _ ≤ A * ({k : ℕ | (k : ℝ) ≤ A}.indicator
            (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k) :=
          mul_nonneg hA (Set.indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _)
            ENNReal.toReal_nonneg) _)
  have hminor := Summable.of_nonneg_of_le
    (f := fun k : ℕ => A * ({k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k => (k : ℝ) ^ 2 * (μ k).toReal) k))
    (g := fun k : ℕ => {k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k => (k : ℝ) ^ 3 * (μ k).toReal) k) (fun k => by
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      ENNReal.toReal_nonneg) _) hpoint hmajor
  unfold truncThird truncSecond
  rw [← tsum_mul_left]
  exact hminor.tsum_le_tsum hpoint hmajor

private theorem truncSecond_eq_integral {μ : PMF ℕ}
    {A : ℝ} (hA : 0 ≤ A) :
    truncSecond μ A = ∫ k in {k : ℕ | (k : ℝ) ≤ A}, (k : ℝ) ^ 2 ∂μ.toMeasure := by
  have hint : IntegrableOn (fun k : ℕ => (k : ℝ) ^ 2)
      {k : ℕ | (k : ℝ) ≤ A} μ.toMeasure := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) (A ^ 2) ?_
    filter_upwards [ae_restrict_mem MeasurableSet.of_discrete] with k hk
    change (k : ℝ) ≤ A at hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [setIntegral_countable (fun k : ℕ => (k : ℝ) ^ 2) (Set.to_countable _) hint]
  unfold truncSecond
  calc
    _ = ∑' k : {k : ℕ // (k : ℝ) ≤ A}, (k.1 : ℝ) ^ 2 * (μ k.1).toReal :=
      (@tsum_subtype ℝ ℕ _ _ {k : ℕ | (k : ℝ) ≤ A}
        (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal)).symm
    _ = _ := by
      apply tsum_congr
      intro k
      simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        measureReal_def, mul_comm]

/-- Slow variation applies to a varying pair of scales whose ratio tends to one. -/
private theorem tendsto_slow_ratio_nat {ι : Type*} {L : ℝ → ℝ} {A D : ι → ℝ}
    {l : Filter ι} (hmeas : Measurable L)
    (hnn : ∀ x, 0 < x → 0 ≤ L x) (hL : SlowlyVarying L) {c : ℝ} (hc : 0 < c)
    (hA : Tendsto A l atTop) (hratio : Tendsto (fun n => D n / A n) l (𝓝 c)) :
    Tendsto (fun n => L (D n) / L (A n)) l (𝓝 1) := by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨X, hX⟩ := SlowVariation.slow_uniform_convergence hmeas hnn hL
    (a := c / 2) (b := 2 * c) (half_pos hc) (by linarith) he
  have hcint : Icc (c / 2) (2 * c) ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hratio.eventually hcint, hA.eventually_ge_atTop X,
    hA.eventually_gt_atTop 0] with n hn hXn hAn
  simpa [Real.dist_eq, div_mul_cancel₀ _ hAn.ne'] using hX (A n) hXn (D n / A n) hn

/-- The canonical Gaussian moment limit transported from the canonical norming to `B`. -/
private theorem tendsto_nat_mul_truncSecondMoment_div_sq {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepLaw μ) (δ * B n) /
      (B n) ^ 2) atTop (𝓝 2) := by
  let ν := stepLaw μ
  let A := norming ν 2
  have hstep : ν {z : ℤ | z < -1} = 0 := stepLaw_lt_neg_one μ
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw hSD.critical
  have hatt : IsStableAttracted ν 2 (mean ν) B := by
    change IsStableAttracted (stepLaw μ) 2 (mean (stepLaw μ)) B
    rw [mean_stepLaw hSD.critical]
    exact stableDomain_isStableAttracted hSD
  obtain ⟨hK, hKinf⟩ :=
    DomainCriterion.truncSecondMoment_slowlyVarying_unbounded hatt hint hsq
  have hA : Tendsto A atTop atTop := CanonicalAttraction.gaussian_norming_tendsto_atTop hK hKinf
  have hB : Tendsto B atTop atTop := Survival.tendsto_B_atTop hSD
  have hAB : Tendsto (fun n => A n / B n) atTop (𝓝 1) :=
    Norming.norming_isEquivalent ν hstep hint hatt
  have hA0 : ∀ᶠ n in atTop, 0 < A n := hA.eventually_gt_atTop 0
  have hB0 : ∀ᶠ n in atTop, 0 < B n := hB.eventually_gt_atTop 0
  have hK0 : ∀ᶠ n in atTop, 0 < truncSecondMoment ν (A n) :=
    (hKinf.comp hA).eventually_gt_atTop 0
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (A n) /
      (A n) ^ 2) atTop (𝓝 2) := by
    have hh := CanonicalAttraction.gaussian_norming_moment_limit hK hKinf one_pos
    simpa only [div_one, one_pow, mul_one] using hh
  have hscale : Tendsto (fun n => truncSecondMoment ν (δ * A n) /
      truncSecondMoment ν (A n)) atTop (𝓝 1) := (hK δ hδ).comp hA
  have hprod : Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (δ * A n) /
      (A n) ^ 2) atTop (𝓝 2) := by
    have hh := hbase.mul hscale
    simp only [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hA0, hK0] with n hAn hKn
    field_simp [hAn.ne', hKn.ne']
  have hBA : Tendsto (fun n => B n / A n) atTop (𝓝 1) := by
    have hh := hAB.inv₀ one_ne_zero
    simp only [inv_one] at hh
    refine hh.congr' ?_
    filter_upwards [hA0, hB0] with n hAn hBn
    field_simp [hAn.ne', hBn.ne']
  have hscaledTop : Tendsto (fun n => δ * A n) atTop atTop := hA.const_mul_atTop hδ
  have hscaledRatio : Tendsto (fun n => (δ * B n) / (δ * A n)) atTop (𝓝 1) := by
    refine hBA.congr' ?_
    filter_upwards [hA0] with n hAn
    field_simp [hAn.ne']
  have htransfer : Tendsto (fun n => truncSecondMoment ν (δ * B n) /
      truncSecondMoment ν (δ * A n)) atTop (𝓝 1) :=
    tendsto_slow_ratio_nat (GaussianBranch.truncSecondMoment_mono (ν := ν)).measurable
      (fun x _ => GaussianBranch.truncSecondMoment_nonneg' x) hK one_pos hscaledTop hscaledRatio
  have hfinal := (hprod.mul htransfer).mul (hAB.mul hAB)
  simp only [mul_one] at hfinal
  apply hfinal.congr'
  filter_upwards [hA0, hB0, hK0,
    (hKinf.comp hscaledTop).eventually_gt_atTop 0] with n hAn hBn hKn hKδn
  dsimp [A, ν] at *
  field_simp

/-- The offspring truncated second moment is comparable with that of the centered step law. -/
private theorem truncSecond_le_step {μ : PMF ℕ}
    {A : ℝ} (hA : 1 ≤ A) :
    truncSecond μ A ≤ 2 * truncSecondMoment (stepLaw μ) A + 2 := by
  let S : Set ℕ := {k | (k : ℝ) ≤ A}
  let U : Set ℕ := {k | |(k : ℝ) - 1| ≤ A}
  let T : Set ℤ := {z | |(z : ℝ)| ≤ A}
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hoff : IntegrableOn (fun k : ℕ => (k : ℝ) ^ 2) S μ.toMeasure := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) (A ^ 2) ?_
    filter_upwards [ae_restrict_mem MeasurableSet.of_discrete] with k hk
    change (k : ℝ) ≤ A at hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : IntegrableOn (fun k : ℕ => ((k : ℝ) - 1) ^ 2) S μ.toMeasure := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) (A ^ 2 + 1) ?_
    filter_upwards [ae_restrict_mem MeasurableSet.of_discrete] with k hk
    change (k : ℝ) ≤ A at hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg ((k : ℝ) - 1)]
  have hU : IntegrableOn (fun k : ℕ => ((k : ℝ) - 1) ^ 2) U μ.toMeasure := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) (A ^ 2) ?_
    filter_upwards [ae_restrict_mem MeasurableSet.of_discrete] with k hk
    change |(k : ℝ) - 1| ≤ A at hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ((k : ℝ) - 1) ^ 2 = |(k : ℝ) - 1| ^ 2 := (sq_abs _).symm
      _ ≤ A ^ 2 := (sq_le_sq₀ (abs_nonneg ((k : ℝ) - 1)) hA0).2 hk
  have hcenter : (∫ k in S, ((k : ℝ) - 1) ^ 2 ∂μ.toMeasure) ≤
      truncSecondMoment (stepLaw μ) A := by
    rw [← integral_indicator MeasurableSet.of_discrete]
    unfold truncSecondMoment
    rw [← integral_indicator MeasurableSet.of_discrete]
    calc
      (∫ k, S.indicator (fun k : ℕ => ((k : ℝ) - 1) ^ 2) k ∂μ.toMeasure) ≤
          ∫ k, U.indicator (fun k : ℕ => ((k : ℝ) - 1) ^ 2) k ∂μ.toMeasure := by
        apply integral_mono (hc.integrable_indicator MeasurableSet.of_discrete)
          (hU.integrable_indicator MeasurableSet.of_discrete)
        intro k
        by_cases hk : k ∈ S
        · have hkU : k ∈ U := by
            change |(k : ℝ) - 1| ≤ A
            change (k : ℝ) ≤ A at hk
            rw [abs_le]
            constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
          simp [Set.indicator_of_mem (s := S) hk, Set.indicator_of_mem (s := U) hkU]
        · rw [Set.indicator_of_notMem hk]
          exact Set.indicator_nonneg (fun _ _ => sq_nonneg ((k : ℝ) - 1)) _
      _ = ∫ k, T.indicator (fun z : ℤ => (z : ℝ) ^ 2) ((k : ℤ) - 1) ∂μ.toMeasure := by
        apply integral_congr_ae
        filter_upwards [] with k
        by_cases hk : k ∈ U
        · have hkT : ((k : ℤ) - 1) ∈ T := by
            change |(((k : ℤ) - 1 : ℤ) : ℝ)| ≤ A
            push_cast
            exact hk
          simp [Set.indicator_of_mem, hk, hkT, U, T]
        · have hkT : ((k : ℤ) - 1) ∉ T := by
            change ¬|(((k : ℤ) - 1 : ℤ) : ℝ)| ≤ A
            push_cast
            exact hk
          simp [Set.indicator_of_notMem, hk, hkT, U, T]
      _ = _ := by
        rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
  rw [truncSecond_eq_integral hA0]
  change (∫ k in S, (k : ℝ) ^ 2 ∂μ.toMeasure) ≤ _
  calc
    _ ≤ ∫ k in S, (2 * ((k : ℝ) - 1) ^ 2 + 2) ∂μ.toMeasure := by
      apply setIntegral_mono_on hoff (hc.const_mul 2 |>.add (integrable_const _))
        MeasurableSet.of_discrete
      intro k hk
      change (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) - 1) ^ 2 + 2
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
    _ = 2 * (∫ k in S, ((k : ℝ) - 1) ^ 2 ∂μ.toMeasure) +
        2 * μ.toMeasure.real S := by
      rw [integral_add (hc.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const]
      simp only [smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
      ring
    _ ≤ _ := by
      have hprob : μ.toMeasure.real S ≤ 1 := measureReal_le_one
      have hpos : 0 ≤ 2 * truncSecondMoment (stepLaw μ) A + 2 :=
        add_nonneg (mul_nonneg (by norm_num)
          (GaussianBranch.truncSecondMoment_nonneg' _)) (by norm_num)
      nlinarith

/-- The offspring first-moment tail is at most twice the centered step's upper mean. -/
private theorem tailFirst_le_meanAbove {μ : PMF ℕ} (hμ : IsCritical μ)
    {A : ℝ} (hA : 2 ≤ A) :
    tailFirst μ A ≤ 2 * GaussianBranch.meanAbove (stepLaw μ) (A - 1) := by
  let S : Set ℕ := {k | A < (k : ℝ)}
  let T : Set ℤ := {z | A - 1 < (z : ℝ)}
  have heq : GaussianBranch.meanAbove (stepLaw μ) (A - 1) =
      ∫ k in S, ((k : ℝ) - 1) ∂μ.toMeasure := by
    unfold GaussianBranch.meanAbove
    rw [← integral_indicator MeasurableSet.of_discrete,
      ← integral_indicator MeasurableSet.of_discrete]
    rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with k
    by_cases hk : k ∈ S
    · have hkT : ((k : ℤ) - 1) ∈ T := by
        change A - 1 < (((k : ℤ) - 1 : ℤ) : ℝ)
        change A < (k : ℝ) at hk
        push_cast
        linarith
      simp [Set.indicator_of_mem, hk, hkT, S, T]
    · have hkT : ((k : ℤ) - 1) ∉ T := by
        change ¬A < (k : ℝ) at hk
        change ¬A - 1 < (((k : ℤ) - 1 : ℤ) : ℝ)
        push_cast
        linarith
      simp [Set.indicator_of_notMem, hk, hkT, S, T]
  rw [tailFirst_eq_integral hμ, heq]
  change (∫ k in S, (k : ℝ) ∂μ.toMeasure) ≤ _
  have hk : IntegrableOn (fun k : ℕ => (k : ℝ)) S μ.toMeasure :=
    (Attraction.integrable_offspring hμ).integrableOn
  have hc : IntegrableOn (fun k : ℕ => (k : ℝ) - 1) S μ.toMeasure :=
    hk.sub (integrable_const _)
  calc
    _ ≤ ∫ k in S, (2 * ((k : ℝ) - 1)) ∂μ.toMeasure := by
      apply setIntegral_mono_on hk (hc.const_mul 2) MeasurableSet.of_discrete
      intro k hkS
      change A < (k : ℝ) at hkS
      linarith
    _ = _ := by rw [integral_const_mul]

private theorem truncSecond_nonneg (μ : PMF ℕ) (A : ℝ) : 0 ≤ truncSecond μ A := by
  unfold truncSecond
  apply tsum_nonneg
  intro k
  exact Set.indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _)
    ENNReal.toReal_nonneg) _

private theorem tailFirst_nonneg (μ : PMF ℕ) (A : ℝ) : 0 ≤ tailFirst μ A := by
  unfold tailFirst
  apply tsum_nonneg
  intro k
  exact Set.indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    ENNReal.toReal_nonneg) _

private theorem truncSecond_le_total {μ : PMF ℕ}
    (hsq : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure)
    {A : ℝ} (hA : 0 ≤ A) :
    truncSecond μ A ≤ ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ.toMeasure := by
  rw [truncSecond_eq_integral hA]
  exact setIntegral_le_integral hsq (ae_of_all _ fun k => sq_nonneg (k : ℝ))

/-- Finite-variance first-moment tail asymptotic. -/
private theorem tendsto_tail_finite {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) {δ : ℝ} (hδ : 0 < δ)
    (hsq : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailFirst μ (δ * B n) / B n) atTop (𝓝 0) := by
  have hB : Tendsto B atTop atTop := Survival.tendsto_B_atTop hSD
  have hB0 : ∀ᶠ n in atTop, 0 < B n := hB.eventually_gt_atTop 0
  have hsum := summable_offspring_second hsq
  have hBt : Tendsto (fun n => B n * tailFirst μ (δ * B n)) atTop (𝓝 0) := by
    simp only [tailFirst, ← tsum_mul_left]
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (hsum.mul_left (1 / δ))
      (f := fun n k => B n * ({k : ℕ | δ * B n < (k : ℝ)}.indicator
        (fun k => (k : ℝ) * (μ k).toReal) k))
      (g := fun _ => 0) (bound := fun k => (1 / δ) * ((k : ℝ) ^ 2 * (μ k).toReal)) ?_ ?_
    · simpa using ht
    · intro k
      apply tendsto_const_nhds.congr'
      filter_upwards [(hB.const_mul_atTop hδ).eventually_ge_atTop (k : ℝ)] with n hn
      simp [Set.indicator_of_notMem, not_lt.mpr hn]
    · filter_upwards [(hB.const_mul_atTop hδ).eventually_ge_atTop 1] with n hn k
      by_cases hk : δ * B n < (k : ℝ)
      · have hBn : 0 ≤ B n := by nlinarith [hn]
        rw [Set.indicator_of_mem (s := {k : ℕ | δ * B n < (k : ℝ)}) hk,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hBn
            (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))]
        have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
        have hμk : 0 ≤ (μ k).toReal := ENNReal.toReal_nonneg
        have hh : B n * ((k : ℝ) * (μ k).toReal) ≤
            (1 / δ) * ((k : ℝ) ^ 2 * (μ k).toReal) := by
          have hbk : B n * (k : ℝ) ≤ (1 / δ) * (k : ℝ) ^ 2 := by
            have hδ0 : 0 < 1 / δ := one_div_pos.mpr hδ
            have hmain : δ * B n * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            calc
              B n * (k : ℝ) = (1 / δ) * (δ * B n * (k : ℝ)) := by field_simp [hδ.ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left hmain hδ0.le
          calc
            B n * ((k : ℝ) * (μ k).toReal) = (B n * (k : ℝ)) * (μ k).toReal := by ring
            _ ≤ ((1 / δ) * (k : ℝ) ^ 2) * (μ k).toReal :=
              mul_le_mul_of_nonneg_right hbk hμk
            _ = _ := by ring
        exact hh
      · rw [Set.indicator_of_notMem (s := {k : ℕ | δ * B n < (k : ℝ)}) hk,
          mul_zero, norm_zero]
        exact mul_nonneg (one_div_nonneg.mpr hδ.le)
          (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
  obtain ⟨C, hC, hbound⟩ := exists_natCast_div_norming_sq_le hSD
  have hupper : Tendsto (fun n => C * (B n * tailFirst μ (δ * B n))) atTop (𝓝 0) :=
    by simpa using hBt.const_mul C
  apply squeeze_zero' (g := fun n => C * (B n * tailFirst μ (δ * B n))) ?_ ?_ hupper
  · filter_upwards [hB0] with n hBn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (tailFirst_nonneg _ _)) hBn.le
  filter_upwards [hB0, hbound] with n hBn hn
  have htail : 0 ≤ tailFirst μ (δ * B n) := tailFirst_nonneg _ _
  calc
    (n : ℝ) * tailFirst μ (δ * B n) / B n =
        ((n : ℝ) / (B n) ^ 2) * (B n * tailFirst μ (δ * B n)) := by
      field_simp [hBn.ne']
    _ ≤ _ := by gcongr


/-- Finite-variance truncated-second-moment asymptotic. -/
private theorem tendsto_second_finite {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) {δ : ℝ} (hδ : 0 < δ)
    (hsq : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecond μ (δ * B n) / (B n) ^ 3) atTop (𝓝 0) := by
  have hB : Tendsto B atTop atTop := Survival.tendsto_B_atTop hSD
  have hB0 : ∀ᶠ n in atTop, 0 < B n := hB.eventually_gt_atTop 0
  obtain ⟨C, hC, hbound⟩ := exists_natCast_div_norming_sq_le hSD
  let V : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ.toMeasure
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hupper : Tendsto (fun n : ℕ => C * V / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB
  apply squeeze_zero' (g := fun n : ℕ => C * V / B n)
    (hB0.mono fun n hBn => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (truncSecond_nonneg _ _)) (pow_pos hBn 3).le) ?_ hupper
  filter_upwards [hB0, hbound, (hB.const_mul_atTop hδ).eventually_ge_atTop 0]
    with n hBn hn hA
  have htrunc := truncSecond_le_total hsq hA
  change truncSecond μ (δ * B n) ≤ V at htrunc
  calc
    (n : ℝ) * truncSecond μ (δ * B n) / (B n) ^ 3 =
        ((n : ℝ) / (B n) ^ 2) * (truncSecond μ (δ * B n) / B n) := by
      field_simp [hBn.ne']
    _ ≤ C * V / B n := by
      have ht0 : 0 ≤ truncSecond μ (δ * B n) / B n :=
        div_nonneg (truncSecond_nonneg μ (δ * B n)) hBn.le
      calc
        _ ≤ C * (truncSecond μ (δ * B n) / B n) :=
          mul_le_mul_of_nonneg_right hn ht0
        _ ≤ C * (V / B n) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right htrunc hBn.le) hC.le
        _ = C * V / B n := by ring

/-- Infinite-variance first-moment tail asymptotic. -/
private theorem tendsto_tail_infinite {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailFirst μ (δ * B n) / B n) atTop (𝓝 0) := by
  let ν := stepLaw μ
  let A : ℕ → ℝ := fun n => δ * B n
  let x : ℕ → ℝ := fun n => A n - 1
  have hstep : ν {z : ℤ | z < -1} = 0 := stepLaw_lt_neg_one μ
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw hSD.critical
  have hatt : IsStableAttracted ν 2 (mean ν) B := by
    change IsStableAttracted (stepLaw μ) 2 (mean (stepLaw μ)) B
    rw [mean_stepLaw hSD.critical]
    exact stableDomain_isStableAttracted hSD
  obtain ⟨hK, hKinf⟩ :=
    DomainCriterion.truncSecondMoment_slowlyVarying_unbounded hatt hint hsq
  have hB : Tendsto B atTop atTop := Survival.tendsto_B_atTop hSD
  have hB0 : ∀ᶠ n in atTop, 0 < B n := hB.eventually_gt_atTop 0
  have hA : Tendsto A atTop atTop := hB.const_mul_atTop hδ
  have hx : Tendsto x atTop atTop := by
    simpa [x, sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1) hA)
  have hratio : Tendsto (fun n => x n / A n) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n => (1 : ℝ) / A n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hA
    have hh : Tendsto (fun n => (1 : ℝ) - 1 / A n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa only [sub_zero] using hh.congr' (by
      filter_upwards [hA.eventually_gt_atTop 0] with n hAn
      dsimp [x]
      field_simp)
  have htransfer : Tendsto (fun n => truncSecondMoment ν (x n) /
      truncSecondMoment ν (A n)) atTop (𝓝 1) :=
    tendsto_slow_ratio_nat (GaussianBranch.truncSecondMoment_mono (ν := ν)).measurable
      (fun x _ => GaussianBranch.truncSecondMoment_nonneg' x) hK one_pos hA hratio
  have hbase := tendsto_nat_mul_truncSecondMoment_div_sq hSD hsq hδ
  have hbaseX : Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment ν (x n) /
      (B n) ^ 2) atTop (𝓝 2) := by
    have hh := hbase.mul htransfer
    simp only [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [(hKinf.comp hA).eventually_gt_atTop 0] with n hKn
    dsimp [A, x] at *
    field_simp
    ring
  have hlit := (GaussianBranch.meanAbove_isLittleO hint hK hKinf).comp hx
  have hA_B : Tendsto (fun n => A n / B n) atTop (𝓝 δ) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hB0] with n hBn
    dsimp [A]
    field_simp
  have hxB : Tendsto (fun n => x n / B n) atTop (𝓝 δ) := by
    have hh := hratio.mul hA_B
    simp only [one_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0] with n hAn
    field_simp
  have hBx : Tendsto (fun n => B n / x n) atTop (𝓝 (1 / δ)) := by
    simpa only [one_div, inv_div] using hxB.inv₀ hδ.ne'
  have hprod := (hbaseX.mul hlit).mul hBx
  have hupper : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * GaussianBranch.meanAbove ν (x n) /
      B n)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, one_div] using hprod.const_mul 2 |>.congr' (by
      filter_upwards [(hKinf.comp hx).eventually_gt_atTop 0,
        hx.eventually_gt_atTop 0, hB0] with n hKn hxn hBn
      dsimp [x, A] at *
      field_simp)
  apply squeeze_zero' (g := fun n : ℕ => 2 * ((n : ℝ) *
    GaussianBranch.meanAbove ν (x n) / B n)) ?_ ?_ hupper
  · filter_upwards [hA.eventually_ge_atTop 2, hB0] with n hAn hBn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (tailFirst_nonneg _ _)) hBn.le
  filter_upwards [hA.eventually_ge_atTop 2, hB0] with n hAn hBn
  have hx0 : 0 ≤ x n := by dsimp [x]; linarith
  have htail := tailFirst_le_meanAbove hSD.critical hAn
  change tailFirst μ (A n) ≤ 2 * GaussianBranch.meanAbove ν (x n) at htail
  dsimp [A, x] at *
  calc
    _ ≤ ((n : ℝ) * (2 * GaussianBranch.meanAbove (stepLaw μ) (δ * B n - 1))) / B n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)) hBn.le
    _ = _ := by ring

/-- Infinite-variance truncated-second-moment asymptotic. -/
private theorem tendsto_second_infinite {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecond μ (δ * B n) / (B n) ^ 3) atTop (𝓝 0) := by
  have hB : Tendsto B atTop atTop := Survival.tendsto_B_atTop hSD
  have hbase := tendsto_nat_mul_truncSecondMoment_div_sq hSD hsq hδ
  obtain ⟨C, hC, hbound⟩ := exists_natCast_div_norming_sq_le hSD
  let U₁ : ℕ → ℝ := fun n => 2 * ((n : ℝ) *
    truncSecondMoment (stepLaw μ) (δ * B n) / (B n) ^ 2) / B n
  let U₂ : ℕ → ℝ := fun n => 2 * C / B n
  have hU₁ : Tendsto U₁ atTop (𝓝 0) := by
    simpa only [U₁, mul_zero, mul_div_assoc] using (hbase.div_atTop hB).const_mul 2
  have hU₂ : Tendsto U₂ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  apply squeeze_zero' (g := fun n => U₁ n + U₂ n) ?_ ?_ (by simpa using hU₁.add hU₂)
  · filter_upwards [hB.eventually_gt_atTop 0] with n hBn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (truncSecond_nonneg _ _))
      (pow_pos hBn 3).le
  filter_upwards [hB.eventually_gt_atTop 0, hbound,
    (hB.const_mul_atTop hδ).eventually_ge_atTop 1] with n hBn hn hA
  have ht := truncSecond_le_step (μ := μ) hA
  have ht0 := truncSecond_nonneg μ (δ * B n)
  have hK0 := GaussianBranch.truncSecondMoment_nonneg' (ν := stepLaw μ) (δ * B n)
  calc
    (n : ℝ) * truncSecond μ (δ * B n) / (B n) ^ 3 ≤
        (n : ℝ) * (2 * truncSecondMoment (stepLaw μ) (δ * B n) + 2) / (B n) ^ 3 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
        (pow_pos hBn 3).le
    _ = 2 * (((n : ℝ) * truncSecondMoment (stepLaw μ) (δ * B n) / (B n) ^ 2) / B n) +
        2 * (((n : ℝ) / (B n) ^ 2) / B n) := by field_simp [hδ.ne']
    _ ≤ U₁ n + U₂ n := by
      dsimp [U₁, U₂]
      have hdiv : ((n : ℝ) / (B n) ^ 2) / B n ≤ C / B n :=
        div_le_div_of_nonneg_right hn hBn.le
      have hmul : 2 * (((n : ℝ) / (B n) ^ 2) / B n) ≤ 2 * (C / B n) :=
        mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 2 by norm_num)
      have hsecond : 2 * (((n : ℝ) / (B n) ^ 2) / B n) ≤ 2 * C / B n := by
        simpa only [mul_div_assoc] using hmul
      exact add_le_add (by apply le_of_eq; ring) hsecond

private theorem eventually_third_infinite {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * truncThird μ (δ * B n) / (B n) ^ 3 ≤ 6 * δ := by
  let ν := stepLaw μ
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw hSD.critical
  have hatt : IsStableAttracted ν 2 (mean ν) B := by
    change IsStableAttracted (stepLaw μ) 2 (mean (stepLaw μ)) B
    rw [mean_stepLaw hSD.critical]
    exact stableDomain_isStableAttracted hSD
  obtain ⟨hK, hKinf⟩ :=
    DomainCriterion.truncSecondMoment_slowlyVarying_unbounded hatt hint hsq
  have hB : Tendsto B atTop atTop := Survival.tendsto_B_atTop hSD
  have hA : Tendsto (fun n => δ * B n) atTop atTop := hB.const_mul_atTop hδ
  have hbase := tendsto_nat_mul_truncSecondMoment_div_sq hSD hsq hδ
  have hupper : Tendsto (fun n : ℕ => (5 / 2 : ℝ) * δ * ((n : ℝ) *
    truncSecondMoment ν (δ * B n) / (B n) ^ 2)) atTop (𝓝 (5 * δ)) := by
    have hc : ((5 / 2 : ℝ) * δ) * 2 = 5 * δ := by ring
    simpa only [hc] using hbase.const_mul ((5 / 2 : ℝ) * δ)
  filter_upwards [hB.eventually_gt_atTop 0, hA.eventually_ge_atTop 1,
    (hKinf.comp hA).eventually_ge_atTop 4,
    hupper.eventually (gt_mem_nhds (show (5 : ℝ) * δ < 6 * δ by nlinarith))]
    with n hBn hAn hKn hun
  have ht3 := truncThird_le_mul_second hSD.critical (by positivity : 0 ≤ δ * B n)
  have ht2 := truncSecond_le_step (μ := μ) hAn
  have hK0 : 0 ≤ truncSecondMoment ν (δ * B n) := GaussianBranch.truncSecondMoment_nonneg' _
  have hKn' : 4 ≤ truncSecondMoment ν (δ * B n) := hKn
  have hKabs : 2 * truncSecondMoment ν (δ * B n) + 2 ≤
      (5 / 2 : ℝ) * truncSecondMoment ν (δ * B n) := by linarith
  have ht : truncThird μ (δ * B n) ≤ (5 / 2 : ℝ) * (δ * B n) *
      truncSecondMoment ν (δ * B n) := by
    calc
      _ ≤ (δ * B n) * truncSecond μ (δ * B n) := ht3
      _ ≤ (δ * B n) * (2 * truncSecondMoment ν (δ * B n) + 2) :=
        mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ (δ * B n) * ((5 / 2 : ℝ) * truncSecondMoment ν (δ * B n)) :=
            mul_le_mul_of_nonneg_left hKabs (by positivity)
          _ = _ := by ring
  calc
    (n : ℝ) * truncThird μ (δ * B n) / (B n) ^ 3 ≤
        (n : ℝ) * ((5 / 2 : ℝ) * (δ * B n) * truncSecondMoment ν (δ * B n)) /
          (B n) ^ 3 := by gcongr
    _ = (5 / 2 : ℝ) * δ * ((n : ℝ) * truncSecondMoment ν (δ * B n) / (B n) ^ 2) := by
      field_simp [hBn.ne']
    _ ≤ 6 * δ := hun.le

private theorem exists_third_bound {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) : ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ n : ℕ in atTop, (n : ℝ) * truncThird μ (δ * B n) / (B n) ^ 3 ≤ M * δ := by
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)
  · have hfin : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure :=
      (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).1
        (Attraction.memLp_offspring_of_integrable_sq hsq)
    obtain ⟨C, hC, hbound⟩ := exists_natCast_div_norming_sq_le hSD
    let V : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ.toMeasure
    have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
    refine ⟨C * V + 1, by positivity, fun {δ} hδ => ?_⟩
    filter_upwards [(Survival.tendsto_B_atTop hSD).eventually_gt_atTop 0,
      hbound] with n hBn hn
    have ht := (truncThird_le_mul_second hSD.critical
      (mul_nonneg hδ.le hBn.le)).trans
      (mul_le_mul_of_nonneg_left (truncSecond_le_total hfin
        (mul_nonneg hδ.le hBn.le)) (mul_nonneg hδ.le hBn.le))
    change truncThird μ (δ * B n) ≤ δ * B n * V at ht
    calc
      (n : ℝ) * truncThird μ (δ * B n) / (B n) ^ 3 ≤
          (n : ℝ) * (δ * B n * V) / (B n) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
          (pow_pos hBn 3).le
      _ = δ * ((n : ℝ) / (B n) ^ 2) * V := by
        field_simp [hBn.ne']
      _ ≤ δ * (C * V) := by
        calc
          _ = δ * (((n : ℝ) / (B n) ^ 2) * V) := by ring
          _ ≤ δ * (C * V) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hn hV) hδ.le
      _ ≤ (C * V + 1) * δ := by nlinarith
  · exact ⟨6, by norm_num, fun {δ} hδ => eventually_third_infinite hSD hsq hδ⟩

private theorem tendsto_tail_bound {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailFirst μ (δ * B n) / B n) atTop (𝓝 0) := by
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)
  · have hfin : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure :=
      (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).1
        (Attraction.memLp_offspring_of_integrable_sq hsq)
    exact tendsto_tail_finite hSD hδ hfin
  · exact tendsto_tail_infinite hSD hsq hδ

/-- The Gaussian-domain WLLN for a centered sequence of spine contributions. -/
private theorem trunkStar_tendsto_gaussian {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) {f : SpineStep → ℝ} {D : ℕ → ℝ} {C₁ C₂ Cf : ℝ}
    (hrow : ∀ k, (∑ j : Fin k, f ⟨(k, j.1 + 1), by omega⟩) = D k)
    (hDsum : HasSum (fun k => (μ k).toReal * D k) 0)
    (hC₁ : 0 ≤ C₁) (hDb : ∀ k, |D k| ≤ C₁ * (k : ℝ))
    (hC₂ : 0 ≤ C₂) (hrowSq : ∀ k, (∑ j : Fin k,
      (f ⟨(k, j.1 + 1), by omega⟩) ^ 2) ≤ C₂ * (k : ℝ) ^ 3)
    (hCf : 0 ≤ Cf) (hf : ∀ st, ‖f st‖ ≤ Cf * ((st.1.1 : ℝ) + 1))
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ⨆ h : {h : ℕ // (h : ℝ) ≤ K * (n : ℝ) / B n},
        (criticalTrunkStarLaw μ hSD.critical h.1).real
          {x | ε * B n < |∑ i : Fin h.1, f (x i)|}) atTop (𝓝 0) := by
  obtain ⟨M, hM, hthird⟩ := exists_third_bound hSD
  apply trunkStar_tendsto_of_moment_limits hSD
    (ν := fun h => criticalTrunkStarLaw μ hSD.critical h)
    (f := f) (D := D) (C₁ := C₁) (C₂ := C₂) (Cf := Cf) (M := M) ?_ hrow hDsum hC₁ hDb
      hC₂ hrowSq hCf hf hM (fun _ hδ => tendsto_tail_bound hSD hδ)
      (fun _ hδ => hthird hδ) hK hε
  intro h
  rfl

end BGW.Looptrees.GaussianIdentification
