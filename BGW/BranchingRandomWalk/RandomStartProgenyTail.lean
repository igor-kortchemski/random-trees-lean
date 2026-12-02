/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.Probability.Distributions.Gamma
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxMeasurable
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxConvolution
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxProduct
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxWeights
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxGamma
import BGW.Probability.ExponentialResidual

/-!
# Critical progeny tails with random starts

Random-start progeny tails of the critical binary branching random walk ([Kortchemski2013],
Theorem `tail2(i)`).  The binary AHZ fixed-start asymptotic is taken as a premise; the module
averages it over the infection clock, combines the branches conditional on the recovery vector,
and computes the Gamma boundary coefficient.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Fixed-start tails and the explicit AHZ premise -/

/-- The real-valued probability that the killed binary walk started at `x` has more than `n`
surviving particles.  An infinite total count lies in the event for every natural `n`.
For `x < 0`, the total surviving progeny and hence this tail are zero. -/
def criticalProgenyTailStart (x : ℝ) (n : ℕ) : ℝ :=
  (fieldLaw sharedShiftCriticalBinaryLaw
    {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal

/-- The fixed-start tail probability is measurable in its real starting point. -/
theorem measurable_criticalProgenyTailStart (n : ℕ) :
    Measurable (fun x : ℝ => criticalProgenyTailStart x n) := by
  have hset : MeasurableSet {p : ℝ × ReproductionField |
      (n : ℝ≥0∞) < totalSurvivingProgeny p.1 p.2} :=
    measurableSet_lt measurable_const measurable_totalSurvivingProgeny
  exact (measurable_measure_prodMk_left hset).ennreal_toReal

/-- The explicit binary fixed-start limiting weight, zero on negative starts. -/
def criticalFixedStartWeight (x : ℝ) : ℝ :=
  if 0 ≤ x then
    (1 + Real.sqrt 2) * (1 + (2 - Real.sqrt 2) * x) *
      Real.exp ((Real.sqrt 2 - 1) * x)
  else 0

/-- The AHZ critical binary fixed-start asymptotic of [Kortchemski2013], Theorem `thm:AHZ(i)`,
retained as a premise rather than asserted as a proved theorem: after multiplication by
`n * (log n)^2`, every nonnegative fixed-start tail tends to `criticalFixedStartWeight`. -/
def AHZCriticalBinaryFixedStartTail : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalProgenyTailStart x n)
      atTop (𝓝 (criticalFixedStartWeight x))

/-! ## Averaging one branch over its infection clock -/

/-- The real tail of the gated progeny whose start is `R - E`, with `E` exponential at the critical
rate and the strict infection gate `E < R`.  For `R ≤ 0`, the exponential support and strict gate
make this tail zero. -/
def randomStartProgenyTail (R : ℝ) (n : ℕ) : ℝ :=
  ∫ e in Set.Iio R, criticalProgenyTailStart (R - e) n
    ∂expMeasure (sharedShiftCriticalRate 2)

/-- The one-branch tail as the real probability under the product of its exponential clock and
reproduction-field laws. -/
theorem randomStartProgenyTail_eq_prod_tail (R : ℝ) (n : ℕ) :
    randomStartProgenyTail R n =
      (((expMeasure (sharedShiftCriticalRate 2)).prod
        (fieldLaw sharedShiftCriticalBinaryLaw))
        {z | (n : ℝ≥0∞) < if z.1 < R then
          totalSurvivingProgeny (R - z.1) z.2 else 0}).toReal := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  let S := {z : ℝ × ReproductionField | (n : ℝ≥0∞) < if z.1 < R then
    totalSurvivingProgeny (R - z.1) z.2 else 0}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (RandomStartProgenyTail.measurable_gatedProgeny R)
  have hm : Measurable (fun e : ℝ => (fieldLaw sharedShiftCriticalBinaryLaw)
      (Prod.mk e ⁻¹' S)) := measurable_measure_prodMk_left hS
  rw [randomStartProgenyTail,
    Measure.prod_apply (μ := expMeasure (sharedShiftCriticalRate 2))
      (ν := fieldLaw sharedShiftCriticalBinaryLaw) hS,
    ← integral_toReal hm.aemeasurable (Measure.ae_measure_lt_top hS (measure_ne_top _ _)),
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with e
  by_cases he : e < R <;>
    simp [criticalProgenyTailStart, S, Set.indicator, he]


/-- The limiting random-start weight `G(R)`, obtained by averaging the fixed-start weight over the
same strictly gated infection clock.  For `R ≤ 0`, the exponential support and strict gate make
this weight zero. -/
def criticalRandomStartWeight (R : ℝ) : ℝ :=
  ∫ e in Set.Iio R, criticalFixedStartWeight (R - e)
    ∂expMeasure (sharedShiftCriticalRate 2)

/-- The random-start tail probability is measurable in the recovery time. -/
theorem measurable_randomStartProgenyTail (n : ℕ) :
    Measurable (fun R : ℝ => randomStartProgenyTail R n) := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  have hm : Measurable (fun p : ℝ × ℝ => (Set.Iio p.1).indicator
      (fun e => criticalProgenyTailStart (p.1 - e) n) p.2) := by
    apply Measurable.indicator _ (measurableSet_lt measurable_snd measurable_fst)
    exact (measurable_criticalProgenyTailStart n).comp (measurable_fst.sub measurable_snd)
  unfold randomStartProgenyTail
  rw [show (fun R : ℝ => ∫ e in Set.Iio R, criticalProgenyTailStart (R - e) n
      ∂expMeasure (sharedShiftCriticalRate 2)) =
      (fun R : ℝ => ∫ e, (Set.Iio R).indicator
        (fun e => criticalProgenyTailStart (R - e) n) e
          ∂expMeasure (sharedShiftCriticalRate 2)) by
    funext R
    rw [integral_indicator measurableSet_Iio]]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The random-start limiting weight is measurable. -/
theorem measurable_criticalRandomStartWeight :
    Measurable criticalRandomStartWeight := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  have hm : Measurable (fun p : ℝ × ℝ => (Set.Iio p.1).indicator
      (fun e => criticalFixedStartWeight (p.1 - e)) p.2) := by
    apply Measurable.indicator _ (measurableSet_lt measurable_snd measurable_fst)
    unfold criticalFixedStartWeight
    apply Measurable.ite (measurableSet_le measurable_const (measurable_fst.sub measurable_snd))
    · fun_prop
    · exact measurable_const
  unfold criticalRandomStartWeight
  rw [show (fun R : ℝ => ∫ e in Set.Iio R, criticalFixedStartWeight (R - e)
      ∂expMeasure (sharedShiftCriticalRate 2)) =
      (fun R : ℝ => ∫ e, (Set.Iio R).indicator
        (fun e => criticalFixedStartWeight (R - e)) e
          ∂expMeasure (sharedShiftCriticalRate 2)) by
    funext R
    rw [integral_indicator measurableSet_Iio]]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- A nonpositive recovery time gives zero gated progeny tail. -/
theorem randomStartProgenyTail_of_nonpos {R : ℝ} (hR : R ≤ 0) (n : ℕ) :
    randomStartProgenyTail R n = 0 := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  apply integral_eq_zero_of_ae
  have henonneg :
      ∀ᵐ e ∂(expMeasure (sharedShiftCriticalRate 2)).restrict (Set.Iio R), 0 ≤ e :=
    (ae_restrict_iff' measurableSet_Iio).mpr
      ((BGW.Probability.expMeasure_ae_nonneg
        (sharedShiftCriticalRate_pos (d := 2) (by norm_num))).mono fun _ he _ => he)
  filter_upwards [ae_restrict_mem measurableSet_Iio, henonneg] with e heR he
  change e < R at heR
  exfalso
  linarith

/-- A nonpositive recovery time gives zero random-start limiting weight. -/
theorem criticalRandomStartWeight_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    criticalRandomStartWeight R = 0 := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  apply integral_eq_zero_of_ae
  have henonneg :
      ∀ᵐ e ∂(expMeasure (sharedShiftCriticalRate 2)).restrict (Set.Iio R), 0 ≤ e :=
    (ae_restrict_iff' measurableSet_Iio).mpr
      ((BGW.Probability.expMeasure_ae_nonneg
        (sharedShiftCriticalRate_pos (d := 2) (by norm_num))).mono fun _ he _ => he)
  filter_upwards [ae_restrict_mem measurableSet_Iio, henonneg] with e heR he
  change e < R at heR
  exfalso
  linarith

/-- The clock average has the displayed universal closed form, including its zero nonpositive
case. -/
theorem criticalRandomStartWeight_eq (R : ℝ) :
    criticalRandomStartWeight R =
      (1 + Real.sqrt 2) * sharedShiftCriticalRate 2 * max R 0 *
        Real.exp ((Real.sqrt 2 - 1) * R) := by
  have hLam : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hLam
  have ha : sharedShiftCriticalTilt 2 + sharedShiftCriticalRate 2 = 2 - Real.sqrt 2 := by
    rw [sharedShiftCriticalTilt_eq]
    have hrate : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
      unfold sharedShiftCriticalRate
      norm_num
    rw [hrate]
    linarith
  unfold criticalRandomStartWeight criticalFixedStartWeight
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    exact sub_eq_iff_eq_add.mpr (by linarith)
  simp_rw [← ha, htilt]
  rw [RandomStartProgenyTail.integral_clock_fixed_weight_eq
    (C := 1 + Real.sqrt 2) (ρ := Real.sqrt 2 - 1) (lam := sharedShiftCriticalRate 2)
    (R := R) hLam]
  by_cases hR : 0 ≤ R
  · simp only [hR, ite_true, max_eq_left]
  · have hR' : R ≤ 0 := le_of_not_ge hR
    simp [hR, max_eq_right hR']


private theorem normalized_randomStartProgenyTail_le {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw sharedShiftCriticalBinaryLaw
        {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt 2 * x) /
          (n * Real.log n ^ 2))) {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : 2 ≤ n) :
    (n * Real.log n ^ 2) * randomStartProgenyTail R n ≤
      C * (R + 1) * Real.exp (sharedShiftCriticalTilt 2 * R) := by
  have hlam : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hlam
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hρ : 0 < sharedShiftCriticalTilt 2 := by
    unfold sharedShiftCriticalTilt
    norm_num
    nlinarith
  let w : ℕ → ℝ := fun n => n * Real.log n ^ 2
  let B : ℝ → ℝ := fun _ => C * (R + 1) * Real.exp (sharedShiftCriticalTilt 2 * R)
  have hw : 0 < w n := by
    dsimp [w]
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact mul_pos (lt_trans zero_lt_one hnR) (pow_pos (Real.log_pos hnR) 2)
  have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos
    (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))).ne'
  have hnorm (e : ℝ) (he : 0 ≤ e) (heR : e < R) :
      w n * criticalProgenyTailStart (R - e) n ≤
        C * (R - e + 1) * Real.exp (sharedShiftCriticalTilt 2 * (R - e)) := by
    have hP := hbound (R - e) (sub_nonneg.mpr heR.le) n hn
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    have ht' := mul_le_mul_of_nonneg_left ht hw.le
    refine ht'.trans_eq ?_
    dsimp [w, criticalProgenyTailStart]
    field_simp [hw.ne', hlog]
  have hBbound (e : ℝ) (he : 0 ≤ e) (heR : e < R) :
      w n * criticalProgenyTailStart (R - e) n ≤ B e := by
    refine (hnorm e he heR).trans ?_
    have hleft : C * (R - e + 1) * Real.exp (sharedShiftCriticalTilt 2 * (R - e)) ≤
        C * (R + 1) * Real.exp (sharedShiftCriticalTilt 2 * R) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      · apply Real.exp_le_exp.mpr
        simpa only [mul_sub] using
          sub_le_self (sharedShiftCriticalTilt 2 * R) (mul_nonneg hρ.le he)
      · positivity
      · positivity
    simpa only [B] using hleft
  have hBint : Integrable B (expMeasure (sharedShiftCriticalRate 2)) := by
    dsimp [B]
    exact integrable_const _
  have htail_nonneg (x : ℝ) : 0 ≤ criticalProgenyTailStart x n := by
    unfold criticalProgenyTailStart
    exact ENNReal.toReal_nonneg
  have htail_one (x : ℝ) : criticalProgenyTailStart x n ≤ 1 := by
    unfold criticalProgenyTailStart
    calc
      _ ≤ (fieldLaw sharedShiftCriticalBinaryLaw Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp
  have htailmeas : AEStronglyMeasurable
      (fun e => w n * criticalProgenyTailStart (R - e) n)
      (expMeasure (sharedShiftCriticalRate 2)) := by
    exact (measurable_const.mul ((measurable_criticalProgenyTailStart n).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have htailint : IntegrableOn (fun e => w n * criticalProgenyTailStart (R - e) n)
      (Set.Iio R) (expMeasure (sharedShiftCriticalRate 2)) := by
    have hwhole : Integrable (fun e => w n * criticalProgenyTailStart (R - e) n)
        (expMeasure (sharedShiftCriticalRate 2)) := by
      apply Integrable.of_bound htailmeas (w n)
      filter_upwards with e
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (htail_nonneg (R - e)))]
      exact mul_le_of_le_one_right hw.le (htail_one (R - e))
    exact hwhole.integrableOn
  have hle : (∫ e in Set.Iio R, w n * criticalProgenyTailStart (R - e) n
      ∂expMeasure (sharedShiftCriticalRate 2)) ≤
      ∫ e in Set.Iio R, B e ∂expMeasure (sharedShiftCriticalRate 2) := by
    apply setIntegral_mono_on_ae htailint hBint.integrableOn measurableSet_Iio
    filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
    intro heR
    exact hBbound e he heR
  rw [randomStartProgenyTail, ← integral_const_mul]
  change (∫ e in Set.Iio R, w n * criticalProgenyTailStart (R - e) n
    ∂expMeasure (sharedShiftCriticalRate 2)) ≤ _
  refine hle.trans ((integral_mono_measure Measure.restrict_le_self (ae_of_all _
    (fun _ => mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.exp_pos _).le)) hBint).trans_eq ?_)
  simp

/-- Under the explicit AHZ premise, averaging the normalized fixed-start tail over the infection
clock gives the normalized random-start asymptotic.  `critical_binary_progeny_tail_le` supplies
the domination. -/
theorem tendsto_randomStartProgenyTail_mul
    (R : ℝ) (hAHZ : AHZCriticalBinaryFixedStartTail) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * randomStartProgenyTail R n)
      atTop (𝓝 (criticalRandomStartWeight R)) := by
  by_cases hR0 : R ≤ 0
  · simp only [randomStartProgenyTail_of_nonpos hR0,
      criticalRandomStartWeight_of_nonpos hR0, mul_zero]
    exact tendsto_const_nhds
  have hR : 0 < R := lt_of_not_ge hR0
  obtain ⟨C, hC, hbound⟩ := critical_binary_progeny_tail_le
  have hlam : 0 < sharedShiftCriticalRate 2 :=
    sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hlam
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hρ : 0 < sharedShiftCriticalTilt 2 := by
    unfold sharedShiftCriticalTilt
    norm_num
    nlinarith
  let w : ℕ → ℝ := fun n => n * Real.log n ^ 2
  let B : ℝ → ℝ := fun _ => C * (R + 1) * Real.exp (sharedShiftCriticalTilt 2 * R)
  have hBint : Integrable B (expMeasure (sharedShiftCriticalRate 2)) := by
    dsimp [B]
    exact integrable_const _
  have hnorm (e : ℝ) (he : 0 ≤ e) (heR : e < R) {n : ℕ} (hn : 2 ≤ n) :
      w n * criticalProgenyTailStart (R - e) n ≤
        C * (R - e + 1) * Real.exp (sharedShiftCriticalTilt 2 * (R - e)) := by
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hnR).ne'
    have hw : 0 < w n := by
      dsimp [w]
      exact mul_pos (lt_trans zero_lt_one hnR) (pow_pos (Real.log_pos hnR) 2)
    have hP := hbound (R - e) (sub_nonneg.mpr heR.le) n hn
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    have ht' := mul_le_mul_of_nonneg_left ht hw.le
    refine ht'.trans_eq ?_
    dsimp [w, criticalProgenyTailStart]
    field_simp [hw.ne', hlog]
  have hBbound (e : ℝ) (he : 0 ≤ e) (heR : e < R) {n : ℕ} (hn : 2 ≤ n) :
      ‖(Set.Iio R).indicator
        (fun e => w n * criticalProgenyTailStart (R - e) n) e‖ ≤ B e := by
    have hw : 0 < w n := by
      have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      dsimp [w]
      exact mul_pos (lt_trans zero_lt_one hnR) (pow_pos (Real.log_pos hnR) 2)
    simp only [Set.indicator, heR, Set.mem_Iio, ite_true]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le (by
      unfold criticalProgenyTailStart
      exact ENNReal.toReal_nonneg))]
    refine (hnorm e he heR hn).trans ?_
    have hleft : C * (R - e + 1) * Real.exp (sharedShiftCriticalTilt 2 * (R - e)) ≤
        C * (R + 1) * Real.exp (sharedShiftCriticalTilt 2 * R) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      · apply Real.exp_le_exp.mpr
        simpa only [mul_sub] using
          sub_le_self (sharedShiftCriticalTilt 2 * R) (mul_nonneg hρ.le he)
      · positivity
      · positivity
    exact hleft.trans (by simpa only [B] using le_rfl)
  have hlim : Tendsto (fun n => ∫ e,
      (Set.Iio R).indicator (fun e => w n * criticalProgenyTailStart (R - e) n) e
        ∂expMeasure (sharedShiftCriticalRate 2)) atTop
      (𝓝 (∫ e, (Set.Iio R).indicator (fun e => criticalFixedStartWeight (R - e)) e
        ∂expMeasure (sharedShiftCriticalRate 2))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards with n
      apply Measurable.aestronglyMeasurable
      apply Measurable.indicator _ measurableSet_Iio
      exact measurable_const.mul ((measurable_criticalProgenyTailStart n).comp
        (measurable_const.sub measurable_id))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
      by_cases heR : e < R
      · exact hBbound e he heR hn
      · simp [Set.indicator, heR, B]
        positivity
    · exact hBint
    · filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
      by_cases heR : e < R
      · have hlocal := hAHZ (R - e) (sub_nonneg.mpr heR.le)
        simpa only [Set.indicator, heR, Set.mem_Iio, ite_true] using hlocal
      · simp [Set.indicator, heR]
  have hind (n : ℕ) :
      (Set.Iio R).indicator (fun e => w n * criticalProgenyTailStart (R - e) n) =
        (w n) • (Set.Iio R).indicator (fun e => criticalProgenyTailStart (R - e) n) := by
    funext e
    by_cases heR : e < R <;> simp [Set.indicator, heR, w]
  simp_rw [hind] at hlim
  unfold randomStartProgenyTail criticalRandomStartWeight
  simp_rw [← integral_indicator measurableSet_Iio, ← integral_const_mul]
  exact hlim

/-! ## Finite independent sums of almost-surely finite counts -/

/-- For independent, almost-surely finite nonnegative extended-real variables with normalized
marginal tail limits `κ i`, a deterministic natural offset plus their finite sum has normalized
tail limit `∑ i, κ i`.  The product law encodes independence, and almost-sure finiteness excludes
an infinite atom.  The a.e.-finiteness premise is implied by `htail` but retained as a direct proof
input.  Empty families and zero coefficients are allowed. -/
theorem tendsto_mul_pi_add_sum_tail {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)]
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) (κ : ι → ℝ)
    (htail : ∀ i, Tendsto
      (fun n : ℕ => (n * Real.log n ^ 2) * (μ i {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 (κ i))) (a : ℕ) :
    Tendsto
      (fun n : ℕ => (n * Real.log n ^ 2) *
        (Measure.pi μ {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}).toReal)
      atTop (𝓝 (∑ i, κ i)) := by
  have ht (i : ι) : Tendsto (fun n : ℕ =>
      RandomStartProgenyTail.weight n *
        RandomStartProgenyTail.tail (μ i) n) atTop (𝓝 (κ i)) := by
    simpa only [RandomStartProgenyTail.tail, RandomStartProgenyTail.weight,
      Measure.real] using htail i
  have hzero := RandomStartProgenyTail.tendsto_pi_sum_tail μ hfin κ ht
  let S := (Measure.pi μ).map (fun z => ∑ i, z i)
  have hsum : Measurable (fun z : (ι → ℝ≥0∞) => ∑ i, z i) := by fun_prop
  have hmap (n : ℕ) : S {z | (n : ℝ≥0∞) < z} =
      Measure.pi μ {z | (n : ℝ≥0∞) < ∑ i, z i} := by
    exact Measure.map_apply (μ := Measure.pi μ) hsum (by measurability)
  have hzero' : Tendsto (fun n : ℕ => RandomStartProgenyTail.weight n *
      (S {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 (∑ i, κ i)) := by
    apply Tendsto.congr' ?_ (by simpa only [RandomStartProgenyTail.weight] using hzero)
    filter_upwards with n
    simp only [RandomStartProgenyTail.weight]
    exact congrArg (fun p : ℝ≥0∞ => (n : ℝ) * Real.log n ^ 2 * p.toReal) (hmap n).symm
  have hmap_shift (n : ℕ) : S {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + z} =
      Measure.pi μ {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i} := by
    exact Measure.map_apply (μ := Measure.pi μ) hsum (by measurability)
  have hshift := RandomStartProgenyTail.tendsto_weight_mul_add_const_tail a S hzero'
  apply Tendsto.congr' ?_ (by simpa only [RandomStartProgenyTail.weight] using hshift)
  filter_upwards with n
  exact congrArg (fun p : ℝ≥0∞ => (n : ℝ) * Real.log n ^ 2 * p.toReal) (hmap_shift n)

/-! ## Conditioning on the entire recovery vector -/

/-- Conditional on a fixed recovery vector `R`, the real product-law tail of `a` plus the gated
branch progenies.  Clocks and reproduction fields are independent across and within branches. -/
def conditionalBoundaryProgenyTail {ι : Type*} [Fintype ι]
    (R : ι → ℝ) (a n : ℕ) : ℝ :=
  (Measure.pi (fun _ : ι =>
      (expMeasure (sharedShiftCriticalRate 2)).prod
        (fieldLaw sharedShiftCriticalBinaryLaw))
    {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
      ∑ i, if (z i).1 < R i then
        totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal

/-- The conditional boundary tail is measurable in the whole recovery vector. -/
theorem measurable_conditionalBoundaryProgenyTail {ι : Type*} [Fintype ι]
    (a n : ℕ) :
    Measurable (fun R : ι → ℝ => conditionalBoundaryProgenyTail R a n) := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  let X := (ι → ℝ) × (ι → ℝ × ReproductionField)
  have hg (i : ι) : Measurable (fun p : X =>
      if (p.2 i).1 < p.1 i then
        totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) := by
    have hi : Measurable (fun p : X => (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact RandomStartProgenyTail.measurable_gatedProgeny_joint.comp hi
  have hn : Measurable (fun p : X => (a : ℝ≥0∞) + ∑ i,
      if (p.2 i).1 < p.1 i then
        totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) :=
    (Finset.measurable_fun_sum _ fun i _ => hg i).const_add _
  exact (measurable_measure_prodMk_left
    (measurableSet_lt (measurable_const (a := (n : ℝ≥0∞))) hn)).ennreal_toReal

/-- On a unique index type with zero deterministic offset, the conditional boundary tail is the
one-branch random-start tail at the unique recovery coordinate. -/
theorem conditionalBoundaryProgenyTail_of_unique {ι : Type*} [Unique ι]
    (R : ι → ℝ) (n : ℕ) :
    conditionalBoundaryProgenyTail R 0 n =
      randomStartProgenyTail (R default) n := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  let μ : ι → Measure (ℝ × ReproductionField) := fun _ =>
    (expMeasure (sharedShiftCriticalRate 2)).prod (fieldLaw sharedShiftCriticalBinaryLaw)
  let S := {z : ℝ × ReproductionField | (n : ℝ≥0∞) <
    if z.1 < R default then totalSurvivingProgeny (R default - z.1) z.2 else 0}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (RandomStartProgenyTail.measurable_gatedProgeny (R default))
  rw [randomStartProgenyTail_eq_prod_tail]
  change conditionalBoundaryProgenyTail R 0 n = (μ default S).toReal
  have heval := measurePreserving_eval μ (default : ι)
  rw [← heval.map_eq, Measure.map_apply heval.measurable hS]
  simp only [conditionalBoundaryProgenyTail, Nat.cast_zero, zero_add, Fintype.sum_unique]
  rfl

/-- Under the AHZ premise, the conditional normalized boundary tail tends to the sum of the
one-branch weights.  The recovery coordinates may have arbitrary dependence because they are fixed
before the product law is taken. -/
theorem tendsto_conditionalBoundaryProgenyTail_mul {ι : Type*} [Fintype ι]
    (R : ι → ℝ) (hAHZ : AHZCriticalBinaryFixedStartTail) (a : ℕ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * conditionalBoundaryProgenyTail R a n)
      atTop (𝓝 (∑ i, criticalRandomStartWeight (R i))) := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  let Q : Measure (ℝ × ReproductionField) :=
    (expMeasure (sharedShiftCriticalRate 2)).prod (fieldLaw sharedShiftCriticalBinaryLaw)
  let g : ι → (ℝ × ReproductionField) → ℝ≥0∞ := fun i z =>
    if z.1 < R i then totalSurvivingProgeny (R i - z.1) z.2 else 0
  have hg (i : ι) : Measurable (g i) := by
    exact RandomStartProgenyTail.measurable_gatedProgeny (R i)
  let μ : ι → Measure ℝ≥0∞ := fun i => Q.map (g i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) := by
    dsimp [μ]
    infer_instance
  have hmapped (i : ι) (n : ℕ) :
      μ i {z | (n : ℝ≥0∞) < z} = Q {z | (n : ℝ≥0∞) < g i z} := by
    dsimp [μ]
    exact Measure.map_apply (μ := Q) (hg i) (measurableSet_lt measurable_const measurable_id)
  have htail (i : ι) : Tendsto (fun n : ℕ =>
      RandomStartProgenyTail.weight n * RandomStartProgenyTail.tail (μ i) n)
      atTop (𝓝 (criticalRandomStartWeight (R i))) := by
    have h := tendsto_randomStartProgenyTail_mul (R i) hAHZ
    simp_rw [randomStartProgenyTail_eq_prod_tail] at h
    apply Tendsto.congr' ?_ h
    filter_upwards with n
    simp only [RandomStartProgenyTail.weight]
    exact congrArg (fun p : ℝ≥0∞ => (n : ℝ) * Real.log n ^ 2 * p.toReal) (hmapped i n).symm
  have hfin (i : ι) : ∀ᵐ z ∂μ i, z ≠ ⊤ := by
    have htop : MeasurableSet {z : ℝ≥0∞ | z ≠ ⊤} :=
      (measurableSet_singleton (⊤ : ℝ≥0∞)).compl
    apply (ae_map_iff (hg i).aemeasurable htop).mpr
    apply (Measure.ae_prod_iff_ae_ae (htop.preimage (hg i))).mpr
    filter_upwards with e
    by_cases he : e < R i
    · simpa only [g, he, ite_true] using ae_totalSurvivingProgeny_ne_top (R i - e)
    · simp [g, he, ENNReal.zero_ne_top]
  have h := tendsto_mul_pi_add_sum_tail μ hfin
    (fun i => criticalRandomStartWeight (R i)) htail a
  let G : (ι → ℝ × ReproductionField) → (ι → ℝ≥0∞) := fun z i => g i (z i)
  have hmap : Measure.pi μ = (Measure.pi (fun _ : ι => Q)).map G :=
    (Measure.pi_map_pi (fun i => (hg i).aemeasurable)).symm
  have hmg : Measurable G :=
    measurable_pi_iff.mpr fun i => (hg i).comp (measurable_pi_apply i)
  apply Tendsto.congr' ?_ h
  filter_upwards with n
  let A : Set (ι → ℝ≥0∞) := {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by
    exact (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).const_add _)
  change (n * Real.log n ^ 2) * (Measure.pi μ A).toReal =
    (n * Real.log n ^ 2) * conditionalBoundaryProgenyTail R a n
  rw [hmap, Measure.map_apply hmg hA]
  rfl

/-! ## Integration over an arbitrary joint recovery law -/

/-- The unconditional boundary tail obtained by integrating the conditional tail over an arbitrary
joint probability law `ρ`; no product structure is imposed on `ρ`.  The conditional tail is
measurable and bounded between zero and one, so the probability law supplies integrability. -/
@[nolint unusedArguments]
def boundaryRecoveryProgenyTail {ι : Type*} [Fintype ι]
    (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (a n : ℕ) : ℝ :=
  ∫ R, conditionalBoundaryProgenyTail R a n ∂ρ

/-- Under the AHZ premise, nonnegative recovery support and integrability of the explicit majorant
of `critical_binary_progeny_tail_le`, the normalized unconditional boundary tail tends to the
integrated sum of one-branch weights. -/
theorem tendsto_boundaryRecoveryProgenyTail_mul {ι : Type*} [Fintype ι]
    (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (a : ℕ)
    (hAHZ : AHZCriticalBinaryFixedStartTail)
    (hsupport : ∀ᵐ R ∂ρ, ∀ i, 0 ≤ R i)
    (hmajorant : Integrable
      (fun R => ∑ i, (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i)) ρ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * boundaryRecoveryProgenyTail ρ a n)
      atTop (𝓝 (∫ R, ∑ i, criticalRandomStartWeight (R i) ∂ρ)) := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (d := 2) (by norm_num))
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
      have hlim : Tendsto (fun n : ℕ => ∫ R : ι → ℝ,
          (n * Real.log n ^ 2) * conditionalBoundaryProgenyTail R a n ∂ρ)
          atTop (𝓝 0) := by
        apply Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
        filter_upwards [eventually_gt_atTop a] with n hn
        symm
        apply integral_eq_zero_of_ae
        filter_upwards with R
        have hn' : ¬(n : ℝ≥0∞) < (a : ℝ≥0∞) := by
          exact not_lt_of_ge (by exact_mod_cast hn.le)
        simp [conditionalBoundaryProgenyTail, hn']
      simpa only [boundaryRecoveryProgenyTail, integral_const_mul,
        Finset.univ_eq_empty, Finset.sum_empty, mul_zero, integral_zero] using hlim
  | inr hnonempty =>
      let K := Fintype.card ι
      have hK : 0 < K := Fintype.card_pos
      obtain ⟨D, hD, hDratio⟩ := RandomStartProgenyTail.exists_weight_ratio_sub_div_bound a K hK
      obtain ⟨C, hC, hbtail⟩ := critical_binary_progeny_tail_le
      let B : (ι → ℝ) → ℝ := fun R => D * C * ∑ i,
        (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i)
      have hBint : Integrable B ρ := hmajorant.const_mul (D * C)
      have hpoint (R : ι → ℝ) : Tendsto (fun n : ℕ =>
          (n * Real.log n ^ 2) * conditionalBoundaryProgenyTail R a n)
          atTop (𝓝 (∑ i, criticalRandomStartWeight (R i))) :=
        tendsto_conditionalBoundaryProgenyTail_mul R hAHZ a
      let Q : Measure (ℝ × ReproductionField) :=
        (expMeasure (sharedShiftCriticalRate 2)).prod (fieldLaw sharedShiftCriticalBinaryLaw)
      let g : (ι → ℝ) → ι → (ℝ × ReproductionField) → ℝ≥0∞ := fun R i z =>
        if z.1 < R i then totalSurvivingProgeny (R i - z.1) z.2 else 0
      have hg (R : ι → ℝ) (i : ι) : Measurable (g R i) := by
        exact RandomStartProgenyTail.measurable_gatedProgeny (R i)
      let μ : (ι → ℝ) → ι → Measure ℝ≥0∞ := fun R i => Q.map (g R i)
      let _ (R : ι → ℝ) (i : ι) : IsProbabilityMeasure (μ R i) := by
        dsimp [μ]
        infer_instance
      have hbound (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i) {n : ℕ} (hn : a + 2 * K ≤ n) :
          (n * Real.log n ^ 2) * conditionalBoundaryProgenyTail R a n ≤ B R := by
        let q := (n - a) / K
        have hq : 2 ≤ q := by
          dsimp [q]
          apply Nat.le_div_iff_mul_le hK |>.mpr
          omega
        have hwq : 0 < (q : ℝ) * Real.log q ^ 2 := by
          have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
          exact mul_pos (lt_trans zero_lt_one hqR) (pow_pos (Real.log_pos hqR) 2)
        have hlogq : Real.log (q : ℝ) ≠ 0 := by
          have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
          exact (Real.log_pos hqR).ne'
        let G : (ι → ℝ × ReproductionField) → ι → ℝ≥0∞ := fun z i => g R i (z i)
        have hmg : Measurable G := by
          apply measurable_pi_iff.mpr
          intro i
          exact (hg R i).comp (measurable_pi_apply i)
        have hmap : Measure.pi (μ R) = (Measure.pi (fun _ : ι => Q)).map G :=
          (Measure.pi_map_pi (fun i => (hg R i).aemeasurable)).symm
        let A : Set (ι → ℝ≥0∞) := {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}
        have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
        have hcond : conditionalBoundaryProgenyTail R a n =
            (Measure.pi (μ R) A).toReal := by
          unfold conditionalBoundaryProgenyTail
          rw [hmap, Measure.map_apply hmg hA]
          rfl
        have hsubset : A ⊆ ⋃ i, {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i} := by
          intro z hz
          change (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i at hz
          have han : (a : ℝ≥0∞) ≤ n := by exact_mod_cast (show a ≤ n by omega)
          have hna : (n : ℝ≥0∞) - (a : ℝ≥0∞) < ∑ i, z i :=
            (ENNReal.sub_lt_iff_lt_right (ENNReal.natCast_ne_top a) han).mpr
              (by simpa only [add_comm] using hz)
          have hKq : (K : ℝ≥0∞) * q ≤ (n : ℝ≥0∞) - a := by
            have hnat : K * q ≤ n - a := by
              dsimp [q]
              simpa [Nat.mul_comm] using Nat.div_mul_le_self (n - a) K
            rw [← ENNReal.natCast_sub]
            exact_mod_cast hnat
          have hlt : (K : ℝ≥0∞) * q < ∑ i, z i := hKq.trans_lt hna
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          by_contra hall
          have hsum : (∑ i, z i) ≤ (K : ℝ≥0∞) * q := by
            calc
              _ ≤ ∑ _i : ι, (q : ℝ≥0∞) :=
                Finset.sum_le_sum (fun i _ => le_of_not_gt fun hi => hall ⟨i, hi⟩)
              _ = (K : ℝ≥0∞) * q := by simp [K]
          exact (not_lt_of_ge hsum) hlt
        have heval (i : ι) :
            (Measure.pi (μ R)) {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i} =
              μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z} := by
          have hproj := measurePreserving_eval (μ R) i
          have hs : MeasurableSet {z : ℝ≥0∞ | (q : ℝ≥0∞) < z} :=
            measurableSet_lt measurable_const measurable_id
          rw [← hproj.map_eq, Measure.map_apply hproj.measurable hs]
          rfl
        have hmeasure : (Measure.pi (μ R)).real A ≤
            ∑ i, (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal := by
          calc
            _ ≤ (Measure.pi (μ R)).real
                (⋃ i, {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i}) :=
              measureReal_mono hsubset
            _ ≤ ∑ i, (Measure.pi (μ R)).real
                {z : ι → ℝ≥0∞ | (q : ℝ≥0∞) < z i} :=
              measureReal_iUnion_fintype_le _
            _ = _ := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [Measure.real]
              rw [heval i]
        have hmarg (i : ι) : (q * Real.log q ^ 2) *
            (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal ≤
            C * (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i) := by
          have hb := normalized_randomStartProgenyTail_le hC hbtail (hR i) hq
          rw [randomStartProgenyTail_eq_prod_tail] at hb
          have hs : MeasurableSet {z : ℝ≥0∞ | (q : ℝ≥0∞) < z} :=
            measurableSet_lt measurable_const measurable_id
          dsimp only [μ]
          rw [Measure.map_apply (hg R i) hs]
          exact hb
        rw [hcond]
        change (n * Real.log n ^ 2) * (Measure.pi (μ R)).real A ≤ B R
        calc
          _ ≤ (n * Real.log n ^ 2) *
              ∑ i, (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal :=
            mul_le_mul_of_nonneg_left hmeasure (by positivity)
          _ = ∑ i, ((n * Real.log n ^ 2) / (q * Real.log q ^ 2)) *
              ((q * Real.log q ^ 2) *
                (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            field_simp [hwq.ne', hlogq]
          _ ≤ ∑ i, D * (C * (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i)) := by
            apply Finset.sum_le_sum
            intro i _
            calc
              _ ≤ D * ((q * Real.log q ^ 2) *
                (μ R i {z : ℝ≥0∞ | (q : ℝ≥0∞) < z}).toReal) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                simpa only [RandomStartProgenyTail.weight] using hDratio n
              _ ≤ D * (C * (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i)) :=
                mul_le_mul_of_nonneg_left (hmarg i) hD
          _ = B R := by simp [B, Finset.mul_sum, mul_assoc]
      have hlim := tendsto_integral_filter_of_dominated_convergence B
        (f := fun R => ∑ i, criticalRandomStartWeight (R i))
        (F := fun (n : ℕ) R => (n * Real.log n ^ 2) * conditionalBoundaryProgenyTail R a n)
        (μ := ρ) (l := atTop) ?_ ?_ hBint ?_
      · simpa only [boundaryRecoveryProgenyTail, ← integral_const_mul] using hlim
      · filter_upwards with n
        exact (measurable_const.mul
          (measurable_conditionalBoundaryProgenyTail a n)).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (a + 2 * K)] with n hn
        filter_upwards [hsupport] with R hR
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (by unfold conditionalBoundaryProgenyTail; positivity))]
        exact hbound R hR hn
      · filter_upwards with R
        exact hpoint R


/-! ## Explicit Gamma boundary weights -/

/-- The mean random-start weight at a Gamma recovery time of shape `k + 1` and rate one. -/
def criticalBoundaryStartWeight (k : ℕ) : ℝ :=
  ∫ R, criticalRandomStartWeight R ∂gammaMeasure (k + 1) 1

/-- The closed form of the binary boundary weight at depth `k + 1` of [Kortchemski2013], proof of
Theorem `tail2(i)`.  At `k = 0` this is `(1 + √2)/2`, so the two depth-one children at the
root-only boundary contribute `1 + √2`. -/
theorem criticalBoundaryStartWeight_eq (k : ℕ) :
    criticalBoundaryStartWeight k =
      (1 + Real.sqrt 2) * (k + 1) / (2 * (2 - Real.sqrt 2) ^ k) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hρ : sharedShiftCriticalTilt 2 < 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    nlinarith
  have hrate : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
    unfold sharedShiftCriticalRate
    norm_num
  have hLam : sharedShiftCriticalRate 2 = (2 - Real.sqrt 2) ^ 2 / 2 := by
    rw [hrate]
    nlinarith
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    ring
  have heq (R : ℝ) : criticalRandomStartWeight R =
      ((1 + Real.sqrt 2) * sharedShiftCriticalRate 2) *
        (max R 0 * Real.exp (sharedShiftCriticalTilt 2 * R)) := by
    rw [criticalRandomStartWeight_eq, htilt]
    ring
  simp_rw [criticalBoundaryStartWeight, heq]
  rw [integral_const_mul]
  have hform : (fun R : ℝ => max R 0 * Real.exp (sharedShiftCriticalTilt 2 * R)) =
      (fun R : ℝ => if 0 ≤ R then R * Real.exp (sharedShiftCriticalTilt 2 * R) else 0) := by
    funext R
    by_cases hR : 0 ≤ R
    · simp [hR]
    · have hR' := le_of_not_ge hR
      simp [hR, hR']
  rw [hform, RandomStartProgenyTail.integral_gamma_first_exp_moment k hρ]
  rw [htilt, hLam, show 1 - (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 by ring]
  have ha : 2 - Real.sqrt 2 ≠ 0 := by nlinarith
  field_simp [ha, pow_ne_zero _ ha]
  ring

end BGW.BranchingRandomWalk
