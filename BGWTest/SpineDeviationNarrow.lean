/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.SpineDeviation
public import BGW.Combinatorics.Dissection.Geodesic

/-!
# Narrow consumer of the [CurienHaasKortchemski2015] spinal deviation interface

Checks for
`BGW.Probability.MarkovAdditive.ExponentialDeviation` and the adapter
`BGW.Combinatorics.Dissection.SpineDeviation`:

1. the deterministic layer: the empty run, a tie, an orientation switch, both directions of the
   L/R collapse, a valid and an invalid spinal pair, and the trajectory API at times zero and one;
2. the generic supplier on an absorbing-`D` kernel (`p=0`, `q=1/2`) and on an irreducible kernel,
   both with an independent unbounded two-sided geometric reward, from both drivers and for both
   tails;
3. the raw start `(0,L)` of the spinal run and the iid branch for `μ_I=(2/3)δ_0+(1/3)δ_3`;
4. the kernel rows, centers `2/3` and `13/25`, and the driven stationary masses `4/5`, `1/5` of
   `μ_D=(3/5)δ_0+(1/5)δ_2+(1/5)δ_3`, with the balance, invariance and expectation equations;
5. the final deviation theorem for both laws at `ε=1/6`, with both tails of positive probability,
   and empty fixture events at `ε=1`;
6. a joint use of `explorationHeight` and the geodesic comparison.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace BGWTest

open BGW.Probability.MarkovAdditive
open BGW.Combinatorics.Dissection
open BGW.Spine

/-! ## 1. The deterministic layer -/

/-- A constant valid spinal-step fixture for the public exploration run. -/
def validSpinalSteps : ℕ → SpineStep := fun _ => ⟨(3, 2), by omega⟩

example (g d : ℕ → ℕ) : explorationSum g d 0 = 0 := by
  simp [explorationSum, explorationRun]

example : explorationStep .L 2 1 = (2, .U) := by decide
example : explorationStep .L 3 0 = (1, .R) := by decide
example : explorationStep .R 0 3 = (1, .L) := by decide
example : collapsedDrivingPosition .L = .D := rfl
example : collapsedDrivingPosition .R = .D := rfl
example : collapsedDrivingPosition .U = .U := rfl
example : spinalExplorationRun validSpinalSteps 0 = (0, .L) := rfl
example : spinalExplorationRun validSpinalSteps 1 = (1, .L) := by decide

/-- A local copy of the ancestral conversion, keeping the invalid-pair junk value visible. -/
def localAncestralData (k j : ℕ) : ℕ × ℕ :=
  if 1 ≤ j ∧ j ≤ k then (j - 1, k - j) else (0, 0)

example : localAncestralData 3 2 = (1, 1) := by decide
example : localAncestralData 0 0 = (0, 0) := by decide

example (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K] (s : MarkovDriver) :
    ∀ᵐ x ∂markovAdditivePathMeasure K s, x 0 = (s, 0) :=
  markovAdditivePathMeasure_ae_zero K s

example (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K] (s : MarkovDriver) :
    (markovAdditivePathMeasure K s).map (fun x => x 1) = K s :=
  markovAdditivePathMeasure_map_one K s

example (x : ℕ → MarkovDriver × ℝ) : markovAdditiveSum x 0 = 0 := markovAdditiveSum_zero x

example (x : ℕ → MarkovDriver × ℝ) : markovAdditiveSum x 1 = (x 1).2 := by
  simp [markovAdditiveSum_succ]

example (g d : ℕ → ℕ) :
    explorationSum g d 1 = (explorationRun g d 0).1 + (explorationRun g d 1).1 := by
  simp [explorationSum, Finset.sum_range_succ]

example (g d : ℕ → ℕ) : explorationSum g d 1 = (explorationRun g d 1).1 := by
  simp [explorationSum, Finset.sum_range_succ]

example (steps : ℕ → SpineStep) : spinalExplorationRun steps 0 = (0, .L) := rfl

example (steps : ℕ → SpineStep) : spinalCollapsedExploration steps 0 = (.D, 0) := by
  show (collapsedDrivingPosition .L, ((0 : ℕ) : ℝ)) = (.D, 0)
  simp [collapsedDrivingPosition]

/-! ## 2. The generic supplier with an unbounded two-sided geometric reward -/

/-- The geometric law `n ↦ 2^{-(n+1)}` on `ℕ`. -/
def geomHalf : PMF ℕ :=
  ⟨fun n => 2⁻¹ ^ (n + 1), by
    rw [ENNReal.summable.hasSum_iff]
    simp only [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem geomHalf_apply (n : ℕ) : geomHalf n = 2⁻¹ ^ (n + 1) := rfl

/-- A two-sided geometric reward: a fair sign times an independent `geomHalf` magnitude. -/
def twoSidedGeom : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • geomHalf.toMeasure.map (fun n : ℕ => (n : ℝ)) +
    (2⁻¹ : ℝ≥0∞) • geomHalf.toMeasure.map (fun n : ℕ => -(n : ℝ))

instance : IsProbabilityMeasure twoSidedGeom := by
  constructor
  simp only [twoSidedGeom, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]

/-- The reward is unbounded on both sides: every half-line beyond `±n` has positive mass. -/
theorem twoSidedGeom_unbounded (n : ℕ) :
    0 < twoSidedGeom (Set.Ici (n : ℝ)) ∧ 0 < twoSidedGeom (Set.Iic (-(n : ℝ))) := by
  have hn : geomHalf.toMeasure {n} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), geomHalf_apply]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  constructor
  · calc (0 : ℝ≥0∞) < 2⁻¹ * geomHalf.toMeasure {n} := ENNReal.mul_pos h2 hn
      _ ≤ 2⁻¹ * geomHalf.toMeasure ((fun k : ℕ => (k : ℝ)) ⁻¹' Set.Ici (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (measure_mono fun k hk => ?_) (by positivity)
          simp only [Set.mem_singleton_iff] at hk
          simp [hk]
      _ ≤ twoSidedGeom (Set.Ici (n : ℝ)) := by
          rw [twoSidedGeom, Measure.add_apply]
          refine le_trans (le_of_eq ?_) le_self_add
          rw [Measure.smul_apply, smul_eq_mul,
            Measure.map_apply (measurable_of_countable _) measurableSet_Ici]
  · calc (0 : ℝ≥0∞) < 2⁻¹ * geomHalf.toMeasure {n} := ENNReal.mul_pos h2 hn
      _ ≤ 2⁻¹ * geomHalf.toMeasure
            ((fun k : ℕ => -(k : ℝ)) ⁻¹' Set.Iic (-(n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (measure_mono fun k hk => ?_) (by positivity)
          simp only [Set.mem_singleton_iff] at hk
          simp [hk]
      _ ≤ twoSidedGeom (Set.Iic (-(n : ℝ))) := by
          rw [twoSidedGeom, Measure.add_apply]
          refine le_trans (le_of_eq ?_) le_add_self
          rw [Measure.smul_apply, smul_eq_mul,
            Measure.map_apply (measurable_of_countable _) measurableSet_Iic]

/-- The reward has an exponential moment at `t = log (3/2)`. -/
theorem integrable_exp_twoSidedGeom :
    Integrable (fun x : ℝ => Real.exp (Real.log (3 / 2) * |x|)) twoSidedGeom := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hgeom : Integrable (fun n : ℕ => Real.exp (Real.log (3 / 2) * n)) geomHalf.toMeasure := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr ?_⟩
    rw [lintegral_countable']
    have hterm (n : ℕ) : ENNReal.ofReal (Real.exp (Real.log (3 / 2) * n)) *
        geomHalf.toMeasure {n} = 2⁻¹ * ENNReal.ofReal (3 / 4) ^ n := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), geomHalf_apply, h2,
        mul_comm (Real.log (3 / 2)), Real.exp_nat_mul,
        Real.exp_log (show (0 : ℝ) < 3 / 2 by norm_num),
        ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2⁻¹ by norm_num),
        ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 3 / 4 by norm_num),
        ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (3 / 2) ^ n by positivity),
        ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2⁻¹ by norm_num)]
      congr 1
      rw [show ((3 : ℝ) / 4) ^ n = (3 / 2) ^ n * 2⁻¹ ^ n by rw [← mul_pow]; norm_num,
        pow_succ]
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simp)
      (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr (by norm_num)))
  have hpos : Integrable (fun x : ℝ => Real.exp (Real.log (3 / 2) * |x|))
      (geomHalf.toMeasure.map (fun n : ℕ => (n : ℝ))) := by
    rw [integrable_map_measure ((by fun_prop : Measurable fun x : ℝ =>
      Real.exp (Real.log (3 / 2) * |x|)).aestronglyMeasurable)
      (measurable_of_countable _).aemeasurable]
    refine hgeom.congr (ae_of_all _ fun n => ?_)
    simp
  have hneg : Integrable (fun x : ℝ => Real.exp (Real.log (3 / 2) * |x|))
      (geomHalf.toMeasure.map (fun n : ℕ => -(n : ℝ))) := by
    rw [integrable_map_measure ((by fun_prop : Measurable fun x : ℝ =>
      Real.exp (Real.log (3 / 2) * |x|)).aestronglyMeasurable)
      (measurable_of_countable _).aemeasurable]
    refine hgeom.congr (ae_of_all _ fun n => ?_)
    simp
  exact (hpos.smul_measure (by simp)).add_measure (hneg.smul_measure (by simp))

/-- Driver rows with an independent `twoSidedGeom` reward. -/
def geomRewardKernel (drv : MarkovDriver → Measure MarkovDriver) :
    Kernel MarkovDriver (MarkovDriver × ℝ) :=
  Kernel.ofFunOfCountable fun s => (drv s).prod twoSidedGeom

instance (drv : MarkovDriver → Measure MarkovDriver) [∀ s, IsProbabilityMeasure (drv s)] :
    IsMarkovKernel (geomRewardKernel drv) :=
  ⟨fun s => by
    change IsProbabilityMeasure ((drv s).prod twoSidedGeom)
    infer_instance⟩

theorem geomRewardKernel_transition (drv : MarkovDriver → Measure MarkovDriver)
    [∀ s, IsProbabilityMeasure (drv s)] (s t : MarkovDriver) :
    twoStateTransitionProbability (geomRewardKernel drv) s t = (drv s {t}).toReal := by
  have hset : {x : MarkovDriver × ℝ | x.1 = t} = {t} ×ˢ Set.univ := by
    ext x
    simp
  change ((drv s).prod twoSidedGeom {x | x.1 = t}).toReal = _
  rw [hset, Measure.prod_prod, measure_univ, mul_one]

theorem geomRewardKernel_moment (drv : MarkovDriver → Measure MarkovDriver)
    [∀ s, IsProbabilityMeasure (drv s)] :
    HasCommonExponentialMoment (geomRewardKernel drv) (Real.log (3 / 2)) :=
  ⟨Real.log_pos (by norm_num), fun s => by
    have h : Integrable (fun x : ℝ => Real.exp (Real.log (3 / 2) * |x|))
        (((drv s).prod twoSidedGeom).map Prod.snd) := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact integrable_exp_twoSidedGeom
    exact h.comp_measurable measurable_snd⟩

/-- Both tails of the supplier conclusion, from every initial driver. -/
theorem geomReward_tails (drv : MarkovDriver → Measure MarkovDriver)
    [∀ s, IsProbabilityMeasure (drv s)]
    (hpq : 0 < twoStateTransitionProbability (geomRewardKernel drv) .D .U +
      twoStateTransitionProbability (geomRewardKernel drv) .U .D) :
    ∃ B N, 0 < B ∧ 1 ≤ N ∧ ∀ n ≥ N, ∀ s,
      (markovAdditivePathMeasure (geomRewardKernel drv) s
        {x | markovAdditiveSum x n / n - twoStateCenter (geomRewardKernel drv) ≥ 1}).toReal ≤
          Real.exp (-B * n) ∧
      (markovAdditivePathMeasure (geomRewardKernel drv) s
        {x | markovAdditiveSum x n / n - twoStateCenter (geomRewardKernel drv) ≤ -1}).toReal ≤
          Real.exp (-B * n) := by
  obtain ⟨B, N, hB, hN, h⟩ := exists_exp_markovAdditive_deviation (geomRewardKernel drv)
    ⟨_, geomRewardKernel_moment drv⟩ hpq one_pos
  refine ⟨B, N, hB, hN, fun n hn s => ⟨?_, ?_⟩⟩
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_))
      (h n hn s)
    have hx' : 1 ≤ markovAdditiveSum x n / n - twoStateCenter (geomRewardKernel drv) := hx
    exact le_trans hx' (le_abs_self _)
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_))
      (h n hn s)
    have hx' : markovAdditiveSum x n / n - twoStateCenter (geomRewardKernel drv) ≤ -1 := hx
    have hx'' : 1 ≤ -(markovAdditiveSum x n / n - twoStateCenter (geomRewardKernel drv)) := by
      linarith
    exact le_trans hx'' (neg_le_abs _)

theorem dirac_driver (a b : MarkovDriver) :
    Measure.dirac a {b} = if a = b then 1 else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton b)]
  by_cases h : a = b <;> simp [h]

/-- The uniform driver row. -/
def halfDriver : Measure MarkovDriver :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac .D + (2⁻¹ : ℝ≥0∞) • Measure.dirac .U

instance : IsProbabilityMeasure halfDriver :=
  ⟨by simp [halfDriver, ENNReal.inv_two_add_inv_two]⟩

theorem halfDriver_apply (t : MarkovDriver) : (halfDriver {t}).toReal = 1 / 2 := by
  cases t <;> simp [halfDriver]

/-- Driver rows with `P(D,U)=0` and `P(U,D)=1/2`. -/
def absorbingDriver : MarkovDriver → Measure MarkovDriver
  | .D => Measure.dirac .D
  | .U => halfDriver

instance (s : MarkovDriver) : IsProbabilityMeasure (absorbingDriver s) := by
  cases s
  · change IsProbabilityMeasure (Measure.dirac MarkovDriver.D)
    infer_instance
  · change IsProbabilityMeasure halfDriver
    infer_instance

theorem absorbing_p :
    twoStateTransitionProbability (geomRewardKernel absorbingDriver) .D .U = 0 := by
  rw [geomRewardKernel_transition]
  change (Measure.dirac MarkovDriver.D {MarkovDriver.U}).toReal = 0
  simp

theorem absorbing_q :
    twoStateTransitionProbability (geomRewardKernel absorbingDriver) .U .D = 1 / 2 := by
  rw [geomRewardKernel_transition]
  exact halfDriver_apply .D

/-- With deterministic `D`-to-`D` transitions, the supplier center is the `D` reward mean. -/
example : twoStateCenter (geomRewardKernel absorbingDriver) =
    twoStateRewardMean (geomRewardKernel absorbingDriver) .D := by
  rw [twoStateCenter, absorbing_p, absorbing_q]
  ring

/-- The absorbing fixture: both tails, from `D` and from `U`. -/
example : ∃ B N, 0 < B ∧ 1 ≤ N ∧ ∀ n ≥ N,
    ((markovAdditivePathMeasure (geomRewardKernel absorbingDriver) .D
      {x | markovAdditiveSum x n / n -
        twoStateCenter (geomRewardKernel absorbingDriver) ≥ 1}).toReal ≤ Real.exp (-B * n) ∧
    (markovAdditivePathMeasure (geomRewardKernel absorbingDriver) .D
      {x | markovAdditiveSum x n / n -
        twoStateCenter (geomRewardKernel absorbingDriver) ≤ -1}).toReal ≤ Real.exp (-B * n)) ∧
    ((markovAdditivePathMeasure (geomRewardKernel absorbingDriver) .U
      {x | markovAdditiveSum x n / n -
        twoStateCenter (geomRewardKernel absorbingDriver) ≥ 1}).toReal ≤ Real.exp (-B * n) ∧
    (markovAdditivePathMeasure (geomRewardKernel absorbingDriver) .U
      {x | markovAdditiveSum x n / n -
        twoStateCenter (geomRewardKernel absorbingDriver) ≤ -1}).toReal ≤
          Real.exp (-B * n)) := by
  obtain ⟨B, N, hB, hN, h⟩ := geomReward_tails absorbingDriver
    (by rw [absorbing_p, absorbing_q]; norm_num)
  exact ⟨B, N, hB, hN, fun n hn => ⟨h n hn .D, h n hn .U⟩⟩

/-- The irreducible fixture: both tails, from `D` and from `U`. -/
example : ∃ B N, 0 < B ∧ 1 ≤ N ∧ ∀ n ≥ N, ∀ s,
    (markovAdditivePathMeasure (geomRewardKernel fun _ => halfDriver) s
      {x | markovAdditiveSum x n / n -
        twoStateCenter (geomRewardKernel fun _ => halfDriver) ≥ 1}).toReal ≤
          Real.exp (-B * n) ∧
    (markovAdditivePathMeasure (geomRewardKernel fun _ => halfDriver) s
      {x | markovAdditiveSum x n / n -
        twoStateCenter (geomRewardKernel fun _ => halfDriver) ≤ -1}).toReal ≤
          Real.exp (-B * n) :=
  geomReward_tails (fun _ => halfDriver)
    (by rw [geomRewardKernel_transition, geomRewardKernel_transition, halfDriver_apply,
      halfDriver_apply]; norm_num)

/-! ## 3–5. The [CurienHaasKortchemski2015] adapter on two finitely supported laws -/

theorem dirac_nat (a k : ℕ) : Measure.dirac a {k} = if k = a then 1 else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton k)]
  by_cases h : k = a
  · subst h
    simp
  · simp [h]

/-- The six spinal steps of degree at most three. -/
def smallSteps : Finset SpineStep :=
  {⟨(1, 1), by omega⟩, ⟨(2, 1), by omega⟩, ⟨(2, 2), by omega⟩, ⟨(3, 1), by omega⟩,
    ⟨(3, 2), by omega⟩, ⟨(3, 3), by omega⟩}

theorem mem_smallSteps (z : SpineStep) (hz : z.1.1 ≤ 3) : z ∈ smallSteps := by
  obtain ⟨⟨k, j⟩, h1, h2⟩ := z
  simp only at hz h1 h2
  have hk : 1 ≤ k := le_trans h1 h2
  interval_cases k <;> interval_cases j <;> simp [smallSteps]

/-- The pushforward map of a kernel row. -/
def rowMap (s : MarkovDriver) (step : SpineStep) : MarkovDriver × ℝ :=
  let p : ExplorationPosition := match s with | .D => .L | .U => .U
  let next := explorationStep p
    (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.2 - 1 else 0)
    (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.1 - step.1.2 else 0)
  (collapsedDrivingPosition next.2, (next.1 : ℝ))

/-- A kernel row of a law supported on degrees at most three, as a finite sum. -/
theorem kernel_apply_small (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hsupp : ∀ k, 3 < k → μ {k} = 0)
    (s : MarkovDriver) {A : Set (MarkovDriver × ℝ)} (hA : MeasurableSet A) :
    spinalRewardKernel μ hmean s A =
      ∑ z ∈ smallSteps, A.indicator (fun _ => μ {z.1.1}) (rowMap s z) := by
  classical
  rw [spinalRewardKernel_eq_map, Measure.map_apply (measurable_of_countable _) hA,
    PMF.toMeasure_apply _ ((measurable_of_countable _) hA)]
  rw [tsum_eq_sum (s := smallSteps)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Set.indicator_apply, Set.indicator_apply, spineStepLaw_apply, hmean, div_one]
    rfl
  · intro z hz
    have hk : 3 < z.1.1 := by
      by_contra h
      exact hz (mem_smallSteps z (by omega))
    rw [Set.indicator_apply, spineStepLaw_apply, hmean, div_one, hsupp _ hk]
    simp

/-- `μ_I=(2/3)δ_0+(1/3)δ_3`: no positive even mass, the iid branch. -/
def muI : Measure ℕ :=
  ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac 3

theorem muI_apply (k : ℕ) :
    muI {k} = (if k = 0 then ENNReal.ofReal (2 / 3) else 0) +
      (if k = 3 then ENNReal.ofReal (1 / 3) else 0) := by
  simp only [muI, Measure.add_apply, Measure.smul_apply, smul_eq_mul, dirac_nat, mul_ite,
    mul_one, mul_zero]

instance : IsProbabilityMeasure muI := by
  constructor
  simp only [muI, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (p := 2 / 3) (q := 1 / 3) (by norm_num) (by norm_num)]
  norm_num

theorem muI_mean : BGW.LocallyFinite.offspringMean muI = 1 := by
  rw [BGW.LocallyFinite.offspringMean, muI, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul,
    Nat.cast_zero, mul_zero, zero_add,
    show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (p := 1 / 3) (by norm_num)]
  norm_num

theorem muI_one : muI {1} = 0 := by
  rw [muI_apply]
  simp

theorem muI_supp (k : ℕ) (hk : 3 < k) : muI {k} = 0 := by
  rw [muI_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem integrable_muI (f : ℕ → ℝ) : Integrable f muI :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

theorem integral_muI (f : ℕ → ℝ) : ∫ k, f k ∂muI = 2 / 3 * f 0 + 1 / 3 * f 3 := by
  have h0 : Integrable f (ENNReal.ofReal (2 / 3) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 / 3) • Measure.dirac 3) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [muI, integral_add_measure h0 h3, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 / 3 by norm_num),
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 3 by norm_num), smul_eq_mul, smul_eq_mul]

theorem muI_posEven : offspringPositiveEvenMass muI = 0 :=
  ENNReal.tsum_eq_zero.mpr fun i => by
    rw [muI_apply]
    split_ifs <;> first | (exfalso; omega) | simp

theorem muI_even : offspringEvenMass muI = ENNReal.ofReal (2 / 3) := by
  rw [offspringEvenMass, tsum_eq_single 0 fun i hi => by
    rw [muI_apply]
    split_ifs <;> first | (exfalso; omega) | simp, muI_apply]
  simp

theorem muI_variance : ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) muI = 2 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, integral_muI,
    integral_muI]
  norm_num

/-- The geometric center of `μ_I` is `2/3`. -/
theorem muI_zero : muI {0} = ENNReal.ofReal (2 / 3) := by
  rw [muI_apply]
  simp

theorem muI_geoMean : meanGeodesicIncrement muI = 2 / 3 := by
  rw [meanGeodesicIncrement, muI_variance, muI_even, muI_zero,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
  norm_num

/-- The spinal run has the fixed raw start `(0,L)`, i.e. the collapsed start `(D,0)`. -/
example : (spinalPathMeasure muI muI_mean).map spinalCollapsedExploration =
    markovAdditivePathMeasure (spinalRewardKernel muI muI_mean) .D :=
  map_spinalCollapsedExploration_eq_markovAdditivePathMeasure muI muI_mean

/-- The iid reward law of `μ_I` from the reachable `D` state. -/
example : (spinalPathMeasure muI muI_mean).map
      (fun steps n => (spinalCollapsedExploration steps (n + 1)).2) =
    Measure.infinitePi fun _ => (spinalRewardKernel muI muI_mean .D).map Prod.snd :=
  map_spinalExplorationRewards_eq_infinitePi_of_positiveEvenMass_eq_zero muI muI_mean muI_posEven

/-- The `D` row of `μ_I`: `(D,0)` with mass `1/3` and `(D,1)` with mass `2/3`. -/
theorem muI_row_D :
    (spinalRewardKernel muI muI_mean .D {(.D, 0)}).toReal = 1 / 3 ∧
    (spinalRewardKernel muI muI_mean .D {(.D, 1)}).toReal = 2 / 3 := by
  constructor
  · rw [kernel_apply_small muI muI_mean muI_supp .D (measurableSet_singleton _)]
    simp [smallSteps, rowMap, explorationStep, muI_apply, Set.indicator_apply,
      collapsedDrivingPosition]
  · rw [kernel_apply_small muI muI_mean muI_supp .D (measurableSet_singleton _)]
    simp [smallSteps, rowMap, explorationStep, muI_apply, Set.indicator_apply,
      collapsedDrivingPosition]
    norm_num [ENNReal.toReal_add]

/-- The `D` reward law of `μ_I`, the iid step law: `0` with mass `1/3`, `1` with mass `2/3`. -/
theorem muI_reward_law :
    (((spinalRewardKernel muI muI_mean .D).map Prod.snd) {0}).toReal = 1 / 3 ∧
    (((spinalRewardKernel muI muI_mean .D).map Prod.snd) {1}).toReal = 2 / 3 := by
  constructor
  · rw [Measure.map_apply measurable_snd (measurableSet_singleton _),
      kernel_apply_small muI muI_mean muI_supp .D (measurable_snd (measurableSet_singleton _))]
    simp [smallSteps, rowMap, explorationStep, muI_apply, collapsedDrivingPosition]
  · rw [Measure.map_apply measurable_snd (measurableSet_singleton _),
      kernel_apply_small muI muI_mean muI_supp .D (measurable_snd (measurableSet_singleton _))]
    simp [smallSteps, rowMap, explorationStep, muI_apply, collapsedDrivingPosition]
    norm_num [ENNReal.toReal_add]

/-- `μ_D=(3/5)δ_0+(1/5)δ_2+(1/5)δ_3`: an irreducible driving chain. -/
def muD : Measure ℕ :=
  ENNReal.ofReal (3 / 5) • Measure.dirac 0 + ENNReal.ofReal (1 / 5) • Measure.dirac 2 +
    ENNReal.ofReal (1 / 5) • Measure.dirac 3

theorem muD_apply (k : ℕ) :
    muD {k} = (if k = 0 then ENNReal.ofReal (3 / 5) else 0) +
      (if k = 2 then ENNReal.ofReal (1 / 5) else 0) +
      (if k = 3 then ENNReal.ofReal (1 / 5) else 0) := by
  simp only [muD, Measure.add_apply, Measure.smul_apply, smul_eq_mul, dirac_nat, mul_ite,
    mul_one, mul_zero]

instance : IsProbabilityMeasure muD := by
  constructor
  simp only [muD, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (p := 3 / 5) (q := 1 / 5) (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (p := 3 / 5 + 1 / 5) (q := 1 / 5) (by norm_num) (by norm_num)]
  norm_num

theorem muD_mean : BGW.LocallyFinite.offspringMean muD = 1 := by
  rw [BGW.LocallyFinite.offspringMean, muD, lintegral_add_measure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul, Nat.cast_zero,
    mul_zero, zero_add,
    show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (p := 1 / 5) (by norm_num),
    ← ENNReal.ofReal_mul (p := 1 / 5) (by norm_num),
    ← ENNReal.ofReal_add (p := 1 / 5 * 2) (q := 1 / 5 * 3) (by norm_num) (by norm_num)]
  norm_num

theorem muD_one : muD {1} = 0 := by
  rw [muD_apply]
  simp

theorem muD_supp (k : ℕ) (hk : 3 < k) : muD {k} = 0 := by
  rw [muD_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem integrable_muD (f : ℕ → ℝ) : Integrable f muD :=
  (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

theorem integral_muD (f : ℕ → ℝ) :
    ∫ k, f k ∂muD = 3 / 5 * f 0 + 1 / 5 * f 2 + 1 / 5 * f 3 := by
  have h0 : Integrable f (ENNReal.ofReal (3 / 5) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 5) • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 / 5) • Measure.dirac 3) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [muD, integral_add_measure (h0.add_measure h2) h3, integral_add_measure h0 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 3 / 5 by norm_num),
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 5 by norm_num), smul_eq_mul, smul_eq_mul,
    smul_eq_mul]

theorem muD_even : offspringEvenMass muD = ENNReal.ofReal (4 / 5) := by
  rw [offspringEvenMass, tsum_eq_sum (s := {0, 1}) fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [muD_apply]
    split_ifs <;> first | (exfalso; omega) | simp]
  rw [Finset.sum_pair (by norm_num),
    show muD {2 * 0} = ENNReal.ofReal (3 / 5) by rw [muD_apply]; simp,
    show muD {2 * 1} = ENNReal.ofReal (1 / 5) by rw [muD_apply]; simp,
    ← ENNReal.ofReal_add (p := 3 / 5) (q := 1 / 5) (by norm_num) (by norm_num)]
  norm_num

theorem muD_posEven : offspringPositiveEvenMass muD = ENNReal.ofReal (1 / 5) := by
  rw [offspringPositiveEvenMass, tsum_eq_single 0 fun i hi => by
    rw [muD_apply]
    split_ifs <;> first | (exfalso; omega) | simp, muD_apply]
  simp

theorem muD_zero : muD {0} = ENNReal.ofReal (3 / 5) := by
  rw [muD_apply]
  simp

theorem muD_variance : ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) muD = 8 / 5 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, integral_muD,
    integral_muD]
  norm_num

/-- The geometric center of `μ_D` is `13/25`. -/
theorem muD_geoMean : meanGeodesicIncrement muD = 13 / 25 := by
  rw [meanGeodesicIncrement, muD_variance, muD_even, muD_zero,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 4 / 5 by norm_num),
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 3 / 5 by norm_num)]
  norm_num

/-- The driven stationary masses of `μ_D` are `4/5` and `1/5`. -/
theorem muD_stationaryMasses :
    (driverStationaryMassD muD).toReal = 4 / 5 ∧ (driverStationaryMassU muD).toReal = 1 / 5 := by
  have hsum : offspringEvenMass muD + offspringPositiveEvenMass muD = 1 := by
    rw [muD_even, muD_posEven,
      ← ENNReal.ofReal_add (p := 4 / 5) (q := 1 / 5) (by norm_num) (by norm_num)]
    norm_num
  rw [driverStationaryMassD, driverStationaryMassU, hsum, div_one, div_one, muD_even, muD_posEven,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- The `D` row of `μ_D`: `(D,0)`, `(D,1)` with mass `2/5` each and `(U,1)` with mass `1/5`. -/
theorem muD_row_D :
    (spinalRewardKernel muD muD_mean .D {(.D, 0)}).toReal = 2 / 5 ∧
    (spinalRewardKernel muD muD_mean .D {(.D, 1)}).toReal = 2 / 5 ∧
    (spinalRewardKernel muD muD_mean .D {(.U, 1)}).toReal = 1 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kernel_apply_small muD muD_mean muD_supp .D (measurableSet_singleton _)]
    simp [smallSteps, rowMap, explorationStep, muD_apply, Set.indicator_apply,
      collapsedDrivingPosition]
    norm_num [ENNReal.toReal_add]
  · rw [kernel_apply_small muD muD_mean muD_supp .D (measurableSet_singleton _)]
    simp [smallSteps, rowMap, explorationStep, muD_apply, Set.indicator_apply,
      collapsedDrivingPosition]
    norm_num [ENNReal.toReal_add]
  · rw [kernel_apply_small muD muD_mean muD_supp .D (measurableSet_singleton _)]
    simp [smallSteps, rowMap, explorationStep, muD_apply, Set.indicator_apply,
      collapsedDrivingPosition]

/-- The `U` row of `μ_D`: `(D,0)` with mass `4/5` and `(U,1)` with mass `1/5`. -/
theorem muD_row_U :
    (spinalRewardKernel muD muD_mean .U {(.D, 0)}).toReal = 4 / 5 ∧
    (spinalRewardKernel muD muD_mean .U {(.U, 1)}).toReal = 1 / 5 := by
  constructor
  · rw [kernel_apply_small muD muD_mean muD_supp .U (measurableSet_singleton _)]
    simp [smallSteps, rowMap, explorationStep, muD_apply, Set.indicator_apply,
      collapsedDrivingPosition]
    norm_num [ENNReal.toReal_add]
  · rw [kernel_apply_small muD muD_mean muD_supp .U (measurableSet_singleton _)]
    simp [smallSteps, rowMap, explorationStep, muD_apply, Set.indicator_apply,
      collapsedDrivingPosition]

/-- Every row of a law supported on degrees at most three has rewards bounded by three. -/
theorem integrable_reward_small (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hsupp : ∀ k, 3 < k → μ {k} = 0)
    (s : MarkovDriver) :
    Integrable (fun x : MarkovDriver × ℝ => x.2) (spinalRewardKernel μ hmean s) := by
  have hA : MeasurableSet {x : MarkovDriver × ℝ | 3 < |x.2|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd)
  have h0 : spinalRewardKernel μ hmean s {x : MarkovDriver × ℝ | 3 < |x.2|} = 0 := by
    rw [kernel_apply_small μ hmean hsupp s hA]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [Set.indicator_of_notMem]
    cases s <;> simp only [smallSteps, Finset.mem_insert, Finset.mem_singleton] at hz <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rowMap, explorationStep, collapsedDrivingPosition]
  refine Integrable.of_bound measurable_snd.aestronglyMeasurable 3 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
  simp only [not_lt] at hx
  simpa [Real.norm_eq_abs] using hx

/-- Replay of the balance, invariance and expectation equations for `μ_D`. -/
example : driverStationaryMassD muD * offspringPositiveEvenMass muD =
    driverStationaryMassU muD * offspringEvenMass muD :=
  driverStationaryMass_balance muD muD_mean muD_one

example : (explorationDrivingStationaryLaw muD).bind
      (fun s => (spinalRewardKernel muD muD_mean s).map Prod.fst) =
    explorationDrivingStationaryLaw muD :=
  explorationDrivingStationaryLaw_invariant muD muD_mean muD_one

example : IsProbabilityMeasure (explorationDrivingStationaryLaw muD) :=
  isProbabilityMeasure_explorationDrivingStationaryLaw muD muD_mean muD_one

/-- The stationary expectation and the supplier center of `μ_D` are both `13/25`. -/
theorem muD_centers : spinalStationaryExpectation muD muD_mean = 13 / 25 ∧
    twoStateCenter (spinalRewardKernel muD muD_mean) = 13 / 25 := by
  have h1 := meanGeodesicIncrement_eq_spinalStationaryExpectation muD muD_mean muD_one
    ⟨1, one_pos, integrable_muD _⟩
  have h2 := spinalStationaryExpectation_eq_twoStateCenter muD muD_mean muD_one
    (integrable_reward_small muD muD_mean muD_supp)
  rw [muD_geoMean] at h1
  exact ⟨h1.symm, h2.symm.trans h1.symm⟩

/-- The center of `μ_I` is also its stationary expectation. -/
example : spinalStationaryExpectation muI muI_mean = 2 / 3 := by
  rw [← meanGeodesicIncrement_eq_spinalStationaryExpectation muI muI_mean muI_one
    ⟨1, one_pos, integrable_muI _⟩,
    muI_geoMean]

/-! ### Deviation tails at `ε=1/6` and empty events at `ε=1` -/

instance (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    IsProbabilityMeasure (spinalPathMeasure μ hmean) := by
  unfold spinalPathMeasure
  infer_instance

/-- The spinal step `(3,1)`: from `L`, reward `0` and stay at `L`. -/
def step31 : SpineStep := ⟨(3, 1), by omega⟩

/-- The spinal step `(3,2)`: from `L`, reward `1` and stay at `L`. -/
def step32 : SpineStep := ⟨(3, 2), by omega⟩

theorem run_step31 {steps : ℕ → SpineStep} {n : ℕ} (h : ∀ i < n, steps i = step31) :
    ∀ m ≤ n, spinalExplorationRun steps m = (0, .L) := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [spinalExplorationRun_succ, ih (by omega), h m (by omega)]
      rfl

theorem run_step32 {steps : ℕ → SpineStep} {n : ℕ} (h : ∀ i < n, steps i = step32) :
    ∀ m ≤ n, spinalExplorationRun steps m = (min m 1, .L) := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [spinalExplorationRun_succ, ih (by omega), h m (by omega),
        show min (m + 1) 1 = 1 by omega]
      rfl

theorem sum_step31 {steps : ℕ → SpineStep} {n : ℕ} (h : ∀ i < n, steps i = step31) :
    spinalExplorationSum steps n = 0 := by
  show ∑ m ∈ Finset.range (n + 1), (spinalExplorationRun steps m).1 = 0
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [run_step31 h m (by have := Finset.mem_range.mp hm; omega)]

theorem sum_step32 {steps : ℕ → SpineStep} {n : ℕ} (h : ∀ i < n, steps i = step32) :
    spinalExplorationSum steps n = n := by
  show ∑ m ∈ Finset.range (n + 1), (spinalExplorationRun steps m).1 = n
  have hs : ∀ m ∈ Finset.range (n + 1), (spinalExplorationRun steps m).1 = min m 1 :=
    fun m hm => by rw [run_step32 h m (by have := Finset.mem_range.mp hm; omega)]
  rw [Finset.sum_congr rfl hs, Finset.sum_range_succ']
  simp

theorem cylinder_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (z : SpineStep) (hz : μ {z.1.1} ≠ 0)
    (n : ℕ) : 0 < spinalPathMeasure μ hmean {steps | ∀ i : Fin n, steps i = z} := by
  rw [spinalPathMeasure_cylinder μ hmean n (fun _ => z)]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), spineStepLaw_apply, hmean,
    div_one]
  exact hz

/-- Both deviation tails of a law with `μ{3}>0` have positive probability at every `n ≥ 1`. -/
theorem tails_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (h3 : μ {3} ≠ 0)
    (hlo : 1 / 6 ≤ meanGeodesicIncrement μ) (hhi : meanGeodesicIncrement μ ≤ 5 / 6) {n : ℕ} (hn : 1 ≤ n) :
    0 < spinalPathMeasure μ hmean
        {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≥ 1 / 6} ∧
      0 < spinalPathMeasure μ hmean
        {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≤ -(1 / 6)} := by
  constructor
  · refine lt_of_lt_of_le (cylinder_pos μ hmean step32 h3 n) (measure_mono fun steps hs => ?_)
    have hs' : ∀ i < n, steps i = step32 := fun i hi => hs ⟨i, hi⟩
    show (1 : ℝ) / 6 ≤ (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ
    rw [sum_step32 hs', div_self (Nat.cast_ne_zero.mpr (by omega))]
    linarith
  · refine lt_of_lt_of_le (cylinder_pos μ hmean step31 h3 n) (measure_mono fun steps hs => ?_)
    have hs' : ∀ i < n, steps i = step31 := fun i hi => hs ⟨i, hi⟩
    show (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≤ -(1 / 6)
    rw [sum_step31 hs']
    simp only [Nat.cast_zero, zero_div, zero_sub, neg_le_neg_iff]
    exact hlo

/-- At `ε=1` the lower tail is empty and the all-one fixture misses the upper tail. -/
theorem tails_one_empty (μ : Measure ℕ) (hlo : 0 < meanGeodesicIncrement μ) (hhi : meanGeodesicIncrement μ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    {steps : ℕ → SpineStep |
      (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≤ -1} = ∅ ∧
      {steps : ℕ → SpineStep | ∀ i : Fin n, steps i = step32} ∩
        {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≥ 1} = ∅ ∧
      {steps : ℕ → SpineStep | ∀ i : Fin n, steps i = step31} ∩
        {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≤ -1} = ∅ := by
  have hlower : {steps : ℕ → SpineStep |
      (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≤ -1} = ∅ := by
    ext steps
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have : 0 ≤ (spinalExplorationSum steps n : ℝ) / n := by positivity
    linarith
  refine ⟨hlower, ?_, by rw [hlower, Set.inter_empty]⟩
  ext steps
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
    not_le]
  intro hs
  rw [sum_step32 fun i hi => hs ⟨i, hi⟩, div_self (Nat.cast_ne_zero.mpr (by omega))]
  linarith

/-- The final deviation theorem for `μ_I` at `ε=1/6`, with both tails positive. -/
theorem muI_deviation : ∃ B N, 0 < B ∧ 1 ≤ N ∧ ∀ n ≥ N,
    0 < (spinalPathMeasure muI muI_mean
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muI ≥ 1 / 6}).toReal ∧
    0 < (spinalPathMeasure muI muI_mean
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muI ≤ -(1 / 6)}).toReal ∧
    (spinalPathMeasure muI muI_mean
      {steps | |(spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muI| ≥ 1 / 6}).toReal ≤
        Real.exp (-B * n) := by
  obtain ⟨B, N, hB, hN, h⟩ := spinal_explorationSum_exp_deviation muI muI_mean muI_one
    ⟨1, one_pos, integrable_muI _⟩ (ε := 1 / 6) (by norm_num)
  have h3 : muI {3} ≠ 0 := by
    rw [muI_apply]
    norm_num
  refine ⟨B, N, hB, hN, fun n hn => ?_⟩
  obtain ⟨hpos1, hpos2⟩ := tails_pos muI muI_mean h3 (by rw [muI_geoMean]; norm_num)
    (by rw [muI_geoMean]; norm_num) (hN.trans hn)
  exact ⟨ENNReal.toReal_pos hpos1.ne' (measure_ne_top _ _),
    ENNReal.toReal_pos hpos2.ne' (measure_ne_top _ _), h n hn⟩

/-- The final deviation theorem for `μ_D` at `ε=1/6`, with both tails positive. -/
theorem muD_deviation : ∃ B N, 0 < B ∧ 1 ≤ N ∧ ∀ n ≥ N,
    0 < (spinalPathMeasure muD muD_mean
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muD ≥ 1 / 6}).toReal ∧
    0 < (spinalPathMeasure muD muD_mean
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muD ≤ -(1 / 6)}).toReal ∧
    (spinalPathMeasure muD muD_mean
      {steps | |(spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muD| ≥ 1 / 6}).toReal ≤
        Real.exp (-B * n) := by
  obtain ⟨B, N, hB, hN, h⟩ := spinal_explorationSum_exp_deviation muD muD_mean muD_one
    ⟨1, one_pos, integrable_muD _⟩ (ε := 1 / 6) (by norm_num)
  have h3 : muD {3} ≠ 0 := by
    rw [muD_apply]
    norm_num
  refine ⟨B, N, hB, hN, fun n hn => ?_⟩
  obtain ⟨hpos1, hpos2⟩ := tails_pos muD muD_mean h3 (by rw [muD_geoMean]; norm_num)
    (by rw [muD_geoMean]; norm_num) (hN.trans hn)
  exact ⟨ENNReal.toReal_pos hpos1.ne' (measure_ne_top _ _),
    ENNReal.toReal_pos hpos2.ne' (measure_ne_top _ _), h n hn⟩

example {n : ℕ} (hn : 1 ≤ n) :
    {steps : ℕ → SpineStep |
      (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muI ≤ -1} = ∅ :=
  (tails_one_empty muI (by rw [muI_geoMean]; norm_num) (by rw [muI_geoMean]; norm_num) hn).1

example {n : ℕ} (hn : 1 ≤ n) :
    {steps : ℕ → SpineStep | ∀ i : Fin n, steps i = step32} ∩
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muD ≥ 1} = ∅ :=
  (tails_one_empty muD (by rw [muD_geoMean]; norm_num) (by rw [muD_geoMean]; norm_num) hn).2.1

/-! ### Both deviation events are null at `ε=1` -/

/-- From any position, a spinal step of degree at most three has reward at most one. -/
theorem reward_le_one_of_small (p : ExplorationPosition) (z : SpineStep) (hz : z.1.1 ≤ 3) :
    (explorationStep p (z.1.2 - 1) (z.1.1 - z.1.2)).1 ≤ 1 := by
  obtain ⟨⟨k, j⟩, h1, h2⟩ := z
  simp only at hz h1 h2 ⊢
  have hk : 1 ≤ k := le_trans h1 h2
  interval_cases k <;> interval_cases j <;> cases p <;> decide

/-- Steps of degree at most three give an inclusive exploration sum at most `n`. -/
theorem explorationSum_le_of_small {steps : ℕ → SpineStep} {n : ℕ}
    (h : ∀ i < n, (steps i).1.1 ≤ 3) : spinalExplorationSum steps n ≤ n := by
  show ∑ m ∈ Finset.range (n + 1), (spinalExplorationRun steps m).1 ≤ n
  rw [Finset.sum_range_succ', show (spinalExplorationRun steps 0).1 = 0 from rfl, add_zero]
  calc ∑ m ∈ Finset.range n, (spinalExplorationRun steps (m + 1)).1
      ≤ ∑ _m ∈ Finset.range n, 1 := Finset.sum_le_sum fun m hm => by
        rw [spinalExplorationRun_succ]
        exact reward_le_one_of_small _ _ (h m (Finset.mem_range.mp hm))
    _ = n := by simp

/-- Under a law supported on degrees at most three, a step of larger degree is null. -/
theorem largeDegree_null (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hsupp : ∀ k, 3 < k → μ {k} = 0) (n : ℕ) :
    spinalPathMeasure μ hmean {steps | ∃ i < n, 3 < (steps i).1.1} = 0 := by
  have hset : {steps : ℕ → SpineStep | ∃ i < n, 3 < (steps i).1.1} =
      ⋃ i ∈ Finset.range n, (fun steps : ℕ → SpineStep => steps i) ⁻¹' {z | 3 < z.1.1} := by
    ext steps
    simp
  rw [hset]
  refine (measure_biUnion_null_iff (Finset.range n).countable_toSet).mpr fun i _ => ?_
  rw [← Measure.map_apply (measurable_pi_apply i) (Set.to_countable _).measurableSet,
    spinalPathMeasure, Measure.infinitePi_map_eval,
    PMF.toMeasure_apply _ (Set.to_countable _).measurableSet]
  refine ENNReal.tsum_eq_zero.mpr fun z => ?_
  by_cases hz : 3 < z.1.1
  · rw [Set.indicator_of_mem (show z ∈ {z : SpineStep | 3 < z.1.1} from hz),
      spineStepLaw_apply, hsupp _ hz, ENNReal.zero_div]
  · exact Set.indicator_of_notMem (show z ∉ {z : SpineStep | 3 < z.1.1} from hz) _

/-- At `ε=1` the upper deviation event is null for a law supported on degrees at most three
with positive center: every reward is at most one. -/
theorem upper_one_null (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hsupp : ∀ k, 3 < k → μ {k} = 0)
    (hc : 0 < meanGeodesicIncrement μ) {n : ℕ} (hn : 1 ≤ n) :
    spinalPathMeasure μ hmean
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ ≥ 1} = 0 := by
  refine measure_mono_null (fun steps hs => ?_) (largeDegree_null μ hmean hsupp n)
  by_contra hgood
  have hgood' : ∀ i < n, (steps i).1.1 ≤ 3 := fun i hi => by
    by_contra h
    exact hgood ⟨i, hi, by omega⟩
  have hle : (spinalExplorationSum steps n : ℝ) ≤ n := by
    exact_mod_cast explorationSum_le_of_small hgood'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (spinalExplorationSum steps n : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr hle
  have hs' : 1 ≤ (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ := hs
  linarith

/-- At `ε=1`, both deviation events of `μ_I` are null: the lower one is empty. -/
example {n : ℕ} (hn : 1 ≤ n) :
    {steps : ℕ → SpineStep |
      (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muI ≤ -1} = ∅ ∧
    spinalPathMeasure muI muI_mean
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muI ≥ 1} = 0 :=
  ⟨(tails_one_empty muI (by rw [muI_geoMean]; norm_num) (by rw [muI_geoMean]; norm_num) hn).1,
    upper_one_null muI muI_mean muI_supp (by rw [muI_geoMean]; norm_num) hn⟩

/-- At `ε=1`, both deviation events of `μ_D` are null: the lower one is empty. -/
example {n : ℕ} (hn : 1 ≤ n) :
    {steps : ℕ → SpineStep |
      (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muD ≤ -1} = ∅ ∧
    spinalPathMeasure muD muD_mean
      {steps | (spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement muD ≥ 1} = 0 :=
  ⟨(tails_one_empty muD (by rw [muD_geoMean]; norm_num) (by rw [muD_geoMean]; norm_num) hn).1,
    upper_one_null muD muD_mean muD_supp (by rw [muD_geoMean]; norm_num) hn⟩

/-! ## 6. Sharing with the geodesic comparison -/

open BGW.PlaneTree in
example {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    |((ClockwiseDissection.graph hn D).dist 0 k : ℝ) -
      (explorationHeight (plantTree (clockwiseSuccessorDualTree hn D).mirror).1
        (clockwiseBoundaryDual hn D k).1 : ℝ)| ≤ 1 :=
  abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one hn D k

end BGWTest
