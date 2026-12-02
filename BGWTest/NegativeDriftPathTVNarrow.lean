/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftPathLimit
import BGWTest.NegativeDriftHittingTailNarrow

/-!
# Structural narrow checks for negative-drift whole-path laws

These examples check the whole-path and joint limits on the shared reciprocal-square fixture,
together with the law constructors, splice formulas, and hitting-time conventions.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators Classical
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk BGW.Skorokhod
open NegativeDriftHittingTailNarrow

namespace NegativeDriftPathTVNarrow

private local instance : IsProbabilityMeasure fixtureSteps := steps_isProbabilityMeasure

example : expectedHittingTime fixtureSteps = 2 := fixtureSteps_expectedHittingTime

example : (iidStepLaw fixtureSteps).toMeasure =
    Measure.infinitePi fun _ : ℕ => fixtureSteps := iidStepLaw_toMeasure fixtureSteps

example : survivalTail fixtureSteps 1 = 1 := survivalTail_one fixtureSteps

example : survivalTail fixtureSteps 1 / expectedHittingTime fixtureSteps = 1 / 2 := by
  rw [survivalTail_one, fixtureSteps_expectedHittingTime]

example (a b : ℕ → ℤ) (x : ℤ) : spliceIncrements 2 a x b 1 = a 1 :=
  spliceIncrements_apply_of_lt (by decide) a x b

example (a b : ℕ → ℤ) (x : ℤ) : spliceIncrements 2 a x b 2 = x := by simp

example (a b : ℕ → ℤ) (x : ℤ) : spliceIncrements 2 a x b 6 = b 3 := by
  simpa using spliceIncrements_apply_add 2 3 a x b

example (n : ℕ) : survivalTail fixtureSteps n =
    (Measure.infinitePi fun _ : ℕ => fixtureSteps).real (prefixEvent n) :=
  survivalTail_eq_measureReal_prefixEvent fixtureSteps n

example : ∃ n : ℕ, (Measure.infinitePi fun _ : ℕ => Measure.dirac (-1))
    (prefixEvent n) = 0 := by
  refine ⟨2, ?_⟩
  rw [Measure.infinitePi_dirac (fun _ : ℕ => (-1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_prefixEvent 2)]
  apply Set.indicator_of_notMem
  intro hmem
  have h := hmem 1 (by decide)
  simp [walkPath_succ, walkPath_zero] at h

example : (conditionedPathLaw (Measure.dirac (-1)) 2).toMeasure = Measure.dirac 0 := by
  apply conditionedPathLaw_eq_dirac
  rw [Measure.infinitePi_dirac (fun _ : ℕ => (-1 : ℤ)),
    Measure.dirac_apply' _ (measurableSet_prefixEvent 2)]
  apply Set.indicator_of_notMem
  intro hmem
  have h := hmem 1 (by decide)
  simp [walkPath_succ, walkPath_zero] at h

example : (oneBigJumpPathLaw fixtureSteps (1 / 2) 0).toMeasure =
    Measure.sum fun k : ℕ =>
      ENNReal.ofReal (survivalTail fixtureSteps (k + 1) / expectedHittingTime fixtureSteps) •
        (oneBigJumpAtLaw fixtureSteps (1 / 2) 0 k).toMeasure :=
  oneBigJumpPathLaw_toMeasure fixtureSteps (1 / 2) 0 fixtureSteps_summable

example : MeasurableSet (oneLargeJumpGoodEvent (1 / 2) 3) :=
  measurableSet_oneLargeJumpGoodEvent (1 / 2) 3

example : (fun i => if i = 0 then (8 : ℤ) else -1) ∈ oneLargeJumpGoodEvent 1 1 := by
  apply mem_oneLargeJumpGoodEvent.mpr
  constructor
  · intro k hk
    interval_cases k <;> simp [walkPath_succ, walkPath_zero]
  · refine ⟨0, ⟨by decide, by norm_num⟩, ?_⟩
    intro y hy
    omega

example : (fun i => if i < 2 then (8 : ℤ) else -1) ∉ oneLargeJumpGoodEvent 1 2 := by
  intro hmem
  obtain ⟨-, w, hw, hunique⟩ := mem_oneLargeJumpGoodEvent.mp hmem
  have h0 := hunique 0 ⟨by decide, by norm_num⟩
  have h1 := hunique 1 ⟨by decide, by norm_num⟩
  omega

example (T : ℝ) (n : ℕ) : Measurable (shiftedStepPath T n) :=
  measurable_shiftedStepPath T n

example (ω : ℕ → ℤ) : shiftedStepPath 2 2 ω ⟨1 / 2, by norm_num⟩ = 0 := by
  norm_num [shiftedStepPath_apply]

example (ω : ℕ → ℤ) : shiftedStepPath 2 2 ω ⟨1, by norm_num⟩ = 0 := by
  norm_num [shiftedStepPath_apply, walkPath_zero]

example (ω : ℕ → ℤ) :
    shiftedStepPath 2 2 ω ⟨3 / 2, by norm_num⟩ = (ω 0 : ℝ) / 2 := by
  norm_num [shiftedStepPath_apply, walkPath_succ, walkPath_zero]

example (J : ℝ) : shiftedParetoPath 2 2 J ⟨1 / 2, by norm_num⟩ = 0 := by
  norm_num [shiftedParetoPath_apply]

example (J : ℝ) : shiftedParetoPath 2 2 J ⟨1, by norm_num⟩ = J := by
  norm_num [shiftedParetoPath_apply]

example (J : ℝ) : shiftedParetoPath 2 2 J ⟨3 / 2, by norm_num⟩ = J - 1 := by
  norm_num [shiftedParetoPath_apply]

example {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (paretoJumpLaw hβ hγ).toMeasure.real (Set.Ici γ) = 1 := by
  rw [paretoJumpLaw_real_Ici hβ hγ le_rfl, div_self hγ.ne']
  simp

example (ω : ℕ → ℤ) (s : Set.Icc (0 : ℝ) 2) (hs : 1 ≤ (s : ℝ)) :
    shiftedStepPath 2 2 ω s = realStepPath 2 2 2 (fun i => (ω i : ℝ))
      ⟨(s : ℝ) - 1, ⟨sub_nonneg.mpr hs, by linarith [s.property.2]⟩⟩ :=
  shiftedStepPath_eq_realStepPath 2 2 ω s hs

private theorem eventually_fixture_prefix_ne_zero : ∀ᶠ n : ℕ in atTop,
    (Measure.infinitePi fun _ : ℕ => fixtureSteps) (prefixEvent n) ≠ 0 := by
  have hlim := tendsto_survivalTail_div_expectedHittingTime_mul_rightTail fixtureSteps
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip fixtureSteps_regularVariation
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < expectedHittingTime fixtureSteps *
      rightTail fixtureSteps ((1 / 2) * (n : ℝ)) := by
    have htail : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    filter_upwards [htail.eventually (eventually_rightTail_pos fixtureSteps
      fixtureSteps_regularVariation)] with n hn
    have hEpos : 0 < expectedHittingTime fixtureSteps :=
      (one_le_expectedHittingTime fixtureSteps fixtureSteps_summable).trans_lt' zero_lt_one
    exact mul_pos hEpos hn
  filter_upwards [hlim.eventually_ne one_ne_zero, hpos] with n hratio hden
  intro hzero
  have hszero : survivalTail fixtureSteps n = 0 := by
    rw [survivalTail_eq_measureReal_prefixEvent, measureReal_def, hzero]
    simp
  rw [hszero] at hratio
  simp at hratio

example : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂(conditionedPathLaw fixtureSteps n).toMeasure,
    walkHitting ω < ⊤ := by
  filter_upwards [eventually_fixture_prefix_ne_zero] with n hn
  exact ae_walkHitting_lt_top_conditionedPathLaw fixtureSteps (by norm_num)
    fixtureSteps_integrable fixtureSteps_mean n hn

example (n : ℕ) : ∀ᵐ ω ∂(oneBigJumpPathLaw fixtureSteps (1 / 2) n).toMeasure,
    walkHitting ω < ⊤ :=
  ae_walkHitting_lt_top_oneBigJumpPathLaw fixtureSteps (by norm_num)
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip n

private theorem beta_one_lt : (1 : ℝ) < 2 := by norm_num
private theorem gamma_pos : (0 : ℝ) < 1 / 2 := by norm_num

example : Tendsto (fun n : ℕ =>
    (oneBigJumpPathLaw fixtureSteps (1 / 2) n).toMeasure.real
      (oneLargeJumpGoodEvent (1 / 2) n))
    atTop (𝓝 1) :=
  tendsto_oneBigJumpPathLaw_mem_goodEvent fixtureSteps beta_one_lt gamma_pos
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip fixtureSteps_regularVariation

example : Tendsto (fun n : ℕ => tvDist (conditionedPathLaw fixtureSteps n).toMeasure
    (oneBigJumpPathLaw fixtureSteps (1 / 2) n).toMeasure) atTop (𝓝 0) :=
  tendsto_tvDist_conditionedPathLaw_oneBigJumpPathLaw fixtureSteps beta_one_lt gamma_pos
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip fixtureSteps_regularVariation

example : Tendsto (fun n : ℕ => tvDist
    ((conditionedPathLaw fixtureSteps n).toMeasure.map walkPath)
    ((oneBigJumpPathLaw fixtureSteps (1 / 2) n).toMeasure.map walkPath)) atTop (𝓝 0) :=
  tendsto_tvDist_walkPath_conditionedPathLaw_oneBigJumpPathLaw fixtureSteps beta_one_lt gamma_pos
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip fixtureSteps_regularVariation

example : Tendsto (fun n : ℕ =>
    jointShiftedStepPathLaw 2 n (oneBigJumpPathLaw fixtureSteps (1 / 2) n))
    atTop (𝓝 (jointShiftedParetoPathLaw 2 (zero_lt_one.trans beta_one_lt) gamma_pos)) :=
  tendsto_joint_oneBigJumpPathLaw_scaledHittingTime fixtureSteps beta_one_lt gamma_pos
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip fixtureSteps_regularVariation
    2 (by norm_num) (by norm_num)

example : Tendsto (fun n : ℕ => jointShiftedStepPathLaw 2 n (conditionedPathLaw fixtureSteps n))
    atTop (𝓝 (jointShiftedParetoPathLaw 2 (zero_lt_one.trans beta_one_lt) gamma_pos)) :=
  tendsto_joint_shiftedStepPath_scaledHittingTime fixtureSteps beta_one_lt gamma_pos
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip fixtureSteps_regularVariation
    2 (by norm_num) (by norm_num)

private def fixtureJumpTail (n : ℕ) : Set ℤ := {z | (1 / 2 : ℝ) * n ≤ (z : ℝ)}

private def fixtureJumpEvent (n : ℕ) : Set (ℕ → ℤ) :=
  (fun ω => ω 0) ⁻¹' fixtureJumpTail n

private theorem fixtureJumpTail_ne_zero (n : ℕ) : fixtureSteps (fixtureJumpTail n) ≠ 0 := by
  obtain ⟨x, hx, hxn⟩ := ((eventually_rightTail_pos fixtureSteps
    fixtureSteps_regularVariation).and (eventually_ge_atTop ((1 / 2 : ℝ) * n))).exists
  have h := measure_mono (μ := fixtureSteps) (s := {z : ℤ | x ≤ (z : ℝ)})
    (t := fixtureJumpTail n) (fun _ hz => hxn.trans hz)
  exact ne_of_gt ((pos_iff_ne_zero.mpr (fun hz => hx.ne'
    (show rightTail fixtureSteps x = 0 by simp [rightTail, measureReal_def, hz]))).trans_le h)

example (n : ℕ) : (tailStepLaw fixtureSteps ((1 / 2 : ℝ) * n)).toMeasure =
    (fixtureSteps (fixtureJumpTail n))⁻¹ • fixtureSteps.restrict (fixtureJumpTail n) :=
  tailStepLaw_toMeasure fixtureSteps (fixtureJumpTail_ne_zero n)

private theorem fixtureJumpEvent_mass (n : ℕ) :
    (oneBigJumpAtLaw fixtureSteps (1 / 2) n 0).toMeasure.real (fixtureJumpEvent n) = 1 := by
  have hm : MeasurableSet (fixtureJumpEvent n) :=
    (measurable_pi_apply 0) MeasurableSet.of_discrete
  rw [oneBigJumpAtLaw_toMeasure, measureReal_def,
    Measure.map_apply (measurable_spliceIncrements 0) hm]
  have he : (fun q => spliceIncrements 0 q.1 q.2.1 q.2.2) ⁻¹' fixtureJumpEvent n =
      (univ : Set (ℕ → ℤ)) ×ˢ (fixtureJumpTail n ×ˢ (univ : Set (ℕ → ℤ))) := by
    ext q
    simp [fixtureJumpEvent]
  rw [he, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul,
    tailStepLaw_toMeasure fixtureSteps (fixtureJumpTail_ne_zero n)]
  change (fixtureSteps[|fixtureJumpTail n] (fixtureJumpTail n)).toReal = 1
  rw [cond_apply_self (fixtureJumpTail_ne_zero n) (measure_ne_top fixtureSteps _),
    ENNReal.toReal_one]

private theorem fixture_weightedJumpEvent_mass (n : ℕ) :
    (ENNReal.ofReal (survivalTail fixtureSteps 1 / expectedHittingTime fixtureSteps) •
      (oneBigJumpAtLaw fixtureSteps (1 / 2) n 0).toMeasure).real (fixtureJumpEvent n) =
      1 / 2 := by
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ← measureReal_def, fixtureJumpEvent_mass, survivalTail_one, fixtureSteps_expectedHittingTime,
    mul_one, ENNReal.toReal_ofReal (by norm_num)]

example (n : ℕ) :
    1 / 2 ≤ (oneBigJumpPathLaw fixtureSteps (1 / 2) n).toMeasure.real (fixtureJumpEvent n) := by
  let M (k : ℕ) := ENNReal.ofReal (survivalTail fixtureSteps (k + 1) /
    expectedHittingTime fixtureSteps) • (oneBigJumpAtLaw fixtureSteps (1 / 2) n k).toMeasure
  have h : M 0 ≤ (oneBigJumpPathLaw fixtureSteps (1 / 2) n).toMeasure := by
    rw [oneBigJumpPathLaw_toMeasure fixtureSteps (1 / 2) n fixtureSteps_summable]
    exact Measure.le_sum _ _
  calc
    1 / 2 = (M 0).real (fixtureJumpEvent n) := (fixture_weightedJumpEvent_mass n).symm
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (h _)

example : ∀ᶠ n : ℕ in atTop,
    (conditionedPathLaw fixtureSteps n).toMeasure =
      (Measure.infinitePi fun _ : ℕ => fixtureSteps)[|prefixEvent n] :=
  eventually_fixture_prefix_ne_zero.mono fun _ hn => conditionedPathLaw_toMeasure fixtureSteps hn

example : (oneBigJumpPathLaw (Measure.dirac (0 : ℤ)) 1 2).toMeasure = Measure.dirac 0 := by
  apply oneBigJumpPathLaw_eq_dirac
  intro hs
  have h : (fun k : ℕ => survivalTail (Measure.dirac (0 : ℤ)) (k + 1)) = fun _ => 1 := by
    funext k
    rw [survivalTail_eq_measureReal_prefixEvent, measureReal_def,
      Measure.infinitePi_dirac (fun _ : ℕ => (0 : ℤ)),
      Measure.dirac_apply' _ (measurableSet_prefixEvent _)]
    simp [prefixEvent, walkPath]
  have hz : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := (h ▸ hs).tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)

example : ((iidStepLaw fixtureSteps).toMeasure.map walkPath).real {w | w 1 = 0} =
    fixtureSteps.real {0} := by
  have hm : MeasurableSet {w : ℕ → ℤ | w 1 = 0} :=
    measurableSet_eq_fun (measurable_pi_apply 1) measurable_const
  rw [map_measureReal_apply measurable_walkPath_fun hm, iidStepLaw_toMeasure]
  have he : walkPath ⁻¹' {w : ℕ → ℤ | w 1 = 0} =
      (fun ω : ℕ → ℤ => ω 0) ⁻¹' {0} := by
    ext ω
    simp [walkPath_succ, walkPath_zero]
  rw [he, ← map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton _),
    Measure.infinitePi_map_eval]

example : Tendsto (fun n : ℕ =>
      (jointShiftedStepPathLaw (1 / 2) n (conditionedPathLaw fixtureSteps n)).map Prod.snd)
    atTop (𝓝 ((paretoJumpLaw (zero_lt_one.trans beta_one_lt) gamma_pos).map
      (fun J => J / (1 / 2 : ℝ)))) := by
  have hlim := tendsto_joint_shiftedStepPath_scaledHittingTime fixtureSteps beta_one_lt gamma_pos
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip fixtureSteps_regularVariation
    (1 / 2) (by norm_num) (by norm_num)
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_snd
  have he : (jointShiftedParetoPathLaw (1 / 2) (zero_lt_one.trans beta_one_lt) gamma_pos).map
      Prod.snd = (paretoJumpLaw (zero_lt_one.trans beta_one_lt) gamma_pos).map
        (fun J => J / (1 / 2 : ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, jointShiftedParetoPathLaw_toMeasure,
      ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_snd (measurable_jointShiftedParetoPath _ _)
  rwa [he] at hp

example (n : ℕ) : ∀ᵐ ω ∂(oneBigJumpPathLaw fixtureSteps (1 / 2) n).toMeasure,
    scaledHittingTime n ω = (walkHitting ω).untopA / (n : ℝ) := by
  filter_upwards [ae_walkHitting_lt_top_oneBigJumpPathLaw fixtureSteps gamma_pos
    fixtureSteps_integrable fixtureSteps_mean fixtureSteps_skip n] with ω hω
  exact scaledHittingTime_eq_untopA_div n ω hω

example (n : ℕ) (ω : ℕ → ℤ) (s : Icc (0 : ℝ) (1 / 2)) :
    shiftedStepPath (1 / 2) n ω s = 0 := by
  have hs : ¬1 ≤ (s : ℝ) := by linarith [s.2.2]
  simp [shiftedStepPath_apply, hs]

example : (1 / 2 : ℝ) / (1 / 2) = 1 := by norm_num

example (n : ℕ) (ω : ℕ → ℤ) (J : ℝ) (hJ : 1 / 2 ≤ J) :
    shiftedStepPath 1 n ω ⟨1, by norm_num⟩ ≠
      shiftedParetoPath 1 (1 / 2) J ⟨1, by norm_num⟩ := by
  norm_num [shiftedStepPath_apply, shiftedParetoPath_apply, walkPath_zero]
  linarith

example : Integrable (fun z : ℤ => (z : ℝ)) (Measure.dirac (-1)) ∧
    mean (Measure.dirac (-1)) = -1 ∧
    Measure.dirac (-1 : ℤ) {z : ℤ | z < -1} = 0 :=
  ⟨integrable_dirac (by simp), by simp [mean], by simp⟩

example (β : ℝ) : ¬ IsRegVaryAtTop (rightTail (Measure.dirac (-1))) (-β) := by
  intro hreg
  have hzero : ∀ᶠ x : ℝ in atTop, rightTail (Measure.dirac (-1)) x = 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [rightTail, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      show ¬ x ≤ -1 by linarith]
  obtain ⟨x, hx, hx'⟩ := ((eventually_rightTail_pos _ hreg).and hzero).exists
  rw [hx'] at hx
  exact (lt_irrefl 0) hx

example : (conditionedPathLaw fixtureSteps 1).toMeasure = (iidStepLaw fixtureSteps).toMeasure := by
  have he : prefixEvent 1 = univ := by
    ext ω
    refine ⟨fun _ => mem_univ _, fun _ i hi => ?_⟩
    have hi' : i = 0 := by omega
    simp [hi', walkPath_zero]
  rw [conditionedPathLaw_toMeasure fixtureSteps (n := 1) (by simp [he]),
    he, cond_univ, iidStepLaw_toMeasure]

example (w : ℕ → ℤ) :
    (iidStepLaw fixtureSteps).toMeasure.map walkPath ≠ Measure.dirac w := by
  let e : (ℕ → ℤ) → ℤ := fun a => a 1
  have hm : Measurable e := measurable_pi_apply 1
  have he : e ∘ walkPath = fun ω => ω 0 := by
    funext ω
    simp [e, walkPath_succ, walkPath_zero]
  have h := Measure.map_map (μ := (iidStepLaw fixtureSteps).toMeasure) hm measurable_walkPath_fun
  rw [he, iidStepLaw_toMeasure, Measure.infinitePi_map_eval] at h
  intro hd
  have hd' : (Measure.infinitePi fun _ : ℕ => fixtureSteps).map walkPath =
      Measure.dirac w := by simpa only [iidStepLaw_toMeasure] using hd
  rw [hd', Measure.map_dirac' hm] at h
  obtain ⟨x, hx, hxw⟩ := ((eventually_rightTail_pos fixtureSteps
    fixtureSteps_regularVariation).and (eventually_gt_atTop ((w 1 : ℤ) : ℝ))).exists
  rw [← h] at hx
  simp [e, rightTail, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    hxw.not_ge] at hx

end NegativeDriftPathTVNarrow
