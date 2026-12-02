/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftPathTV
public import BGW.Skorokhod.ExitPartition
public import BGW.Skorokhod.PolishTightness
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Pareto
import Mathlib.Topology.Algebra.Order.Floor
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import BGW.Probability.RandomWalk.NegativeDriftPathTimeChangeAux
import BGW.Probability.RandomWalk.NegativeDriftPathCouplingAux
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Shifted paths and the joint negative-drift limit interface

On a compact horizon `T ≥ 0`, shifted time is `s = t + 1`. The step path is zero for `s < 1` and
is `n⁻¹ W_{⌊n(s-1)⌋₊}` for `s ≥ 1`. Its intended limit is zero before time one and
`J - γ(s-1)`
afterwards. The scaled hitting time is `ζ / n`, with division by zero and an infinite hitting time
totalized to zero. The Pareto variable supplies both the limiting path and the hitting coordinate
`J / γ`. The integer position paths become real paths by coordinatewise casting.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators
open BGW.Analysis.RegularVariation
open BGW.Skorokhod

namespace BGW.Probability.RandomWalk

/-- Casting an integer walk position gives the corresponding real partial sum. -/
theorem walkPath_cast_eq_partialSum (ω : ℕ → ℤ) (k : ℕ) :
    (walkPath ω k : ℝ) = RealWalk.partialSum (fun i => (ω i : ℝ)) k := by
  simp [walkPath, RealWalk.partialSum]

private theorem tendsto_natFloor_right (x : ℝ) :
    Tendsto (fun y : ℝ => ⌊y⌋₊) (𝓝[≥] x) (pure ⌊x⌋₊) := by
  rw [← Int.floor_toNat]
  exact (tendsto_pure_pure (fun z : ℤ => z.toNat) _).comp
    (tendsto_floor_right_pure_floor x)

private theorem isCadlag_realStep (n : ℕ) (ω : ℕ → ℝ) (hn : 0 < n) :
    IsCadlag (fun t : ℝ => RealWalk.partialSum ω ⌊(n : ℝ) * t⌋₊ / (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro x
    have hx : Tendsto (fun y : ℝ => (n : ℝ) * y) (𝓝[>] x)
        (𝓝[≥] ((n : ℝ) * x)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_le_mul_of_nonneg_left hy.le hn'.le
    have h := (tendsto_natFloor_right ((n : ℝ) * x)).comp hx
    exact (tendsto_pure_nhds (fun k : ℕ => RealWalk.partialSum ω k / (n : ℝ)) _).comp h
  · intro x
    have hx : Tendsto (fun y : ℝ => (n : ℝ) * y) (𝓝[<] x)
        (𝓝[<] ((n : ℝ) * x)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_lt_mul_of_pos_left hy hn'
    have hf := (tendsto_floor_left_pure_ceil_sub_one ((n : ℝ) * x)).comp hx
    have hf' := (tendsto_pure_pure (fun z : ℤ =>
      RealWalk.partialSum ω z.toNat / (n : ℝ)) _).comp hf
    exact ⟨RealWalk.partialSum ω (⌈(n : ℝ) * x⌉ - 1).toNat / (n : ℝ),
      hf'.mono_right (pure_le_nhds _)⟩

private theorem isCadlag_zeroUntil_one {F : ℝ → ℝ} (hF : IsCadlag F) :
    IsCadlag (fun t : ℝ => if 1 ≤ t then F (t - 1) else 0) := by
  constructor
  · intro x
    by_cases hx : 1 ≤ x
    · have hsub : Tendsto (fun y : ℝ => y - 1) (𝓝[>] x) (𝓝[>] (x - 1)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with y hy
          have hxy : x < y := hy
          exact sub_lt_sub_right hxy 1
      have hlim := (hF.isRightContinuous (x - 1)).tendsto.comp hsub
      simp only [ContinuousWithinAt, ite_eq_left hx]
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply]
      rw [ite_eq_left (hx.trans (show x ≤ y from (show x < y from hy).le))]
    · have hlt : x < 1 := lt_of_not_ge hx
      have hnhd : Set.Iio 1 ∈ 𝓝 x := Iio_mem_nhds hlt
      have hev : ∀ᶠ y : ℝ in 𝓝[>] x, y < 1 := mem_nhdsWithin_of_mem_nhds hnhd
      have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] x) (𝓝 0) := tendsto_const_nhds
      simp only [ContinuousWithinAt, ite_eq_right hx]
      apply hzero.congr'
      filter_upwards [hev] with y hy
      simp [not_le_of_gt hy]
  · intro x
    by_cases hx : 1 < x
    · have hsub : Tendsto (fun y : ℝ => y - 1) (𝓝[<] x) (𝓝[<] (x - 1)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with y hy
          have hxy : y < x := hy
          exact sub_lt_sub_right hxy 1
      obtain ⟨l, hl⟩ := hF.tendsto_nhdsLT (x - 1)
      refine ⟨l, (hl.comp hsub).congr' ?_⟩
      have hev : ∀ᶠ y : ℝ in 𝓝[<] x, 1 < y :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)
      filter_upwards [self_mem_nhdsWithin, hev] with y hy hy1
      simp only [Function.comp_apply]
      rw [ite_eq_left hy1.le]
    · have hle : x ≤ 1 := le_of_not_gt hx
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hxy : y < x := hy
      simp [show ¬1 ≤ y by linarith]

/-- The displayed shifted floor-step function is cadlag on every compact horizon. -/
private theorem isCadlag_shiftedStepPath (T : ℝ) (n : ℕ) (ω : ℕ → ℤ) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T => if 1 ≤ (s : ℝ) then
      (walkPath ω ⌊(n : ℝ) * ((s : ℝ) - 1)⌋₊ : ℝ) / (n : ℝ) else 0) := by
  by_cases hn : n = 0
  · subst n
    convert (IsCadlag.const : IsCadlag (fun _ : Set.Icc (0 : ℝ) T => (0 : ℝ))) using 1
    funext s
    simp [walkPath_zero]
  · have hreal := isCadlag_zeroUntil_one
      (isCadlag_realStep n (fun i => (ω i : ℝ)) (Nat.pos_of_ne_zero hn))
    have hglobal : IsCadlag (fun t : ℝ => if 1 ≤ t then
        (walkPath ω ⌊(n : ℝ) * (t - 1)⌋₊ : ℝ) / (n : ℝ) else 0) := by
      convert hreal using 1
      funext t
      split_ifs <;> simp [walkPath_cast_eq_partialSum]
    constructor
    · intro x
      have h := hglobal.isRightContinuous (x : ℝ)
      have hc : Tendsto (fun y : Set.Icc (0 : ℝ) T => (y : ℝ))
          (𝓝[>] x) (𝓝[>] (x : ℝ)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact continuous_subtype_val.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact hy
      exact h.tendsto.comp hc
    · intro x
      obtain ⟨l, hl⟩ := hglobal.tendsto_nhdsLT (x : ℝ)
      refine ⟨l, hl.comp ?_⟩
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact continuous_subtype_val.continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy

/-- On horizon `T`, the shifted cadlag step path is zero before time one. At `n = 0` it is zero;
for `T < 0` the empty-domain convention applies. -/
@[no_expose]
noncomputable def shiftedStepPath (T : ℝ) (n : ℕ) (ω : ℕ → ℤ) : D T ℝ where
  toFun s := if 1 ≤ (s : ℝ) then
    (walkPath ω ⌊(n : ℝ) * ((s : ℝ) - 1)⌋₊ : ℝ) / (n : ℝ) else 0
  isCadlag' := isCadlag_shiftedStepPath T n ω

/-- The shifted step-path formula, including its zero branch before time one. -/
@[simp] theorem shiftedStepPath_apply (T : ℝ) (n : ℕ) (ω : ℕ → ℤ)
    (s : Set.Icc (0 : ℝ) T) :
    shiftedStepPath T n ω s = if 1 ≤ (s : ℝ) then
      (walkPath ω ⌊(n : ℝ) * ((s : ℝ) - 1)⌋₊ : ℝ) / (n : ℝ) else 0 := by
  rfl

/-- After shifted time one, the integer step path is the translated canonical real step path. -/
theorem shiftedStepPath_eq_realStepPath (T : ℝ) (n : ℕ) (ω : ℕ → ℤ)
    (s : Set.Icc (0 : ℝ) T) (hs : 1 ≤ (s : ℝ)) :
    shiftedStepPath T n ω s =
      realStepPath T n (n : ℝ) (fun i => (ω i : ℝ))
        ⟨(s : ℝ) - 1, ⟨sub_nonneg.mpr hs, by linarith [s.property.2]⟩⟩ := by
  simp [shiftedStepPath_apply, hs, realStepPath_apply, walkPath_cast_eq_partialSum]

private theorem isCadlag_shiftedParetoPath (T γ J : ℝ) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T =>
      if 1 ≤ (s : ℝ) then J - γ * ((s : ℝ) - 1) else 0) := by
  have hcont : Continuous (fun t : ℝ => J - γ * t) := by fun_prop
  have hreal := isCadlag_zeroUntil_one hcont.isCadlag
  constructor
  · intro x
    have h := hreal.isRightContinuous (x : ℝ)
    have hc : Tendsto (fun y : Set.Icc (0 : ℝ) T => (y : ℝ))
        (𝓝[>] x) (𝓝[>] (x : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact continuous_subtype_val.continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy
    exact h.tendsto.comp hc
  · intro x
    obtain ⟨l, hl⟩ := hreal.tendsto_nhdsLT (x : ℝ)
    refine ⟨l, hl.comp ?_⟩
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact continuous_subtype_val.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hy

/-- The limiting cadlag path with jump size `J` at shifted time one. -/
@[no_expose]
noncomputable def shiftedParetoPath (T γ J : ℝ) : D T ℝ where
  toFun s := if 1 ≤ (s : ℝ) then J - γ * ((s : ℝ) - 1) else 0
  isCadlag' := isCadlag_shiftedParetoPath T γ J

/-- The shifted Pareto-path formula before, at, and after time one. -/
@[simp] theorem shiftedParetoPath_apply (T γ J : ℝ) (s : Set.Icc (0 : ℝ) T) :
    shiftedParetoPath T γ J s =
      if 1 ≤ (s : ℝ) then J - γ * ((s : ℝ) - 1) else 0 := by
  rfl

/-- The first strictly negative time divided by `n`; infinite times and `n = 0` totalize to zero. -/
noncomputable def scaledHittingTime (n : ℕ) (ω : ℕ → ℤ) : ℝ :=
  (ENat.toENNReal (walkHitting ω)).toReal / (n : ℝ)

/-- The shifted path depends measurably on the infinite increment sequence. -/
theorem measurable_shiftedStepPath (T : ℝ) (n : ℕ) :
    Measurable (shiftedStepPath T n) := by
  let N := ⌊(n : ℝ) * max 0 (T - 1)⌋₊
  let pref : (ℕ → ℤ) → (Fin N → ℤ) := fun ω i => ω i
  let fill : (Fin N → ℤ) → (ℕ → ℤ) := fun a i => if h : i < N then a ⟨i, h⟩ else 0
  have hpref : Measurable pref := by fun_prop
  have hcount : (Set.range pref).Countable := Set.to_countable _
  have hfactor : shiftedStepPath T n =
      (fun a => shiftedStepPath T n (fill a)) ∘ pref := by
    funext ω
    apply BGW.Skorokhod.ext
    intro s
    simp only [Function.comp_apply, shiftedStepPath_apply]
    split_ifs with hs
    · congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have hfloor : ⌊(n : ℝ) * ((s : ℝ) - 1)⌋₊ ≤ N := by
        apply Nat.floor_mono
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        have hsT : (s : ℝ) ≤ T := s.property.2
        exact (sub_le_sub_right hsT 1).trans (le_max_right _ _)
      have hiN : i < N := (Finset.mem_range.mp hi).trans_le hfloor
      simp [fill, pref, hiN]
    · rfl
  rw [hfactor]
  exact Measurable.comp_of_countable_range hpref hcount _

/-- The limiting shifted path depends measurably on its Pareto jump variable. -/
theorem measurable_shiftedParetoPath (T γ : ℝ) :
    Measurable (shiftedParetoPath T γ) := by
  have hlip : LipschitzWith 1 (shiftedParetoPath T γ) := by
    apply LipschitzWith.of_dist_le_mul
    intro J K
    have hdist : dist (shiftedParetoPath T γ J) (shiftedParetoPath T γ K) ≤ dist J K := by
      by_cases hT : 0 ≤ T
      · let _ : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, by simp [hT]⟩⟩
        calc
          _ ≤ ⨆ s, dist (shiftedParetoPath T γ J s) (shiftedParetoPath T γ K s) :=
            dist_le_iSup_dist _ _
          _ ≤ dist J K := by
            apply ciSup_le
            intro s
            simp only [shiftedParetoPath_apply]
            split_ifs
            · simp [Real.dist_eq]
            · simp
      · have heq : shiftedParetoPath T γ J = shiftedParetoPath T γ K := by
          ext s
          have hs0 := s.property.1
          have hsT := s.property.2
          linarith
        rw [heq]
        simp
    simpa using hdist
  exact hlip.continuous.measurable

/-- The scaled first-negative hitting time is measurable. -/
theorem measurable_scaledHittingTime (n : ℕ) : Measurable (scaledHittingTime n) := by
  exact (((measurable_of_countable ENat.toENNReal).comp
    measurable_walkHitting).ennreal_toReal).div_const _

/-- The paired shifted step path and scaled hitting time form a measurable map. -/
theorem measurable_jointShiftedStepPath (T : ℝ) (n : ℕ) :
    Measurable (fun ω : ℕ → ℤ => (shiftedStepPath T n ω, scaledHittingTime n ω)) := by
  exact (measurable_shiftedStepPath T n).prodMk (measurable_scaledHittingTime n)

/-- The paired shifted Pareto path and `J / γ` form a measurable map of `J`. -/
theorem measurable_jointShiftedParetoPath (T γ : ℝ) :
    Measurable (fun J : ℝ => (shiftedParetoPath T γ J, J / γ)) := by
  exact (measurable_shiftedParetoPath T γ).prodMk (measurable_id.div_const γ)

/-- At a finite hitting time, the scaled clock is its natural-number value divided by `n`. -/
theorem scaledHittingTime_eq_untopA_div (n : ℕ) (ω : ℕ → ℤ)
    (h : walkHitting ω < ⊤) :
    scaledHittingTime n ω = (walkHitting ω).untopA / (n : ℝ) := by
  obtain ⟨ζ, hζ⟩ := ENat.ne_top_iff_exists.mp h.ne
  have hto : ENat.toENNReal (walkHitting ω) = (ζ : ℝ≥0∞) := by
    rw [← hζ, ENat.toENNReal_coe]
  have hu : (walkHitting ω).untopA = ζ := by
    rw [← hζ]
    rfl
  rw [scaledHittingTime, hto, hu]
  simp

/-- Joint finite-horizon law of the shifted step path and scaled hitting time. -/
noncomputable def jointShiftedStepPathLaw (T : ℝ) (n : ℕ)
    (P : ProbabilityMeasure (ℕ → ℤ)) : ProbabilityMeasure (D T ℝ × ℝ) :=
  P.map (fun ω => (shiftedStepPath T n ω, scaledHittingTime n ω))

/-- The joint step-path law is the measure pushforward of its displayed paired map. -/
theorem jointShiftedStepPathLaw_toMeasure (T : ℝ) (n : ℕ)
    (P : ProbabilityMeasure (ℕ → ℤ)) :
    (jointShiftedStepPathLaw T n P).toMeasure =
      P.toMeasure.map (fun ω => (shiftedStepPath T n ω, scaledHittingTime n ω)) := by
  rfl

/-- The Pareto jump law on `ℝ`, packaged using its existing Mathlib probability instance. -/
noncomputable def paretoJumpLaw {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ProbabilityMeasure ℝ :=
  ⟨paretoMeasure γ β, isProbabilityMeasure_paretoMeasure hγ hβ⟩

/-- The underlying Pareto measure is the existing Mathlib measure. -/
@[simp] theorem paretoJumpLaw_toMeasure {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (paretoJumpLaw hβ hγ).toMeasure = paretoMeasure γ β := by
  rfl

/-- The Pareto jump has the closed upper tail `P(J ≥ x) = (γ / x)^β` for `x ≥ γ`. -/
theorem paretoJumpLaw_real_Ici {β γ x : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hx : γ ≤ x) :
    (paretoJumpLaw hβ hγ).toMeasure.real (Set.Ici x) = (γ / x) ^ β := by
  have hxpos : 0 < x := hγ.trans_le hx
  rw [paretoJumpLaw_toMeasure, measureReal_def, paretoMeasure,
    withDensity_apply _ measurableSet_Ici, setLIntegral_congr_fun measurableSet_Ici]
  · rw [← integral_eq_lintegral_of_nonneg_ae]
    · rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_Ioi_rpow_of_lt (a := -(β + 1)) (by linarith) hxpos]
      change β * γ ^ β * (-x ^ (-(β + 1) + 1) / (-(β + 1) + 1)) = (γ / x) ^ β
      rw [show -(β + 1) + 1 = -β by ring]
      have hβne : -β ≠ 0 := neg_ne_zero.mpr hβ.ne'
      field_simp [hβne, ne_of_gt (Real.rpow_pos_of_pos hγ β),
        ne_of_gt (Real.rpow_pos_of_pos hxpos β)]
      rw [Real.div_rpow hγ.le hxpos.le, Real.rpow_neg hxpos.le, div_eq_mul_inv]
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      have hnonneg := paretoPDFReal_nonneg hγ.le hβ.le y
      rw [paretoPDFReal, ite_eq_left (hx.trans hy)] at hnonneg
      exact hnonneg
    · fun_prop
  · intro y hy
    exact paretoPDF_of_le (hx.trans hy)

/-- Joint limit law of the shifted Pareto path and the hitting coordinate `J / γ`. -/
noncomputable def jointShiftedParetoPathLaw (T : ℝ) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) : ProbabilityMeasure (D T ℝ × ℝ) :=
  (paretoJumpLaw hβ hγ).map (fun J => (shiftedParetoPath T γ J, J / γ))

/-- The joint Pareto law is the Pareto-measure pushforward of its displayed paired map. -/
theorem jointShiftedParetoPathLaw_toMeasure (T : ℝ) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    (jointShiftedParetoPathLaw T hβ hγ).toMeasure =
      (paretoJumpLaw hβ hγ).toMeasure.map
        (fun J => (shiftedParetoPath T γ J, J / γ)) := by
  rfl

private theorem ae_eventually_walkPath_lt (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ : 0 < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), ∀ C : ℝ, ∃ N : ℕ,
      (walkPath ω N : ℝ) < C := by
  filter_upwards [ae_tendsto_intWalkAverage ν hint] with ω hω
  rw [hmean] at hω
  intro C
  have hneg : -γ < 0 := neg_neg_of_pos hγ
  have hlim : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, (ω i : ℝ)) / (N : ℝ) - C / (N : ℝ)) atTop
      (𝓝 (-γ)) := by
    simpa using hω.sub (tendsto_const_div_atTop_nhds_zero_nat C)
  obtain ⟨N, hN, hNpos⟩ := (hlim.eventually (Iio_mem_nhds hneg)).and
    (eventually_gt_atTop (0 : ℕ)) |>.exists
  refine ⟨N, ?_⟩
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hNpos
  rw [walkPath_cast_eq_partialSum]
  exact (div_lt_div_iff_of_pos_right hNreal).mp (sub_neg.mp hN)

private theorem ae_walkHitting_lt_top_iid (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ : 0 < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), walkHitting ω < ⊤ := by
  filter_upwards [ae_eventually_walkPath_lt ν hγ hint hmean] with ω hω
  obtain ⟨N, hN⟩ := hω 0
  have hmem : walkPath ω N ∈ Set.Iio (0 : ℤ) := by exact_mod_cast hN
  have hle : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h
    subst N
    rw [walkPath_zero] at hmem
    exact (lt_irrefl (0 : ℤ) hmem).elim
  exact (hittingAfter_le_of_mem (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
    (s := Set.Iio 0) (n := 1) (i := N) hle hmem).trans_lt (WithTop.coe_lt_top N)

private theorem walkPath_splice_add (k N : ℕ) (a b : ℕ → ℤ) (x : ℤ) :
    walkPath (spliceIncrements k a x b) (k + 1 + N) =
      walkPath (spliceIncrements k a x b) (k + 1) + walkPath b N := by
  induction N with
  | zero => simp [walkPath_zero]
  | succ N ih =>
      have hcoord : k + 1 + N = k + N + 1 := by omega
      calc
        _ = walkPath (spliceIncrements k a x b) (k + 1 + N) +
            spliceIncrements k a x b (k + 1 + N) := walkPath_succ _ _
        _ = (walkPath (spliceIncrements k a x b) (k + 1) + walkPath b N) + b N := by
          rw [ih, hcoord, spliceIncrements_apply_add]
        _ = walkPath (spliceIncrements k a x b) (k + 1) + (walkPath b N + b N) :=
          Int.add_assoc _ _ _
        _ = walkPath (spliceIncrements k a x b) (k + 1) + walkPath b (N + 1) := by
          exact congrArg (fun z => walkPath (spliceIncrements k a x b) (k + 1) + z)
            (walkPath_succ b N).symm

private theorem ae_walkHitting_lt_top_oneBigJumpAtLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (n k : ℕ) :
    ∀ᵐ ω ∂(oneBigJumpAtLaw ν γ n k).toMeasure, walkHitting ω < ⊤ := by
  have hmap : MeasurableSet {ω : ℕ → ℤ | walkHitting ω < ⊤} := by
    exact measurable_walkHitting (MeasurableSet.of_discrete :
      MeasurableSet {t : ℕ∞ | t < ⊤})
  have hP : MeasurableSet {q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) |
      walkHitting (spliceIncrements k q.1 q.2.1 q.2.2) < ⊤} :=
    (measurable_walkHitting.comp (measurable_spliceIncrements k))
      (MeasurableSet.of_discrete : MeasurableSet {t : ℕ∞ | t < ⊤})
  rw [oneBigJumpAtLaw_toMeasure, ae_map_iff (measurable_spliceIncrements k).aemeasurable hmap]
  rw [Measure.ae_prod_iff_ae_ae hP]
  filter_upwards [] with a
  have hPa : MeasurableSet {q : ℤ × (ℕ → ℤ) |
      walkHitting (spliceIncrements k a q.1 q.2) < ⊤} := by
    have hm : Measurable (fun q : ℤ × (ℕ → ℤ) => spliceIncrements k a q.1 q.2) :=
      (measurable_spliceIncrements k).comp (measurable_const.prodMk measurable_id)
    exact (measurable_walkHitting.comp hm)
      (MeasurableSet.of_discrete : MeasurableSet {t : ℕ∞ | t < ⊤})
  rw [Measure.ae_prod_iff_ae_ae hPa]
  filter_upwards [] with x
  filter_upwards [ae_eventually_walkPath_lt ν hγ hint hmean] with b hb
  obtain ⟨N, hN⟩ := hb (-(walkPath (spliceIncrements k a x b) (k + 1) : ℝ))
  have hsum : (walkPath (spliceIncrements k a x b) (k + 1 + N) : ℝ) < 0 := by
    rw [walkPath_splice_add, Int.cast_add]
    linarith [hN]
  have hmem : walkPath (spliceIncrements k a x b) (k + 1 + N) ∈ Set.Iio (0 : ℤ) := by
    exact_mod_cast hsum
  exact (hittingAfter_le_of_mem (u := fun j (ω : ℕ → ℤ) => walkPath ω j)
    (s := Set.Iio 0) (n := 1) (i := k + 1 + N) (by omega) hmem).trans_lt
      (WithTop.coe_lt_top (k + 1 + N))

/-- Under the stated hypotheses, the comparison one-big-jump law has an a.s. finite hitting time. -/
theorem ae_walkHitting_lt_top_oneBigJumpPathLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0) (n : ℕ) :
    ∀ᵐ ω ∂(oneBigJumpPathLaw ν γ n).toMeasure, walkHitting ω < ⊤ := by
  have hs := summable_survivalTail_add_one ν hγ hint hmean hskip
  rw [oneBigJumpPathLaw_toMeasure ν γ n hs, Measure.ae_sum_iff]
  intro k
  exact Measure.ae_smul_measure (ae_walkHitting_lt_top_oneBigJumpAtLaw ν hγ hint hmean n k) _

/-- On a nonnull survival prefix, the conditioned whole-path law has an a.s. finite hitting time. -/
theorem ae_walkHitting_lt_top_conditionedPathLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (n : ℕ) (hn : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent n) ≠ 0) :
    ∀ᵐ ω ∂(conditionedPathLaw ν n).toMeasure, walkHitting ω < ⊤ := by
  rw [conditionedPathLaw_toMeasure ν hn, ae_iff]
  have hbad : (Measure.infinitePi fun _ : ℕ => ν) {ω | ¬walkHitting ω < ⊤} = 0 := by
    exact ae_iff.mp (ae_walkHitting_lt_top_iid ν hγ hint hmean)
  have hBmeas : MeasurableSet {ω : ℕ → ℤ | ¬walkHitting ω < ⊤} := by
    exact measurable_walkHitting (MeasurableSet.of_discrete :
      MeasurableSet {t : ℕ∞ | ¬t < ⊤})
  rw [ProbabilityTheory.cond_apply' hBmeas]
  have hinter : (Measure.infinitePi fun _ : ℕ => ν)
      (prefixEvent n ∩ {ω | ¬walkHitting ω < ⊤}) = 0 :=
    measure_mono_null Set.inter_subset_right hbad
  rw [hinter, mul_zero]

private theorem tendsto_scaledHittingTime_splice {γ J : ℝ} (hγ : 0 < γ) (hJ : 0 < J)
    (k : ℕ) {a b : ℕ → ℤ} (ha : a ∈ prefixEvent (k + 1)) (x : ℕ → ℤ)
    (hx : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 J))
    (hb : Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ))) :
    Tendsto (fun n : ℕ => scaledHittingTime n (spliceIncrements k a (x n) b))
      atTop (𝓝 (J / γ)) := by
  let z (n : ℕ) : ℝ := (walkPath a k : ℝ) + x n
  have hz : Tendsto (fun n : ℕ => z n / (n : ℝ)) atTop (𝓝 J) := by
    simpa only [z, add_div, zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (walkPath a k : ℝ)).add hx
  have hbounds {δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) :
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        (z n / (n : ℝ) - C / (n : ℝ)) / (γ + δ) <
          scaledHittingTime n (spliceIncrements k a (x n) b) ∧
        scaledHittingTime n (spliceIncrements k a (x n) b) ≤
          (z n / (n : ℝ) + C / (n : ℝ)) / (γ - δ) + (k + 2 : ℝ) / (n : ℝ) := by
    obtain ⟨C, _, hC⟩ := walk_error_bound hδ hb
    refine ⟨C, ?_⟩
    filter_upwards [hz.eventually_const_lt hJ, eventually_gt_atTop (0 : ℕ)] with n hzn hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hzn' : 0 < z n := (by simpa using (lt_div_iff₀ hn').mp hzn)
    let w := spliceIncrements k a (x n) b
    have hval (i : ℕ) : (walkPath w (k + 1 + i) : ℝ) = z n + (walkPath b i : ℝ) := by
      simp only [w, walkPath_splice_after, Int.cast_add, z]
    obtain ⟨m, hm⟩ := exists_nat_gt ((z n + C) / (γ - δ))
    have hm' := (div_lt_iff₀ (sub_pos.mpr hδγ)).mp hm
    have hneg : walkPath w (k + 1 + m) ∈ Iio (0 : ℤ) := by
      have hs := (abs_le.mp (hC m)).2
      have hh : (walkPath w (k + 1 + m) : ℝ) < 0 := by rw [hval]; linarith
      exact_mod_cast hh
    have hfin : walkHitting w < ⊤ :=
      (hittingAfter_le_of_mem (u := fun i (ω : ℕ → ℤ) => walkPath ω i)
        (n := 1) (by omega) hneg).trans_lt (WithTop.coe_lt_top _)
    let H := (walkHitting w).untopA
    have hH : (H : WithTop ℕ) = walkHitting w := by
      rw [show H = (walkHitting w).untop hfin.ne from WithTop.untopA_eq_untop hfin.ne]
      exact WithTop.coe_untop _ hfin.ne
    have hHneg : walkPath w H < 0 := hittingAfter_mem_set_of_ne_top hfin.ne
    have hsurv (i : ℕ) (hi : i ≤ k + 1) : 0 ≤ walkPath w i := by
      by_cases hik : i ≤ k
      · rw [walkPath_splice_before _ _ _ _ _ hik]
        exact ha i (by omega)
      · have he : i = k + 1 + 0 := by omega
        rw [he]
        exact_mod_cast (show 0 ≤ (walkPath w (k + 1 + 0) : ℝ) by
          rw [hval, walkPath_zero]
          simpa using hzn'.le)
    have hpos : k + 1 < H := lt_of_not_ge fun h => hHneg.not_ge (hsurv H h)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show k + 2 ≤ H by omega)
    have hHprev : (k + 1 + i : ℕ) < H := by omega
    have hprev : 0 ≤ walkPath w (k + 1 + i) := by
      apply le_of_not_gt
      have htime : ((k + 1 + i : ℕ) : WithTop ℕ) < walkHitting w := by
        rw [← hH]
        exact_mod_cast hHprev
      exact notMem_of_lt_hittingAfter (u := fun j (ω : ℕ → ℤ) => walkPath ω j)
        (s := Iio 0) (n := 1) htime (by omega)
    have hlast : (walkPath w (k + 1 + (i + 1)) : ℝ) < 0 := by
      have he : k + 1 + (i + 1) = H := by omega
      rw [he]
      exact_mod_cast hHneg
    have hu : 0 ≤ (walkPath w (k + 1 + i) : ℝ) := by exact_mod_cast hprev
    rw [hval] at hu hlast
    have hlow : z n - C < (γ + δ) * (H : ℝ) := by
      have hle : ((i + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (show i + 1 ≤ H by omega)
      have hh := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ γ + δ)
      linarith [(abs_le.mp (hC (i + 1))).1]
    have hu' : (γ - δ) * (i : ℝ) ≤ z n + C := by
      linarith [(abs_le.mp (hC i)).2]
    rw [scaledHittingTime_eq_untopA_div n w hfin]
    change _ < (H : ℝ) / n ∧ (H : ℝ) / n ≤ _
    refine ⟨?_, ?_⟩
    · rw [← sub_div, div_right_comm, div_lt_div_iff_of_pos_right hn',
        div_lt_iff₀ (by linarith)]
      linarith
    · rw [← add_div, div_right_comm (z n + C), ← add_div, div_le_div_iff_of_pos_right hn']
      have hi' : (H : ℝ) = (k : ℝ) + 2 + (i : ℝ) := by exact_mod_cast hi
      have hdiv : (i : ℝ) ≤ (z n + C) / (γ - δ) :=
        (le_div_iff₀ (sub_pos.mpr hδγ)).mpr (by linarith)
      linarith
  have hcont {u : ℝ} (hu : u ≠ 0) :
      ContinuousAt (fun t : ℝ => J / t) u := continuousAt_const.div continuousAt_id hu
  rw [tendsto_order]
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · have hlim : Tendsto (fun δ : ℝ => J / (γ + δ)) (𝓝[>] 0) (𝓝 (J / γ)) := by
      exact (hcont hγ.ne').tendsto.comp
        (by
          have hf : Continuous (fun t : ℝ => γ + t) := by fun_prop
          simpa using (hf.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto)
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < γ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hγ)
    obtain ⟨δ, ⟨hδl, hδγ⟩, hδ⟩ :=
      (((hlim.eventually_const_lt hl).and hsmall).and self_mem_nhdsWithin).exists
    obtain ⟨C, hC⟩ := hbounds hδ hδγ
    have h := (hz.sub (tendsto_const_div_atTop_nhds_zero_nat C)).div_const (γ + δ)
    rw [sub_zero] at h
    filter_upwards [h.eventually_const_lt hδl, hC] with n hn hn'
    exact hn.trans hn'.1
  · have hlim : Tendsto (fun δ : ℝ => J / (γ - δ)) (𝓝[>] 0) (𝓝 (J / γ)) := by
      exact (hcont hγ.ne').tendsto.comp
        (by
          have hf : Continuous (fun t : ℝ => γ - t) := by fun_prop
          simpa using (hf.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto)
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < γ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hγ)
    obtain ⟨δ, ⟨hδu, hδγ⟩, hδ⟩ :=
      (((hlim.eventually_lt_const hu).and hsmall).and self_mem_nhdsWithin).exists
    obtain ⟨C, hC⟩ := hbounds hδ hδγ
    have h := ((hz.add (tendsto_const_div_atTop_nhds_zero_nat C)).div_const (γ - δ)).add
      (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 2))
    rw [add_zero, add_zero] at h
    filter_upwards [h.eventually_lt_const hδu, hC] with n hn hn'
    exact hn'.2.trans_lt hn

private theorem tendsto_shiftedStepPath_splice {γ J : ℝ} (hγ : 0 < γ)
    (T : ℝ) (hT : 0 ≤ T) (hT1 : T ≠ 1)
    (k : ℕ) (a b : ℕ → ℤ) (x : ℕ → ℤ)
    (hx : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 J))
    (hb : Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ))) :
    Tendsto (fun n : ℕ => shiftedStepPath T n (spliceIncrements k a (x n) b))
      atTop (𝓝 (shiftedParetoPath T γ J)) := by
  rcases lt_or_gt_of_ne hT1 with h | h
  · apply tendsto_const_nhds.congr
    intro n
    ext t
    have ht : ¬1 ≤ (t : ℝ) := not_le.mpr (t.2.2.trans_lt h)
    simp [shiftedStepPath_apply, shiftedParetoPath_apply, ht]
  let r (n : ℕ) := 1 + ((k : ℝ) + 1) / (n : ℝ)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 1))
  let σ (n : ℕ) : TimeChange T :=
    if hn : 0 < r n ∧ r n < T then
      (exists_align_timeChange h hn.1 hn.2).choose
    else OrderIso.refl _
  have hσ : ∀ᶠ n in atTop,
      (∀ t : Icc (0 : ℝ) T, 1 ≤ (t : ℝ) ↔ r n ≤ (σ n t : ℝ)) ∧
      ∀ t : Icc (0 : ℝ) T, |(σ n t : ℝ) - t| ≤ |r n - 1| := by
    filter_upwards [hr.eventually_const_lt zero_lt_one, hr.eventually_lt_const h] with n h₀ h₁
    simpa only [σ, dite_eq_left (show 0 < r n ∧ r n < T from ⟨h₀, h₁⟩)] using
      (exists_align_timeChange h h₀ h₁).choose_spec
  have hr0 : Tendsto (fun n => |r n - 1|) atTop (𝓝 0) := by
    simpa using (hr.sub_const 1).abs
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨σ, ?_, ?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun n => Real.iSup_nonneg fun _ => abs_nonneg _)
      (hσ.mono fun _ hn => ciSup_le hn.2) hr0
  have htime : Tendsto (fun n : ℕ => γ * (((k : ℝ) + 2) / (n : ℝ) + |r n - 1|))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 2)).add hr0).const_mul γ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₅ : 0 < ε / 5 := by positivity
  have hpre : ∀ᶠ n : ℕ in atTop, ∀ m ≤ k, |(walkPath a m : ℝ) / n| < ε / 5 := by
    have hf (m : ℕ) : Tendsto (fun n : ℕ => |(walkPath a m : ℝ) / n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using (tendsto_const_div_atTop_nhds_zero_nat
        (walkPath a m : ℝ)).abs
    have hsmall : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range (k + 1),
        |(walkPath a m : ℝ) / n| < ε / 5 := by
      rw [Finset.eventually_all]
      exact fun m _ => (hf m).eventually_lt_const hε₅
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hsmall
  filter_upwards [hσ, eventually_gt_atTop (0 : ℕ), hpre, htime.eventually_lt_const hε₅,
    eventually_walk_error_on_compact hb T hε₅, (Metric.tendsto_nhds.mp hx _ hε₅)]
    with n hσn hn hpren htimeN herror hxN
  let w := spliceIncrements k a (x n) b
  have hnu : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ ⨆ t : Icc (0 : ℝ) T,
      dist (shiftedStepPath T n w (σ n t)) (shiftedParetoPath T γ J t) :=
    Real.iSup_nonneg fun _ => dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) (show 4 * (ε / 5) < ε by linarith)
  let s := σ n t
  let m := ⌊(n : ℝ) * ((s : ℝ) - 1)⌋₊
  have hcut : k + 1 ≤ m ↔ r n ≤ (s : ℝ) := by
    rw [Nat.le_floor_iff' (by omega : k + 1 ≠ 0)]
    push_cast
    change (k : ℝ) + 1 ≤ (n : ℝ) * ((s : ℝ) - 1) ↔ _
    have hrEq : r n ≤ (s : ℝ) ↔ ((k : ℝ) + 1) / (n : ℝ) ≤ (s : ℝ) - 1 := by
      change (1 + ((k : ℝ) + 1) / (n : ℝ) ≤ (s : ℝ)) ↔ _
      rw [add_comm (1 : ℝ), le_sub_iff_add_le]
    rw [hrEq, div_le_iff₀ hnu]
    rw [mul_comm ((s : ℝ) - 1)]
  change dist (shiftedStepPath T n w s) (shiftedParetoPath T γ J t) ≤ _
  by_cases ht : 1 ≤ (t : ℝ)
  · have hs : r n ≤ (s : ℝ) := (hσn.1 t).mp ht
    have hr₁ : 1 ≤ r n := le_add_of_nonneg_right (div_nonneg (by positivity) hnu.le)
    have hs' : 1 ≤ (s : ℝ) := hr₁.trans hs
    have hm := hcut.mpr hs
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hm
    have hm1 : (m : ℝ) ≤ (n : ℝ) * ((s : ℝ) - 1) :=
      Nat.floor_le (mul_nonneg hnu.le (sub_nonneg.mpr hs'))
    have hm2 : (n : ℝ) * ((s : ℝ) - 1) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hi1 : (i : ℝ) ≤ T * (n : ℝ) := by
      have hle : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show i ≤ m by omega)
      have hle' := mul_le_mul_of_nonneg_left (show (s : ℝ) - 1 ≤ T by linarith [s.2.2]) hnu.le
      linarith [mul_comm T (n : ℝ)]
    have hi2 : |(i : ℝ) / (n : ℝ) - ((s : ℝ) - 1)| ≤ ((k : ℝ) + 2) / (n : ℝ) := by
      have hi' : (m : ℝ) = (k : ℝ) + 1 + i := by exact_mod_cast hi
      have hup : (i : ℝ) / n ≤ (s : ℝ) - 1 := (div_le_iff₀ hnu).mpr (by linarith)
      have hlower : (s : ℝ) - 1 ≤ ((i : ℝ) + ((k : ℝ) + 2)) / n :=
        (le_div_iff₀ hnu).mpr (by linarith [mul_comm ((s : ℝ) - 1) (n : ℝ)])
      rw [add_div] at hlower
      rw [abs_of_nonpos (sub_nonpos.mpr hup)]
      linarith
    have hdiff : γ * |(i : ℝ) / (n : ℝ) - ((t : ℝ) - 1)| < ε / 5 := by
      have he : (i : ℝ) / n - ((t : ℝ) - 1) =
          ((i : ℝ) / n - ((s : ℝ) - 1)) + ((s : ℝ) - t) := by ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add hi2 (hσn.2 t))) hγ.le).trans_lt htimeN
    have herr : |((walkPath b i : ℝ) + γ * i) / (n : ℝ)| ≤ ε / 5 := by
      rw [abs_div, abs_of_pos hnu, div_le_iff₀ hnu]
      exact herror i hi1
    have hval : (walkPath w m : ℝ) / (n : ℝ) - (J - γ * ((t : ℝ) - 1)) =
        (walkPath a k : ℝ) / n + ((x n : ℝ) / n - J) +
        ((walkPath b i : ℝ) + γ * i) / n - γ * ((i : ℝ) / n - ((t : ℝ) - 1)) := by
      rw [hi, walkPath_splice_after, Int.cast_add, Int.cast_add]
      ring
    rw [shiftedStepPath_apply, shiftedParetoPath_apply, ite_eq_left hs', ite_eq_left ht,
      Real.dist_eq, hval]
    rw [Real.dist_eq] at hxN
    let A := (walkPath a k : ℝ) / n
    let B := (x n : ℝ) / n - J
    let C := ((walkPath b i : ℝ) + γ * i) / n
    let E := γ * ((i : ℝ) / n - ((t : ℝ) - 1))
    change |A + B + C - E| ≤ _
    calc
      _ ≤ |A + B + C| + |E| := abs_sub _ _
      _ ≤ |A| + |B| + |C| + |E| := add_le_add
        ((abs_add_le (A + B) C).trans (add_le_add (abs_add_le A B) le_rfl)) le_rfl
      _ ≤ _ := by
        dsimp [A, B, C, E]
        rw [abs_mul, abs_of_pos hγ]
        linarith [hpren k le_rfl]
  · rw [shiftedParetoPath_apply, ite_eq_right ht, Real.dist_eq, sub_zero, shiftedStepPath_apply]
    by_cases hs : 1 ≤ (s : ℝ)
    · rw [ite_eq_left hs]
      have hm : m ≤ k := by
        have hr' : ¬r n ≤ (s : ℝ) := fun h => ht ((hσn.1 t).mpr h)
        have hh : ¬k + 1 ≤ m := fun h => hr' (hcut.mp h)
        omega
      rw [walkPath_splice_before _ _ _ _ _ hm]
      linarith [hpren m hm]
    · rw [ite_eq_right hs, abs_zero]
      positivity

/-- At every nonnegative continuity horizon `T ≠ 1`, the comparison law converges jointly in local
`J₁` to the Pareto single-jump path and `J / γ`, with the same `J` in both coordinates.
Finite horizons are nonnegative; for `T < 0` the path space is a point. -/
theorem tendsto_joint_oneBigJumpPathLaw_scaledHittingTime
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (T : ℝ) (hT : 0 ≤ T) (hT1 : T ≠ 1) :
    Tendsto (fun n : ℕ => jointShiftedStepPathLaw T n (oneBigJumpPathLaw ν γ n))
      atTop (𝓝 (jointShiftedParetoPathLaw T (zero_lt_one.trans hβ) hγ)) := by
  let Q := paretoJumpLaw (zero_lt_one.trans hβ) hγ
  let qlim := jointShiftedParetoPathLaw T (zero_lt_one.trans hβ) hγ
  have htail (y : ℝ) (hy : γ ≤ y) :
      Q.toMeasure.real (Ici y) = (γ / y) ^ β :=
    paretoJumpLaw_real_Ici (zero_lt_one.trans hβ) hγ hy
  have hatom (y : ℝ) : Q.toMeasure {y} = 0 := by
    change paretoMeasure γ β {y} = 0
    rw [paretoMeasure, withDensity_apply _ (measurableSet_singleton y)]
    simp
  obtain ⟨X, J, hX, hJ, hXlaw, hJlaw, hconv⟩ :=
    exists_tailStep_coupling ν hγ hreg Q htail hatom
  let W := ℕ → ℤ
  let U : ProbabilityMeasure ℝ :=
    ⟨BGW.Probability.RealCoupling.unitProbability, inferInstance⟩
  let B := iidStepLaw ν
  let G (j : ℝ) := (shiftedParetoPath T γ j, j / γ)
  let F (n : ℕ) (w : W) := (shiftedStepPath T n w, scaledHittingTime n w)
  have hF (n : ℕ) : Measurable (F n) := measurable_jointShiftedStepPath T n
  have hG : Measurable G := measurable_jointShiftedParetoPath T γ
  let P (n k : ℕ) := jointShiftedStepPathLaw T n (oneBigJumpAtLaw ν γ n k)
  have hcomp (k : ℕ) : Tendsto (fun n => P n k) atTop (𝓝 qlim) := by
    let A := conditionedPathLaw ν (k + 1)
    let M := A.prod (U.prod B)
    let H (n : ℕ) (q : W × ℝ × W) := F n (spliceIncrements k q.1 (X n q.2.1) q.2.2)
    let L (q : W × ℝ × W) := G (J q.2.1)
    have hH (n : ℕ) : Measurable (H n) := (hF n).comp <|
      (measurable_spliceIncrements k).comp (measurable_fst.prodMk
        (((hX n).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    have hL : Measurable L :=
      hG.comp (hJ.comp (measurable_fst.comp measurable_snd))
    have hA : ∀ᵐ a ∂A.toMeasure, a ∈ prefixEvent (k + 1) := by
      rw [conditionedPathLaw_toMeasure ν (prefix_ne_zero ν hreg k)]
      exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_prefixEvent _)) _
    have h1 : MeasurePreserving Prod.fst M.toMeasure A.toMeasure := measurePreserving_fst
    have h2 : MeasurePreserving (fun q : W × ℝ × W => q.2.1) M.toMeasure U.toMeasure :=
      (measurePreserving_fst (μ := U.toMeasure) (ν := B.toMeasure)).comp
        (measurePreserving_snd (μ := A.toMeasure))
    have h3 : MeasurePreserving (fun q : W × ℝ × W => q.2.2) M.toMeasure B.toMeasure :=
      (measurePreserving_snd (μ := U.toMeasure) (ν := B.toMeasure)).comp
        (measurePreserving_snd (μ := A.toMeasure))
    have hJconv : ∀ᵐ q ∂M.toMeasure, Tendsto (fun n => H n q) atTop (𝓝 (L q)) := by
      filter_upwards [h1.quasiMeasurePreserving.ae hA, h2.quasiMeasurePreserving.ae hconv,
        h3.quasiMeasurePreserving.ae (ae_walk_average ν hint hmean)] with q qa qj qb
      exact (tendsto_shiftedStepPath_splice hγ T hT hT1 k q.1 q.2.2 (fun n => X n q.2.1)
        qj.2 qb).prodMk_nhds
        (tendsto_scaledHittingTime_splice hγ (hγ.trans_le qj.1) k qa
          (fun n => X n q.2.1) qj.2 qb)
    have hlim : Tendsto (fun n => M.map (H n)) atTop (𝓝 (M.map L)) :=
      (tendstoInDistribution_of_ae_tendsto (fun n => (hH n).aemeasurable)
        hL.aemeasurable hJconv).tendsto
    have hLlaw : M.map L = qlim := by
      apply ProbabilityMeasure.toMeasure_injective
      change M.toMeasure.map L =
        (jointShiftedParetoPathLaw T (zero_lt_one.trans hβ) hγ).toMeasure
      rw [jointShiftedParetoPathLaw_toMeasure]
      change M.toMeasure.map (G ∘ J ∘ (fun q : W × ℝ × W => q.2.1)) = Q.toMeasure.map G
      rw [← Measure.map_map hG (hJ.comp h2.measurable),
        ← Measure.map_map hJ h2.measurable, h2.map_eq]
      rw [show U.toMeasure.map J = Q.toMeasure from hJlaw]
    rw [hLlaw] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    change M.toMeasure.map (H n) = (P n k).toMeasure
    rw [jointShiftedStepPathLaw_toMeasure, oneBigJumpAtLaw_toMeasure]
    have hsplit : M.toMeasure.map (Prod.map id (Prod.map (X n) id)) =
        A.toMeasure.prod ((tailStepLaw ν (γ * (n : ℝ))).toMeasure.prod B.toMeasure) := by
      simp only [M, ProbabilityMeasure.toMeasure_prod]
      rw [← Measure.map_prod_map _ _ measurable_id ((hX n).prodMap measurable_id),
        ← Measure.map_prod_map _ _ (hX n) measurable_id]
      simp only [Measure.map_id]
      rw [show U.toMeasure.map (X n) = _ from hXlaw n hn]
    rw [← hsplit, Measure.map_map (measurable_spliceIncrements k) (by fun_prop),
      Measure.map_map (hF n) ((measurable_spliceIncrements k).comp (by fun_prop))]
    rfl
  have hs := summable_survivalTail_add_one ν hγ hint hmean hskip
  let w (k : ℕ) := survivalTail ν (k + 1) / expectedHittingTime ν
  have hE := zero_lt_one.trans_le (one_le_expectedHittingTime ν hs)
  have hw (k : ℕ) : 0 ≤ w k := div_nonneg ENNReal.toReal_nonneg hE.le
  have hsum : (∑' k, w k) = 1 := by
    rw [show (∑' k, w k) = _ from tsum_div_const, ← expectedHittingTime, div_self hE.ne']
  have hmixture (n : ℕ) : (jointShiftedStepPathLaw T n (oneBigJumpPathLaw ν γ n)).toMeasure =
      Measure.sum fun k => ENNReal.ofReal (w k) • (P n k).toMeasure := by
    rw [jointShiftedStepPathLaw_toMeasure, oneBigJumpPathLaw_toMeasure ν γ n hs]
    rw [Measure.map_sum (hF n).aemeasurable]
    simp only [Measure.map_smul _ (hF n).aemeasurable, P, jointShiftedStepPathLaw_toMeasure, w, F]
    rfl
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have ht := tendsto_tsum_of_dominated_convergence ((hs.div_const
    (expectedHittingTime ν)).mul_right ‖φ‖)
    (f := fun n k => w k * ∫ y, φ y ∂(P n k).toMeasure)
    (g := fun k => w k * ∫ y, φ y ∂qlim.toMeasure)
    (fun k => ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hcomp k)) φ).const_mul (w k))
    (Eventually.of_forall fun n k => by
      rw [norm_mul, Real.norm_of_nonneg (hw k)]
      apply mul_le_mul_of_nonneg_left _ (hw k)
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := (P n k).toMeasure)
          (Eventually.of_forall fun y => φ.norm_coe_le_norm y))
  rw [tsum_mul_right, hsum, one_mul] at ht
  apply ht.congr
  intro n
  have hInt := φ.integrable (jointShiftedStepPathLaw T n (oneBigJumpPathLaw ν γ n)).toMeasure
  rw [hmixture] at hInt ⊢
  rw [integral_sum_measure hInt]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (hw _), smul_eq_mul]

private theorem levyProkhorovDist_map_le_tvDist
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → E} (hf : Measurable f) :
    levyProkhorovDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  apply levyProkhorovDist_le_of_forall_le (P.map f) (Q.map f) tvDist_nonneg
  intro ε B hε hB
  let A := f ⁻¹' B
  have hA : MeasurableSet A := hf hB
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  have hr : P.real A ≤ Q.real A + ε := by
    linarith [(le_abs_self (P.real A - Q.real A)).trans hv']
  have hε' : 0 < ε := tvDist_nonneg.trans_lt hε
  have hmass := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add measureReal_nonneg hε'.le,
    measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P A),
    ENNReal.ofReal_toReal (measure_ne_top Q A)] at hmass
  have hmass' : (P.map f) B ≤ (Q.map f) B + ENNReal.ofReal ε := by
    simpa only [Measure.map_apply hf hB] using hmass
  exact hmass'.trans (add_le_add (measure_mono (Metric.self_subset_thickening hε' B)) le_rfl)

/-- At every nonnegative continuity horizon `T ≠ 1`, whole-path TV transfers the local-`J₁`
joint limit from the comparison law to the conditioned shifted step path and scaled hitting time.
Finite horizons are nonnegative; for `T < 0` the path space is a point. -/
theorem tendsto_joint_shiftedStepPath_scaledHittingTime
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (T : ℝ) (hT : 0 ≤ T) (hT1 : T ≠ 1) :
    Tendsto (fun n : ℕ => jointShiftedStepPathLaw T n (conditionedPathLaw ν n))
      atTop (𝓝 (jointShiftedParetoPathLaw T (zero_lt_one.trans hβ) hγ)) := by
  let P (n : ℕ) := jointShiftedStepPathLaw T n (conditionedPathLaw ν n)
  let R (n : ℕ) := jointShiftedStepPathLaw T n (oneBigJumpPathLaw ν γ n)
  let Q := jointShiftedParetoPathLaw T (zero_lt_one.trans hβ) hγ
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := D T ℝ × ℝ)
  have hR : Tendsto R atTop (𝓝 Q) :=
    tendsto_joint_oneBigJumpPathLaw_scaledHittingTime ν hβ hγ hint hmean hskip hreg T hT hT1
  have hRe : Tendsto (fun n => e (R n)) atTop (𝓝 (e Q)) :=
    e.continuous.continuousAt.tendsto.comp hR
  have hd : Tendsto (fun n => dist (e (P n)) (e (R n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_tvDist_conditionedPathLaw_oneBigJumpPathLaw ν hβ hγ hint hmean hskip hreg)
      (fun _ => dist_nonneg)
    intro n
    change levyProkhorovDist
      (jointShiftedStepPathLaw T n (conditionedPathLaw ν n)).toMeasure
      (jointShiftedStepPathLaw T n (oneBigJumpPathLaw ν γ n)).toMeasure ≤ _
    rw [jointShiftedStepPathLaw_toMeasure, jointShiftedStepPathLaw_toMeasure]
    exact levyProkhorovDist_map_le_tvDist _ _ (measurable_jointShiftedStepPath T n)
  have he : Tendsto (fun n => e (P n)) atTop (𝓝 (e Q)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (e (P n)) (e (R n)) (e Q))
      (by simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp hRe))
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    e.symm.continuous.continuousAt.tendsto.comp he

end BGW.Probability.RandomWalk
