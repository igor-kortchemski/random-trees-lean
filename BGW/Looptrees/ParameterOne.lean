/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.StableConvergence
public import BGW.Looptrees.CircleLimit
public import BGW.Looptrees.CircleMetric
public import Mathlib.MeasureTheory.Measure.DiracProba
import BGW.Looptrees.ParameterOneAuxBridge
import BGW.MetricMeasure.WeakPerturbation
import BGW.Skorokhod.OptionalGaps
import BGW.Looptrees.ParameterOneAux

/-!
# Stable looptrees as the index approaches one

The normalized stable excursion has affine away-from-zero asymptotics and one dominant jump as
its index decreases to one. A dominant jump coordinate and the residual carried by all other
coordinates give a deterministic Gromov--Hausdorff criterion for convergence of coded looptrees
to the unit-circumference circle. The stable-law convergence result uses a Borel selector
choosing the first
enumerated time that attains a positive maximum jump.

For `L = excursionJump f s > 0` and `R = parameterOneResidual f s`, exhaustion identifies the
residual with the other coordinates. The running infimum traverses the selected coordinate from
`L` to zero continuously after `s`, making projection to its circle surjective. Discarded circle
terms contribute at most `2 * R` to the GH error. Rescaling to circumference one adds at most
`|L - 1| / 4`, so the total GH distance is at most `2 * R + |L - 1| / 4` by the geodesic
distance on `AddCircle`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Topology
open BGW.Skorokhod BGW.StableTrees
open GromovHausdorff

namespace BGW.Looptrees

attribute [local instance] ghMeasurableSpace ghBorelSpace

/-- Uniform excursion error against `1 - t` on times at least `ε`; other times contribute zero.
Càdlàg boundedness (`isBounded_range`) makes the real supremum genuine. For `ε > 1` the error is
zero, while for `ε ≤ 0` it includes the time-zero error, equal to one for a loop excursion. -/
def parameterOneUniformError (f : D 1 ℝ) (ε : ℝ) : ℝ :=
  ⨆ t : unitInterval, if ε ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0

/-- The strict threshold events for `parameterOneUniformError` are measurable. The proof reduces
the supremum to a countable dense set of times in `[ε, 1)` and the terminal time by right
continuity. -/
theorem measurableSet_parameterOneUniformError_lt {ε δ : ℝ} :
    MeasurableSet {f : D 1 ℝ | δ < parameterOneUniformError f ε} := by
  let F : D 1 ℝ → unitInterval → ℝ := fun f t =>
    if ε ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0
  have hmeas (t : unitInterval) : Measurable fun f => F f t := by
    apply Measurable.ite (MeasurableSet.const (ε ≤ (t : ℝ)))
    · exact continuous_abs.measurable.comp
        ((BGW.Skorokhod.measurable_eval t).sub measurable_const)
    · exact measurable_const
  have hright (f : D 1 ℝ) (t : unitInterval) : ContinuousWithinAt (F f) (Ici t) t := by
    apply ParameterOneAux.continuousWithinAt_ite_le_right
    exact (((continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous t)).sub
      (continuous_const.sub continuous_subtype_val).continuousWithinAt).abs)
  have hbound (f : D 1 ℝ) : BddAbove (range (F f)) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
    refine ⟨C + dist (f 0) (1 - (0 : ℝ)) + 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : ε ≤ (t : ℝ)
    · simp only [F, ht, ite_true]
      rw [← Real.dist_eq]
      calc
        dist (f t) (1 - (t : ℝ)) ≤ dist (f t) (f 0) +
            dist (f 0) (1 - (0 : ℝ)) + dist (1 - (0 : ℝ)) (1 - (t : ℝ)) :=
          dist_triangle4 _ _ _ _
        _ ≤ C + dist (f 0) (1 - (0 : ℝ)) + 1 := by
          have hft := hC t 0
          have ht1 : dist (1 - (0 : ℝ)) (1 - (t : ℝ)) ≤ 1 := by
            rw [Real.dist_eq]
            have ht0 := t.2.1
            have ht1 := t.2.2
            rw [show (1 - (0 : ℝ)) - (1 - (t : ℝ)) = (t : ℝ) by ring,
              abs_of_nonneg ht0]
            exact ht1
          linarith
    · have hCnonneg : 0 ≤ C := by simpa using hC 0 0
      simp only [F, ht, ite_false]
      positivity
  have hm : Measurable fun f => ⨆ t, F f t :=
    ParameterOneAux.measurable_iSup_rightContinuous F hmeas hright hbound
  exact measurableSet_lt measurable_const hm

/-- The height not carried by the coordinate at `s`. Càdlàg boundedness and nonnegativity of
`excursionTotalCoord` make the real supremum finite on every path. For a loop excursion,
`excursionTotalCoord_spec` gives its coordinate bounds. Under `ExcursionExhaustion`, the pointwise
residual is the sum of all coordinates other than the one at `s`, identifying it with remaining
loop mass. -/
def parameterOneResidual (f : D 1 ℝ) (s : unitInterval) : ℝ :=
  ⨆ t : unitInterval, f t - excursionTotalCoord f s t

/-- Joint strict threshold events for the residual are Borel measurable, yielding joint Borel
measurability of `(f, s) ↦ parameterOneResidual f s`. Joint coordinate measurability and right
continuity in the observation time reduce its supremum to rational times plus the terminal time. -/
theorem measurableSet_parameterOneResidual_lt (δ : ℝ) :
    MeasurableSet {p : D 1 ℝ × unitInterval | δ < parameterOneResidual p.1 p.2} := by
  let F : D 1 ℝ × unitInterval → unitInterval → ℝ := fun p t =>
    p.1 t - excursionTotalCoord p.1 p.2 t
  have hcoord (t : unitInterval) : Measurable
      (fun p : D 1 ℝ × unitInterval => excursionTotalCoord p.1 p.2 t) := by
    have hi : Measurable (fun p : D 1 ℝ × unitInterval => excursionInf p.1 p.2 t) :=
      measurable_excursionInf.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
      ((hi.sub measurable_unitLeftLim).max measurable_const) measurable_const
  have hmeas (t : unitInterval) : Measurable fun p => F p t := by
    exact (BGW.Skorokhod.measurable_eval₂.comp
      (measurable_fst.prodMk measurable_const)).sub (hcoord t)
  have hright (p : D 1 ℝ × unitInterval) (t : unitInterval) :
      ContinuousWithinAt (F p) (Ici t) t :=
    (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag p.1).isRightContinuous t)).sub
      (ParameterOneAux.continuousWithinAt_excursionTotalCoord_right p.1 p.2 t)
  have hbound (p : D 1 ℝ × unitInterval) : BddAbove (range (F p)) := by
    obtain ⟨C, hC⟩ := (isBounded_range p.1).bddAbove
    refine ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hnonneg : 0 ≤ excursionTotalCoord p.1 p.2 t := by
      simp only [excursionTotalCoord]
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    exact (sub_le_self _ hnonneg).trans (hC ⟨t, rfl⟩)
  have hm : Measurable fun p => ⨆ t, F p t :=
    ParameterOneAux.measurable_iSup_rightContinuous F hmeas hright hbound
  exact measurableSet_lt measurable_const hm

/-- The normalized stable excursion converges in probability to `1 - t`, uniformly on every
`Icc ε 1` with `0 < ε < 1`. This is [CurienKortchemski2014] lemma `cv:Xeps`, line 646. -/
theorem tendsto_stableExcursionLaw_uniform_at_one {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
      {f | δ < parameterOneUniformError f ε}) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  let a := ε / 2
  let L := 1 + min (δ / 4) (1 / 2)
  have ha : 0 < a := half_pos hε.1
  have hL : 1 < L := lt_add_of_pos_right _ (lt_min (by positivity) (by norm_num))
  have hK : ContinuousAt (fun θ : ℝ => a ^ (-(1 / θ)) / (1 - L ^ (-(1 / θ)))) 1 := by
    have hp : ContinuousAt (fun θ : ℝ => -(1 / θ)) 1 :=
      (continuousAt_const.div continuousAt_id (one_ne_zero : (1 : ℝ) ≠ 0)).neg
    have hnum := (Real.continuousAt_const_rpow ha.ne').comp hp
    have hden : ContinuousAt (fun θ : ℝ => 1 - L ^ (-(1 / θ))) 1 :=
      continuousAt_const.sub ((Real.continuousAt_const_rpow (zero_lt_one.trans hL).ne').comp hp)
    apply hnum.div hden
    exact (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num))).ne'
  have hlim := (hK.tendsto.mono_left nhdsWithin_le_nhds).mul
    (ParameterOneAux.tendsto_stableProcessLaw_drift_at_one (T := 2)
      (δ := δ / 4) (by norm_num) (by positivity))
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hθ hθ'
  apply ParameterOneAux.lateExcursionError_le ⟨hθ, hθ'.le⟩ hε hδ _
    measurableSet_parameterOneUniformError_lt
  intro f hf
  by_contra! hnone
  change δ < parameterOneUniformError f ε at hf
  apply hf.not_ge
  change (⨆ t : unitInterval, if ε ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0) ≤ δ
  apply ciSup_le
  intro t
  by_cases ht : ε ≤ (t : ℝ)
  · simpa only [ite_eq_left ht] using hnone t ht
  · simpa only [ite_eq_right ht] using hδ.le

/-- The largest positive jump of the normalized stable excursion tends in law to one as `α ↓ 1`.
The map is measurable by `lipschitzWith_two_maxJump.continuous.measurable`, so the mapped laws are
genuine rather than junk-zero maps. -/
theorem tendsto_stableExcursionLaw_maxJump_at_one :
    Tendsto (fun θ => (levyExcLaw θ).map maxJump) (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (1 : ℝ))) := by
  have hmax : Measurable (maxJump : D 1 ℝ → ℝ) :=
    lipschitzWith_two_maxJump.continuous.measurable
  have htail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
        {f | δ < |maxJump f - 1|}) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    apply ParameterOneAuxBridge.tendsto_stableExcursionLaw_bad_at_one
      (fun _ ha _ he => tendsto_stableExcursionLaw_uniform_at_one ha he)
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hmax.sub measurable_const)))
      (lt_min (half_pos hδ) (by norm_num) : 0 < min (δ / 2) (1 / 8))
    intro f s e _ he hs halign
    have hjump := (ParameterOneAux.jump_error_and_residual_le_of_aligned f s hs halign).1
    have heighth := he.trans (min_le_right (δ / 2) (1 / 8))
    have hpos : 0 ≤ excursionJump f s := by
      linarith [(abs_le.mp hjump).1]
    have hsize := (ParameterOneAux.maxJump_attainment_iff_of_aligned f s hs
      (by linarith) halign s).2 rfl
    change max (excursionJump f s) 0 = maxJump f at hsize
    rw [max_eq_left hpos] at hsize
    change ¬ δ < |maxJump f - 1|
    rw [← hsize]
    exact not_lt_of_ge (hjump.trans (by linarith [he.trans (min_le_left _ _)]))
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hconst (n : ℕ) :
      (levyExcLaw (q n)).map (fun _ : D 1 ℝ => (1 : ℝ)) = diracProba 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (levyExcLaw (q n) : Measure (D 1 ℝ)).map (fun _ => (1 : ℝ)) = Measure.dirac 1
    rw [Measure.map_const, measure_univ, one_smul]
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun n => levyExcLaw (q n)) (F := fun _ => maxJump) (G := fun _ _ => (1 : ℝ))
    (fun _ => hmax) (fun _ => measurable_const) (fun δ hδ => ?_) ?_
  · simpa only [Real.dist_eq, Function.comp_def] using (htail δ hδ).comp hq
  · simpa only [hconst] using tendsto_const_nhds
      (x := diracProba (1 : ℝ)) (f := (atTop : Filter ℕ))

/-- If the largest jumps converge in law to one, jumps at most one half have vanishing mass. -/
private theorem measureReal_small_maxJump_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (D 1 ℝ)}
    (h : Tendsto (fun i => (P i).map maxJump) l (𝓝 (diracProba (1 : ℝ)))) :
    Tendsto (fun i => (P i : Measure (D 1 ℝ)).real {f | maxJump f ≤ 1 / 2}) l (𝓝 0) := by
  have hfrontier : (diracProba (1 : ℝ) : Measure ℝ) (frontier (Iic (1 / 2))) = 0 := by
    rw [diracProba_toMeasure_apply' _ isClosed_frontier.measurableSet]
    simp
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfrontier
  have hzero : (diracProba (1 : ℝ) : Measure ℝ) (Iic (1 / 2)) = 0 := by
    rw [diracProba_toMeasure_apply' _ measurableSet_Iic]
    norm_num
  rw [hzero] at hport
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hport
  have hset : (maxJump : D 1 ℝ → ℝ) ⁻¹' Iic (1 / 2) = {f | maxJump f ≤ 1 / 2} := rfl
  simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def,
    ProbabilityMeasure.toMeasure_map, Measure.map_apply
      lipschitzWith_two_maxJump.continuous.measurable measurableSet_Iic, hset] using hreal

/-- For each `δ > 0`, the probability that some largest-jump attainment time lies after `δ`
tends to zero. The event is measurable using `unitJumpTimeCover_spec` and joint left-limit
evaluation. At a continuous path every time maximizes the zero jump; no uniqueness is asserted.
This does not assert the held full-interval reversed `J₁` convergence. -/
theorem tendsto_stableExcursionLaw_dominantJumpTime_at_one {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real {f |
      ∃ t : unitInterval, max (f t - Function.leftLim f t) 0 = maxJump f ∧ δ < (t : ℝ)})
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  let a := min (δ / 2) (1 / 2)
  have ha0 : 0 < a := lt_min (by positivity) (by norm_num)
  have had : a < δ := (min_le_left _ _).trans_lt (by linarith)
  have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htail := tendsto_stableExcursionLaw_uniform_at_one ⟨ha0, ha1⟩
    (by norm_num : 0 < (1 / 8 : ℝ))
  have hlow := measureReal_small_maxJump_tendsto
    tendsto_stableExcursionLaw_maxJump_at_one
  have hsub : {f : D 1 ℝ |
      ∃ t : unitInterval, max (f t - Function.leftLim f t) 0 = maxJump f ∧ δ < (t : ℝ)} ⊆
      {f | 1 / 8 < parameterOneUniformError f a} ∪ {f | maxJump f ≤ 1 / 2} := by
    rintro f ⟨t, hmax, ht⟩
    by_cases herr : 1 / 8 < parameterOneUniformError f a
    · exact Or.inl herr
    · right
      have hpoint (u : unitInterval) (hu : a ≤ (u : ℝ)) :
          |f u - (1 - (u : ℝ))| ≤ 1 / 8 := by
        have hb : BddAbove (range fun v : unitInterval =>
            if a ≤ (v : ℝ) then |f v - (1 - (v : ℝ))| else 0) := by
          obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
          refine ⟨C + |f 0| + 1, ?_⟩
          rintro _ ⟨v, rfl⟩
          have hCv := hC v 0
          rw [Real.dist_eq] at hCv
          change (if a ≤ (v : ℝ) then |f v - (1 - (v : ℝ))| else 0) ≤ C + |f 0| + 1
          split
          · exact abs_le.mpr ⟨by linarith [(abs_le.mp hCv).1, neg_abs_le (f 0), v.2.1],
              by linarith [(abs_le.mp hCv).2, le_abs_self (f 0), v.2.2]⟩
          · have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 0)
            positivity
        have hle : (if a ≤ (u : ℝ) then |f u - (1 - (u : ℝ))| else 0) ≤
            parameterOneUniformError f a := by
          unfold parameterOneUniformError
          exact le_ciSup hb u
        rw [ite_eq_left hu] at hle
        exact hle.trans (le_of_not_gt herr)
      change maxJump f ≤ 1 / 2
      rw [← hmax]
      exact (ParameterOneAux.positiveJump_le_of_tail_error f (by norm_num) hpoint t
        (had.trans ht) (hδ.trans ht)).trans (by norm_num)
  have hsum := htail.add hlow
  rw [add_zero] at hsum
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hsum
  intro θ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- The first enumerated time attaining the positive maximum jump, and zero if there is none.
The first description refers to the index in `unitJumpTimeCover`, not chronological order. The
zero default also applies when `maxJump f` is not positive. This gives a common Borel witness
across parameters and thresholds. -/
def parameterOneDominantJumpTime (f : D 1 ℝ) : unitInterval := by
  classical
  exact if h : 0 < maxJump f ∧ ∃ n : ℕ,
    max (f (unitJumpTimeCover n f) -
      Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f then
    unitJumpTimeCover (Nat.find h.2) f
  else 0

/-- The first-maximizer selector is Borel measurable. On the branch selecting index `n`, compare
its jump with `maxJump` and exclude every earlier maximizing index; the default branch is
constant. -/
theorem measurable_parameterOneDominantJumpTime :
    Measurable parameterOneDominantJumpTime := by
  classical
  let A : Set (D 1 ℝ) := {f | 0 < maxJump f ∧ ∃ n : ℕ,
    max (f (unitJumpTimeCover n f) -
      Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f}
  have hmax : Measurable (maxJump : D 1 ℝ → ℝ) :=
    lipschitzWith_two_maxJump.continuous.measurable
  have hjump (n : ℕ) : Measurable (fun f : D 1 ℝ =>
      max (f (unitJumpTimeCover n f) -
        Function.leftLim f (unitJumpTimeCover n f)) 0) :=
    ((BGW.Skorokhod.measurable_eval₂.comp
        (measurable_id.prodMk (unitJumpTimeCover_spec.1 n))).sub
      (measurable_unitLeftLim.comp
        (measurable_id.prodMk (unitJumpTimeCover_spec.1 n)))).max measurable_const
  have hA : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const hmax
    · change MeasurableSet {f : D 1 ℝ | ∃ n : ℕ,
        max (f (unitJumpTimeCover n f) -
          Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f}
      rw [show {f : D 1 ℝ | ∃ n : ℕ,
          max (f (unitJumpTimeCover n f) -
            Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f} =
        ⋃ n, {f : D 1 ℝ | max (f (unitJumpTimeCover n f) -
          Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f} by
          ext f; simp]
      exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (hjump n) hmax
  change Measurable (fun f => if hf : f ∈ A then
    unitJumpTimeCover (Nat.find hf.2) f else 0)
  apply Measurable.dite (s := A)
    (f := fun f : A => unitJumpTimeCover (Nat.find f.property.2) f.1)
    (g := fun _ : (Aᶜ : Set (D 1 ℝ)) => (0 : unitInterval)) ?_ measurable_const hA
  apply Measurable.find (fun n => (unitJumpTimeCover_spec.1 n).comp measurable_subtype_coe)
  intro n
  exact measurableSet_eq_fun ((hjump n).comp measurable_subtype_coe)
    (hmax.comp measurable_subtype_coe)

/-- At positive maximum jump, the selected time attains that maximum. Maximum-jump attainment and
`unitJumpTimeCover_spec` provide an enumerated witness, and `Nat.find` chooses its first index. -/
theorem parameterOneDominantJumpTime_spec (f : D 1 ℝ) (hf : 0 < maxJump f) :
    excursionJump f (parameterOneDominantJumpTime f) = maxJump f := by
  classical
  obtain ⟨t, ht⟩ := exists_eq_maxJump (show (0 : ℝ) ≤ 1 by norm_num) f
  have hne : f t ≠ Function.leftLim f t := by
    intro heq
    simp [heq] at ht
    linarith
  obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 f t hne
  have hex : ∃ n : ℕ, max (f (unitJumpTimeCover n f) -
      Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f := by
    exact ⟨n, by simpa only [hn] using ht⟩
  have h : 0 < maxJump f ∧ ∃ n : ℕ,
      max (f (unitJumpTimeCover n f) -
        Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f := ⟨hf, hex⟩
  simp only [parameterOneDominantJumpTime, h]
  have hspec := Nat.find_spec h.2
  rw [excursionJump]
  have hdiff : 0 ≤ f (unitJumpTimeCover (Nat.find h.2) f) -
      Function.leftLim f (unitJumpTimeCover (Nat.find h.2) f) := by
    by_contra hd
    rw [max_eq_right (le_of_not_ge hd)] at hspec
    linarith
  rw [max_eq_left hdiff] at hspec
  exact hspec

/-- A path-measurable selector gives simultaneous convergence in
probability of the jump to one and of its residual to zero as `θ → 1⁺`. Its witness is
`parameterOneDominantJumpTime`. Together with almost-sure good-loop support, the direct geometric
estimate `d_GH ≤ 2 R + |L - 1| / 4` gives the quantitative GH tail bound used by weak
perturbation;
no almost-sure subsequence is needed. -/
theorem exists_stableExcursionLaw_dominantJump_residual_at_one :
    ∃ S : D 1 ℝ → unitInterval, Measurable S ∧ ∀ {δ η : ℝ}, 0 < δ → 0 < η →
      Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real {f |
        δ < |excursionJump f (S f) - 1| ∨ η < parameterOneResidual f (S f)})
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  refine ⟨parameterOneDominantJumpTime, measurable_parameterOneDominantJumpTime, ?_⟩
  intro δ η hδ hη
  have hs : Measurable (fun f : D 1 ℝ => (f, parameterOneDominantJumpTime f)) :=
    measurable_id.prodMk measurable_parameterOneDominantJumpTime
  have hjump : Measurable (fun f : D 1 ℝ => excursionJump f (parameterOneDominantJumpTime f)) :=
    (BGW.Skorokhod.measurable_eval₂.sub measurable_unitLeftLim).comp hs
  have hB : MeasurableSet {f : D 1 ℝ | δ < |excursionJump f (parameterOneDominantJumpTime f) - 1|
      ∨ η < parameterOneResidual f (parameterOneDominantJumpTime f)} :=
    (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hjump.sub measurable_const))).union
      (hs (measurableSet_parameterOneResidual_lt η))
  apply ParameterOneAuxBridge.tendsto_stableExcursionLaw_bad_at_one
    (fun _ ha _ he => tendsto_stableExcursionLaw_uniform_at_one ha he) hB
    (lt_min (lt_min (half_pos hδ) (by positivity)) (by norm_num) :
      0 < min (min (δ / 2) (η / 3)) (1 / 8))
  intro f s e _ he hspos halign
  have ⟨hjumpError, hresidual⟩ :=
    ParameterOneAux.jump_error_and_residual_le_of_aligned f s hspos halign
  have hesmall : e < 1 / 4 := by
    linarith [he.trans (min_le_right (min (δ / 2) (η / 3)) (1 / 8))]
  have hpos : 0 < excursionJump f s := by linarith [(abs_le.mp hjumpError).1]
  have hmax : 0 < maxJump f :=
    hpos.trans_le ((le_max_left _ _).trans (le_ciSup (bddAbove_maxJump f) s))
  have hsel := parameterOneDominantJumpTime_spec f hmax
  have htime : parameterOneDominantJumpTime f = s := by
    apply (ParameterOneAux.maxJump_attainment_iff_of_aligned f s hspos hesmall halign _).mp
    change max (excursionJump f (parameterOneDominantJumpTime f)) 0 = maxJump f
    rw [hsel, max_eq_left hmax.le]
  have he' := he.trans (min_le_left _ _)
  have hsize : 2 * e ≤ δ := by linarith [he'.trans (min_le_left (δ / 2) (η / 3))]
  have hres : 3 * e ≤ η := by linarith [he'.trans (min_le_right (δ / 2) (η / 3))]
  change ¬ (δ < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
    η < parameterOneResidual f (parameterOneDominantJumpTime f))
  rw [htime]
  exact not_or.mpr ⟨not_lt_of_ge (hjumpError.trans hsize),
    not_lt_of_ge (hresidual.trans hres)⟩

/-- `circleGH` at circumference one is the GH class of `AddCircle 1`, connecting the existing
scaled-circle API with the target used for the parameter-one limit. -/
theorem circleGH_one : circleGH (1 : ℝ) = toGHSpace (AddCircle (1 : ℝ)) := by
  rw [circleGH_of_pos zero_lt_one]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let c : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let e : BGW.MetricMeasure.ScaledMetric c (AddCircle (1 : ℝ)) ≃ᵢ AddCircle (1 : ℝ) :=
    { toEquiv := (BGW.MetricMeasure.ScaledMetric.equiv c (AddCircle (1 : ℝ))).symm
      isometry_toFun := by
        apply Isometry.of_dist_eq
        intro x y
        change dist (BGW.MetricMeasure.ScaledMetric.ofScaled c x)
          (BGW.MetricMeasure.ScaledMetric.ofScaled c y) =
            1 * dist (BGW.MetricMeasure.ScaledMetric.ofScaled c x)
              (BGW.MetricMeasure.ScaledMetric.ofScaled c y)
        rw [one_mul] }
  exact ⟨e⟩

/-- A loop excursion whose only nonzero jump has size one codes exactly the circle of unit
circumference. Every other loop term vanishes, and the running infimum after the jump covers the
coordinate interval. The conclusion reuses `loopCircleDist_eq_addCircle_dist`. -/
theorem codedLoopGH_of_single_unit_jump (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (hjump : ∃ s : unitInterval, excursionJump f s = 1 ∧
      ∀ r : unitInterval, r ≠ s → excursionJump f r = 0) :
    looptreeGH f = toGHSpace (AddCircle (1 : ℝ)) := by
  classical
  obtain ⟨s, hs, hother⟩ := hjump
  let e : LoopExcursion := ⟨f, hf⟩
  have hspos : 0 < excursionJump f s := by rw [hs]; norm_num
  let _ : Fact (0 < excursionJump f s) := ⟨hspos⟩
  have hsingle (a b : unitInterval) :
      excursionLoopDist f a b = excursionLoopTerm f a b s := by
    rw [excursionLoopDist]
    apply tsum_eq_single s
    intro r hrs
    have hra := (excursionTotalCoord_spec f hf r a).1
    have hrb := (excursionTotalCoord_spec f hf r b).1
    rw [hother r hrs] at hra hrb
    have hza : excursionTotalCoord f r a = 0 := le_antisymm hra.2 hra.1
    have hzb : excursionTotalCoord f r b = 0 := le_antisymm hrb.2 hrb.1
    simp [excursionLoopTerm, hother r hrs, hza, hzb, loopCircleDist]
  obtain ⟨Φ, hΦiso, hΦ⟩ := exists_loop_isometry e s hspos
  have hΦsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨t, rfl⟩ := looptreeProjection_surjective e x
    let u := excursionTotalCoord f s t
    let v := excursionJump f s - u
    have hu : u ∈ Icc 0 (excursionJump f s) := (excursionTotalCoord_spec f hf s t).1
    have hv : v ∈ Icc 0 (excursionJump f s) := by
      exact ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
    have hp := loopPassageTime_spec e s hspos v hv
    have hcoord : excursionTotalCoord f s (loopPassageTime f s v) = u := by
      rw [(excursionTotalCoord_spec f hf s _).2.1 hp.2.1, hp.2.2]
      dsimp [v]
      ring
    refine ⟨(v : AddCircle (excursionJump f s)), ?_⟩
    rw [hΦ v hv]
    apply eq_of_dist_eq_zero
    rw [dist_looptreeProjection, hsingle, excursionLoopTerm, hcoord]
    exact (loopCircleDist_laws (excursionJump f s)
      ((excursionJump_nonneg f hf).1 s) u u u hu hu hu).2.1
  let iΦ : AddCircle (excursionJump f s) ≃ᵢ CodedLooptree e :=
    { toEquiv := Equiv.ofBijective Φ ⟨hΦiso.injective, hΦsurj⟩
      isometry_toFun := hΦiso }
  calc
    looptreeGH f = toGHSpace (CodedLooptree e) := by simp [looptreeGH, hf, e]
    _ = toGHSpace (AddCircle (excursionJump f s)) :=
      toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨iΦ.symm⟩
    _ = circleGH (excursionJump f s) :=
      ParameterOneAux.toGHSpace_addCircle_eq_circleGH _
    _ = circleGH (1 : ℝ) := congrArg circleGH hs
    _ = toGHSpace (AddCircle (1 : ℝ)) := circleGH_one

/-- Convergence criterion: if one coordinated jump has size tending to one and residual tending
to zero, the coded GH classes converge to the unit-circumference circle.

Writing `L n = excursionJump (f n) (s n)` and `R n = parameterOneResidual (f n) (s n)`, projection
to the embedded `s n`-circle is surjective, giving GH error at most `2 * R n`. Circumference
rescaling adds at most `|L n - 1| / 4`, so the quantitative bound directly yields convergence.
The proof uses circle geodesic distance, not interval distance, and no reversed full-interval path
limit. -/
theorem codedLoopGH_at_one (f : ℕ → D 1 ℝ) (hf : ∀ n, f n ∈ goodLoopExcursions)
    (s : ℕ → unitInterval)
    (hjump : Tendsto (fun n => excursionJump (f n) (s n)) atTop (𝓝 1))
    (hresidual : Tendsto (fun n => parameterOneResidual (f n) (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => looptreeGH (f n)) atTop (𝓝 (toGHSpace (AddCircle (1 : ℝ)))) := by
  have hpos : ∀ᶠ n in atTop, 0 < excursionJump (f n) (s n) := by
    exact hjump.eventually (Ioi_mem_nhds zero_lt_one)
  have hRbound (f : D 1 ℝ) (s t : unitInterval) :
      f t - excursionTotalCoord f s t ≤ parameterOneResidual f s := by
    obtain ⟨C, hC⟩ := (isBounded_range f).bddAbove
    apply le_ciSup (f := fun t => f t - excursionTotalCoord f s t) _ t
    refine ⟨C, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hnonneg : 0 ≤ excursionTotalCoord f s u := by
      simp only [excursionTotalCoord]
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    exact (sub_le_self _ hnonneg).trans (hC ⟨u, rfl⟩)
  have hbound (n : ℕ) (hn : 0 < excursionJump (f n) (s n)) :
      dist (looptreeGH (f n)) (toGHSpace (AddCircle (1 : ℝ))) ≤
        2 * parameterOneResidual (f n) (s n) +
          |excursionJump (f n) (s n) - 1| / 4 :=
    ParameterOneAux.dist_looptreeGH_addCircle_one_le (f n) (hf n) (s n) _
      (hRbound (f n) (s n)) circleGH_one hn
  rw [tendsto_iff_dist_tendsto_zero]
  have habs : Tendsto (fun n => |excursionJump (f n) (s n) - 1|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => excursionJump (f n) (s n) - (1 : ℝ)) atTop (𝓝 0) := by
      simpa using hjump.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using hsub.abs
  have hlim : Tendsto (fun n => 2 * parameterOneResidual (f n) (s n) +
      |excursionJump (f n) (s n) - 1| / 4) atTop (𝓝 0) := by
    simpa using (hresidual.const_mul 2).add (habs.div_const 4)
  apply squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) _ hlim
  filter_upwards [hpos] with n hn
  exact hbound n hn

/-- The stable looptree laws converge to the Dirac law on the GH class of the unit-circumference
circle as `α ↓ 1`. This is [CurienKortchemski2014] theorem `thm:1and2`(i). The direct proof
combines the simultaneous
stable-law convergence result and almost-sure good-loop support with the pointwise
estimate
`d_GH ≤ 2 R + |L - 1| / 4`, then applies weak perturbation to the resulting GH error
probabilities. -/
theorem tendsto_looptreeLaw_at_one :
    Tendsto looptreeLaw (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (toGHSpace (AddCircle (1 : ℝ))))) := by
  obtain ⟨S, hSm, hS⟩ := exists_stableExcursionLaw_dominantJump_residual_at_one
  apply Filter.tendsto_of_seq_tendsto
  intro q hq
  let C := toGHSpace (AddCircle (1 : ℝ))
  let μ : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n => levyExcLaw (q n)
  have hrange : ∀ᶠ n in atTop, 1 < q n ∧ q n < 2 := by
    filter_upwards [hq.eventually self_mem_nhdsWithin,
      (tendsto_nhdsWithin_iff.mp hq).1.eventually (Iio_mem_nhds (by norm_num : 1 < (2 : ℝ)))]
      with n hn h2
    exact ⟨hn, h2⟩
  have herror (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n =>
      (μ n : Measure (D 1 ℝ)).real {f | ε < dist (looptreeGH f) C}) atTop (𝓝 0) := by
    let r := min (ε / 8) (1 / 8)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    have hbad := (hS hr hr).comp hq
    rw [Metric.tendsto_nhds]
    intro ξ hξ
    filter_upwards [hbad.eventually_lt_const hξ, hrange] with n hn hθ
    have hgood : (μ n : Measure (D 1 ℝ)) goodLoopExcursions = 1 :=
      levyExcLaw_goodLoopExcursions hθ
    have hgcomp : (μ n : Measure (D 1 ℝ)).real goodLoopExcursionsᶜ = 0 := by
      rw [measureReal_def, measure_compl measurableSet_goodLoopExcursions (by simp [hgood]),
        hgood, measure_univ, tsub_self, ENNReal.toReal_zero]
    have hsub : {f | ε < dist (looptreeGH f) C} ⊆
        {f | r < |excursionJump f (S f) - 1| ∨ r < parameterOneResidual f (S f)} ∪
          goodLoopExcursionsᶜ := by
      intro f hf
      by_cases hgoodf : f ∈ goodLoopExcursions
      · left
        by_contra hnot
        change ¬ (r < |excursionJump f (S f) - 1| ∨
          r < parameterOneResidual f (S f)) at hnot
        rw [not_or, not_lt, not_lt] at hnot
        have hpos : 0 < excursionJump f (S f) := by
          have hr1 : r ≤ 1 / 8 := min_le_right _ _
          have habs := hnot.1.trans hr1
          cases abs_le.mp habs with
          | intro hlo hhi => linarith
        have hRbound (t : unitInterval) :
            f t - excursionTotalCoord f (S f) t ≤ parameterOneResidual f (S f) := by
          obtain ⟨C, hC⟩ := (isBounded_range f).bddAbove
          apply le_ciSup (f := fun t => f t - excursionTotalCoord f (S f) t) _ t
          refine ⟨C, ?_⟩
          rintro _ ⟨u, rfl⟩
          have hnonneg : 0 ≤ excursionTotalCoord f (S f) u := by
            simp only [excursionTotalCoord]
            split_ifs
            · exact le_max_right _ _
            · exact le_rfl
          exact (sub_le_self _ hnonneg).trans (hC ⟨u, rfl⟩)
        have hbound := ParameterOneAux.dist_looptreeGH_addCircle_one_le f hgoodf (S f) _
          hRbound circleGH_one hpos
        change dist (looptreeGH f) C ≤ _ at hbound
        change ε < dist (looptreeGH f) C at hf
        have hrε : r ≤ ε / 8 := min_le_left _ _
        dsimp [C] at hf
        linarith
      · exact Or.inr hgoodf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    calc
      (μ n : Measure (D 1 ℝ)).real {f | ε < dist (looptreeGH f) C} ≤
          (μ n : Measure (D 1 ℝ)).real
            ({f | r < |excursionJump f (S f) - 1| ∨
              r < parameterOneResidual f (S f)} ∪ goodLoopExcursionsᶜ) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (μ n : Measure (D 1 ℝ)).real
            {f | r < |excursionJump f (S f) - 1| ∨
              r < parameterOneResidual f (S f)} +
          (μ n : Measure (D 1 ℝ)).real goodLoopExcursionsᶜ := measureReal_union_le _ _
      _ < ξ := by simpa [hgcomp] using hn
  have hlim : Tendsto (fun n => (μ n).map (fun _ : D 1 ℝ => C))
      atTop (𝓝 (diracProba C)) := by
    convert tendsto_const_nhds using 1
    ext n A hA
    simp [Measure.map_const]
  change Tendsto (fun n => (levyExcLaw (q n)).map looptreeGH) atTop (𝓝 (diracProba C))
  exact BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μ
    (fun _ => measurable_looptreeGH) (fun _ => measurable_const) herror hlim

end BGW.Looptrees
