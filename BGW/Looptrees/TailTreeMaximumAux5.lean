/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.TailTreeMaximumAux6
import BGW.MetricMeasure.WeakPerturbation
import BGW.LocallyFinite.SurvivalBridges

/-!
# Transfer from conditioned paths to finite-tree statistics
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk BGW.Skorokhod

namespace BGW.Looptrees.TailTreeMaximumLimits

private theorem pmf_one_ne_one_of_mean_lt {μ : PMF ℕ}
    (hm : LocallyFinite.offspringMean μ.toMeasure < 1) : μ 1 ≠ 1 := by
  intro h
  have hle := ENNReal.le_tsum (f := fun j : ℕ => (j : ℝ≥0∞) * μ j) 1
  rw [← LocallyFinite.offspringMean_toMeasure, h, Nat.cast_one, mul_one] at hle
  exact hm.not_ge hle

private theorem tendsto_scaled_clock_map
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n => (conditionedPathLaw ν n).map (fun w => γ * scaledHittingTime n w))
      atTop (𝓝 (paretoJumpLaw (zero_lt_one.trans hβ) hγ)) := by
  let g (p : D 0 ℝ × ℝ) := γ * p.2
  have hg : Continuous g := continuous_const.mul continuous_snd
  have hlim := tendsto_joint_shiftedStepPath_scaledHittingTime
    ν hβ hγ hint hmean hskip hreg 0 le_rfl zero_ne_one
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hg
  have hr : (jointShiftedParetoPathLaw 0 (zero_lt_one.trans hβ) hγ).map g =
      paretoJumpLaw (zero_lt_one.trans hβ) hγ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, jointShiftedParetoPathLaw_toMeasure,
      Measure.map_map hg.measurable (measurable_jointShiftedParetoPath 0 γ)]
    have hid : g ∘ (fun j => (shiftedParetoPath 0 γ j, j / γ)) = id := by
      funext j
      simp [g, mul_div_cancel₀ _ hγ.ne']
    rw [hid, Measure.map_id]
  rw [hr] at h
  refine h.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, jointShiftedStepPathLaw_toMeasure,
    Measure.map_map hg.measurable (measurable_jointShiftedStepPath 0 n)]
  rfl

private theorem tendsto_decoded_tree_statistics
    [MeasurableSpace PlaneTree] [DiscreteMeasurableSpace PlaneTree]
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β))
    (decode : (ℕ → ℤ) → PlaneTree) (hM : Measurable decode)
    (hdecode : ∀ {ω : ℕ → ℤ} {l : ℕ}, walkHitting ω = l →
      (∀ i < l, -1 ≤ ω i) → (decode ω).increments = (List.range l).map ω)
    (P : ℕ → ProbabilityMeasure PlaneTree)
    (hP : ∀ n, (conditionedPathLaw ν n).map decode = P n) :
    (Tendsto (fun n : ℕ => (P n).map (fun t => (t.maxDegree : ℝ) / n))
      atTop (𝓝 (paretoJumpLaw (zero_lt_one.trans hβ) hγ))) ∧
    (Tendsto (fun n => (P n).toMeasure.real {t | t.maximalVertices.card = 1}) atTop (𝓝 1)) ∧
    ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => (P n).toMeasure.real
      {t | ε < (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) / n})
      atTop (𝓝 0) := by
  let R (n : ℕ) := conditionedPathLaw ν n
  let degree (n : ℕ) (t : PlaneTree) := (t.maxDegree : ℝ) / n
  let detached (n : ℕ) (t : PlaneTree) :=
    (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) / (n : ℝ)
  let F (n : ℕ) := degree n ∘ decode
  let G (n : ℕ) (w : ℕ → ℤ) := γ * scaledHittingTime n w
  let A (n : ℕ) := detached n ∘ decode
  let U := {t : PlaneTree | t.maximalVertices.card = 1}
  let S (ε : ℝ) (n : ℕ) : Set (ℕ → ℤ) :=
    decode ⁻¹' U ∩ {w | dist (F n w) (G n w) ≤ ε} ∩ {w | A n w ≤ ε}
  have hF (n : ℕ) : Measurable (F n) := (measurable_of_countable (degree n)).comp hM
  have hG (n : ℕ) : Measurable (G n) := measurable_const.mul (measurable_scaledHittingTime n)
  have hA (n : ℕ) : Measurable (A n) := (measurable_of_countable (detached n)).comp hM
  have hS (ε : ℝ) (n : ℕ) : MeasurableSet (S ε n) :=
    ((hM MeasurableSet.of_discrete).inter
      (measurableSet_le ((hF n).dist (hG n)) measurable_const)).inter
      (measurableSet_le (hA n) measurable_const)
  have hgood (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => (R n).toMeasure.real (S ε n)) atTop (𝓝 1) := by
    apply TailTreeMaximumSplice.tendsto_splice_event_probability
      ν hβ hγ hint hmean hskip hreg _ (hS ε)
    intro k a b x J ha has hbs hJ hx hb
    filter_upwards [TailTreeMaximumSplice.eventually_splice_tree_estimates
      decode @hdecode hγ (hγ.trans_le hJ) k ha has hbs x hx hb hε] with n hn
    exact ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩
  have hbad (ε : ℝ) (hε : 0 < ε) (B : ℕ → Set (ℕ → ℤ))
      (hB : ∀ n, B n ⊆ (S ε n)ᶜ) :
      Tendsto (fun n => (R n).toMeasure.real (B n)) atTop (𝓝 0) := by
    have h := (hgood ε hε).const_sub 1
    rw [sub_self] at h
    apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
    rw [← probReal_univ (μ := (R n).toMeasure), ← measureReal_compl (hS ε n)]
    exact measureReal_mono (hB n)
  refine ⟨?_, ?_, ?_⟩
  · have herr (ε : ℝ) (hε : 0 < ε) :
        Tendsto (fun n => (R n).toMeasure.real {w | ε < dist (F n w) (G n w)})
          atTop (𝓝 0) := by
      apply hbad ε hε
      intro n w he hs
      exact (not_le_of_gt (show ε < dist (F n w) (G n w) from he)) hs.1.2
    have h := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
      R hF hG herr (tendsto_scaled_clock_map ν hβ hγ hint hmean hskip hreg)
    apply h.congr
    intro n
    rw [← hP]
    apply ProbabilityMeasure.toMeasure_injective
    change (R n).toMeasure.map (F n) = ((R n).map decode).toMeasure.map (degree n)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_of_countable (degree n)) hM]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hgood 1 one_pos) tendsto_const_nhds
    · intro n
      change (R n).toMeasure.real (S 1 n) ≤ (P n).toMeasure.real U
      rw [← hP]
      simp only [measureReal_def, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hM (MeasurableSet.of_discrete : MeasurableSet U)]
      exact measureReal_mono (fun _ hs => hs.1.1)
    · exact fun _ => measureReal_le_one
  · intro ε hε
    have h := hbad ε hε (fun n => {w | ε < A n w})
      (fun n w he hs => (not_le_of_gt (show ε < A n w from he)) hs.2)
    apply h.congr
    intro n
    change (R n).toMeasure.real {w | ε < A n w} = (P n).toMeasure.real {t | ε < detached n t}
    rw [← hP]
    simp only [measureReal_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hM (MeasurableSet.of_discrete : MeasurableSet {t | ε < detached n t})]
    rfl

end BGW.Looptrees.TailTreeMaximumLimits
