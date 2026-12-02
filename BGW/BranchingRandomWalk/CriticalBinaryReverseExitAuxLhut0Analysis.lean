/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimates
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxReverse
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform

/-!
# Analytic assembly for `Lhut0`

This module supplies the ordinary-walk survival limit, a weighted form of the conditional
moment estimate, and the elementary two-parameter limit argument used for both parts of `Lhut0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

private abbrev lhutSurvival (r : ℝ) (K : ℕ) : Set (ℕ → ℝ) :=
  {ξ | ∀ n ≤ K, walkPositions 0 ξ n ≤ r}

private theorem measurableSet_lhutSurvival (r : ℝ) (K : ℕ) :
    MeasurableSet (lhutSurvival r K) := by
  simp only [lhutSurvival, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_walkPositions 0 _) measurable_const

private theorem lhutSurvival_antitone (r : ℝ) : Antitone (lhutSurvival r) := by
  intro i j hij ξ hξ n hn
  exact hξ n (hn.trans hij)

private theorem tendsto_lhutSurvival (r : ℝ) :
    Tendsto (fun K : ℕ => (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
      (lhutSurvival r K)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let μ := Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw
  have hz : μ (⋂ K, lhutSurvival r K) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_firstStrictAbove_ne_top_ordinary (le_refl 0) r] with ξ hξ hmem
    have hex : ∃ n, r < walkPositions 0 ξ n := by
      by_contra! hno
      exact hξ (MeasureTheory.hittingAfter_eq_top_iff.mpr fun n _ => by simpa using hno n)
    obtain ⟨n, hn⟩ := hex
    have hle : walkPositions 0 ξ n ≤ r := by
      apply Set.mem_iInter.mp hmem n
      exact le_rfl
    exact (not_lt_of_ge hle) hn
  have hlim := tendsto_measure_iInter_atTop
    (μ := μ) (s := lhutSurvival r)
    (fun K => (measurableSet_lhutSurvival r K).nullMeasurableSet)
    (lhutSurvival_antitone r) ⟨0, measure_ne_top _ _⟩
  exact hz ▸ hlim

private theorem tendsto_lhutSurvival_toReal (r : ℝ) :
    Tendsto (fun K : ℕ => ((Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
      (lhutSurvival r K)).toReal) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (tendsto_lhutSurvival r)

/-- Multiply a setwise conditional bound by an arbitrary nonnegative history weight. -/
private theorem lintegral_mul_history_le_of_setwise {Ω H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] {μ : Measure Ω}
    (T : Ω → H) (f : H → ℝ) (g : Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (hT : Measurable T) (hf : Measurable f) (hf0 : ∀ h, 0 ≤ f h) (hg : Measurable g)
    (hset : ∀ A : Set H, MeasurableSet A →
      (∫⁻ ω in T ⁻¹' A, g ω ∂μ) ≤ C * μ (T ⁻¹' A)) :
    (∫⁻ ω, g ω * ENNReal.ofReal (f (T ω)) ∂μ) ≤
      C * ∫⁻ ω, ENNReal.ofReal (f (T ω)) ∂μ := by
  let ν := μ.withDensity g
  let F : Ω → ℝ := fun ω => f (T ω)
  have hF : Measurable F := hf.comp hT
  have htail (t : ℝ) : MeasurableSet {ω | t ≤ F ω} :=
    measurableSet_le measurable_const hF
  have hpoint (t : ℝ) : ν {ω | t ≤ F ω} ≤ C * μ {ω | t ≤ F ω} := by
    rw [show {ω | t ≤ F ω} = T ⁻¹' {h | t ≤ f h} by rfl,
      withDensity_apply _ ((measurableSet_le measurable_const hf).preimage hT)]
    exact hset _ (measurableSet_le measurable_const hf)
  have hleft : (∫⁻ ω, ENNReal.ofReal (F ω) ∂ν) =
      ∫⁻ ω, g ω * ENNReal.ofReal (F ω) ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul μ hg hF.ennreal_ofReal]
    rfl
  rw [← hleft, lintegral_eq_lintegral_meas_le ν
    (Eventually.of_forall fun ω => hf0 (T ω)) hF.aemeasurable]
  calc
    (∫⁻ t in Ioi 0, ν {ω | t ≤ F ω}) ≤
        ∫⁻ t in Ioi 0, C * μ {ω | t ≤ F ω} := lintegral_mono fun _ => hpoint _
    _ = C * ∫⁻ t in Ioi 0, μ {ω | t ≤ F ω} := by
      rw [lintegral_const_mul (μ := volume.restrict (Ioi 0)) C
        (f := fun t => μ {ω | t ≤ F ω}) (Antitone.measurable fun _ _ hst =>
          measure_mono fun _ h => hst.trans h)]
    _ = C * ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ := by
      rw [← lintegral_eq_lintegral_meas_le μ
        (Eventually.of_forall fun ω => hf0 (T ω)) hF.aemeasurable]

private theorem tendsto_exp_neg_mul_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (-a * (n : ℝ))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)

private theorem tendsto_exp_neg_mul_nat_add_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (-a * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have h := Tendsto.const_mul_atTop ha hnat
  simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h

/-- A nonnegative bounded sequence vanishes if every shift of a vanishing error controls its
limsup after multiplication by a second sequence which already tends to zero. -/
private theorem tendsto_of_uniform_limsup_error {F E : ℕ → ℝ} {G : ℕ → ℕ → ℝ}
    (hF0 : ∀ K, 0 ≤ F K)
    (hG : ∀ r, Tendsto (G r) atTop (𝓝 0)) (hE : Tendsto E atTop (𝓝 0))
    (hbound : ∀ r K, F K ≤ 2 * G r K + E r) : Tendsto F atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hE' : ∀ᶠ r : ℕ in atTop, E r < ε / 2 :=
    (tendsto_order.1 hE).2 _ (half_pos hε)
  obtain ⟨r, hr⟩ := eventually_atTop.1 hE'
  have hG' : ∀ᶠ K : ℕ in atTop, G r K < ε / 4 :=
    (tendsto_order.1 (hG r)).2 _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hG'
  refine ⟨max r N, fun K hK => ?_⟩
  have hEr : E r < ε / 2 := hr r le_rfl
  have hGK : G r K < ε / 4 := hN K (le_trans (le_max_right _ _) hK)
  have hFK := hbound r K
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF0 K)]
  linarith

end BGW.BranchingRandomWalk
