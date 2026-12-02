/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.Looptrees.ParameterOne
/-!
# Narrow consumer checks for the parameter-one looptree interface
-/
open Filter MeasureTheory Set Topology
open scoped Topology
open BGW.Skorokhod BGW.StableTrees
open GromovHausdorff
namespace BGWTest.LooptreeParameterOneNarrow
noncomputable section
open BGW.Looptrees
attribute [local instance] ghMeasurableSpace ghBorelSpace
private def acceptanceAffinePath : D 1 ℝ :=
  ⟨fun t => 1 - (t : ℝ), (continuous_const.sub continuous_subtype_val).isCadlag⟩
private def acceptanceZeroPath : D 1 ℝ := ⟨fun _ => 0, continuous_const.isCadlag⟩
private theorem acceptanceAffine_uniformError (ε : ℝ) :
    parameterOneUniformError acceptanceAffinePath ε = 0 := by
  simp [parameterOneUniformError, acceptanceAffinePath]
private theorem acceptanceAffine_uniformError_quarter :
    parameterOneUniformError acceptanceAffinePath (1 / 4) = 0 :=
  acceptanceAffine_uniformError _
private theorem acceptanceZero_uniformError_quarter :
    parameterOneUniformError acceptanceZeroPath (1 / 4) = 3 / 4 := by
  apply le_antisymm
  · unfold parameterOneUniformError
    apply ciSup_le
    intro t
    by_cases ht : (1 / 4 : ℝ) ≤ (t : ℝ)
    · simp only [acceptanceZeroPath, coe_mk, ht, ite_true, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      linarith
    · rw [ite_eq_right ht]
      norm_num
  · let t : unitInterval := ⟨1 / 4, by norm_num⟩
    have hb : BddAbove (range fun u : unitInterval =>
        if (1 / 4 : ℝ) ≤ (u : ℝ) then
          |acceptanceZeroPath u - (1 - (u : ℝ))| else 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u, rfl⟩
      by_cases hu : (1 / 4 : ℝ) ≤ (u : ℝ)
      · simp only [acceptanceZeroPath, coe_mk, hu, ite_true, zero_sub, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr u.2.2)]
        linarith [u.2.1]
      · change (if (1 / 4 : ℝ) ≤ (u : ℝ) then
          |acceptanceZeroPath u - (1 - (u : ℝ))| else 0) ≤ 1
        rw [ite_eq_right hu]
        norm_num
    have hle := le_ciSup hb t
    norm_num [acceptanceZeroPath, t] at hle
    unfold parameterOneUniformError
    simpa [acceptanceZeroPath, abs_sub_comm] using hle
private theorem acceptanceAffine_errors_tendsto :
    Tendsto (fun n : ℕ => parameterOneUniformError acceptanceAffinePath (1 / (n + 2)))
      atTop (𝓝 0) := by
  simp only [acceptanceAffine_uniformError]
  exact tendsto_const_nhds
private theorem acceptance_continuous_maxJump :
    maxJump acceptanceAffinePath = 0 :=
  maxJump_eq_zero_of_continuous (continuous_const.sub continuous_subtype_val)
private theorem acceptance_continuous_every_time_maximizes (t : unitInterval) :
    max (acceptanceAffinePath t - Function.leftLim acceptanceAffinePath t) 0 =
      maxJump acceptanceAffinePath := by
  have hleft : Function.leftLim acceptanceAffinePath t = acceptanceAffinePath t :=
    (continuous_const.sub continuous_subtype_val).continuousAt.continuousWithinAt.leftLim_eq
  rw [hleft, acceptance_continuous_maxJump]
  simp
private theorem acceptance_uniform_measurable {ε δ : ℝ} :
    MeasurableSet {f : D 1 ℝ | δ < parameterOneUniformError f ε} :=
  measurableSet_parameterOneUniformError_lt
private theorem acceptance_residual_measurable (δ : ℝ) :
    MeasurableSet {p : D 1 ℝ × unitInterval | δ < parameterOneResidual p.1 p.2} :=
  measurableSet_parameterOneResidual_lt δ
private theorem acceptance_selector_measurable : Measurable parameterOneDominantJumpTime :=
  measurable_parameterOneDominantJumpTime
private theorem acceptance_maxJump_measurable : Measurable (maxJump : D 1 ℝ → ℝ) :=
  lipschitzWith_two_maxJump.continuous.measurable
private theorem acceptance_seam_measurable (n : ℕ) :
    MeasurableSet {f : D 1 ℝ |
      max (f (unitJumpTimeCover n f) - Function.leftLim f (unitJumpTimeCover n f)) 0 =
        maxJump f ∧ (1 / 4 : ℝ) < (unitJumpTimeCover n f : ℝ)} := by
  have hj : Measurable (fun f : D 1 ℝ =>
      max (f (unitJumpTimeCover n f) - Function.leftLim f (unitJumpTimeCover n f)) 0) :=
    ((BGW.Skorokhod.measurable_eval₂.comp
      (measurable_id.prodMk (unitJumpTimeCover_spec.1 n))).sub
      (measurable_unitLeftLim.comp
        (measurable_id.prodMk (unitJumpTimeCover_spec.1 n)))).max measurable_const
  exact (measurableSet_eq_fun hj acceptance_maxJump_measurable).inter
    (measurableSet_lt measurable_const
      (measurable_subtype_coe.comp (unitJumpTimeCover_spec.1 n)))
private theorem acceptance_fullSeam_measurable :
    MeasurableSet {f : D 1 ℝ | ∃ t : unitInterval,
      max (f t - Function.leftLim f t) 0 = maxJump f ∧ (1 / 4 : ℝ) < (t : ℝ)} := by
  let A (n : ℕ) : Set (D 1 ℝ) := {f |
    max (f (unitJumpTimeCover n f) - Function.leftLim f (unitJumpTimeCover n f)) 0 =
      maxJump f ∧ (1 / 4 : ℝ) < (unitJumpTimeCover n f : ℝ)}
  have heq : {f : D 1 ℝ | ∃ t : unitInterval,
      max (f t - Function.leftLim f t) 0 = maxJump f ∧ (1 / 4 : ℝ) < (t : ℝ)} =
      (⋃ n, A n) ∪ {f | maxJump f = 0} := by
    ext f
    constructor
    · rintro ⟨t, ht, htlate⟩
      by_cases hzero : maxJump f = 0
      · exact Or.inr hzero
      · have hne : f t ≠ Function.leftLim f t := by
          intro heq
          rw [heq, sub_self, max_eq_right le_rfl] at ht
          exact hzero ht.symm
        obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 f t hne
        have ha : f ∈ A n := by
          change max (f (unitJumpTimeCover n f) -
            Function.leftLim f (unitJumpTimeCover n f)) 0 = maxJump f ∧
            (1 / 4 : ℝ) < (unitJumpTimeCover n f : ℝ)
          rw [hn]
          exact ⟨ht, htlate⟩
        exact Or.inl (mem_iUnion.2 ⟨n, ha⟩)
    · rintro (hf | hzero)
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hf
        exact ⟨unitJumpTimeCover n f, hn⟩
      · refine ⟨1, ?_, by norm_num⟩
        change maxJump f = 0 at hzero
        calc
          max (f (1 : unitInterval) - Function.leftLim f (1 : unitInterval)) 0 = 0 := by
            rw [max_eq_right]
            have hle := le_ciSup (bddAbove_maxJump f) (1 : unitInterval)
            change max (f (1 : unitInterval) -
              Function.leftLim f (1 : unitInterval)) 0 ≤ maxJump f at hle
            rw [hzero, max_le_iff] at hle
            exact hle.1
          _ = maxJump f := hzero.symm
  rw [heq]
  exact (MeasurableSet.iUnion acceptance_seam_measurable).union
    (measurableSet_eq_fun acceptance_maxJump_measurable measurable_const)

private theorem acceptance_selector_default :
    parameterOneDominantJumpTime acceptanceAffinePath = 0 := by
  classical
  simp [parameterOneDominantJumpTime, acceptance_continuous_maxJump]
private theorem acceptance_selector_positive (f : D 1 ℝ) (hf : 0 < maxJump f) :
    excursionJump f (parameterOneDominantJumpTime f) = maxJump f :=
  parameterOneDominantJumpTime_spec f hf
private theorem acceptance_uniform_interface :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
      {f | (1 / 5 : ℝ) < parameterOneUniformError f (1 / 4)})
      (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  tendsto_stableExcursionLaw_uniform_at_one ⟨by norm_num, by norm_num⟩ (by norm_num)
private theorem acceptance_maxJump_interface :
    Tendsto (fun θ => (levyExcLaw θ).map maxJump) (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (1 : ℝ))) :=
  tendsto_stableExcursionLaw_maxJump_at_one
private theorem acceptance_seam_interface :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real {f |
      ∃ t : unitInterval, max (f t - Function.leftLim f t) 0 = maxJump f ∧
        (1 / 4 : ℝ) < (t : ℝ)}) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  tendsto_stableExcursionLaw_dominantJumpTime_at_one (by norm_num)
private theorem acceptance_selectedTimes_criterion (f : ℕ → D 1 ℝ)
    (hf : ∀ n, f n ∈ goodLoopExcursions)
    (hjump : Tendsto (fun n => excursionJump (f n) (parameterOneDominantJumpTime (f n)))
      atTop (𝓝 1))
    (hresidual : Tendsto (fun n =>
      parameterOneResidual (f n) (parameterOneDominantJumpTime (f n))) atTop (𝓝 0)) :
    Tendsto (fun n => looptreeGH (f n)) atTop (𝓝 (toGHSpace (AddCircle (1 : ℝ)))) :=
  codedLoopGH_at_one f hf (fun n => parameterOneDominantJumpTime (f n)) hjump hresidual
private theorem acceptance_existential_supplier :
    ∃ S : D 1 ℝ → unitInterval, Measurable S ∧ ∀ {δ η : ℝ}, 0 < δ → 0 < η →
      Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real {f |
        δ < |excursionJump f (S f) - 1| ∨ η < parameterOneResidual f (S f)})
        (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  exists_stableExcursionLaw_dominantJump_residual_at_one
private theorem acceptance_circle_bridge : circleGH (1 : ℝ) = toGHSpace (AddCircle (1 : ℝ)) :=
  circleGH_one
private theorem acceptance_goodLoop_support {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), f ∈ goodLoopExcursions :=
  (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
    (levyExcLaw_goodLoopExcursions hθ)
private theorem acceptance_final_law :
    Tendsto looptreeLaw (𝓝[>] (1 : ℝ))
      (𝓝 (diracProba (toGHSpace (AddCircle (1 : ℝ))))) :=
  tendsto_looptreeLaw_at_one


end
end BGWTest.LooptreeParameterOneNarrow
