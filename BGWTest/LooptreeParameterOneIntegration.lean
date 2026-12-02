/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.Looptrees.ParameterOne
import BGW.Looptrees.ParameterOneAux
import BGW.Looptrees.ParameterOneAuxBridge
/-!
# Integration checks for the parameter-one looptree interface
-/
open Filter MeasureTheory Set Topology
open scoped Topology
open BGW.Skorokhod BGW.StableTrees
open GromovHausdorff
namespace BGWTest.LooptreeParameterOneIntegration
noncomputable section
open BGW.Looptrees
attribute [local instance] ghMeasurableSpace ghBorelSpace
private theorem acceptance_namedSupplier {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real {f |
      δ < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
        η < parameterOneResidual f (parameterOneDominantJumpTime f)})
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hs : Measurable (fun f : D 1 ℝ => (f, parameterOneDominantJumpTime f)) :=
    measurable_id.prodMk measurable_parameterOneDominantJumpTime
  have hjump : Measurable (fun f : D 1 ℝ => excursionJump f (parameterOneDominantJumpTime f)) :=
    (BGW.Skorokhod.measurable_eval₂.sub measurable_unitLeftLim).comp hs
  have hB : MeasurableSet {f : D 1 ℝ |
      δ < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
        η < parameterOneResidual f (parameterOneDominantJumpTime f)} :=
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
private theorem acceptance_namedSupplier_first_thresholds :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real {f |
      1 / 4 < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
        1 / 5 < parameterOneResidual f (parameterOneDominantJumpTime f)})
      (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  acceptance_namedSupplier (by norm_num) (by norm_num)
private theorem acceptance_namedSupplier_second_thresholds :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real {f |
      1 / 7 < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
        1 / 9 < parameterOneResidual f (parameterOneDominantJumpTime f)})
      (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  acceptance_namedSupplier (by norm_num) (by norm_num)
private theorem acceptance_stableLaw_quantitativeGHTail {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
      {f | ε < dist (looptreeGH f) (toGHSpace (AddCircle (1 : ℝ)))})
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  let C := toGHSpace (AddCircle (1 : ℝ))
  let r := min (ε / 8) (1 / 8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hbad := acceptance_namedSupplier hr hr
  rw [Metric.tendsto_nhds]
  intro ξ hξ
  filter_upwards [hbad.eventually_lt_const hξ, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hn hθ hθ'
  have hgood : (levyExcLaw θ : Measure (D 1 ℝ)) goodLoopExcursions = 1 :=
    levyExcLaw_goodLoopExcursions ⟨hθ, hθ'⟩
  have hgcomp : (levyExcLaw θ : Measure (D 1 ℝ)).real goodLoopExcursionsᶜ = 0 := by
    rw [measureReal_def, measure_compl measurableSet_goodLoopExcursions (by simp [hgood]),
      hgood, measure_univ, tsub_self, ENNReal.toReal_zero]
  have hsub : {f | ε < dist (looptreeGH f) C} ⊆
      {f | r < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
        r < parameterOneResidual f (parameterOneDominantJumpTime f)} ∪ goodLoopExcursionsᶜ := by
    intro f hf
    by_cases hgoodf : f ∈ goodLoopExcursions
    · left
      by_contra hnot
      change ¬ (r < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
        r < parameterOneResidual f (parameterOneDominantJumpTime f)) at hnot
      rw [not_or, not_lt, not_lt] at hnot
      have hpos : 0 < excursionJump f (parameterOneDominantJumpTime f) := by
        have habs := hnot.1.trans (min_le_right (ε / 8) (1 / 8))
        obtain ⟨hlo, hhi⟩ := abs_le.mp habs
        linarith
      have hRbound (t : unitInterval) :
          f t - excursionTotalCoord f (parameterOneDominantJumpTime f) t ≤
            parameterOneResidual f (parameterOneDominantJumpTime f) := by
        obtain ⟨K, hK⟩ := (isBounded_range f).bddAbove
        apply le_ciSup (f := fun t => f t -
          excursionTotalCoord f (parameterOneDominantJumpTime f) t) _ t
        refine ⟨K, ?_⟩
        rintro _ ⟨u, rfl⟩
        have hnonneg : 0 ≤ excursionTotalCoord f (parameterOneDominantJumpTime f) u := by
          simp only [excursionTotalCoord]
          split_ifs
          · exact le_max_right _ _
          · exact le_rfl
        exact (sub_le_self _ hnonneg).trans (hK ⟨u, rfl⟩)
      have hbound := ParameterOneAux.dist_looptreeGH_addCircle_one_le f hgoodf
        (parameterOneDominantJumpTime f) _ hRbound circleGH_one hpos
      change dist (looptreeGH f) C ≤ _ at hbound
      change ε < dist (looptreeGH f) C at hf
      have hrε : r ≤ ε / 8 := min_le_left _ _
      dsimp [C] at hf
      linarith
    · exact Or.inr hgoodf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc
    (levyExcLaw θ : Measure (D 1 ℝ)).real {f | ε < dist (looptreeGH f) C} ≤
        (levyExcLaw θ : Measure (D 1 ℝ)).real
          ({f | r < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
            r < parameterOneResidual f (parameterOneDominantJumpTime f)} ∪
            goodLoopExcursionsᶜ) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (levyExcLaw θ : Measure (D 1 ℝ)).real
          {f | r < |excursionJump f (parameterOneDominantJumpTime f) - 1| ∨
            r < parameterOneResidual f (parameterOneDominantJumpTime f)} +
        (levyExcLaw θ : Measure (D 1 ℝ)).real goodLoopExcursionsᶜ := measureReal_union_le _ _
    _ < ξ := by simpa [hgcomp] using hn


end
end BGWTest.LooptreeParameterOneIntegration
