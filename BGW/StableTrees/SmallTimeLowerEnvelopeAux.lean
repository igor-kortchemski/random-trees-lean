/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StablePassageSubordinator
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Auxiliary estimates for the small-time lower envelope

The almost-sure inclusion of the strict lower-envelope failure event in the complement of the
weak passage event bounds its measure by the complementary passage probability.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

/-- The strict lower-envelope failure event is contained, almost surely, in the complement of the
weak passage event. -/
lemma measure_lowerEnvelope_failure_le {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (x t : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc) {f | -(x : ℝ) < runningInfLoc f t} ≤
      1 - passageLaw θ x (Set.Iic (t : ℝ)) := by
  have hTm : Measurable fun f : DLoc => ((passageTime x f : ℝ≥0) : ℝ) :=
    (measurable_passageTime x).coe_nnreal_real
  have hms : MeasurableSet
      {f : DLoc | ((passageTime x f : ℝ≥0) : ℝ) ≤ (t : ℝ)} := hTm measurableSet_Iic
  have hmap : (stableLocalLaw θ : Measure DLoc)
      {f | ((passageTime x f : ℝ≥0) : ℝ) ≤ (t : ℝ)} =
        passageLaw θ x (Set.Iic (t : ℝ)) := by
    rw [passageLaw, Measure.map_apply hTm measurableSet_Iic]
    congr 1
  calc
    (stableLocalLaw θ : Measure DLoc) {f | -(x : ℝ) < runningInfLoc f t} ≤
        (stableLocalLaw θ : Measure DLoc)
          {f | ¬((passageTime x f : ℝ≥0) : ℝ) ≤ (t : ℝ)} := by
      apply measure_mono_ae
      filter_upwards [ae_passageTime_eq_firstPassageBelow hθ,
        ae_runningInf_le_of_firstPassageBelow_le hθ] with f hf hInf hfail
      intro hle
      have hfirst : firstPassageBelow x f ≤ (t : WithTop ℝ≥0) := by
        rw [hf.1 x]
        exact_mod_cast hle
      exact (not_le_of_gt hfail) (hInf x t hfirst)
    _ = 1 - (stableLocalLaw θ : Measure DLoc)
        {f | ((passageTime x f : ℝ≥0) : ℝ) ≤ (t : ℝ)} := by
      rw [show {f | ¬((passageTime x f : ℝ≥0) : ℝ) ≤ (t : ℝ)} =
        {f | ((passageTime x f : ℝ≥0) : ℝ) ≤ (t : ℝ)}ᶜ by ext; simp,
        measure_compl hms]
      · simp
      · exact measure_ne_top _ _
    _ = 1 - passageLaw θ x (Set.Iic (t : ℝ)) := by rw [hmap]

end BGW.StableTrees
