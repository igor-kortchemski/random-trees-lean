/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Measurability for gated progeny starts
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.RandomStartProgenyTail

private theorem measurable_gated_joint {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ × Ω → ℝ≥0∞} (hN : Measurable N) :
    Measurable (fun p : ℝ × (ℝ × Ω) =>
      if p.2.1 < p.1 then N (p.1 - p.2.1, p.2.2) else 0) := by
  have hR : Measurable (fun p : ℝ × (ℝ × Ω) => p.1) := measurable_fst
  have he : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.1) := measurable_fst.comp measurable_snd
  have hω : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.2) := measurable_snd.comp measurable_snd
  exact Measurable.ite (measurableSet_lt he hR) (hN.comp ((hR.sub he).prodMk hω))
    measurable_const

private theorem measurable_gatedProgeny_joint :
    Measurable (fun p : ℝ × (ℝ × ReproductionField) =>
      if p.2.1 < p.1 then totalSurvivingProgeny (p.1 - p.2.1) p.2.2 else 0) :=
  measurable_gated_joint measurable_totalSurvivingProgeny

private theorem measurable_gatedProgeny (x : ℝ) :
    Measurable (fun z : ℝ × ReproductionField =>
      if z.1 < x then totalSurvivingProgeny (x - z.1) z.2 else 0) :=
  measurable_gatedProgeny_joint.comp (measurable_const.prodMk measurable_id)

end BGW.BranchingRandomWalk.RandomStartProgenyTail
