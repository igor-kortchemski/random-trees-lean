/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.Basic

/-! Narrow Dirac-path checks for the generic bridge prefix objects. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod

private noncomputable def zeroPath (T : ℝ) : D T ℝ :=
  ⟨fun _ => 0, IsCadlag.const⟩

private noncomputable def diracPath (T : ℝ) : ProbabilityMeasure (D T ℝ) :=
  ⟨Measure.dirac (zeroPath T), inferInstance⟩

private theorem prefixLaw_diracPath {a : ℝ≥0} (ha : a ≤ 1) :
    prefixLaw (diracPath 1) a ha = diracPath a := by
  apply Subtype.ext
  change Measure.map _ (Measure.dirac (zeroPath 1)) = Measure.dirac (zeroPath a)
  rw [Measure.map_dirac]
  · rfl

private example (a : ℝ≥0) : endValue a (zeroPath a) = 0 := rfl

private example {T c r : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    MeasurableSet (windowExceed (T := T) c r) :=
  measurableSet_windowExceed hc0 hcT

private theorem prefixLaw_dirac_withDensity_one {a : ℝ≥0} (ha : a ≤ 1) :
    ((prefixLaw (diracPath 1) a ha : ProbabilityMeasure (D (a : ℝ) ℝ)) :
      Measure (D (a : ℝ) ℝ)) =
      ((prefixLaw (diracPath 1) a ha : ProbabilityMeasure (D (a : ℝ) ℝ)) :
        Measure (D (a : ℝ) ℝ)).withDensity (fun _ => ENNReal.ofReal (1 : ℝ)) := by
  rw [prefixLaw_diracPath]
  change Measure.dirac (zeroPath a) =
    (Measure.dirac (zeroPath a)).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))
  simp

private noncomputable def halfNN : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private theorem halfNN_mem : halfNN ∈ Ioo (0 : ℝ≥0) 1 := by
  constructor
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 / 2 : ℝ) < 1
    norm_num

private theorem ae_continuousAt_zeroPath {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ∀ᵐ x : D 1 ℝ ∂(diracPath 1 : Measure (D 1 ℝ)),
      ContinuousAt x ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha.2.le⟩ := by
  change ∀ᵐ x : D 1 ℝ ∂(Measure.dirac (zeroPath 1)), _
  rw [ae_dirac_eq]
  exact eventually_pure.mpr continuousAt_const

private theorem tendsto_dirac_prefixLaw_withDensity :
    Tendsto (fun _ : ℕ => prefixLaw (diracPath 1) halfNN halfNN_mem.2.le) atTop
      (𝓝 (prefixLaw (diracPath 1) halfNN halfNN_mem.2.le)) := by
  apply tendsto_prefixLaw_of_withDensity
    (U := fun _ => diracPath 1) (B := fun _ => diracPath 1)
    (Q := diracPath 1) (Qbr := diracPath 1) (ha := halfNN_mem)
    (ρ := fun _ _ => 1) (rhoLimit := fun _ => 1)
  · exact tendsto_const_nhds
  · exact ae_continuousAt_zeroPath halfNN_mem
  · exact Eventually.of_forall fun _ => prefixLaw_dirac_withDensity_one _
  · exact prefixLaw_dirac_withDensity_one _
  · exact fun _ => measurable_const
  · exact measurable_const
  · intro x y hxy
    exact tendsto_const_nhds
  · exact ⟨1, Eventually.of_forall fun _ _ => ⟨zero_le_one, le_rfl⟩⟩

private theorem diracPath_windowExceed_eq_zero {c r : ℝ} (hr : 0 < r) :
    (diracPath 1 : Measure (D 1 ℝ)) (windowExceed c r) = 0 := by
  have hnot : zeroPath 1 ∉ windowExceed c r := by
    rintro ⟨t, ht, hx⟩
    change r < |(0 : ℝ)| at hx
    simp only [abs_zero] at hx
    exact (not_lt_of_ge hr.le) hx
  change Measure.dirac (zeroPath 1) (windowExceed c r) = 0
  rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]

private theorem tendsto_dirac_of_prefixLaw :
    Tendsto (fun _ : ℕ => diracPath 1) atTop (𝓝 (diracPath 1)) := by
  apply tendsto_of_prefixLaw_tendsto (B := fun _ => diracPath 1) (Q := diracPath 1)
  · intro a ha
    exact tendsto_const_nhds
  · intro ε η hε hη
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Eventually.of_forall fun _ => ?_⟩
    rw [diracPath_windowExceed_eq_zero hε]
    exact ENNReal.ofReal_pos.mpr hη
  · intro ε η hε hη
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [diracPath_windowExceed_eq_zero hε]
    exact ENNReal.ofReal_pos.mpr hη

end BGW.Probability.BridgeConvergence
