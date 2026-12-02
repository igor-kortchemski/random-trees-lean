/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.JumpEnumeration
import BGW.Skorokhod.JumpMatching
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Continuity cutoffs for jump sizes

A countable measurable jump cover allows cutoffs tending to zero to avoid all positive-mass
jump-size levels of a finite path measure.
-/

open MeasureTheory Set Filter Topology BGW.Skorokhod
open scoped Topology

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

private theorem exists_continuity_cutoffs (μ : Measure (D 1 ℝ)) [IsFiniteMeasure μ] :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ f ∂μ, ∀ t : unitInterval, |pathJump f t| ≠ δ n := by
  let J (k : ℕ) (f : D 1 ℝ) := |pathJump f (unitJumpTimeCover k f)|
  have hj : Measurable (fun p : D 1 ℝ × unitInterval => pathJump p.1 p.2) :=
    measurable_eval₂.sub measurable_unitLeftLim
  have hJ (k : ℕ) : Measurable (J k) :=
    continuous_abs.measurable.comp (hj.comp
      (measurable_id.prodMk (unitJumpTimeCover_spec.1 k)))
  let A : Set ℝ := ⋃ k : ℕ, {d | 0 < μ {f | J k f = d}}
  have hA : A.Countable := countable_iUnion fun k =>
    Measure.countable_meas_level_set_pos (hJ k)
  have hδ (n : ℕ) : ∃ d : ℝ, d ∉ A ∧ 0 < d ∧ d < 1 / ((n : ℝ) + 1) := by
    obtain ⟨d, hd, hda⟩ :=
      (hA.dense_compl ℝ).inter_open_nonempty (Ioo 0 (1 / ((n : ℝ) + 1))) isOpen_Ioo
        (nonempty_Ioo.mpr (by positivity))
    exact ⟨d, hda, hd.1, hd.2⟩
  choose δ hδA hδpos hδle using hδ
  refine ⟨δ, hδpos, squeeze_zero (fun n => (hδpos n).le)
    (fun n => (hδle n).le) tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro n
  have he (k : ℕ) : ∀ᵐ f ∂μ, J k f ≠ δ n := by
    rw [ae_iff]
    push Not
    apply nonpos_iff_eq_zero.mp
    exact not_lt.mp (fun h => hδA n (mem_iUnion.mpr ⟨k, h⟩))
  filter_upwards [ae_all_iff.mpr he] with f hf t ht
  have hne : pathJump f t ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at ht
    exact (hδpos n).ne' ht.symm
  obtain ⟨k, hk⟩ := unitJumpTimeCover_spec.2 f t (sub_ne_zero.mp hne)
  exact hf k (by simpa only [J, hk] using ht)

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
