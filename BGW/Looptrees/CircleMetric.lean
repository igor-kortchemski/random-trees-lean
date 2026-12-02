/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Circle metric

The pseudodistance on an interval with its endpoints identified, and its comparison with
Mathlib's normed additive circle.
-/

@[expose] public section

noncomputable section
open Set

namespace BGW.Looptrees

/-- Circle pseudodistance on `[0,L]`; no metric meaning outside that domain ([CurienKortchemski2014]
l. 367–370). -/
def loopCircleDist (L a b : ℝ) : ℝ := min |a - b| (L - |a - b|)

/-- Elementary pseudometric laws on the valid circle domain ([CurienKortchemski2014] l. 367–370). -/
theorem loopCircleDist_laws (L : ℝ) (hL : 0 ≤ L) (a b c : ℝ)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hc : c ∈ Icc 0 L) :
    0 ≤ loopCircleDist L a b ∧ loopCircleDist L a a = 0 ∧
    loopCircleDist L a b = loopCircleDist L b a ∧
    loopCircleDist L a c ≤ loopCircleDist L a b + loopCircleDist L b c ∧
    loopCircleDist L a b ≤ |a - b| := by
  rcases ha with ⟨ha0, haL⟩
  rcases hb with ⟨hb0, hbL⟩
  rcases hc with ⟨hc0, hcL⟩
  have hab : |a - b| ≤ L := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨le_min (abs_nonneg _) (by linarith), ?_, ?_, ?_, min_le_left _ _⟩
  · simp [loopCircleDist, hL]
  · simp only [loopCircleDist, abs_sub_comm a b]
  · rcases abs_cases (a - b) with ⟨hab', hab0⟩ | ⟨hab', hab0⟩ <;>
      rcases abs_cases (b - c) with ⟨hbc', hbc0⟩ | ⟨hbc', hbc0⟩ <;>
      rcases abs_cases (a - c) with ⟨hac', hac0⟩ | ⟨hac', hac0⟩
    all_goals
      simp only [loopCircleDist]
      rcases le_total |a - c| (L - |a - c|) with hac | hac
      · rw [min_eq_left hac]
        rcases min_choice |a - b| (L - |a - b|) with hminab | hminab <;>
          rcases min_choice |b - c| (L - |b - c|) with hminbc | hminbc <;>
          rw [hminab, hminbc] <;> linarith
      · rw [min_eq_right hac]
        rcases min_choice |a - b| (L - |a - b|) with hminab | hminab <;>
          rcases min_choice |b - c| (L - |b - c|) with hminbc | hminbc <;>
          rw [hminab, hminbc] <;> linarith

/-- Endpoint identification, reflection, and zero-length convention ([CurienKortchemski2014] l.
367–370). -/
theorem loopCircleDist_endpoints (L : ℝ) (hL : 0 ≤ L) (a b : ℝ)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    loopCircleDist L 0 L = 0 ∧
    loopCircleDist L (L - a) (L - b) = loopCircleDist L a b ∧
    (L = 0 → loopCircleDist L a b = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [loopCircleDist, abs_of_nonneg hL, hL]
  · have hreflect : |(L - a) - (L - b)| = |a - b| := by
      rw [show (L - a) - (L - b) = -(a - b) by ring, abs_neg]
    simp only [loopCircleDist, hreflect]
  · intro hzero
    subst L
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    subst a
    subst b
    simp [loopCircleDist]

/-- Positive-length circle identification with Mathlib's normed additive circle
([CurienKortchemski2014] l. 370). -/
theorem loopCircleDist_eq_addCircle_dist (L : ℝ) (hL : 0 < L) (a b : ℝ)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    loopCircleDist L a b = dist (a : AddCircle L) (b : AddCircle L) := by
  rcases ha with ⟨ha0, haL⟩
  rcases hb with ⟨hb0, hbL⟩
  have hab : |a - b| ≤ L := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [loopCircleDist, dist_eq_norm, ← AddCircle.coe_sub]
  by_cases hshort : |a - b| ≤ L / 2
  · rw [min_eq_left (by linarith : |a - b| ≤ L - |a - b|)]
    exact ((AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by
      simpa [abs_of_pos hL] using hshort)).symm
  · have hlong : L / 2 < |a - b| := lt_of_not_ge hshort
    rw [min_eq_right (by linarith : L - |a - b| ≤ |a - b|)]
    by_cases hab0 : 0 ≤ a - b
    · have hxnonpos : a - b - L ≤ 0 := by
        have := (abs_le.mp hab).2
        linarith
      have habs : |a - b - L| = L - |a - b| := by
        rw [abs_of_nonpos hxnonpos, abs_of_nonneg hab0]
        ring
      have hnorm : ‖((a - b - L : ℝ) : AddCircle L)‖ = |a - b - L| :=
        (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by
          rw [habs, abs_of_pos hL]
          linarith)
      have hcoe : ((a - b - L : ℝ) : AddCircle L) = ((a - b : ℝ) : AddCircle L) := by
        calc
          ((a - b - L : ℝ) : AddCircle L) =
              (((a - b - L) + L : ℝ) : AddCircle L) :=
            (AddCircle.coe_add_period L (a - b - L)).symm
          _ = ((a - b : ℝ) : AddCircle L) := by ring_nf
      rw [← hcoe, hnorm, habs]
    · have habneg : a - b < 0 := lt_of_not_ge hab0
      have hxnonneg : 0 ≤ a - b + L := by
        have := (abs_le.mp hab).1
        linarith
      have habs : |a - b + L| = L - |a - b| := by
        rw [abs_of_nonneg hxnonneg, abs_of_neg habneg]
        ring
      have hnorm : ‖((a - b + L : ℝ) : AddCircle L)‖ = |a - b + L| :=
        (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by
          rw [habs, abs_of_pos hL]
          linarith)
      have hcoe : ((a - b + L : ℝ) : AddCircle L) = ((a - b : ℝ) : AddCircle L) :=
        AddCircle.coe_add_period L (a - b)
      rw [← hcoe, hnorm, habs]

end BGW.Looptrees
