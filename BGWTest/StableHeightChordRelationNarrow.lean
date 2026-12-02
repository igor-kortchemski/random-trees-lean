/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionHeightReversal
public import BGW.Laminations.StableHeightChordRelation

/-!
# Narrow consumer for stable height-coded chords

Concrete continuous paths test both clauses of the height relation and deterministic reflection.
The final examples use the joint law with its carrier written explicitly.
-/

@[expose] public section

open Set MeasureTheory
open BGW.Skorokhod BGW.StableTrees

namespace BGWTest.StableHeightChordRelationNarrow

open BGW.Laminations BGW.StableTrees

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num⟩

private noncomputable def oneThird : unitInterval := ⟨1 / 3, by norm_num⟩

private noncomputable def twoThirds : unitInterval := ⟨2 / 3, by norm_num⟩

private theorem zero_lt_half : (0 : unitInterval) < half := by
  change (0 : ℝ) < 1 / 2
  norm_num

private theorem zero_le_half : (0 : unitInterval) ≤ half := zero_lt_half.le

private theorem half_lt_one : half < (1 : unitInterval) := by
  change (1 / 2 : ℝ) < 1
  norm_num

private theorem half_le_one : half ≤ (1 : unitInterval) := half_lt_one.le

private theorem zero_lt_oneThird : (0 : unitInterval) < oneThird := by
  change (0 : ℝ) < 1 / 3
  norm_num

private theorem oneThird_lt_half : oneThird < half := by
  change (1 / 3 : ℝ) < 1 / 2
  norm_num

private theorem oneThird_lt_twoThirds : oneThird < twoThirds := by
  change (1 / 3 : ℝ) < 2 / 3
  norm_num

private theorem twoThirds_lt_one : twoThirds < (1 : unitInterval) := by
  change (2 / 3 : ℝ) < 1
  norm_num

/-- A nonconstant concave parabola with positive interior and class endpoints zero and one. -/
private noncomputable def tentHeight : C(unitInterval, ℝ) :=
  ⟨fun t => (t : ℝ) * (1 - (t : ℝ)), by fun_prop⟩

/-- A linear continuous path used as an asymmetric reversal fixture. -/
private noncomputable def linearHeight : C(unitInterval, ℝ) :=
  ⟨fun t => (t : ℝ), by fun_prop⟩

/-- A two-peak height with zeros exactly at the two seam times and the midpoint. -/
private noncomputable def twoPeakHeight : C(unitInterval, ℝ) :=
  ⟨fun t => (t : ℝ) * (1 - (t : ℝ)) * |(t : ℝ) - 1 / 2|, by fun_prop⟩

/-- A nonnegative height with zeros at zero, one third, two thirds and one. -/
private noncomputable def fourZeroHeight : C(unitInterval, ℝ) :=
  ⟨fun t => (t : ℝ) * (1 - (t : ℝ)) * |(t : ℝ) - 1 / 3| * |(t : ℝ) - 2 / 3|,
    by fun_prop⟩

/-- Nonnegative continuous paths have a minimality chord between any two zeros. -/
private theorem continuousChordRelation_of_zeros {H : C(unitInterval, ℝ)}
    (hH : ∀ r, 0 ≤ H r) {s t : unitInterval} (hs : H s = 0) (ht : H t = 0) :
    (s, t) ∈ continuousChordRelation H := by
  have hm : BGW.ContinuumTrees.Coding.intervalMin H s t = 0 := by
    apply le_antisymm
    · exact (BGW.ContinuumTrees.Coding.intervalMin_le_left H s t).trans_eq hs
    · exact BGW.ContinuumTrees.Coding.le_intervalMin H s t (fun r _ => hH r)
  simp only [continuousChordRelation, Set.mem_ofPred_eq]
  rcases le_total s t with hst | hts
  · simp [min_eq_left hst, max_eq_right hst, hs, ht, hm]
  · rw [min_eq_right hts, max_eq_left hts]
    simp [hs, ht, hm]

/-- A nonnegative value on the unit interval for the parabola. -/
private theorem tentHeight_nonneg (r : unitInterval) : 0 ≤ tentHeight r := by
  exact mul_nonneg r.property.1 (sub_nonneg.mpr r.property.2)

/-- Nonnegativity of the two-peak fixture. -/
private theorem twoPeakHeight_nonneg (r : unitInterval) : 0 ≤ twoPeakHeight r := by
  exact mul_nonneg (mul_nonneg r.property.1 (sub_nonneg.mpr r.property.2)) (abs_nonneg _)

/-- Nonnegativity of the four-zero fixture. -/
private theorem fourZeroHeight_nonneg (r : unitInterval) : 0 ≤ fourZeroHeight r := by
  exact mul_nonneg (mul_nonneg (mul_nonneg r.property.1
    (sub_nonneg.mpr r.property.2)) (abs_nonneg _)) (abs_nonneg _)

/-- The parabola realizes a non-diagonal consecutive pair and the diagonal. -/
private theorem tent_consecutive_and_diagonal :
    (0, 1) ∈ heightChordRelation tentHeight ∧
      (half, half) ∈ heightChordRelation tentHeight ∧
        tentHeight half = 1 / 4 := by
  refine ⟨?_, heightChordRelation_refl _ _, ?_⟩
  · refine ⟨continuousChordRelation_of_zeros tentHeight_nonneg
      (by norm_num [tentHeight]) (by norm_num [tentHeight]), Or.inl ?_⟩
    intro r hr
    simp only [min_eq_left (zero_le_one : (0 : unitInterval) ≤ 1),
      max_eq_right (zero_le_one : (0 : unitInterval) ≤ 1), Set.mem_Ioo] at hr
    change tentHeight 0 < tentHeight r
    norm_num [tentHeight]
    exact mul_pos hr.1 (sub_pos.mpr hr.2)
  · norm_num [tentHeight, half]

/-- The two consecutive pairs in the three-time class are chords, with strict height excess
throughout their open intervals; this non-vacuously exercises the first relation clause. -/
private theorem twoPeak_consecutive_members :
    (0, half) ∈ heightChordRelation twoPeakHeight ∧
      (half, 1) ∈ heightChordRelation twoPeakHeight ∧
        (∀ r ∈ Ioo 0 half, twoPeakHeight 0 < twoPeakHeight r) ∧
          ∀ r ∈ Ioo half 1, twoPeakHeight half < twoPeakHeight r := by
  have hpos : ∀ r ∈ Ioo (0 : unitInterval) 1, r ≠ half → 0 < twoPeakHeight r := by
    intro r hr hne
    have hrabs : (r : ℝ) - 1 / 2 ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      apply hne
      apply Subtype.ext
      simpa [half] using heq
    exact mul_pos (mul_pos hr.1 (sub_pos.mpr hr.2)) (abs_pos.mpr hrabs)
  have hfirst : ∀ r ∈ Ioo (0 : unitInterval) half, twoPeakHeight 0 < twoPeakHeight r := by
    intro r hr
    have hr1 : r < (1 : unitInterval) := hr.2.trans half_lt_one
    rw [show twoPeakHeight 0 = 0 by norm_num [twoPeakHeight]]
    exact hpos r ⟨hr.1, hr1⟩ (ne_of_lt hr.2)
  have hsecond : ∀ r ∈ Ioo half 1, twoPeakHeight half < twoPeakHeight r := by
    intro r hr
    have hr0 : (0 : unitInterval) < r := zero_lt_half.trans hr.1
    rw [show twoPeakHeight half = 0 by norm_num [twoPeakHeight, half]]
    exact hpos r ⟨hr0, hr.2⟩ (ne_of_gt hr.1)
  have h0 : twoPeakHeight 0 = 0 := by norm_num [twoPeakHeight]
  have hh : twoPeakHeight half = 0 := by norm_num [twoPeakHeight, half]
  have h1 : twoPeakHeight 1 = 0 := by norm_num [twoPeakHeight]
  refine ⟨⟨continuousChordRelation_of_zeros twoPeakHeight_nonneg h0 hh, Or.inl ?_⟩,
    ⟨continuousChordRelation_of_zeros twoPeakHeight_nonneg hh h1, Or.inl ?_⟩, hfirst, hsecond⟩
  · simpa only [min_eq_left (zero_le_half),
      max_eq_right (zero_le_half)] using hfirst
  · simpa only [min_eq_left (half_le_one),
      max_eq_right (half_le_one)] using hsecond

/-- The extreme seam-to-seam pair is also a chord, but its interior contains the midpoint zero,
so this fixture genuinely requires the class-extrema clause rather than the first clause. -/
private theorem twoPeak_extreme_pair :
    (0, 1) ∈ heightChordRelation twoPeakHeight ∧
      ¬ (∀ r ∈ Ioo (0 : unitInterval) 1, twoPeakHeight 0 < twoPeakHeight r) := by
  have h0 : twoPeakHeight 0 = 0 := by norm_num [twoPeakHeight]
  have hh : twoPeakHeight half = 0 := by norm_num [twoPeakHeight, half]
  have h1 : twoPeakHeight 1 = 0 := by norm_num [twoPeakHeight]
  have hclass (r : unitInterval) (hr : (0, r) ∈ continuousChordRelation twoPeakHeight) :
      min (0 : unitInterval) 1 ≤ r ∧ r ≤ max (0 : unitInterval) 1 := by
    rw [min_eq_left (zero_le_one : (0 : unitInterval) ≤ 1),
      max_eq_right (zero_le_one : (0 : unitInterval) ≤ 1)]
    exact ⟨bot_le, le_top⟩
  refine ⟨⟨continuousChordRelation_of_zeros twoPeakHeight_nonneg h0 h1, Or.inr hclass⟩, ?_⟩
  intro h
  have hmid := h half ⟨zero_lt_half, half_lt_one⟩
  rw [h0, hh] at hmid
  exact lt_irrefl 0 hmid

/-- For constant zero height, `(0, half)` is a continuous minimality chord but not a height chord:
the interior has no strict excess and the class member `1` defeats containment. -/
private theorem zeroHeight_relation_difference :
    (0, half) ∈ continuousChordRelation (0 : C(unitInterval, ℝ)) ∧
      (0, half) ∉ heightChordRelation (0 : C(unitInterval, ℝ)) := by
  have hc : (0, half) ∈ continuousChordRelation (0 : C(unitInterval, ℝ)) :=
    continuousChordRelation_of_zeros (fun _ => le_rfl) rfl rfl
  refine ⟨hc, ?_⟩
  rintro ⟨_, h | h⟩
  · have hm := h oneThird (by
      simp only [min_eq_left (zero_le_half),
        max_eq_right (zero_le_half), Set.mem_Ioo]
      exact ⟨zero_lt_oneThird, oneThird_lt_half⟩)
    change (0 : ℝ) < 0 at hm
    exact (lt_irrefl 0) hm
  · have hone : (0, (1 : unitInterval)) ∈ continuousChordRelation (0 : C(unitInterval, ℝ)) :=
      continuousChordRelation_of_zeros (fun _ => le_rfl) rfl rfl
    have hb := h 1 hone
    have hb' : (1 : unitInterval) ≤ half := by
      simpa only [max_eq_right zero_le_half] using hb.2
    exact (not_le_of_gt half_lt_one) hb'

/-- The four-zero path excludes `(0, twoThirds)` from the height relation: the zero at `oneThird`
defeats strict excess, and the zero-class member `1` defeats class containment. -/
private theorem fourZeroHeight_relation_difference :
    (0, twoThirds) ∈ continuousChordRelation fourZeroHeight ∧
      (0, twoThirds) ∉ heightChordRelation fourZeroHeight := by
  have h0 : fourZeroHeight 0 = 0 := by norm_num [fourZeroHeight]
  have h1 : fourZeroHeight 1 = 0 := by norm_num [fourZeroHeight]
  have hthird : fourZeroHeight oneThird = 0 := by norm_num [fourZeroHeight, oneThird]
  have htwo : fourZeroHeight twoThirds = 0 := by norm_num [fourZeroHeight, twoThirds]
  refine ⟨continuousChordRelation_of_zeros fourZeroHeight_nonneg h0 htwo, ?_⟩
  rintro ⟨_, h | h⟩
  · have hb := h oneThird (by
      have h0two : (0 : unitInterval) ≤ twoThirds := zero_lt_oneThird.trans
        oneThird_lt_twoThirds |>.le
      simp only [min_eq_left h0two, max_eq_right h0two, Set.mem_Ioo]
      exact ⟨zero_lt_oneThird, oneThird_lt_twoThirds⟩)
    rw [h0, hthird] at hb
    exact lt_irrefl 0 hb
  · have hone : (0, (1 : unitInterval)) ∈ continuousChordRelation fourZeroHeight :=
      continuousChordRelation_of_zeros fourZeroHeight_nonneg h0 h1
    have hb := h 1 hone
    have h0two : (0 : unitInterval) ≤ twoThirds := zero_lt_oneThird.trans
      oneThird_lt_twoThirds |>.le
    have hb' : (1 : unitInterval) ≤ twoThirds := by
      simpa only [max_eq_right h0two] using hb.2
    exact (not_le_of_gt twoThirds_lt_one) hb'

/-- The parabola is symmetric under normalized-time reversal. -/
private theorem reverseHeight_tentHeight : reverseHeight tentHeight = tentHeight := by
  ext r
  simp only [reverseHeight, ContinuousMap.comp_apply, ContinuousMap.coe_mk, tentHeight,
    ContinuousMap.coe_mk, unitInterval.coe_symm_eq]
  ring

/-- The linear path is asymmetric under normalized-time reversal. -/
private theorem reverseHeight_linearHeight : reverseHeight linearHeight ≠ linearHeight := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  norm_num [reverseHeight, linearHeight] at h0

/-- Carrier check: the bridge at `θ = 3/2` with the joint law's own carrier
`C(Set.Icc (0 : ℝ) 1, ℝ)` written explicitly. -/
example : ∀ᵐ p : D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) ∂(excLaw (3 / 2)).toMeasure,
      (∀ u : unitInterval,
        (∃ s ∈ {r | (u, r) ∈ continuousChordRelation p.2},
          ∃ t ∈ {r | (u, r) ∈ continuousChordRelation p.2},
            s ≠ t ∧ s ≠ u ∧ t ≠ u) →
          ∃ a ∈ {r | (u, r) ∈ continuousChordRelation p.2}, 0 < pathJump p.1 a) ∧
        ∀ a : unitInterval, 0 < pathJump p.1 a →
          ∃ b : unitInterval,
            IsFirstReturn p.1 a b ∧
              Set.Infinite {r | (a, r) ∈ continuousChordRelation p.2} ∧
              IsLeast {r | (a, r) ∈ continuousChordRelation p.2} a ∧
              IsGreatest {r | (a, r) ∈ continuousChordRelation p.2} b :=
  ae_heightChordRelation_jump_extrema (by norm_num)

/-- Carrier check: the identification at `θ = 3/2` with the explicit carrier. -/
example : ∀ᵐ p : D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) ∂(excLaw (3 / 2)).toMeasure,
      cadlagChordRelation p.1 = heightChordRelation p.2 :=
  ae_cadlagChordRelation_eq_heightChordRelation (by norm_num)

end BGWTest.StableHeightChordRelationNarrow
