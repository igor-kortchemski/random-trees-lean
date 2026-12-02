/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryNermanRatiosAux

/-!
# Elementary real-time remainder bounds

The inequality `y * exp (-y) ≤ exp (-1)` bounds a finite line remainder by a fixed multiple
of its line count. Positivity of the count then gives a zero limit after division by real time.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.NermanRatiosAux

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- The extended-nonnegative number of elements of `A`, written as an indicator sum. -/
def indicatorCount {ι : Type*} (A : Set ι) : ℝ≥0∞ :=
  ∑' u : ι, A.indicator (fun _ => (1 : ℝ≥0∞)) u

/-- The indicator count of a set is its extended cardinality. -/
theorem indicatorCount_eq_encard {ι : Type*} (A : Set ι) :
    indicatorCount A = (A.encard : ℝ≥0∞) := by
  rw [indicatorCount, ← tsum_subtype]
  exact ENNReal.tsum_set_one _

private theorem finite_of_indicatorCount_ne_top {ι : Type*} {A : Set ι}
    (hfin : indicatorCount A ≠ ⊤) : A.Finite := by
  rw [indicatorCount_eq_encard] at hfin
  apply Set.encard_ne_top_iff.mp
  exact_mod_cast hfin

private theorem tsum_indicator_bounds {ι : Type*} {A : Set ι} {f : ι → ℝ} {B : ℝ}
    (hA : A.Finite) (hf : ∀ x ∈ A, 0 ≤ f x) (hfB : ∀ x ∈ A, f x ≤ B) :
    0 ≤ ∑' x, A.indicator f x ∧
      ∑' x, A.indicator f x ≤ B * (A.encard : ℝ≥0∞).toReal := by
  classical
  have hsum : ∑' x, A.indicator f x = ∑ x ∈ hA.toFinset, f x := by
    rw [sum_eq_tsum_indicator, hA.coe_toFinset]
  have hcard : (A.encard : ℝ≥0∞).toReal = (hA.toFinset.card : ℝ) := by
    rw [hA.encard_eq_coe_toFinset_card]
    simp
  rw [hsum, hcard]
  constructor
  · exact Finset.sum_nonneg fun x hx => hf x (by simpa using hx)
  · calc
      ∑ x ∈ hA.toFinset, f x ≤ ∑ _x ∈ hA.toFinset, B :=
        Finset.sum_le_sum fun x hx => hfB x (by simpa using hx)
      _ = B * (hA.toFinset.card : ℝ) := by simp [mul_comm]

private theorem remainder_bounds {ι : Type*} {A : Set ι} {y : ι → ℝ}
    (hy : ∀ u ∈ A, y u < 0) (hfin : indicatorCount A ≠ ⊤) :
    0 ≤ -(∑' u, A.indicator (fun u => y u * Real.exp (y u)) u) ∧
      -(∑' u, A.indicator (fun u => y u * Real.exp (y u)) u) ≤
        Real.exp (-1) * (indicatorCount A).toReal := by
  let f : ι → ℝ := fun u => -y u * Real.exp (y u)
  have hA : A.Finite := finite_of_indicatorCount_ne_top hfin
  have hf : ∀ u ∈ A, 0 ≤ f u := by
    intro u hu
    exact mul_nonneg (le_of_lt (neg_pos.mpr (hy u hu))) (Real.exp_pos _).le
  have hfB : ∀ u ∈ A, f u ≤ Real.exp (-1) := by
    intro u _
    dsimp [f]
    simpa only [neg_neg] using Real.mul_exp_neg_le_exp_neg_one (-y u)
  have h := tsum_indicator_bounds hA hf hfB
  have hrw : -(∑' u, A.indicator (fun u => y u * Real.exp (y u)) u) =
      ∑' u, A.indicator f u := by
    rw [← tsum_neg]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ A
    · simp only [Set.indicator_of_mem hu]
      dsimp [f]
      ring
    · simp [Set.indicator, hu]
  rw [hrw, indicatorCount_eq_encard]
  exact h

/-- Direct `$1/s$` corollary for a positive line remainder, from the universal bound
`$y * exp (-y) ≤ exp (-1)$`. -/
theorem tendsto_neg_mul_exp_div {ι ω : Type*} [MeasurableSpace ω] (μ : Measure ω)
    (A : ℝ → ω → Set ι) (y : ℝ → ω → ι → ℝ)
    (hfin : ∀ᵐ x ∂μ, ∀ s : ℝ, indicatorCount (A s x) ≠ ⊤)
    (hpos : ∀ᵐ x ∂μ, ∀ s : ℝ, 0 ≤ s → 0 < indicatorCount (A s x))
    (hy : ∀ (s : ℝ) (x : ω) (u : ι), u ∈ A s x → y s x u < 0) :
    ∀ᵐ x ∂μ, Tendsto (fun s : ℝ =>
      -(∑' u, (A s x).indicator (fun u => y s x u * Real.exp (y s x u)) u) /
        (s * (indicatorCount (A s x)).toReal)) atTop (𝓝 0) := by
  filter_upwards [hfin, hpos] with x hxfin hxpos
  apply squeeze_zero' (g := fun s : ℝ => Real.exp (-1) / s)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hb := (remainder_bounds (hy s x) (hxfin s)).1
    have hN : 0 < (indicatorCount (A s x)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (hxpos s hs.le)) (hxfin s)
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hb := (remainder_bounds (hy s x) (hxfin s)).2
    have hN : 0 < (indicatorCount (A s x)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (hxpos s hs.le)) (hxfin s)
    calc
      _ ≤ (Real.exp (-1) * (indicatorCount (A s x)).toReal) /
          (s * (indicatorCount (A s x)).toReal) := by gcongr
      _ = Real.exp (-1) / s := by field_simp
  · simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)) :
        Tendsto (fun s : ℝ => Real.exp (-1) * s⁻¹) atTop
          (𝓝 (Real.exp (-1) * 0)))

end BGW.BranchingRandomWalk.NermanRatiosAux
