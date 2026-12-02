/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxClock
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxPotential
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxSecond
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBad

/-!
# Moment comparison for lower exits of the critical binary walk
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

local notation "R" => sharedShiftCriticalBinaryLawAux
local notation "box" L => Icc 0 L
local notation "leftExit" => Iio (0 : ℝ)

/-- The sibling test at a single edge from a position inside the box. -/
private def goodEdge (L x : ℝ) (r : Reproduction) (j : ℕ) : Prop :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin r.1 => i.val + 1 ≠ j),
    (1 + Real.exp (ρ * active r i))) ≤ Real.exp (ρ * (L - x) / 2)

private theorem goodEdge_binary (L x : ℝ) (d : ℕ → ℝ) (i : Fin 2) :
    goodEdge L x (2, d) (i.val + 1) ↔
      1 + Real.exp (ρ * d (1 - i.val)) ≤ Real.exp (ρ * (L - x) / 2) := by
  unfold goodEdge
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> simp [active]

private def scale (L x : ℝ) : ℝ :=
  2 * overshootFactor * Real.exp (ρ * x) * (1 + a * (L - x)) / (2 + a * L)

private theorem scale_nonneg {L x : ℝ} (hx : x ∈ box L) : 0 ≤ scale L x := by
  have := hx.1.trans hx.2
  have := sub_nonneg.mpr hx.2
  have := overshootFactor_pos
  have := a_pos
  unfold scale
  positivity

private theorem mean_le_jumpWeight {L x : ℝ} (hx : x ∈ box L) (d : ℝ) :
    lowerMeanBound L (x + d) ≤ ENNReal.ofReal (scale L x * jumpWeight d) := by
  have hL := hx.1.trans hx.2
  have ht := sub_nonneg.mpr hx.2
  have ha := a_pos
  have hρ := rho_pos
  have hc : 1 ≤ overshootFactor := by
    unfold overshootFactor
    apply (le_div_iff₀ (sub_pos.mpr rho_lt_a)).2
    linarith
  have hD : 0 < 2 + a * L := by positivity
  by_cases hy : x + d ∈ box L
  · rw [lowerMeanBound_of_mem hy]
    apply ENNReal.ofReal_le_ofReal
    have hprod : 1 + a * (L - (x + d)) ≤
        (1 + a * (L - x)) * (1 + a * |d|) := by
      have h := neg_abs_le d
      nlinarith [mul_le_mul_of_nonneg_left h ha.le,
        mul_nonneg (mul_nonneg ha.le ht) (mul_nonneg ha.le (abs_nonneg d))]
    have h₁ : Real.exp (ρ * (x + d)) ≤
        Real.exp (ρ * x) * Real.exp (ρ * max d 0) := by
      rw [mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ.le)) (Real.exp_nonneg _)
    have h₂ : lowerProfile L (x + d) ≤
        overshootFactor * ((1 + a * (L - x)) * (1 + a * |d|)) / (2 + a * L) := by
      unfold lowerProfile upperProfile
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod hD.le)
        (zero_le_one.trans hc)
    have h₂nonneg : 0 ≤ lowerProfile L (x + d) := by
      have hh := sub_nonneg.mpr hy.2
      have hu := overshootFactor_pos
      unfold lowerProfile upperProfile
      positivity
    calc
      _ ≤ Real.exp (ρ * x) * Real.exp (ρ * max d 0) *
          (overshootFactor * ((1 + a * (L - x)) * (1 + a * |d|)) / (2 + a * L)) :=
        mul_le_mul h₁ h₂ h₂nonneg (by positivity)
      _ ≤ _ := by
        unfold scale jumpWeight
        have h : 0 ≤ Real.exp (ρ * x) * Real.exp (ρ * max d 0) *
            (overshootFactor * ((1 + a * (L - x)) * (1 + a * |d|)) / (2 + a * L)) :=
          by positivity
        ring_nf at h ⊢
        linarith
  · by_cases hz : x + d < 0
    · rw [lowerMeanBound_of_neg hz, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hd : x ≤ |d| := by linarith [neg_abs_le d]
      have hprod : 1 + a * L ≤ (1 + a * (L - x)) * (1 + a * |d|) := by
        nlinarith [mul_le_mul_of_nonneg_left hd ha.le,
          mul_nonneg (mul_nonneg ha.le ht) (mul_nonneg ha.le (abs_nonneg d))]
      have hmul : (2 + a * L) ≤ 2 * ((1 + a * (L - x)) * (1 + a * |d|)) := by
        nlinarith [mul_nonneg ha.le hL]
      unfold scale jumpWeight
      calc
        1 ≤ 2 * ((1 + a * (L - x)) * (1 + a * |d|)) / (2 + a * L) :=
          (le_div_iff₀ hD).2 (by simpa only [one_mul] using hmul)
        _ ≤ _ := by
          have hE := Real.one_le_exp (mul_nonneg hρ.le hx.1)
          have hE' := Real.one_le_exp (mul_nonneg hρ.le (le_max_right d 0))
          rw [show 2 * overshootFactor * Real.exp (ρ * x) * (1 + a * (L - x)) /
            (2 + a * L) * ((1 + a * |d|) * Real.exp (ρ * max d 0)) =
              (overshootFactor * Real.exp (ρ * x) * Real.exp (ρ * max d 0)) *
                (2 * ((1 + a * (L - x)) * (1 + a * |d|)) / (2 + a * L)) by ring]
          exact le_mul_of_one_le_left (by positivity)
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hE) hE')
    · simp [lowerMeanBound, lowerBoundary, hy, hz]

private theorem ae_root_binary : ∀ᵐ r ∂R, r.1 = 2 := by
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff measurable_fst.aemeasurable hs, criticalBinary_count_map_aux,
    ae_dirac_iff hs]

private theorem cost_bad_bound {L x : ℝ} (hx : x ∈ box L) {K : ℝ} (hK : 0 < K)
    (hint : (∫⁻ r, ENNReal.ofReal (jumpWeight (r.2 0) * jumpWeight (r.2 1)) ∂R) ≤
      ENNReal.ofReal K) :
    (∫⁻ r, ∑ i : Fin 2, if goodEdge L x r (i.val + 1) then 0
      else lowerMeanBound L (x + r.2 i.val) ∂R) ≤
      ENNReal.ofReal ((8 * overshootFactor * K * (1 + a / (ρ / 4)) / (2 + a * L)) *
        Real.exp (ρ * x) * reward L x) := by
  have hs := scale_nonneg hx
  have ha := a_pos
  have hρ := rho_pos
  have ho := overshootFactor_pos
  have hL := hx.1.trans hx.2
  have ht := sub_nonneg.mpr hx.2
  let w (r : Reproduction) := ENNReal.ofReal (jumpWeight (r.2 0) * jumpWeight (r.2 1))
  let c := 4 * scale L x * Real.exp (-(ρ * (L - x) / 2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hm : Measurable w := ((measurable_jumpWeight.comp (by fun_prop)).mul
    (measurable_jumpWeight.comp (by fun_prop))).ennreal_ofReal
  have hb :
      (∫⁻ r, ∑ i : Fin 2, if goodEdge L x r (i.val + 1) then 0
          else lowerMeanBound L (x + r.2 i.val) ∂R) ≤
        ∫⁻ r, ENNReal.ofReal c * w r ∂R := by
    apply lintegral_mono_ae
    filter_upwards [ae_root_binary] with r hr
    rcases r with ⟨k, d⟩
    change k = 2 at hr
    subst k
    have hterm (i : Fin 2) :
        (if goodEdge L x (2, d) (i.val + 1) then 0 else
          lowerMeanBound L (x + d i.val)) ≤
        ENNReal.ofReal ((c / 2) * (jumpWeight (d 0) * jumpWeight (d 1))) := by
      by_cases h : goodEdge L x (2, d) (i.val + 1)
      · simp [h]
      · simp only [ite_eq_right h]
        refine (mean_le_jumpWeight hx (d i.val)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        have hbad := lt_of_not_ge (mt (goodEdge_binary L x d i).mpr h)
        have hpos := Real.exp_pos (ρ * (L - x) / 2)
        have hW := one_le_jumpWeight (d (1 - i.val))
        have hE := exp_le_jumpWeight (d (1 - i.val))
        have hle : 1 ≤ 2 * jumpWeight (d (1 - i.val)) * Real.exp (-(ρ * (L - x) / 2)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
          linarith
        have hsd : 0 ≤ scale L x * jumpWeight (d i.val) :=
          mul_nonneg hs (zero_le_one.trans (one_le_jumpWeight _))
        have hm := mul_le_mul_of_nonneg_left hle hsd
        dsimp [c]
        fin_cases i <;> norm_num at hm ⊢ <;> nlinarith
    rw [Fin.sum_univ_two]
    refine (add_le_add (hterm 0) (hterm 1)).trans_eq ?_
    have hc' : 0 ≤ c / 2 * (jumpWeight (d 0) * jumpWeight (d 1)) := by
      have := zero_le_one.trans (one_le_jumpWeight (d 0))
      have := zero_le_one.trans (one_le_jumpWeight (d 1))
      positivity
    simp only [w]
    rw [← ENNReal.ofReal_add hc' hc', ← ENNReal.ofReal_mul hc]
    congr 1
    ring
  refine hb.trans ?_
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right hint _).trans ?_
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have he := affine_le_exp_mul (show 0 < ρ / 4 by positivity) ht
  have he' : (1 + a * (L - x)) * Real.exp (-(ρ * (L - x) / 2)) ≤
      (1 + a / (ρ / 4)) * reward L x := by
    refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans_eq ?_
    unfold reward
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hD : 0 < 2 + a * L := by positivity
  have heq : c * K =
      (8 * overshootFactor * K * Real.exp (ρ * x) / (2 + a * L)) *
        ((1 + a * (L - x)) * Real.exp (-(ρ * (L - x) / 2))) := by
    dsimp [c, scale]
    ring
  rw [heq]
  convert mul_le_mul_of_nonneg_left he' (by positivity :
    0 ≤ 8 * overshootFactor * K * Real.exp (ρ * x) / (2 + a * L)) using 1
  ring

private theorem cost_sq_bound {L x : ℝ} (hx : x ∈ box L) {K : ℝ} (hK : 0 < K)
    (hint : (∫⁻ r, ENNReal.ofReal (jumpWeight (r.2 0) * jumpWeight (r.2 1)) ∂R) ≤
      ENNReal.ofReal K) :
    2 * (∫⁻ r, lowerMeanBound L (x + r.2 0) * lowerMeanBound L (x + r.2 1) ∂R) ≤
      ENNReal.ofReal ((8 * overshootFactor ^ 2 * K * (1 + a / (ρ / 4)) ^ 2 *
        Real.exp (ρ * L) / (2 + a * L) ^ 2) * Real.exp (ρ * x) * reward L x) := by
  have hs := scale_nonneg hx
  have ha := a_pos
  have hρ := rho_pos
  have ho := overshootFactor_pos
  have hL := hx.1.trans hx.2
  have ht := sub_nonneg.mpr hx.2
  let w (r : Reproduction) := ENNReal.ofReal (jumpWeight (r.2 0) * jumpWeight (r.2 1))
  have hm : Measurable w := ((measurable_jumpWeight.comp (by fun_prop)).mul
    (measurable_jumpWeight.comp (by fun_prop))).ennreal_ofReal
  have hb :
      (∫⁻ r, lowerMeanBound L (x + r.2 0) * lowerMeanBound L (x + r.2 1) ∂R) ≤
        ∫⁻ r, ENNReal.ofReal (scale L x ^ 2) * w r ∂R := by
    apply lintegral_mono
    intro r
    refine (mul_le_mul' (mean_le_jumpWeight hx _) (mean_le_jumpWeight hx _)).trans_eq ?_
    have hj := fun i : ℕ => zero_le_one.trans (one_le_jumpWeight (r.2 i))
    simp only [w]
    rw [← ENNReal.ofReal_mul (mul_nonneg hs (hj 0)), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hmom :
      (∫⁻ r, lowerMeanBound L (x + r.2 0) * lowerMeanBound L (x + r.2 1) ∂R) ≤
        ENNReal.ofReal (scale L x ^ 2) * ENNReal.ofReal K := by
    refine hb.trans ?_
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul_right hint _
  refine (mul_le_mul_right hmom 2).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have hA := affine_le_exp_mul (show 0 < ρ / 4 by positivity) ht
  have hE : (1 + a * (L - x)) ^ 2 * Real.exp (-(ρ * (L - x))) ≤
      (1 + a / (ρ / 4)) ^ 2 * reward L x := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 2)
      (Real.exp_nonneg _)).trans ?_
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    unfold reward
    gcongr
    nlinarith [mul_nonneg hρ.le ht]
  have hD : 0 < 2 + a * L := by positivity
  have heq : 2 * (scale L x ^ 2 * K) =
      (8 * overshootFactor ^ 2 * K * Real.exp (ρ * L) * Real.exp (ρ * x) /
        (2 + a * L) ^ 2) * ((1 + a * (L - x)) ^ 2 * Real.exp (-(ρ * (L - x)))) := by
    unfold scale
    rw [show -(ρ * (L - x)) = ρ * x - ρ * L by ring, Real.exp_sub]
    field_simp [hD.ne', (Real.exp_pos (ρ * L)).ne']
    ring
  rw [heq]
  convert mul_le_mul_of_nonneg_left hE (by positivity :
    0 ≤ 8 * overshootFactor ^ 2 * K * Real.exp (ρ * L) * Real.exp (ρ * x) /
      (2 + a * L) ^ 2) using 1
  ring

end BGW.BranchingRandomWalk.CriticalProgenyMoments
