/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBounds
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxLaplace

/-!
# A comparison function for occupation near the upper barrier
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

/-- The exponential weight towards the top of the box. -/
private def reward (L x : ℝ) : ℝ := Real.exp (-(ρ / 4) * (L - x))

private theorem exp_reward_le_upper {L x b : ℝ} (hb : 0 < b) (hx : x ∈ Icc 0 L) :
    Real.exp (-b * (L - x)) ≤ (2 + 2 * a / b) * upperProfile L x := by
  have hL := hx.1.trans hx.2
  have ha := a_pos
  have hC : (2 : ℝ) ≤ 2 + 2 * a / b := by linarith [show 0 ≤ 2 * a / b by positivity]
  have hD : 0 < 2 + a * L := by positivity
  unfold upperProfile
  rw [← mul_div_assoc, le_div_iff₀ hD]
  by_cases h : L / 2 ≤ x
  · calc
      _ ≤ 1 * (2 + a * L) := by
        gcongr
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (sub_nonneg.mpr hx.2))
      _ ≤ 2 * (1 + a * x) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by have := hx.1; positivity)
  · have hE : Real.exp (-b * (L - x)) ≤ (1 + b * (L / 2))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      apply inv_anti₀ (by positivity)
      linarith [Real.add_one_le_exp (b * (L - x)),
        mul_le_mul_of_nonneg_left (show L / 2 ≤ L - x by linarith) hb.le]
    calc
      _ ≤ (1 + b * (L / 2))⁻¹ * (2 + a * L) :=
        mul_le_mul_of_nonneg_right hE hD.le
      _ ≤ 2 + 2 * a / b := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
        have he : (2 + 2 * a / b) * (1 + b * (L / 2)) =
            (2 + a * L) + (2 * a / b + b * L) := by field_simp; ring
        rw [he]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by
        have := mul_nonneg ha.le hx.1
        nlinarith [mul_nonneg (show 0 ≤ 2 + 2 * a / b by positivity) this]

private theorem robin_left (a b L K A e : ℝ) (ha : a ≠ 0) (hd : 2 + a * L ≠ 0) :
    let B := K * (1 - b / a) * e
    (A + B * (1 + a * L)) / (2 + a * L) - K * e -
      ((A - B) * a / (2 + a * L) - K * b * e) / a = 0 := by
  dsimp only
  field_simp [ha, hd]
  ring

private theorem robin_right (a b L K B D : ℝ) (ha : a ≠ 0) (hd : 2 + a * L ≠ 0) :
    let A := K * (1 + b / a + D)
    (A - B) * a / (2 + a * L) * L + (A + B * (1 + a * L)) / (2 + a * L) - K +
      ((A - B) * a / (2 + a * L) - K * b) / a = K * D := by
  dsimp only
  field_simp [ha, hd]
  ring

private theorem exists_occupation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L ≥ 0, ∃ F : ℝ → ℝ≥0∞, Measurable F ∧
      (∀ x ∉ Icc 0 L, F x = 0) ∧ ∀ x ∈ Icc 0 L,
        ENNReal.ofReal (reward L x) + (∫⁻ u, F (x + u) ∂Q) ≤ F x ∧
          F x ≤ ENNReal.ofReal (C * upperProfile L x) := by
  let b := ρ / 4
  have hb : 0 < b := by dsimp [b]; linarith [rho_pos]
  have ha := a_pos
  have hba : b ≤ a := by rw [a_eq]; dsimp [b]; linarith [rho_lt_half]
  have hd : 0 ≤ 1 - b / a := by rw [sub_nonneg, div_le_iff₀ ha, one_mul]; exact hba
  let K := (a / b) ^ 2
  let D := 2 + 2 * a / b
  let A := K * (1 + b / a + D)
  have hK : 0 ≤ K := sq_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A, K]; positivity
  refine ⟨A + K * (1 - b / a) * D + D, by positivity, fun L hL => ?_⟩
  let E (z : ℝ) := Real.exp (-b * (L - z))
  let B := K * (1 - b / a) * E 0
  let denom := 2 + a * L
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let m := (A - B) * a / denom
  let k := (A + B * (1 + a * L)) / denom
  let q (z : ℝ) := m * z + k - K * E z
  let dq (z : ℝ) := m - K * b * E z
  let ddq (z : ℝ) := -a ^ 2 * E z
  have hB : 0 ≤ B := by dsimp [B, E]; positivity
  have hq (z : ℝ) : q z =
      A * upperProfile L z + B * upperProfile L (L - z) - K * E z := by
    unfold q m k upperProfile denom
    ring
  have hq0 (z : ℝ) (hz : z ∈ Icc 0 L) : 0 ≤ q z := by
    have hu : 0 ≤ upperProfile L z := by unfold upperProfile; have := hz.1; positivity
    have hv : 0 ≤ upperProfile L (L - z) := by
      unfold upperProfile
      have := sub_nonneg.mpr hz.2
      positivity
    have hw := mul_le_mul_of_nonneg_left (exp_reward_le_upper hb hz) hK
    change K * E z ≤ K * (D * upperProfile L z) at hw
    rw [hq]
    have he : K * D ≤ A := by
      dsimp [A]
      apply mul_le_mul_of_nonneg_left _ hK
      linarith [div_nonneg hb.le ha.le]
    nlinarith [mul_le_mul_of_nonneg_right he hu, mul_nonneg hB hv]
  have hcont : Continuous (fun z => q z + E z) := by unfold q E; fun_prop
  let F := (Icc 0 L).indicator (fun z => ENNReal.ofReal (q z + E z))
  refine ⟨F, hcont.measurable.ennreal_ofReal.indicator measurableSet_Icc,
    fun z hz => indicator_of_notMem hz _, fun x hx => ⟨?_, ?_⟩⟩
  · have he (z : ℝ) : HasDerivAt E (b * E z) z := by
      unfold E
      convert ((((hasDerivAt_const z L).sub (hasDerivAt_id z)).const_mul (-b)).exp) using 1
      · rfl
      · simp only [zero_sub, neg_mul, mul_neg, mul_one, neg_neg, Pi.sub_apply, id_eq]
        exact mul_comm _ _
    have hq' (z : ℝ) : HasDerivAt q (dq z) z := by
      unfold q dq
      convert (((hasDerivAt_id z).const_mul m).add_const k).sub ((he z).const_mul K) using 1
      · rfl
      · ring
    have hdq' (z : ℝ) : HasDerivAt dq (ddq z) z := by
      unfold dq ddq
      convert (hasDerivAt_const z m).sub ((he z).const_mul (K * b)) using 1
      dsimp [K]
      field_simp [hb.ne']
      ring
    have hddq (z : ℝ) : q z - ddq z / a ^ 2 = q z + E z := by
      have hh (v y f : ℝ) (hv : v ≠ 0) : f - (-v ^ 2 * y) / v ^ 2 = f + y := by
        field_simp [hv]
        ring
      exact hh a (E z) (q z) ha.ne'
    have hRobin₀ : q 0 - dq 0 / a = 0 := by
      simpa only [q, dq, m, k, denom, B, mul_zero, zero_add] using
        robin_left a b L K A (E 0) ha.ne' hdenom.ne'
    have hRobinL : 0 ≤ q L + dq L / a := by
      have heq : q L + dq L / a = K * D := by
        simpa only [q, dq, m, k, denom, A, E, sub_self, mul_zero, Real.exp_zero, mul_one] using
          robin_right a b L K B D ha.ne' hdenom.ne'
      rw [heq]
      positivity
    have heq := avg_sub_deriv ha.ne' hx.1 hx.2 hq' hdq' (by unfold ddq E; fun_prop)
    simp_rw [hddq] at heq
    have hle : avg a L x (fun z => q z + E z) ≤ q x := by
      rw [heq, hRobin₀]
      nlinarith [mul_nonneg (Real.exp_nonneg (-a * (L - x))) hRobinL]
    change ENNReal.ofReal (E x) + (∫⁻ u, F (x + u) ∂Q) ≤ F x
    rw [lintegral_box_Q hL hcont (fun z hz => add_nonneg (hq0 z hz) (Real.exp_nonneg _))]
    refine add_le_add_right (ENNReal.ofReal_le_ofReal hle) _ |>.trans ?_
    simp only [F, indicator_of_mem hx]
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (hq0 x hx), add_comm]
  · have hu := exp_reward_le_upper hb hx
    change E x ≤ D * upperProfile L x at hu
    have hv : upperProfile L (L - x) ≤ 1 := by
      unfold upperProfile
      rw [div_le_iff₀ hdenom, one_mul]
      nlinarith [mul_nonneg ha.le hx.1]
    have hE : E 0 ≤ E x := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hb.le hx.1])
    simp only [F, indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    rw [hq]
    have h₁ := mul_le_mul_of_nonneg_left hv hB
    have h₂ := mul_le_mul_of_nonneg_left (hE.trans hu)
      (mul_nonneg hK hd)
    change B ≤ K * (1 - b / a) * _ at h₂
    nlinarith [mul_nonneg hK (Real.exp_nonneg (-b * (L - x)))]

end BGW.BranchingRandomWalk.CriticalProgenyMoments
