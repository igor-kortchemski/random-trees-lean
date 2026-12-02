/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.LaplaceReverseExitCoordinates
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform

/-!
The finite Lyapunov potential for the Laplace strip reward.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Classical Topology
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
namespace BGW.BranchingRandomWalk

/-- A finite measurable strip potential dominates the exponential reward. Private to the
occupation proof. Twin: `LhutOcc.exists_strip_potential`; the law-free reward and M_A's
`CriticalDaryProgenyEstimatesAux.upperProfile` are reused. -/
private theorem exists_laplaceStripPotential {a b : ℝ} (ha : 0 < a)
    (hba : 0 < b) (hba_le : b ≤ a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∃ C : ℝ, 0 < C ∧ ∀ L ≥ 0, ∃ F : ℝ → ℝ≥0∞, Measurable F ∧
      (∀ x ∉ Set.Icc 0 L, F x = 0) ∧ ∀ x ∈ Set.Icc 0 L,
        ENNReal.ofReal (LhutOcc.reward b L x) +
          (∫⁻ u, F (x + u) ∂laplaceLaw a) ≤ F x ∧
        F x ≤ ENNReal.ofReal (C * upperProfile a L x) := by
  have hb : 0 < b := hba
  have hd : 0 ≤ 1 - b / a := by rw [sub_nonneg, div_le_iff₀ ha, one_mul]; exact hba_le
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
      A * upperProfile a L z + B * upperProfile a L (L - z) - K * E z := by
    unfold q m k upperProfile denom
    ring
  have hq0 (z : ℝ) (hz : z ∈ Icc 0 L) : 0 ≤ q z := by
    have hu : 0 ≤ upperProfile a L z := by unfold upperProfile; have := hz.1; positivity
    have hv : 0 ≤ upperProfile a L (L - z) := by
      unfold upperProfile
      have := sub_nonneg.mpr hz.2
      positivity
    have hw := mul_le_mul_of_nonneg_left (exp_reward_le_upper ha hb hz) hK
    change K * E z ≤ K * (D * upperProfile a L z) at hw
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
    have heq := laplaceAvg_sub_deriv ha.ne' hx.1 hx.2 hq' hdq' (by unfold ddq E; fun_prop)
    simp_rw [hddq] at heq
    have hle : laplaceAvg a L x (fun z => q z + E z) ≤ q x := by
      rw [heq, hRobin₀]
      nlinarith [mul_nonneg (Real.exp_nonneg (-a * (L - x))) hRobinL]
    change ENNReal.ofReal (E x) + (∫⁻ u, F (x + u) ∂laplaceLaw a) ≤ F x
    rw [lintegral_box_laplace ha hL hcont
      (fun z hz => add_nonneg (hq0 z hz) (Real.exp_nonneg _))]
    refine add_le_add_right (ENNReal.ofReal_le_ofReal hle) _ |>.trans ?_
    simp only [F, indicator_of_mem hx]
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (hq0 x hx), add_comm]
  · have hu := exp_reward_le_upper ha hb hx
    change E x ≤ D * upperProfile a L x at hu
    have hv : upperProfile a L (L - x) ≤ 1 := by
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


end BGW.BranchingRandomWalk
