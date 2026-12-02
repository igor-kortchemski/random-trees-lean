/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Private comparison potentials for the critical-binary killed strip.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical Interval Topology

namespace BGW.BranchingRandomWalk.LhutOcc

open BGW.LocallyFinite

/-- The critical exponential tilt. -/
abbrev ρ := sharedShiftCriticalTilt 2
/-- The bilateral Laplace rate of the critical step. -/
abbrev a := (1 + sharedShiftCriticalRate 2) / 2
/-- The critical tilted step law. -/
abbrev Q := criticalBinaryStepLaw

private theorem rate_eq : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
  norm_num [sharedShiftCriticalRate]

private theorem rho_pos : 0 < ρ := sharedShiftCriticalTilt_pos (by norm_num)
private theorem rho_lt_half : ρ < 1 / 2 := by
  rw [show ρ = (1 - sharedShiftCriticalRate 2) / 2 from sharedShiftCriticalTilt_eq _]
  linarith [sharedShiftCriticalRate_pos (d := 2) (by norm_num)]

private theorem a_eq : a = 1 - ρ := by
  rw [show ρ = (1 - sharedShiftCriticalRate 2) / 2 from sharedShiftCriticalTilt_eq _]
  change (1 + sharedShiftCriticalRate 2) / 2 = _
  ring

private theorem a_pos : 0 < a := by rw [a_eq]; linarith [rho_lt_half]

private theorem Q_eq_density :
    Q = volume.withDensity (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|))) := by
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by rw [hm]; norm_num
  have h := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ)) hmean
  simp only [hm] at h
  change Q = _ at h
  rw [h]
  congr 1
  funext u
  congr 1
  have hc : sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal / (1 + sharedShiftCriticalRate 2) =
      a / 2 := by
    have hp : 0 < 1 + sharedShiftCriticalRate 2 := by
      linarith [sharedShiftCriticalRate_pos (d := 2) (by norm_num)]
    change _ = (1 + sharedShiftCriticalRate 2) / 2 / 2
    field_simp [hp.ne']
    rw [rate_eq]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hc]
  congr 2
  change -(1 + sharedShiftCriticalRate 2) * |u| / 2 =
    -((1 + sharedShiftCriticalRate 2) / 2) * |u|
  ring

private def avg (a L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ z in 0..L, (a / 2 * Real.exp (-a * |z - x|)) * f z

private theorem avg_sub_deriv
    {a L x : ℝ} (ha : a ≠ 0) (hx : 0 ≤ x) (hxL : x ≤ L)
    {f g h : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (g z) z)
    (hg : ∀ z, HasDerivAt g (h z) z) (hh : Continuous h) :
    avg a L x (fun z => f z - h z / a ^ 2) =
      f x - Real.exp (-a * x) * (f 0 - g 0 / a) / 2 -
        Real.exp (-a * (L - x)) * (f L + g L / a) / 2 := by
  have hf' : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hleft : ∀ z, HasDerivAt
      (fun z => Real.exp (a * (z - x)) * (f z - g z / a) / 2)
      (a / 2 * Real.exp (a * (z - x)) * (f z - h z / a ^ 2)) z := by
    intro z
    have he := (((hasDerivAt_id z).sub_const x).const_mul a).exp
    convert (he.mul ((hf z).sub ((hg z).div_const a))).div_const 2 using 1
    · rfl
    · simp only [id_eq, Pi.sub_apply]
      field_simp [ha]
      ring
  have hright : ∀ z, HasDerivAt
      (fun z => -Real.exp (-a * (z - x)) * (f z + g z / a) / 2)
      (a / 2 * Real.exp (-a * (z - x)) * (f z - h z / a ^ 2)) z := by
    intro z
    have he := (((hasDerivAt_id z).sub_const x).const_mul (-a)).exp.neg
    convert (he.mul ((hf z).add ((hg z).div_const a))).div_const 2 using 1
    · rfl
    · simp only [id_eq, Pi.add_apply, Pi.neg_apply]
      field_simp [ha]
      ring
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun z _ => hleft z) (by apply Continuous.intervalIntegrable; fun_prop)
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := L)
    (fun z _ => hright z) (by apply Continuous.intervalIntegrable; fun_prop)
  unfold avg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := x) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_congr (g := fun z =>
    a / 2 * Real.exp (a * (z - x)) * (f z - h z / a ^ 2)) (fun z hz => by
      rw [Set.uIcc_of_le hx] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), neg_mul, mul_neg, neg_neg])]
  rw [intervalIntegral.integral_congr (a := x) (b := L) (g := fun z =>
    a / 2 * Real.exp (-a * (z - x)) * (f z - h z / a ^ 2)) (fun z hz => by
      rw [Set.uIcc_of_le hxL] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)])]
  rw [hl, hr]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, neg_mul, zero_sub, mul_neg]
  ring

private theorem lintegral_box_Q {L x : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ z ∈ Icc 0 L, 0 ≤ f z) :
    (∫⁻ u, (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u) ∂Q) =
      ENNReal.ofReal (avg a L x f) := by
  have hm : Measurable (fun u : ℝ =>
      (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u)) :=
    (hf.measurable.ennreal_ofReal.indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  rw [Q_eq_density, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  have he : (fun u : ℝ => x + u ∈ Icc 0 L) = fun u => u ∈ Icc (-x) (L - x) := by
    funext u
    simp only [mem_Icc]
    exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hfun : (fun u : ℝ =>
      ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
        (Icc 0 L).indicator (fun z => ENNReal.ofReal (f z)) (x + u)) =
      (Icc (-x) (L - x)).indicator
        (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|) * f (x + u))) := by
    funext u
    have hiff : x + u ∈ Icc 0 L ↔ u ∈ Icc (-x) (L - x) := Iff.of_eq (congrFun he u)
    by_cases hu : x + u ∈ Icc 0 L
    · rw [indicator_of_mem hu, indicator_of_mem (hiff.mp hu)]
      have := a_pos
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ a / 2 * Real.exp (-a * |u|))]
    · rw [indicator_of_notMem hu, indicator_of_notMem (mt hiff.mpr hu), mul_zero]
  simp only [Pi.mul_apply]
  rw [hfun, lintegral_indicator measurableSet_Icc]
  have hle : -x ≤ L - x := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hshift := intervalIntegral.integral_comp_add_right
      (a := -x) (b := L - x) (fun z => a / 2 * Real.exp (-a * |z - x|) * f z) x
    simpa [avg, add_comm x, sub_add_cancel] using hshift
  · exact (by fun_prop : Continuous (fun u : ℝ =>
      a / 2 * Real.exp (-a * |u|) * f (x + u))).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hfu : 0 ≤ f (x + u) := hf0 _ (by simpa only [congrFun he u] using hu)
    have := a_pos
    exact mul_nonneg (by positivity) hfu


/-- The affine upper-strip profile used to dominate the potential. -/
def upperProfile (L x : ℝ) : ℝ := (1 + a * x) / (2 + a * L)

/-- The reverse exponential reward on the killed strip. -/
def reward (b L x : ℝ) : ℝ := Real.exp (-b * (L - x))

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

/-- A finite measurable occupation potential dominates the strip reward and is uniformly bounded. -/
theorem exists_occupation_bound {b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ L ≥ 0, ∃ F : ℝ → ℝ≥0∞, Measurable F ∧
      (∀ x ∉ Icc 0 L, F x = 0) ∧ ∀ x ∈ Icc 0 L,
        ENNReal.ofReal (reward b L x) + (∫⁻ u, F (x + u) ∂Q) ≤ F x ∧
          F x ≤ ENNReal.ofReal (C * upperProfile L x) := by
  have ha := a_pos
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


end BGW.BranchingRandomWalk.LhutOcc
