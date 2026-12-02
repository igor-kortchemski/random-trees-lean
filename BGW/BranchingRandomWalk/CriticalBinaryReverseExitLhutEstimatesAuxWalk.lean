/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxOccupation
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange

/-!
Private estimates for the positive critical walk and its next marked litter.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk.LhutOcc

open BGW.LocallyFinite

/-- On nonnegative starts, the positive-walk weight is the explicit linear renewal weight. -/
theorem positiveWalkWeight_eq {y : ℝ} (hy : 0 ≤ y) :
    criticalPositiveWalkWeight y = 1 + (1 + sharedShiftCriticalRate 2) * y / 2 := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have h := criticalHighBarrierStartWeight_eq hy
  unfold criticalHighBarrierStartWeight at h
  simp only [hy, ite_true] at h
  change criticalPositiveWalkWeight y * Real.exp (criticalBinaryTilt * y) =
    (1 + (1 + sharedShiftCriticalRate 2) * y / 2) *
      Real.exp (sharedShiftCriticalTilt 2 * y) at h
  exact (mul_right_cancel₀ (Real.exp_ne_zero _) h)

/-- The totalized positive-walk weight vanishes at strictly negative starts. -/
theorem positiveWalkWeight_nonpos {y : ℝ} (hy : y < 0) :
    criticalPositiveWalkWeight y = 0 := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  rw [show criticalPositiveWalkWeight y =
    (stoppedRenewal criticalBinaryStepLaw y).toReal from rfl]
  unfold stoppedRenewal
  have hsum (ξ : ℕ → ℝ) : ∑' j : ℕ,
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) then
        Set.indicator (Set.Ici (-y)) (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)
      else 0) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ)
    · have hnot : walkPositions 0 ξ j ∉ Set.Ici (-y) := by
        cases j with
        | zero => simp [walkPositions_zero, not_le_of_gt (neg_pos.mpr hy)]
        | succ j =>
            have hneg := (lt_firstNonnegative_iff (walkPositions 0 ξ) (j + 1)).mp hj
              (j + 1) (by omega) le_rfl
            exact not_le_of_gt (hneg.trans_le (by linarith))
      simp [hj, Set.indicator_of_notMem hnot]
    · simp [hj]
  simp_rw [hsum]
  simp

/-- The positive-walk weight is nonnegative at every start. -/
theorem positiveWalkWeight_nonneg (y : ℝ) : 0 ≤ criticalPositiveWalkWeight y := by
  by_cases hy : 0 ≤ y
  · rw [positiveWalkWeight_eq hy]
    have h : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
    positivity
  · rw [positiveWalkWeight_nonpos (not_le.mp hy)]

/-- The positive-walk weight is strictly positive at every nonnegative start. -/
theorem positiveWalkWeight_pos {y : ℝ} (hy : 0 ≤ y) :
    0 < criticalPositiveWalkWeight y := by
  rw [positiveWalkWeight_eq hy]
  have h : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  positivity

/-- The explicit nonnegative-start formula and negative-start fallback are jointly measurable. -/
theorem measurable_positiveWalkWeight : Measurable criticalPositiveWalkWeight := by
  have heq : criticalPositiveWalkWeight = fun y => if 0 ≤ y then
      1 + (1 + sharedShiftCriticalRate 2) * y / 2 else 0 := by
    funext y
    by_cases hy : 0 ≤ y
    · simp [hy, positiveWalkWeight_eq hy]
    · simp [hy, positiveWalkWeight_nonpos (not_le.mp hy)]
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const

/-- Every comparand is zero outside the strip. -/
theorem exists_strip_potential {b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ L ≥ 0, ∃ F : ℝ → ℝ≥0∞, Measurable F ∧
      (∀ x ∉ Icc 0 L, F x = 0) ∧ ∀ x ∈ Icc 0 L,
        ENNReal.ofReal (reward b L x) + (∫⁻ u, F (x + u) ∂Q) ≤ F x ∧
          F x ≤ ENNReal.ofReal (C * upperProfile L x) :=
  exists_occupation_bound hb hba

end BGW.BranchingRandomWalk.LhutOcc

namespace BGW.BranchingRandomWalk.LhutSibling

open BGW.LocallyFinite Preorder

local notation "ρ" => criticalBinaryTilt
local notation "R" => criticalPositiveWalkWeight

/-- The frozen sibling weight as a function of a litter and a selected direction. -/
def siblingWeight (p : Reproduction × ℕ) : ℝ≥0∞ :=
  let s := Finset.univ.filter (fun i : Fin p.1.1 => (i : ℕ) + 1 ≠ p.2)
  (∑ i ∈ s, ENNReal.ofReal (Real.exp (ρ * active p.1 i))) +
    ((∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (ρ * active p.1 i))) ^ (2 : ℕ)) ^ ρ

private theorem siblingWeight_restrict (r : Reproduction) (j : ℕ) :
    siblingWeight (restrictActive r, j) = siblingWeight (r, j) := by
  unfold siblingWeight
  simp only [active_restrictActive]
  with_unfolding_all rfl

private theorem measurable_siblingWeight : Measurable siblingWeight := by
  apply measurable_from_prod_countable_left
  intro j
  apply measurable_from_prod_countable_right
  intro n
  unfold siblingWeight
  dsimp only [Prod.fst, Prod.snd, active]
  let s := Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 ≠ j)
  have heval (i : Fin n) : Measurable (fun a : ℕ → ℝ => Real.exp (ρ * a i)) := by
    have hi : Measurable (fun a : ℕ → ℝ => a i) := measurable_pi_apply (i : ℕ)
    exact (measurable_const.mul hi).exp
  have h₁ : Measurable (fun a : ℕ → ℝ =>
      ∑ i ∈ s, ENNReal.ofReal (Real.exp (ρ * a (i : ℕ)))) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ENNReal.measurable_ofReal.comp (heval i)
  have h₂ : Measurable (fun a : ℕ → ℝ =>
      ∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (ρ * a (i : ℕ)))) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ENNReal.measurable_ofReal.comp
        (measurable_const.add (heval i))
  exact h₁.add (ENNReal.continuous_rpow_const.measurable.comp (h₂.pow_const 2))

private def cap (r : Reproduction) : ℝ := max 0 (max (r.2 0) (r.2 1))

private theorem measurable_cap : Measurable cap :=
  measurable_const.max (((measurable_pi_apply 0).comp measurable_snd).max
    ((measurable_pi_apply 1).comp measurable_snd))

private theorem cap_nonneg (r : Reproduction) : 0 ≤ cap r := le_max_left _ _

private theorem displacement_le_cap {r : Reproduction} {i : ℕ} (hi : i < 2) :
    r.2 i ≤ cap r := by
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem siblingWeight_le {r : Reproduction} (hr : r.1 = 2) (j : ℕ) :
    siblingWeight (r, j) ≤ ENNReal.ofReal (18 * Real.exp ((2 * ρ) * cap r)) := by
  have hρ : 0 < ρ := sharedShiftCriticalTilt_pos (d := 2) (by norm_num)
  have hρ₁ : ρ < 1 := sharedShiftCriticalTilt_lt_one (d := 2) (by norm_num)
  let u := Real.exp (ρ * cap r)
  have hu : 1 ≤ u := Real.one_le_exp (mul_nonneg hρ.le (cap_nonneg r))
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  let s := Finset.univ.filter (fun i : Fin r.1 => (i : ℕ) + 1 ≠ j)
  have hc : s.card ≤ 2 := by
    calc
      s.card ≤ Fintype.card (Fin r.1) := Finset.card_le_univ _
      _ = 2 := by simpa
  have hterm (i : Fin r.1) : Real.exp (ρ * active r i) ≤ u :=
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
      (displacement_le_cap (hr ▸ i.isLt)) hρ.le
  have hs₁ : (∑ i ∈ s, ENNReal.ofReal (Real.exp (ρ * active r i))) ≤
      ENNReal.ofReal (2 * u) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ _i ∈ s, u := Finset.sum_le_sum fun i _ => hterm i
      _ = s.card * u := by simp
      _ ≤ 2 * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hu₀
  have hs₂ : (∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (ρ * active r i))) ≤
      ENNReal.ofReal (4 * u) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ _i ∈ s, (2 * u) := Finset.sum_le_sum fun i _ => by linarith [hterm i]
      _ = s.card * (2 * u) := by simp
      _ ≤ 4 * u := by
        have hh := mul_le_mul_of_nonneg_right
          (show (s.card : ℝ) ≤ 2 by exact_mod_cast hc) (show 0 ≤ 2 * u by positivity)
        linarith
  let U := ENNReal.ofReal (4 * u)
  have hU : 1 ≤ U := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpow : (U ^ (2 : ℕ)) ^ ρ ≤ U ^ (2 : ℕ) := by
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le
      (show 1 ≤ U ^ (2 : ℕ) from one_le_pow₀ hU) hρ₁.le
  change _ + (_ ^ (2 : ℕ)) ^ ρ ≤ _
  calc
    _ ≤ ENNReal.ofReal (2 * u) + U ^ (2 : ℕ) :=
      add_le_add hs₁ ((ENNReal.rpow_le_rpow (pow_le_pow_left' hs₂ 2) hρ.le).trans hpow)
    _ = ENNReal.ofReal (2 * u + (4 * u) ^ 2) := by
      dsimp only [U]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show (2 * ρ) * cap r = ρ * cap r + ρ * cap r by ring, Real.exp_add]
      change 2 * u + (4 * u) ^ 2 ≤ 18 * (u * u)
      nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu)]

private def slope : ℝ := (1 + sharedShiftCriticalRate 2) / 2

private theorem slope_pos : 0 < slope := by
  have h := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  unfold slope
  positivity

private theorem ratio_le {y z H : ℝ} (hy : 0 ≤ y) (hH : 0 ≤ H) (hzH : z ≤ H) :
    binarySpinalPositiveRatio y z ≤ ENNReal.ofReal (1 + slope * H) := by
  unfold binarySpinalPositiveRatio
  apply ENNReal.ofReal_le_ofReal
  split_ifs with h
  · change R (y + z) / R y ≤ _
    rw [div_le_iff₀ (LhutOcc.positiveWalkWeight_pos hy),
      LhutOcc.positiveWalkWeight_eq h, LhutOcc.positiveWalkWeight_eq hy]
    have h₁ := mul_le_mul_of_nonneg_left hzH slope_pos.le
    have h₂ := mul_nonneg (mul_nonneg slope_pos.le hH) (mul_nonneg slope_pos.le hy)
    change (0 : ℝ) ≤ slope * H * (slope * y) at h₂
    unfold slope at *
    nlinarith only [h₁, h₂]
  · exact add_nonneg zero_le_one (mul_nonneg slope_pos.le hH)

private theorem count_two_ae :
    ∀ᵐ r ∂sharedShiftCriticalBinaryLaw, r.1 = 2 := by
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff measurable_fst.aemeasurable hs, sharedShiftCriticalBinaryLaw_map_fst,
    ae_dirac_iff hs]

private theorem finite_cap_weight {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (q * cap r)) ∂sharedShiftCriticalBinaryLaw) < ∞ := by
  have hi : exponentialIntensity sharedShiftCriticalBinaryLaw q < ∞ := by
    have hRate := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
    have hdomain : -sharedShiftCriticalRate 2 < q ∧ q < 1 := ⟨by linarith, hq₁⟩
    let _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
    let _ := isProbabilityMeasure_expMeasure (r := sharedShiftCriticalRate 2) hRate
    let _ := isProbabilityMeasure_expMeasure
      (r := sharedShiftCriticalRate (offspringMean (Measure.dirac (2 : ℕ)))) (by
        simpa [offspringMean] using hRate)
    have he := exponentialIntensity_sharedShiftLaw_exp (Measure.dirac (2 : ℕ))
      hRate hdomain
    rw [show exponentialIntensity sharedShiftCriticalBinaryLaw q =
        2 * ENNReal.ofReal (sharedShiftCriticalRate 2 /
          ((1 - q) * (sharedShiftCriticalRate 2 + q))) from by
      simpa [sharedShiftCriticalBinaryLaw, offspringMean] using he]
    exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  let F : Reproduction → ℝ≥0∞ := fun r =>
    1 + ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (q * active r i))
  refine lt_of_le_of_lt (lintegral_mono_ae (g := F) ?_) ?_
  · filter_upwards [count_two_ae] with r hr
    have hzero : (1 : ℝ≥0∞) ≤ F r := le_self_add
    have hcoord (i : Fin r.1) : ENNReal.ofReal (Real.exp (q * r.2 i)) ≤ F r := by
      exact (Finset.single_le_sum (f := fun j : Fin r.1 =>
        ENNReal.ofReal (Real.exp (q * active r j))) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans le_add_self
    rcases le_total (r.2 0) (r.2 1) with h | h
    · rw [cap, max_eq_right h]
      rcases le_total 0 (r.2 1) with h₁ | h₁
      · rw [max_eq_right h₁]
        exact hcoord ⟨1, by omega⟩
      · simpa only [max_eq_left h₁, mul_zero, Real.exp_zero, ENNReal.ofReal_one] using hzero
    · rw [cap, max_eq_left h]
      rcases le_total 0 (r.2 0) with h₀ | h₀
      · rw [max_eq_right h₀]
        exact hcoord ⟨0, by omega⟩
      · simpa only [max_eq_left h₀, mul_zero, Real.exp_zero, ENNReal.ofReal_one] using hzero
  · dsimp only [F]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have he : (∫⁻ r, ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (q * active r i))
        ∂sharedShiftCriticalBinaryLaw) = exponentialIntensity sharedShiftCriticalBinaryLaw q := by
      rw [exponentialIntensity, lintegral_intensity _ (by fun_prop)]
      rfl
    rw [he]
    exact ENNReal.add_lt_top.mpr ⟨by simp, hi⟩

private def rowRatio (y : ℝ) (p : BinarySpinalMarkedStep) : ℝ≥0∞ :=
  if 0 ≤ y then binarySpinalPositiveRatio y (binarySpinalMarkedIncrement p) else 1

private theorem measurable_rowRatio (y : ℝ) : Measurable (rowRatio y) := by
  unfold rowRatio
  split_ifs
  · exact measurable_binarySpinalPositiveRatio.comp
      (measurable_const.prodMk measurable_binarySpinalMarkedIncrement)
  · exact measurable_const

private theorem row_density (y : ℝ) :
    binarySpinalPositiveMarkedStepLaw y = binarySpinalMarkedStepLaw.withDensity (rowRatio y) := by
  unfold binarySpinalPositiveMarkedStepLaw
  split_ifs with hy
  · congr 1
    exact (funext fun p => ite_eq_left hy).symm
  · rw [show rowRatio y = 1 from funext fun p => ite_eq_right hy, withDensity_one]

private theorem measurable_siblingPower (δ : ℝ) :
    Measurable (fun p => siblingWeight p ^ δ) :=
  ENNReal.continuous_rpow_const.measurable.comp measurable_siblingWeight

private theorem row_moment : ∃ δ : ℝ, ∃ C : ℝ≥0∞, 0 < δ ∧ C < ∞ ∧
    ∀ y : ℝ, (∫⁻ p, siblingWeight p ^ δ ∂binarySpinalPositiveMarkedStepLaw y) ≤ C := by
  have hρ : 0 < ρ := sharedShiftCriticalTilt_pos (by norm_num)
  have hρ₁ : ρ < 1 := sharedShiftCriticalTilt_lt_one (by norm_num)
  let ε : ℝ := (1 - ρ) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let δ : ℝ := ε / (2 * ρ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let q : ℝ := ρ + 2 * ε
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by dsimp [q, ε]; linarith
  let D : ℝ := (1 + slope / ε) * (18 : ℝ) ^ δ
  have hD : 0 ≤ D := by dsimp [D]; positivity [slope_pos]
  let f : Reproduction → ℝ≥0∞ := fun r => ENNReal.ofReal (D * Real.exp (q * cap r))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_cap.const_mul q).exp.const_mul D)
  let C := 2 * ∫⁻ r, f r ∂sharedShiftCriticalBinaryLaw
  refine ⟨δ, C, hδ, ?_, ?_⟩
  · dsimp only [C]
    apply ENNReal.mul_lt_top (by norm_num)
    simp only [f, ENNReal.ofReal_mul hD]
    have hm : Measurable (fun r => ENNReal.ofReal (Real.exp (q * cap r))) :=
      ENNReal.measurable_ofReal.comp (measurable_cap.const_mul q).exp
    rw [lintegral_const_mul _ hm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_cap_weight hq hq₁)
  intro y
  rw [row_density, lintegral_withDensity_eq_lintegral_mul _ (measurable_rowRatio y)
    (measurable_siblingPower δ), binarySpinalMarkedStepLaw,
    lintegral_withDensity_eq_lintegral_mul _ measurable_binarySpinalMarkedStepWeight
      ((measurable_rowRatio y).mul (measurable_siblingPower δ)),
    lintegral_prod _ (measurable_binarySpinalMarkedStepWeight.mul
      ((measurable_rowRatio y).mul (measurable_siblingPower δ))).aemeasurable]
  change _ ≤ 2 * ∫⁻ r, f r ∂sharedShiftCriticalBinaryLaw
  rw [← lintegral_const_mul _ hf]
  apply lintegral_mono_ae
  filter_upwards [count_two_ae] with r hr
  have hpoint (j : ℕ) :
      binarySpinalMarkedStepWeight (r, j) * (rowRatio y (r, j) * siblingWeight (r, j) ^ δ) ≤
        if j ∈ Finset.Icc (1 : ℕ) 2 then f r else 0 := by
    by_cases hj : binarySpinalValidMarkedStep (r, j)
    · have hmem : j ∈ Finset.Icc (1 : ℕ) 2 := by
        simpa [binarySpinalValidMarkedStep, hr] using hj
      have hz := displacement_le_cap (r := r) (i := j - 1) (by
        change 1 ≤ j ∧ j ≤ r.1 at hj
        omega)
      have ha : rowRatio y (r, j) ≤ ENNReal.ofReal (1 + slope * cap r) := by
        unfold rowRatio
        split_ifs with hy
        · exact ratio_le hy (cap_nonneg r) hz
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
            (mul_nonneg slope_pos.le (cap_nonneg r)))
      have hpoly : 1 + slope * cap r ≤ (1 + slope / ε) * Real.exp (ε * cap r) := by
        have he := Real.add_one_le_exp (ε * cap r)
        have hcap := mul_nonneg hε.le (cap_nonneg r)
        have hh := mul_le_mul_of_nonneg_left he
          (show 0 ≤ 1 + slope / ε by positivity [slope_pos])
        have hid : (slope / ε) * ε = slope := div_mul_cancel₀ _ hε.ne'
        have heq : (slope / ε) * (ε * cap r) = slope * cap r := by
          rw [← mul_assoc, hid]
        calc
          1 + slope * cap r ≤ (1 + slope / ε) * (ε * cap r + 1) := by
            rw [mul_add, add_mul, one_mul, heq]
            linarith [div_nonneg slope_pos.le hε.le]
          _ ≤ _ := hh
      have hb : siblingWeight (r, j) ^ δ ≤
          ENNReal.ofReal ((18 : ℝ) ^ δ * Real.exp (ε * cap r)) := by
        refine (ENNReal.rpow_le_rpow (siblingWeight_le hr j) hδ.le).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ.le,
          Real.mul_rpow (by norm_num) (Real.exp_nonneg _), ← Real.exp_mul]
        congr 3
        change 2 * ρ * cap r * (ε / (2 * ρ)) = ε * cap r
        field_simp
      have hw : binarySpinalMarkedStepWeight (r, j) ≤
          ENNReal.ofReal (Real.exp (ρ * cap r)) := by
        rw [binarySpinalMarkedStepWeight, ite_eq_left hj]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hz hρ.le))
      rw [ite_eq_left hmem]
      calc
        _ ≤ ENNReal.ofReal (Real.exp (ρ * cap r)) *
            (ENNReal.ofReal ((1 + slope / ε) * Real.exp (ε * cap r)) *
              ENNReal.ofReal ((18 : ℝ) ^ δ * Real.exp (ε * cap r))) := by
          gcongr
          exact ha.trans (ENNReal.ofReal_le_ofReal hpoly)
        _ = f r := by
          rw [← ENNReal.ofReal_mul (by positivity [slope_pos]),
            ← ENNReal.ofReal_mul (by positivity)]
          unfold f D q
          congr 1
          rw [show (ρ + 2 * ε) * cap r = ρ * cap r + ε * cap r + ε * cap r by ring,
            Real.exp_add, Real.exp_add]
          ring
    · have hmem : j ∉ Finset.Icc (1 : ℕ) 2 := by
        simpa [binarySpinalValidMarkedStep, hr] using hj
      simp [binarySpinalMarkedStepWeight, hj, hmem]
  rw [lintegral_count]
  refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
  rw [tsum_eq_sum (s := Finset.Icc (1 : ℕ) 2) (fun j hj => ite_eq_right hj)]
  have hsum : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hsum]
  norm_num [two_mul]

private abbrev History (k : ℕ) := (Fin k → ℝ) × (Fin k → Reproduction × ℕ)

private def truncate {k : ℕ} (v : History (k + 1)) : History k :=
  (fun i => v.1 i.castSucc, fun i => v.2 i.castSucc)

private theorem measurable_truncate (k : ℕ) : Measurable (truncate (k := k)) :=
  (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd)

private theorem sequence_moment {δ : ℝ} {C : ℝ≥0∞}
    (hrow : ∀ y : ℝ, (∫⁻ p, siblingWeight p ^ δ ∂binarySpinalPositiveMarkedStepLaw y) ≤ C)
    (x : ℝ) (k : ℕ) (A : Set (History k)) (hA : MeasurableSet A) :
    (∫⁻ ξ in markedPrefix_sequenceJoint k ⁻¹' A,
      siblingWeight (ξ k) ^ δ ∂binarySpinalPositiveSequenceLaw x) ≤
      C * binarySpinalPositiveSequenceLaw x (markedPrefix_sequenceJoint k ⁻¹' A) := by
  let _ := binarySpinalPositiveMarkedStepLaw_probability x
  let _ : ∀ n, IsMarkovKernel (binarySpinalPositiveHistoryKernel x n) :=
    binarySpinalPositiveHistoryIsMarkov x
  let μ := binarySpinalPositiveSequenceLaw x
  let _ : IsProbabilityMeasure μ := binarySpinalPositiveSequenceLaw_probability x
  cases k with
  | zero =>
    let h : History 0 := (Fin.elim0, Fin.elim0)
    have hh : markedPrefix_sequenceJoint 0 = fun _ => h := by
      funext ξ
      exact Subsingleton.elim _ _
    have hm : μ.map (fun ξ => ξ 0) = binarySpinalPositiveMarkedStepLaw x := by
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => BinarySpinalMarkedStep)
      have h₁ : (fun ξ : ℕ → BinarySpinalMarkedStep => ξ 0) = e ∘ frestrictLe 0 := rfl
      have h₂ := Measure.map_map (μ := μ) e.measurable (measurable_frestrictLe 0)
      rw [h₁, ← h₂]
      have h₃ : μ.map (frestrictLe 0) = (binarySpinalPositiveMarkedStepLaw x).map e.symm :=
        binarySpinal_traj_prefix_zero _ _
      rw [h₃, Measure.map_map e.measurable e.symm.measurable]
      have hid : (e : _ → BinarySpinalMarkedStep) ∘ e.symm = id :=
        funext e.apply_symm_apply
      rw [hid, Measure.map_id]
    by_cases ha : h ∈ A
    · have he : markedPrefix_sequenceJoint 0 ⁻¹' A = Set.univ := by ext ξ; simp [hh, ha]
      rw [he, Measure.restrict_univ, measure_univ, mul_one,
        ← lintegral_map (measurable_siblingPower δ) (measurable_pi_apply 0), hm]
      exact hrow x
    · have he : markedPrefix_sequenceJoint 0 ⁻¹' A = ∅ := by ext ξ; simp [hh, ha]
      simp [he]
  | succ k =>
    let embed : Fin (k + 1) → Finset.Iic k := fun i =>
      ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
    let H : (Finset.Iic k → BinarySpinalMarkedStep) → History (k + 1) := fun h =>
      ((fun i => binarySpinalMarkedIncrement (h (embed i))),
        (fun i => (restrictActive (h (embed i)).1, (h (embed i)).2)))
    have hH : Measurable H := by
      apply Measurable.prodMk
      · exact Measurable.of_eval fun i => measurable_binarySpinalMarkedIncrement.comp
          (measurable_pi_apply _)
      · exact Measurable.of_eval fun i =>
          ((measurable_restrictActive.comp measurable_fst).prodMk measurable_snd).comp
            (measurable_pi_apply _)
    let B := H ⁻¹' A
    have hB : MeasurableSet B := hA.preimage hH
    let F : (ℕ → BinarySpinalMarkedStep) → (Finset.Iic k → BinarySpinalMarkedStep) × BinarySpinalMarkedStep :=
      fun ξ => (frestrictLe k ξ, ξ (k + 1))
    have hF : Measurable F := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    let μ₀ := μ.map (frestrictLe k)
    let _ : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe k).aemeasurable).mpr
        inferInstance
    have hmap : μ.map F = μ₀ ⊗ₘ binarySpinalPositiveHistoryKernel x k := by
      exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    have he : markedPrefix_sequenceJoint (k + 1) ⁻¹' A = F ⁻¹' (B ×ˢ Set.univ) := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, F]
      rfl
    have hE : MeasurableSet (B ×ˢ (Set.univ : Set BinarySpinalMarkedStep)) :=
      hB.prod MeasurableSet.univ
    have hmeasure : μ (markedPrefix_sequenceJoint (k + 1) ⁻¹' A) = μ₀ B := by
      change μ ((frestrictLe k) ⁻¹' B) = _
      exact (Measure.map_apply (measurable_frestrictLe k) hB).symm
    have hG : Measurable (fun z : (Finset.Iic k → BinarySpinalMarkedStep) × BinarySpinalMarkedStep =>
        siblingWeight z.2 ^ δ) := (measurable_siblingPower δ).comp measurable_snd
    rw [hmeasure, he, ← setLIntegral_map hE hG hF, hmap,
      Measure.setLIntegral_compProd hG hB MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _ in B, C ∂μ₀ := by
        apply lintegral_mono
        intro h
        change (∫⁻ p in Set.univ, siblingWeight p ^ δ
          ∂binarySpinalPositiveMarkedStepLaw (binarySpinalMarkedHistoryPosition x h)) ≤ C
        rw [Measure.restrict_univ]
        exact hrow (binarySpinalMarkedHistoryPosition x h)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

private theorem history_eq_raw (x : ℝ) (n : ℕ)
    (H : CriticalMarkedField → History n)
    (hH : H = fun m =>
      ((fun i : Fin n => criticalMarkedIncrements x m i), (fun i : Fin n =>
        (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) :
    markedPrefix x n = H := by
  have hs := markedPrefix_addr_eq criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  funext m
  rw [hH]
  simp only [markedPrefix, markedPrefix_markedIncrements, markedPrefix_markedPosition,
    hs, criticalMarkedIncrements, criticalMarkedPosition]

private theorem map_history_sequence {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (H : CriticalMarkedField → History n)
    (hH : H = fun m =>
      ((fun i : Fin n => criticalMarkedIncrements x m i), (fun i : Fin n =>
         (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) :
    (criticalPositiveMarkedFieldLaw x).map H =
      (binarySpinalPositiveSequenceLaw x).map (markedPrefix_sequenceJoint n) := by
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  let _ := binarySpinalPositiveSequenceLaw_probability x
  let _ := binarySpinalPositiveAssembledLaw_probability x
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hs := markedPrefix_addr_eq criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hobs := binarySpinal_positive_observation_of_selection hx _ criticalSpineAddress ha
    (criticalPositiveMarkedFieldLaw_generation_spine_selection hx) rfl rfl
  have hQR : ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, markedPrefix_isMarkedRay m := by
    filter_upwards [ae_criticalPositiveMarkedRay hx] with m hm
    simpa only [markedPrefix_isMarkedRay, hs, criticalIsMarkedRay] using hm.1
  have hPR : ∀ᵐ m ∂binarySpinalPositiveAssembledLaw x, markedPrefix_isMarkedRay m := by
    filter_upwards [ae_binarySpinalPositiveAssembledLaw_ray hx] with m hm
    simpa only [markedPrefix_isMarkedRay, hs, ha] using hm.1
  have hprefix := markedPrefix_map_prefix_of_observation (x := x) hobs hQR hPR n
  rw [← history_eq_raw x n H hH, hprefix]
  have hJ : markedPrefix x n ∘ binarySpinalAssemble =
      markedPrefix_sequenceJoint n ∘ Prod.fst := by
    funext z
    apply Prod.ext
    · funext i
      change markedPrefix_markedIncrements x (binarySpinalAssemble z) i.1 = binarySpinalMarkedIncrement (z.1 i.1)
      unfold markedPrefix_markedIncrements markedPrefix_markedPosition
      simp only [hs, ha]
      change position x (binarySpinalField z.1 z.2)
        (binarySpinalSpineAddress (fun k => (z.1 k).2) (i.1 + 1)) -
        position x (binarySpinalField z.1 z.2)
          (binarySpinalSpineAddress (fun k => (z.1 k).2) i.1) = _
      rw [binarySpinal_position_spine, binarySpinal_position_spine, walkPositions_succ]
      ring
    · funext i
      simp [Function.comp_apply, markedPrefix, markedPrefix_sequenceJoint, binarySpinalAssemble,
        binarySpinalField, hs, ha, binarySpinal_length_spineAddress]
  unfold binarySpinalPositiveAssembledLaw
  rw [Measure.map_map (measurable_markedPrefix x n) measurable_binarySpinalAssemble,
    hJ, ← Measure.map_map (markedPrefix_measurable_sequenceJoint n) measurable_fst,
    measurePreserving_fst.map_eq]

/-- A bound for the next litter, integrated against any measurable event in the marked past. -/
theorem conditional_moment
    (H : (x : ℝ) → (k : ℕ) → CriticalMarkedField →
      (Fin k → ℝ) × (Fin k → Reproduction × ℕ))
    (hH : ∀ x n, H x n = fun m =>
      ((fun i : Fin n => criticalMarkedIncrements x m i), (fun i : Fin n =>
        (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1))))
    (W : CriticalMarkedField → ℕ → ℝ≥0∞)
    (hW : ∀ m k, W m k = siblingWeight (m.1 (criticalSpineAddress m.2 k), m.2 k)) :
    ∃ δ : ℝ, ∃ C : ℝ≥0∞, 0 < δ ∧ C < ∞ ∧
      ∀ {x : ℝ}, 0 ≤ x → ∀ k : ℕ,
        ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)), MeasurableSet A →
          (∫⁻ m in H x k ⁻¹' A, W m k ^ δ ∂criticalPositiveMarkedFieldLaw x) ≤
            C * criticalPositiveMarkedFieldLaw x (H x k ⁻¹' A) := by
  obtain ⟨δ, C, hδ, hC, hrow⟩ := row_moment
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro x hx k A hA
  let Q := criticalPositiveMarkedFieldLaw x
  let B := truncate (k := k) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_truncate k)
  let g : History (k + 1) → ℝ≥0∞ := fun v => siblingWeight (v.2 (Fin.last k)) ^ δ
  have hg : Measurable g := (measurable_siblingPower δ).comp
    ((measurable_pi_apply _).comp measurable_snd)
  have hm : Measurable (H x (k + 1)) := by
    rw [← history_eq_raw x (k + 1) _ (hH x (k + 1))]
    exact measurable_markedPrefix x (k + 1)
  have hset : H x k ⁻¹' A = H x (k + 1) ⁻¹' B := by
    rw [hH x k, hH x (k + 1)]
    rfl
  have he : (fun m => W m k ^ δ) = g ∘ H x (k + 1) := by
    funext m
    rw [hW, hH x (k + 1)]
    change siblingWeight (m.1 (criticalSpineAddress m.2 k), m.2 k) ^ δ =
      siblingWeight (restrictActive (m.1 (criticalSpineAddress m.2 k)), m.2 k) ^ δ
    rw [siblingWeight_restrict]
  rw [hset, he]
  have hInt := setLIntegral_map (μ := Q) hB hg hm
  change (∫⁻ m in H x (k + 1) ⁻¹' B, g (H x (k + 1) m) ∂Q) ≤ _
  rw [← hInt, ← Measure.map_apply hm hB, map_history_sequence hx _ _ (hH x (k + 1)),
    setLIntegral_map hB hg (markedPrefix_measurable_sequenceJoint (k + 1)),
    Measure.map_apply (markedPrefix_measurable_sequenceJoint (k + 1)) hB]
  have hset' : markedPrefix_sequenceJoint (k + 1) ⁻¹' B = markedPrefix_sequenceJoint k ⁻¹' A := rfl
  rw [hset']
  have hf : (fun ξ => g (markedPrefix_sequenceJoint (k + 1) ξ)) =
      fun ξ => siblingWeight (ξ k) ^ δ := by
    funext ξ
    change siblingWeight (restrictActive (ξ k).1, (ξ k).2) ^ δ = _
    rw [siblingWeight_restrict]
  rw [hf]
  exact sequence_moment hrow x k A hA

end BGW.BranchingRandomWalk.LhutSibling
