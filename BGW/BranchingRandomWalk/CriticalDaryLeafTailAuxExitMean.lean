/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module


public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitInverseLaw
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxExitWeight
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxLowerExit

/-!
# Mean of the exit weight and hitting at the AHZ barrier

The exit weight `W_L` is the integral of `e^{ρ z}` against the overshoot measure of the first
strict upper exits. Its mean satisfies `L e^{ρ L} E_x W_L → S(x) / C_R`, with
`S = criticalDaryHighBarrierStartWeight d hd` and `C_R = criticalDaryHighBarrierCR d = 1 - ρ`:
  the upper bound is
the first-moment supersolution of the exit weight; the lower bound tests the high-barrier
Laplace limit of the inverse-spine law with `s e^{ρ z} χ_n(z)` and lets `s → 0`, `n → ∞`
([AidekonHuZindy2013], proof of Theorem 2(i), at finite `L`). At the
AHZ barrier `L_{n,A}` the hitting probability and the mean of `W_L` have the normalizations
`n (log n)² P(H_L > 0) → ρ e^A S(x) Λ(0)` and `n (log n)² E W_L → ρ e^A S(x) / C_R`; the second
moment of `W_L` is bounded by a constant times `P(H_L > 0)`.
-/

-- Proof-only import: used only to unfold the ENNReal joint carrier and
-- hitting-probability definition in the two private interface lemmas below.

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalDaryLeafTailAux

/-! ## Constants and the overshoot form -/

/-- The critical `d`-ary value `C_R = (1 + λ_c) / 2` equals `1 - ρ`. -/
private theorem daryLeafTail_criticalDaryHighBarrierCR_eq (d : ℕ) (_hd : 2 ≤ d) :
  criticalDaryHighBarrierCR d = 1 - sharedShiftCriticalTilt d := by
  rw [criticalDaryHighBarrierCR, sharedShiftCriticalTilt_eq]
  ring

private theorem daryLeafTail_criticalDaryHighBarrierCR_pos (d : ℕ) (hd : 2 ≤ d) : 0 <
  criticalDaryHighBarrierCR d := by
  rw [criticalDaryHighBarrierCR]
  linarith [sharedShiftCriticalRate_pos ((by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))]

private theorem daryLeafTail_one_sub_tilt_pos (d : ℕ) (hd : 2 ≤ d) : 0 < 1 - sharedShiftCriticalTilt
  d := by
  rw [← daryLeafTail_criticalDaryHighBarrierCR_eq d hd]
  exact daryLeafTail_criticalDaryHighBarrierCR_pos d hd

private theorem daryLeafTail_startWeight_pos (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 < criticalDaryHighBarrierStartWeight d hd x := by
  rw [criticalDaryHighBarrierStartWeight_eq d hd hx]
  apply mul_pos
  · have hCR : 0 < criticalDaryHighBarrierCR d := by
      have ha := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
      have ht := sharedShiftCriticalTilt_eq d
      unfold criticalDaryHighBarrierCR
      nlinarith
    nlinarith [mul_nonneg hCR.le hx]
  · exact Real.exp_pos _

/-- The exit weight is the integral of `e^{ρ z}` against the overshoot measure. -/
private theorem criticalDaryExitWeight_eq_lintegral_overshoot (d : ℕ) (_hd : 2 ≤ d) (L x : ℝ) (ω
  : ReproductionField) :
    criticalDaryExitWeight d L x ω = ∫⁻ z, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * z))
      ∂highBarrierOvershootMeasure L x ω := by
  classical
  simp only [highBarrierOvershootMeasure, lintegral_sum_measure, lintegral_finsetSum_measure,
    lintegral_dirac]
  rw [tsum_sum_filter_generation_eq_tsum_present]
  unfold criticalDaryExitWeight
  refine tsum_congr fun u => ?_
  by_cases h : ω ∈ upperExitEvent L x u
  · have h' : Present (tree ω) u ∧ ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω u) := h
    rw [criticalDaryExitConfig, ite_eq_left h, ite_eq_left h']
  · have h' : ¬(Present (tree ω) u ∧ ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω u)) := h
    rw [criticalDaryExitConfig, ite_eq_right h, ite_eq_right h', ENNReal.ofReal_zero]

/-! ## The AHZ barrier normalization -/

/-- A limit of `L e^{ρ L} F(L)` transfers to the AHZ barrier with the factor `ρ e^A`. -/
private theorem daryLeafTail_tendsto_ahz_of_tendsto (d : ℕ) (hd : 2 ≤ d) {F : ℝ → ℝ} {c : ℝ}
    (hF : Tendsto (fun L => (L * Real.exp (sharedShiftCriticalTilt d * L)) * F L) atTop (𝓝 c))
    (A : ℝ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * F (criticalDaryAhzBarrier d n A)) atTop
      (𝓝 (sharedShiftCriticalTilt d * Real.exp A * c)) := by
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hcomp := hF.comp (tendsto_criticalDaryAhzBarrier d hd A)
  have hr := (tendsto_log_div_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd A).const_mul
    (sharedShiftCriticalTilt d * Real.exp A)
  rw [mul_one] at hr
  refine (hr.mul hcomp).congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd A).eventually_gt_atTop 0]
      with n hn hpos
  have hL : criticalDaryAhzBarrier d n A ≠ 0 := by
    intro h
    rw [h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  simp only [Function.comp_apply]
  rw [exp_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd hn A, Real.exp_neg]
  have hA := Real.exp_pos A
  field_simp

/-- The field-law form of I3's hitting probability. -/
private theorem daryLeafTail_hittingProbability_eq (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
    criticalDaryHighBarrierHittingProbability d hd L x =
      (fieldLaw (sharedShiftCriticalDaryLaw d hd) (highBarrierHitEvent L x)).toReal := by
  rfl

/-- Hitting at the AHZ barrier: `n (log n)² P(H(L_{n,A}) > 0) → ρ e^A S(x) Λ(0)`. -/
private theorem tendsto_normalized_hitting_criticalDaryAhzBarrier (d : ℕ) (hd : 2 ≤ d) {x : ℝ}
  (hx : 0 ≤ x) (A : ℝ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
        {ω | absorbedAtLevel (criticalDaryAhzBarrier d n A) x ω ≠ 0}) atTop
      (𝓝 (sharedShiftCriticalTilt d * Real.exp A * criticalDaryHighBarrierStartWeight d hd x *
        criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ))) := by
  have h := daryLeafTail_tendsto_ahz_of_tendsto d hd
    (tendsto_criticalDaryHighBarrierHittingProbability d hd hx) A
  rw [← mul_assoc] at h
  simpa only [daryLeafTail_hittingProbability_eq, highBarrierHitEvent, measureReal_def]
    using h

/-! ## Upper bound for the mean -/

private theorem daryLeafTail_tendsto_div_affine (d : ℕ) (_hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => L / (2 + a * L)) atTop (𝓝 (1 / a)) := by
  have h : Tendsto (fun L : ℝ => (2 / L + a)⁻¹) atTop (𝓝 (1 / a)) := by
    have h0 : Tendsto (fun L : ℝ => 2 / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h1 := (h0.add_const a).inv₀ (by rw [zero_add]; exact ha.ne')
    rwa [zero_add, ← one_div] at h1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  field_simp

private theorem daryLeafTail_startWeight_div_CR (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    criticalDaryHighBarrierStartWeight d hd x / criticalDaryHighBarrierCR d =
      Real.exp (sharedShiftCriticalTilt d * x) * (1 + (1 - sharedShiftCriticalTilt d) * x) *
        (1 / (1 - sharedShiftCriticalTilt d)) := by
  rw [criticalDaryHighBarrierStartWeight_eq d hd hx,
    daryLeafTail_criticalDaryHighBarrierCR_eq d hd]
  have h : (1 + sharedShiftCriticalRate d) / 2 = 1 - sharedShiftCriticalTilt d := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  rw [← h]
  ring


private theorem daryLeafTail_eventually_mul_lintegral_criticalDaryExitWeight_lt (d : ℕ) (hd : 2 ≤ d)
  {x : ℝ} (hx : 0 ≤ x) {b : ℝ}
    (hb : criticalDaryHighBarrierStartWeight d hd x / criticalDaryHighBarrierCR d < b) :
    ∀ᶠ L : ℝ in atTop, (L * Real.exp (sharedShiftCriticalTilt d * L)) *
      (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)).toReal
        < b := by
  set a := 1 - sharedShiftCriticalTilt d with ha_def
  have ha : 0 < a := daryLeafTail_one_sub_tilt_pos d hd
  have hU : Tendsto (fun L : ℝ => Real.exp (sharedShiftCriticalTilt d * x) * (1 + a * x) *
      (L / (2 + a * L))) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight d hd x / criticalDaryHighBarrierCR d)) := by
    rw [daryLeafTail_startWeight_div_CR d hd hx]
    exact (daryLeafTail_tendsto_div_affine d hd ha).const_mul _
  filter_upwards [hU.eventually (gt_mem_nhds hb), eventually_ge_atTop x,
    eventually_gt_atTop 0] with L hUL hxL hL0
  refine lt_of_le_of_lt ?_ hUL
  have hD : 0 < 2 + a * L := by positivity
  have hm := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lintegral_criticalDaryExitWeight_le d hd hx hxL)
  have hpos : 0 ≤ L * Real.exp (sharedShiftCriticalTilt d * L) := by positivity
  calc (L * Real.exp (sharedShiftCriticalTilt d * L)) *
        (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)).toReal
      ≤ (L * Real.exp (sharedShiftCriticalTilt d * L)) *
          (Real.exp (sharedShiftCriticalTilt d * (x - L)) * (1 + a * x) / (2 + a * L)) :=
        mul_le_mul_of_nonneg_left hm hpos
    _ = Real.exp (sharedShiftCriticalTilt d * x) * (1 + a * x) * (L / (2 + a * L)) := by
        have he : Real.exp (sharedShiftCriticalTilt d * L) * Real.exp (sharedShiftCriticalTilt
          d * (x - L)) =
            Real.exp (sharedShiftCriticalTilt d * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← he]
        ring

/-! ## Lower bound for the mean -/

/-- The `@[no_expose]` I3 joint transform, unfolded through its private building blocks
`highBarrierLaplaceValue`, `laplaceValueOfMeasure` and `laplaceMassOfMeasure`. -/
private theorem daryLeafTail_criticalHighBarrierJointLaplace_eq (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) (f : ℝ
  → ℝ) :
    criticalDaryHighBarrierJointLaplace d hd L x f =
      (∫⁻ ω in highBarrierHitEvent L x, ENNReal.ofReal
        (if (∫⁻ y, ENNReal.ofReal (f y) ∂highBarrierOvershootMeasure L x ω) = ⊤ then 0
          else Real.exp (-(∫⁻ y, ENNReal.ofReal (f y) ∂highBarrierOvershootMeasure L x ω).toReal))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)).toReal := by
  rfl

/-- Since `X ≥ (1 - e^{-s X}) / s`, the exit-weight mean dominates the Laplace defect of the
hitting event for every test below `e^{ρ z}`. -/
private theorem daryLeafTail_hit_sub_joint_le (d : ℕ) (hd : 2 ≤ d) {L x s : ℝ} (hx : 0 ≤ x) (hxL : x
  ≤ L) (hs : 0 < s)
    {g : ℝ → ℝ} (hg : ∀ z, g z ≤ Real.exp (sharedShiftCriticalTilt d * z)) :
    criticalDaryHighBarrierHittingProbability d hd L x -
        criticalDaryHighBarrierJointLaplace d hd L x (fun z => s * g z) ≤
      s * (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d
        hd)).toReal := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  set H := highBarrierHitEvent L x
  set M : ReproductionField → ℝ≥0∞ := fun ω =>
    ∫⁻ y, ENNReal.ofReal (s * g y) ∂highBarrierOvershootMeasure L x ω with hM_def
  set v : ReproductionField → ℝ := fun ω =>
    if M ω = ⊤ then 0 else Real.exp (-(M ω).toReal) with hv_def
  have hJ : criticalDaryHighBarrierJointLaplace d hd L x (fun z => s * g z) =
      (∫⁻ ω in H, ENNReal.ofReal (v ω) ∂P).toReal :=
    daryLeafTail_criticalHighBarrierJointLaplace_eq d hd L x _
  have hM (ω : ReproductionField) : M ω ≤ ENNReal.ofReal s * criticalDaryExitWeight d L x ω := by
    rw [criticalDaryExitWeight_eq_lintegral_overshoot d hd L x ω, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul hs.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg y) hs.le)
  have hpt (ω : ReproductionField) :
      1 ≤ ENNReal.ofReal (v ω) + ENNReal.ofReal s * criticalDaryExitWeight d L x ω := by
    by_cases htop : M ω = ⊤
    · have h : ENNReal.ofReal s * criticalDaryExitWeight d L x ω = ⊤ := top_unique (htop ▸ hM ω)
      rw [h, add_top]
      exact le_top
    · have hv : v ω = Real.exp (-(M ω).toReal) := ite_eq_right htop
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (Real.exp (-(M ω).toReal) + (M ω).toReal) :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(M ω).toReal)])
        _ = ENNReal.ofReal (v ω) + M ω := by
          rw [ENNReal.ofReal_add (Real.exp_nonneg _) ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal htop, hv]
        _ ≤ _ := add_le_add le_rfl (hM ω)
  have hv1 (ω : ReproductionField) : ENNReal.ofReal (v ω) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    by_cases htop : M ω = ⊤
    · rw [show v ω = 0 from ite_eq_left htop]
      exact zero_le_one
    · rw [show v ω = Real.exp (-(M ω).toReal) from ite_eq_right htop]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hfin : ∫⁻ ω, criticalDaryExitWeight d L x ω ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_criticalDaryExitWeight_le d hd hx hxL)
  have hJfin : (∫⁻ ω in H, ENNReal.ofReal (v ω) ∂P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in H, (1 : ℝ≥0∞) ∂P) ?_ (lintegral_mono hv1)
    rw [setLIntegral_one]
    exact measure_ne_top P H
  have hsfin : ENNReal.ofReal s * ∫⁻ ω, criticalDaryExitWeight d L x ω ∂P ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hmain : P H ≤ (∫⁻ ω in H, ENNReal.ofReal (v ω) ∂P) +
      ENNReal.ofReal s * ∫⁻ ω, criticalDaryExitWeight d L x ω ∂P := by
    calc P H = ∫⁻ _ in H, (1 : ℝ≥0∞) ∂P := (setLIntegral_one H).symm
      _ ≤ ∫⁻ ω in H, (ENNReal.ofReal (v ω) + ENNReal.ofReal s * criticalDaryExitWeight d L x ω)
        ∂P :=
        lintegral_mono hpt
      _ = (∫⁻ ω in H, ENNReal.ofReal (v ω) ∂P) +
          ENNReal.ofReal s * ∫⁻ ω in H, criticalDaryExitWeight d L x ω ∂P := by
        rw [lintegral_add_right _ ((measurable_criticalDaryExitWeight d L x).const_mul _),
          lintegral_const_mul _ (measurable_criticalDaryExitWeight d L x)]
      _ ≤ _ := by
        gcongr
        exact Measure.restrict_le_self
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJfin, hsfin⟩) hmain
  rw [ENNReal.toReal_add hJfin hsfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le] at h
  rw [hJ]
  rw [daryLeafTail_hittingProbability_eq d hd]
  linarith

/-- The plateau cutoff, equal to one on `[-n, n]` and to zero outside `[-(n + 1), n + 1]`. -/
private def daryLeafTailCutoff (n : ℕ) (z : ℝ) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - |z|))

/-- The truncated test `e^{ρ z} χ_n(z)`. -/
private def daryLeafTailTest (d : ℕ) (_hd : 2 ≤ d) (n : ℕ) (z : ℝ) : ℝ := Real.exp
  (sharedShiftCriticalTilt d * z) * daryLeafTailCutoff n z

private theorem daryLeafTailTest_continuous (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Continuous (daryLeafTailTest d
  hd n) := by
  unfold daryLeafTailTest daryLeafTailCutoff
  fun_prop

private theorem daryLeafTailCutoff_nonneg (n : ℕ) (z : ℝ) : 0 ≤ daryLeafTailCutoff n z := le_max_left _ _

private theorem daryLeafTailCutoff_le_one (n : ℕ) (z : ℝ) : daryLeafTailCutoff n z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem daryLeafTailTest_nonneg (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (z : ℝ) : 0 ≤ daryLeafTailTest d hd n z :=
  mul_nonneg (Real.exp_nonneg _) (daryLeafTailCutoff_nonneg n z)

private theorem daryLeafTailTest_le (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (z : ℝ) : daryLeafTailTest d hd n z ≤
  Real.exp (sharedShiftCriticalTilt d * z) :=
  mul_le_of_le_one_right (Real.exp_nonneg _) (daryLeafTailCutoff_le_one n z)

private theorem daryLeafTailTest_hasCompactSupport (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : HasCompactSupport
  (daryLeafTailTest d hd n) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1))
    fun z hz => ?_
  have hz' : (n : ℝ) + 1 < |z| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with h | h
    · rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      linarith
    · rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      exact h
  have hc : daryLeafTailCutoff n z = 0 := by
    unfold daryLeafTailCutoff
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [daryLeafTailTest, hc, mul_zero]

private theorem daryLeafTailTest_eventually_eq (d : ℕ) (hd : 2 ≤ d) (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, daryLeafTailTest d hd n z = Real.exp (sharedShiftCriticalTilt d * z) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |z|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : |z| ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hc : daryLeafTailCutoff n z = 1 := by
    unfold daryLeafTailCutoff
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [daryLeafTailTest, hc, mul_one]

/-- `m e^{-s m} ≤ (1 - e^{-s m}) / s ≤ m` for `s > 0` and `m ≥ 0`. -/
private theorem daryLeafTail_laplace_defect_bounds (d : ℕ) (_hd : 2 ≤ d) {s m : ℝ} (hs : 0 < s) :
    m * Real.exp (-(s * m)) ≤ (1 - Real.exp (-(s * m))) / s ∧
      (1 - Real.exp (-(s * m))) / s ≤ m := by
  have h1 := Real.add_one_le_exp (-(s * m))
  have h2 := Real.add_one_le_exp (s * m)
  have h3 : Real.exp (-(s * m)) * Real.exp (s * m) = 1 := by
    rw [← Real.exp_add]
    simp
  have he := Real.exp_pos (-(s * m))
  constructor
  · rw [le_div_iff₀ hs]
    nlinarith
  · rw [div_le_iff₀ hs]
    nlinarith

private theorem daryLeafTail_eventually_lt_mul_lintegral_criticalDaryExitWeight (d : ℕ) (hd : 2 ≤ d)
  {x : ℝ} (hx : 0 ≤ x) {b : ℝ}
    (hb : b < criticalDaryHighBarrierStartWeight d hd x / criticalDaryHighBarrierCR d) :
    ∀ᶠ L : ℝ in atTop, b < (L * Real.exp (sharedShiftCriticalTilt d * L)) *
      (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)).toReal
        := by
  obtain ⟨Q, hQ, -, ⟨hQae, -⟩, hΛ, hΛ0, hΛpos, -⟩ :=
    exists_criticalDaryHighBarrierInverseSpineLaw d hd
  set S := criticalDaryHighBarrierStartWeight d hd x with hS_def
  set C := criticalDaryHighBarrierCR d with hC_def
  have hSpos : 0 < S := daryLeafTail_startWeight_pos d hd hx
  have hCpos : 0 < C := daryLeafTail_criticalDaryHighBarrierCR_pos d hd
  -- the truncated masses and the normalized Laplace defects
  let m : ℕ → CriticalHighBarrierInverseSpineSample → ℝ := fun n p => ∫ z, daryLeafTailTest d hd n z
    ∂p.1.1
  let sn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let φ : ℕ → CriticalHighBarrierInverseSpineSample → ℝ := fun n p =>
    (1 - Real.exp (-(sn n * m n p))) / sn n * p.2⁻¹
  have hsn (n : ℕ) : 0 < sn n := by positivity
  have hm_eq (n : ℕ) (p : CriticalHighBarrierInverseSpineSample) :
      m n p = (∫⁻ z, ENNReal.ofReal (daryLeafTailTest d hd n z) ∂p.1.1).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (daryLeafTailTest_nonneg d hd n))
      (daryLeafTailTest_continuous d hd n).aestronglyMeasurable
  have hm_meas (n : ℕ) : Measurable (m n) := by
    have h : Measurable fun p : CriticalHighBarrierInverseSpineSample =>
        (∫⁻ z, ENNReal.ofReal (daryLeafTailTest d hd n z) ∂p.1.1).toReal :=
      ((Measure.measurable_lintegral (daryLeafTailTest_continuous d hd n).measurable.ennreal_ofReal).comp
        (measurable_fst.comp measurable_fst)).ennreal_toReal
    convert h using 1
    funext p
    exact hm_eq n p
  have hm_nonneg (n : ℕ) (p : CriticalHighBarrierInverseSpineSample) : 0 ≤ m n p :=
    integral_nonneg (daryLeafTailTest_nonneg d hd n)
  have hφ_meas (n : ℕ) : Measurable (φ n) :=
    ((measurable_const.sub (Real.measurable_exp.comp
      ((hm_meas n).const_mul (sn n)).neg)).div_const _).mul measurable_snd.inv
  -- almost sure properties of the sample
  have hgood : ∀ᵐ p ∂Q, 0 < p.2 ∧ (∀ n, m n p ≤ p.2) ∧
      Tendsto (fun n => m n p) atTop (𝓝 p.2) := by
    filter_upwards [hQae] with p hp
    obtain ⟨-, -, -, -, -, hp2, hint, hpeq⟩ := hp
    have hint' : Integrable (fun z => Real.exp (sharedShiftCriticalTilt d * z)) p.1.1 := hint
    have hpeq' : p.2 = ∫ z, Real.exp (sharedShiftCriticalTilt d * z) ∂p.1.1 := hpeq
    refine ⟨hp2, fun n => ?_, ?_⟩
    · rw [hpeq']
      exact integral_mono_of_nonneg (ae_of_all _ (daryLeafTailTest_nonneg d hd n)) hint'
        (ae_of_all _ (daryLeafTailTest_le d hd n))
    · rw [hpeq']
      refine tendsto_integral_of_dominated_convergence
        (fun z => Real.exp (sharedShiftCriticalTilt d * z))
        (fun n => (daryLeafTailTest_continuous d hd n).aestronglyMeasurable) hint' (fun n => ?_) ?_
      · refine ae_of_all _ fun z => ?_
        rw [Real.norm_of_nonneg (daryLeafTailTest_nonneg d hd n z)]
        exact daryLeafTailTest_le d hd n z
      · exact ae_of_all _ fun z =>
          tendsto_const_nhds.congr' (EventuallyEq.symm (daryLeafTailTest_eventually_eq d hd z))
  -- step A: the normalized defects integrate to something tending to one
  have hA : Tendsto (fun n => ∫ p, φ n p ∂Q) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n => ∫ p, φ n p ∂Q) atTop (𝓝 (∫ _, (1 : ℝ) ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hφ_meas n).aestronglyMeasurable) (integrable_const 1) (fun n => ?_) ?_
      · filter_upwards [hgood] with p hp
        obtain ⟨hp2, hle, -⟩ := hp
        obtain ⟨hlo, hhi⟩ := daryLeafTail_laplace_defect_bounds d hd (hsn n) (m := m n p)
        have hφ0 : 0 ≤ φ n p := mul_nonneg
          ((mul_nonneg (hm_nonneg n p) (Real.exp_nonneg _)).trans hlo) (inv_nonneg.mpr hp2.le)
        rw [Real.norm_of_nonneg hφ0]
        calc φ n p ≤ p.2 * p.2⁻¹ :=
              mul_le_mul_of_nonneg_right (hhi.trans (hle n)) (inv_nonneg.mpr hp2.le)
          _ = 1 := mul_inv_cancel₀ hp2.ne'
      · filter_upwards [hgood] with p hp
        obtain ⟨hp2, -, hconv⟩ := hp
        have hs0 : Tendsto sn atTop (𝓝 0) := by
          have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          exact h
        have hlow : Tendsto (fun n => m n p * Real.exp (-(sn n * m n p))) atTop
            (𝓝 (p.2 * Real.exp (-(0 * p.2)))) :=
          hconv.mul ((Real.continuous_exp.tendsto _).comp ((hs0.mul hconv).neg))
        rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at hlow
        have hψ : Tendsto (fun n => (1 - Real.exp (-(sn n * m n p))) / sn n) atTop (𝓝 p.2) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hconv
            (fun n => (daryLeafTail_laplace_defect_bounds d hd (hsn n) (m := m n p)).1)
            (fun n => (daryLeafTail_laplace_defect_bounds d hd (hsn n) (m := m n p)).2)
        have := hψ.mul_const p.2⁻¹
        rwa [mul_inv_cancel₀ hp2.ne'] at this
    simpa using hlim
  -- step B: the Laplace defect of `Λ` in terms of the normalized defect
  have hinv : Integrable (fun p : CriticalHighBarrierInverseSpineSample => p.2⁻¹) Q := by
    by_contra h
    rw [integral_undef h, zero_div] at hΛ0
    exact lt_irrefl 0 (hΛ0 ▸ hΛpos)
  have hB (n : ℕ) : criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) -
      criticalDaryHighBarrierLaplace d hd (fun z => sn n * daryLeafTailTest d hd n z) =
        sn n * (∫ p, φ n p ∂Q) / C := by
    have hf := hΛ (fun z => sn n * daryLeafTailTest d hd n z)
      (continuous_const.mul (daryLeafTailTest_continuous d hd n))
      ((daryLeafTailTest_hasCompactSupport d hd n).mul_left)
      (fun z => mul_nonneg (hsn n).le (daryLeafTailTest_nonneg d hd n z))
    have hexp_int : Integrable (fun p : CriticalHighBarrierInverseSpineSample =>
        Real.exp (-(sn n * m n p)) * p.2⁻¹) Q := by
      refine hinv.mono ((Real.measurable_exp.comp ((hm_meas n).const_mul (sn n)).neg).mul
        measurable_snd.inv).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (hsn n).le (hm_nonneg n p)))
    have hint_eq : (fun p : CriticalHighBarrierInverseSpineSample =>
        Real.exp (-∫ y, sn n * daryLeafTailTest d hd n y ∂p.1.1) * p.2⁻¹) =
        fun p => Real.exp (-(sn n * m n p)) * p.2⁻¹ := by
      funext p
      rw [integral_const_mul]
    rw [hf, hΛ0, hint_eq, ← sub_div, ← integral_sub hinv hexp_int, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [φ]
    field_simp [(hsn n).ne']
  -- step C: choose a truncation level
  have hC_lim : Tendsto (fun n => S * (∫ p, φ n p ∂Q) / C) atTop (𝓝 (S / C)) := by
    have := (hA.const_mul S).div_const C
    rwa [mul_one] at this
  obtain ⟨n, hn⟩ := (hC_lim.eventually (lt_mem_nhds hb)).exists
  -- step D: the limit in `L` at this level
  have hJ := tendsto_criticalDaryHighBarrierJointLaplace d hd hx (f := fun z => sn n *
    daryLeafTailTest d hd n z)
    (continuous_const.mul (daryLeafTailTest_continuous d hd n))
    ((daryLeafTailTest_hasCompactSupport d hd n).mul_left)
    (fun z => mul_nonneg (hsn n).le (daryLeafTailTest_nonneg d hd n z))
  have hH := tendsto_criticalDaryHighBarrierHittingProbability d hd hx
  have hD : Tendsto (fun L : ℝ => ((L * Real.exp (sharedShiftCriticalTilt d * L)) *
      criticalDaryHighBarrierHittingProbability d hd L x - (L * Real.exp
        (sharedShiftCriticalTilt d * L)) *
        criticalDaryHighBarrierJointLaplace d hd L x (fun z => sn n * daryLeafTailTest d hd n z)) /
          sn n) atTop
      (𝓝 (S * (∫ p, φ n p ∂Q) / C)) := by
    have h := (hH.sub hJ).div_const (sn n)
    have hval : (S * criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) -
        S * criticalDaryHighBarrierLaplace d hd (fun z => sn n * daryLeafTailTest d hd n z)) / sn n =
          S * (∫ p, φ n p ∂Q) / C := by
      rw [← mul_sub, hB n]
      field_simp [(hsn n).ne']
    rw [hval] at h
    exact h
  filter_upwards [hD.eventually (lt_mem_nhds hn), eventually_ge_atTop x,
    eventually_ge_atTop 0] with L hL hxL hL0
  refine lt_of_lt_of_le hL ?_
  have hle := daryLeafTail_hit_sub_joint_le d hd hx hxL (hsn n) (g := daryLeafTailTest d hd n)
    (daryLeafTailTest_le d hd n)
  have hpos : 0 ≤ L * Real.exp (sharedShiftCriticalTilt d * L) := by positivity
  rw [← mul_sub, div_le_iff₀ (hsn n)]
  calc (L * Real.exp (sharedShiftCriticalTilt d * L)) *
    (criticalDaryHighBarrierHittingProbability d hd L x -
        criticalDaryHighBarrierJointLaplace d hd L x (fun z => sn n * daryLeafTailTest d hd n z))
      ≤ (L * Real.exp (sharedShiftCriticalTilt d * L)) * (sn n *
          (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d
            hd)).toReal) :=
        mul_le_mul_of_nonneg_left hle hpos
    _ = _ := by ring

/-- The mean of the exit weight: `L e^{ρ L} E_x W_L → S(x) / C_R` for `x ≥ 0`. -/
private theorem tendsto_mul_lintegral_criticalDaryExitWeight (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx :
  0 ≤ x) :
    Tendsto (fun L : ℝ => (L * Real.exp (sharedShiftCriticalTilt d * L)) *
      (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d
        hd)).toReal) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight d hd x / criticalDaryHighBarrierCR d)) :=
  tendsto_order.2 ⟨fun _ hb => daryLeafTail_eventually_lt_mul_lintegral_criticalDaryExitWeight d hd hx hb,
    fun _ hb => daryLeafTail_eventually_mul_lintegral_criticalDaryExitWeight_lt d hd hx hb⟩

/-- The exit-weight mean at the AHZ barrier: `n (log n)² E_x W_{L_{n,A}} → ρ e^A S(x) / C_R`. -/
private theorem tendsto_normalized_lintegral_criticalDaryExitWeight_criticalDaryAhzBarrier (d :
  ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (A : ℝ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      (∫⁻ ω, criticalDaryExitWeight d (criticalDaryAhzBarrier d n A) x ω ∂fieldLaw
        (sharedShiftCriticalDaryLaw d hd)).toReal)
      atTop (𝓝 (sharedShiftCriticalTilt d * Real.exp A * criticalDaryHighBarrierStartWeight d hd x /
        criticalDaryHighBarrierCR d)) := by
  have h := daryLeafTail_tendsto_ahz_of_tendsto d hd (tendsto_mul_lintegral_criticalDaryExitWeight d
    hd hx) A
  rwa [← mul_div_assoc] at h

/-! ## Second moment relative to the hitting probability -/

/-- The second moment of the exit weight is eventually at most a constant times the hitting
probability: `E_x W_L² ≤ B P(H(L) > 0)` for all large `L`. -/
private theorem eventually_lintegral_criticalDaryExitWeight_sq_le (d : ℕ) (hd : 2 ≤ d) {x : ℝ}
  (hx : 0 ≤ x) :
    ∃ B : ℝ, ∀ᶠ L in atTop, x ≤ L ∧ 1 ≤ sharedShiftCriticalTilt d * L ∧
      ∫⁻ ω, criticalDaryExitWeight d L x ω ^ 2 ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) ≤
        ENNReal.ofReal B * fieldLaw (sharedShiftCriticalDaryLaw d hd)
          {ω | absorbedAtLevel L x ω ≠ 0} := by
  set ρ := sharedShiftCriticalTilt d with hρ_def
  set a := 1 - ρ with ha_def
  have hρ : 0 < ρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have ha : 0 < a := daryLeafTail_one_sub_tilt_pos d hd
  set S0 := criticalDaryHighBarrierStartWeight d hd x * criticalDaryHighBarrierLaplace d hd (0
    : ℝ → ℝ) with hS0_def
  have hS0 : 0 < S0 := mul_pos (daryLeafTail_startWeight_pos d hd hx)
    (criticalDaryHighBarrierLaplace_zero_pos d hd)
  have hc : 0 ≤ a / (a - ρ) :=
    div_nonneg ha.le (sub_pos.mpr (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a).le
  set K := 4 * (a / (a - ρ)) * Real.exp (ρ * x) * (1 + a * x) / a + Real.exp (ρ * x) / ρ
    with hK_def
  refine ⟨2 * K / S0, ?_⟩
  have hH := tendsto_criticalDaryHighBarrierHittingProbability d hd hx
  filter_upwards [hH.eventually (lt_mem_nhds (half_lt_self hS0)), eventually_ge_atTop x,
    eventually_ge_atTop (1 / ρ), eventually_gt_atTop 0] with L hL hxL hρL hL0
  refine ⟨hxL, by rwa [div_le_iff₀ hρ, mul_comm] at hρL, ?_⟩
  set h := criticalDaryHighBarrierHittingProbability d hd L x with hh_def
  have hE := Real.exp_pos (ρ * L)
  have hLE : 0 < L * Real.exp (ρ * L) := mul_pos hL0 hE
  -- the bound of the second moment, times `L e^{ρ L}`
  set R := 4 * (a / (a - ρ)) * Real.exp (ρ * (x - L)) * (1 + a * x) / (2 + a * L) +
    Real.exp (ρ * x - 2 * ρ * L) with hR_def
  have hRK : L * Real.exp (ρ * L) * R ≤ K := by
    have hD : 0 < 2 + a * L := by positivity
    have he1 : Real.exp (ρ * L) * Real.exp (ρ * (x - L)) = Real.exp (ρ * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp (ρ * L) * Real.exp (ρ * x - 2 * ρ * L) =
        Real.exp (ρ * x) * Real.exp (-(ρ * L)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hfrac : L / (2 + a * L) ≤ 1 / a := by
      rw [div_le_div_iff₀ hD ha]
      nlinarith
    have hLexp : L * Real.exp (-(ρ * L)) ≤ 1 / ρ := by
      have h1 := Real.add_one_le_exp (ρ * L)
      have h2 : Real.exp (-(ρ * L)) * Real.exp (ρ * L) = 1 := by
        rw [← Real.exp_add]
        simp
      rw [le_div_iff₀ hρ]
      nlinarith [Real.exp_pos (-(ρ * L))]
    have hρa := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a
    have hc0 : 0 ≤ 4 * (a / (a - ρ)) * Real.exp (ρ * x) * (1 + a * x) := by positivity
    have hsplit : L * Real.exp (ρ * L) * R =
        4 * (a / (a - ρ)) * Real.exp (ρ * x) * (1 + a * x) * (L / (2 + a * L)) +
          Real.exp (ρ * x) * (L * Real.exp (-(ρ * L))) := by
      rw [hR_def, mul_add]
      congr 1
      · rw [← he1]
        field_simp
      · rw [mul_assoc, he2]
        ring
    rw [hsplit, hK_def]
    gcongr
    · calc 4 * (a / (a - ρ)) * Real.exp (ρ * x) * (1 + a * x) * (L / (2 + a * L))
          ≤ 4 * (a / (a - ρ)) * Real.exp (ρ * x) * (1 + a * x) * (1 / a) :=
            mul_le_mul_of_nonneg_left hfrac hc0
        _ = _ := by ring
    · calc Real.exp (ρ * x) * (L * Real.exp (-(ρ * L))) ≤ Real.exp (ρ * x) * (1 / ρ) :=
            mul_le_mul_of_nonneg_left hLexp (Real.exp_nonneg _)
        _ = _ := by ring
  have hRle : R ≤ 2 * K / S0 * h := by
    have hh : S0 / 2 < L * Real.exp (ρ * L) * h := hL
    rw [div_mul_eq_mul_div, le_div_iff₀ hS0]
    have hK0 : 0 ≤ K := le_trans (show 0 ≤ L * Real.exp (ρ * L) * R by
      rw [hR_def]
      positivity) hRK
    nlinarith
  have hsq := lintegral_criticalDaryExitWeight_sq_le d hd hx hxL
  refine hsq.trans ?_
  have hPfin : fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | absorbedAtLevel L x ω ≠ 0} ≠ ⊤ :=
    measure_ne_top _ _
  have hh0 : 0 ≤ h := by
    rw [hh_def, daryLeafTail_hittingProbability_eq d hd L x]
    exact ENNReal.toReal_nonneg
  calc ENNReal.ofReal R ≤ ENNReal.ofReal (2 * K / S0 * h) := ENNReal.ofReal_le_ofReal hRle
    _ = ENNReal.ofReal (2 * K / S0) * fieldLaw (sharedShiftCriticalDaryLaw d hd)
          {ω | absorbedAtLevel L x ω ≠ 0} := by
      rw [ENNReal.ofReal_mul (by
        have hK0 : 0 ≤ K := le_trans (show 0 ≤ L * Real.exp (ρ * L) * R by
      rw [hR_def]
      positivity) hRK
        positivity), hh_def, daryLeafTail_hittingProbability_eq d hd, highBarrierHitEvent,
        ENNReal.ofReal_toReal hPfin]

end BGW.BranchingRandomWalk
