/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxExitBase
import all BGW.BranchingRandomWalk.CriticalProgenyMoments
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxFinal

/-!
# Lower exits before the AHZ barrier

At the original-position barrier `L_{n,A}`, the first strict lower exits that never reach the
barrier are negligible at the scale `n (log n)^2`, uniformly once `A` is large. The binary model
has the second-moment bound of [AidekonHuZindy2013], Lemma 14, for all lower exits.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The second moment of all lower exits -/

/-- All lower exits of the critical binary walk satisfy the second-moment bound of
[AidekonHuZindy2013], Lemma 14: uniformly in barriers with `1 ≤ ρ⋆ L` and starts `0 ≤ x ≤ L`,
`E_x Z[0, L]² ≤ C (1 + ρ⋆ x) e^{ρ⋆ x + ρ⋆ L} / (ρ⋆ L)³`. -/
theorem lowerExitProgeny_sq_expectation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L x : ℝ, 1 ≤ sharedShiftCriticalTilt 2 * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, lowerExitProgeny L x ω ^ 2 ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
        ENNReal.ofReal (C * (1 + sharedShiftCriticalTilt 2 * x) *
          Real.exp (sharedShiftCriticalTilt 2 * x + sharedShiftCriticalTilt 2 * L) /
            (sharedShiftCriticalTilt 2 * L) ^ 3) := by
  obtain ⟨C, hC, h⟩ := CriticalProgenyMoments.lower_exit_sq_bound measurable_lowerCount
  refine ⟨C, hC, fun L x hL hx hxL => ?_⟩
  simpa only [lowerExitProgeny, lowerTestedGeneration, criticalFieldLaw_eq] using
    h L x hL ⟨hx, hxL⟩

/-! ## Barrier algebra -/

/-- At the AHZ barrier, `exp (ρ L_{n,A}) = n log n e^{-A}` once `log n > 0`. -/
theorem exp_criticalBinaryTilt_mul_ahzBarrier {n : ℕ} (hn : 2 ≤ n) (A : ℝ) :
    Real.exp (criticalBinaryTilt * ahzBarrier n A) = n * Real.log n * Real.exp (-A) := by
  have hρ : criticalBinaryTilt ≠ 0 := (sharedShiftCriticalTilt_pos (by norm_num)).ne'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [ahzBarrier, mul_div_cancel₀ _ hρ, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_log hn0, Real.exp_log hlog]

/-- `log log n / log n → 0`. -/
private theorem tendsto_log_log_div_log :
    Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog

/-- The rescaled barrier tends to infinity. -/
theorem tendsto_criticalBinaryTilt_mul_ahzBarrier (A : ℝ) :
    Tendsto (fun n : ℕ => criticalBinaryTilt * ahzBarrier n A) atTop atTop := by
  have hρ : criticalBinaryTilt ≠ 0 := (sharedShiftCriticalTilt_pos (by norm_num)).ne'
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hsum := (hlog.atTop_add_atTop hll).atTop_add (tendsto_const_nhds (x := -A))
  refine hsum.congr fun n => ?_
  rw [ahzBarrier, mul_div_cancel₀ _ hρ]
  ring

/-- The barrier tends to infinity. -/
theorem tendsto_ahzBarrier (A : ℝ) : Tendsto (fun n : ℕ => ahzBarrier n A) atTop atTop := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have h := (tendsto_criticalBinaryTilt_mul_ahzBarrier A).atTop_mul_const (inv_pos.mpr hρ)
  refine h.congr fun n => ?_
  field_simp

/-- `log n / (ρ L_{n,A}) → 1`. -/
theorem tendsto_log_div_criticalBinaryTilt_mul_ahzBarrier (A : ℝ) :
    Tendsto (fun n : ℕ => Real.log n / (criticalBinaryTilt * ahzBarrier n A)) atTop (𝓝 1) := by
  have hρ : criticalBinaryTilt ≠ 0 := (sharedShiftCriticalTilt_pos (by norm_num)).ne'
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => A / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hden : Tendsto (fun n : ℕ => 1 + Real.log (Real.log n) / Real.log n - A / Real.log n)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add tendsto_log_log_div_log).sub hA
  have hinv := hden.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with n hn
  rw [ahzBarrier, mul_div_cancel₀ _ hρ]
  field_simp

/-! ## Lower exits are negligible -/

/-- The lower exits before the AHZ barrier are negligible: for every `η, ε > 0` there is `A₀`
such that for every `A ≥ A₀`, eventually `n (log n)² P(Z[0, L_{n,A}] > η n) ≤ ε`
([AidekonHuZindy2013], proof of Theorem 2(i), via Lemma 14 and Chebyshev's inequality). -/
theorem eventually_lowerExitTail_le {x : ℝ} (hx : 0 ≤ x) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ᶠ n : ℕ in atTop,
      (n * Real.log n ^ 2) * (fieldLaw sharedShiftCriticalBinaryLaw
        {ω | ENNReal.ofReal (η * n) < lowerExitProgeny (ahzBarrier n A) x ω}).toReal ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := lowerExitProgeny_sq_expectation_le
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  set ρ := criticalBinaryTilt with hρdef
  set K : ℝ := C * (1 + ρ * x) * Real.exp (ρ * x) with hKdef
  have hK : 0 < K := by positivity
  refine ⟨Real.log (2 * K / (η ^ 2 * ε)), fun A hA => ?_⟩
  have hpos : 0 < 2 * K / (η ^ 2 * ε) := div_pos (mul_pos two_pos hK) (by positivity)
  have hexpA : Real.exp (-A) ≤ η ^ 2 * ε / (2 * K) := by
    calc Real.exp (-A) ≤ Real.exp (-Real.log (2 * K / (η ^ 2 * ε))) :=
          Real.exp_le_exp.mpr (neg_le_neg hA)
      _ = η ^ 2 * ε / (2 * K) := by rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  have hratio := tendsto_log_div_criticalBinaryTilt_mul_ahzBarrier A
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_criticalBinaryTilt_mul_ahzBarrier A).eventually_ge_atTop 1,
    (tendsto_ahzBarrier A).eventually_ge_atTop x,
    hratio.eventually (ge_mem_nhds (show (1 : ℝ) < 5 / 4 by norm_num))] with n hn hL hxL hr
  set L := ahzBarrier n A with hLdef
  set ℓ := ρ * L with hℓdef
  have hℓ : 0 < ℓ := lt_of_lt_of_le zero_lt_one hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hηn : 0 < η * n := mul_pos hη hn0
  -- Chebyshev's inequality in `ℝ≥0∞`.
  have hmeas : Measurable (fun ω : ReproductionField => lowerExitProgeny L x ω) := by
    have hm : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_lowerExitProgeny L).comp hm
  set B : ℝ := C * (1 + ρ * x) * Real.exp (ρ * x + ℓ) / ℓ ^ 3 with hBdef
  have hcheb : fieldLaw sharedShiftCriticalBinaryLaw
      {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω} ≤
        ENNReal.ofReal (B / (η * n) ^ 2) := by
    have hsub : {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω} ⊆
        {ω | ENNReal.ofReal ((η * n) ^ 2) ≤ lowerExitProgeny L x ω ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [ENNReal.ofReal_pow hηn.le]
      exact pow_le_pow_left₀ bot_le hω.le 2
    refine (measure_mono hsub).trans ?_
    refine (meas_ge_le_lintegral_div (hmeas.pow_const 2).aemeasurable
      (by simpa using (pow_pos hηn 2).ne') ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos (pow_pos hηn 2)]
    exact ENNReal.div_le_div_right (hbound L x hL hx hxL) _
  have hreal : (fieldLaw sharedShiftCriticalBinaryLaw
      {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω}).toReal ≤ B / (η * n) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb
  have hexp : Real.exp ℓ = n * Real.log n * Real.exp (-A) :=
    exp_criticalBinaryTilt_mul_ahzBarrier hn A
  have hr' : Real.log n / ℓ ≤ 5 / 4 := hr
  have hcube : (Real.log n / ℓ) ^ 3 ≤ 2 := by
    have h0 : 0 ≤ Real.log n / ℓ := div_nonneg hlogn.le hℓ.le
    calc (Real.log n / ℓ) ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ h0 hr' 3
      _ ≤ 2 := by norm_num
  calc (n * Real.log n ^ 2) * (fieldLaw sharedShiftCriticalBinaryLaw
        {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω}).toReal
      ≤ (n * Real.log n ^ 2) * (B / (η * n) ^ 2) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = K * Real.exp (-A) / η ^ 2 * (Real.log n / ℓ) ^ 3 := by
        rw [hBdef, Real.exp_add, hexp, hKdef]
        field_simp
    _ ≤ K * (η ^ 2 * ε / (2 * K)) / η ^ 2 * 2 := by
        gcongr
    _ = ε := by
        field_simp

end BGW.BranchingRandomWalk
