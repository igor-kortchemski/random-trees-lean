/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.BorelOffspringRows
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxScalar
import all BGW.Multitype.TwoType.BorelZeroDensityAuxScales
import Mathlib.Probability.Moments.MGFAnalytic

/-! Private cumulant calculations for the zero-density [FerayKortchemski2018] moment asymptotics. -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW.Probability.BridgeConvergence

private theorem iteratedDeriv_three_cgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) {v : ℝ}
    (h : v ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 3 (cgf X μ) v = μ[fun ω => X ω ^ 3 * Real.exp (v * X ω)] / mgf X μ v -
      3 * deriv (cgf X μ) v * (μ[fun ω => X ω ^ 2 * Real.exp (v * X ω)] / mgf X μ v) +
      2 * deriv (cgf X μ) v ^ 3 := by
  let A : ℝ → ℝ := fun t => μ[fun ω => X ω ^ 2 * Real.exp (t * X ω)]
  let B : ℝ → ℝ := mgf X μ
  let C : ℝ → ℝ := deriv (cgf X μ)
  have hmem : ∀ᶠ t in 𝓝 v, t ∈ interior (integrableExpSet X μ) :=
    isOpen_interior.eventually_mem h
  have htwo : iteratedDeriv 2 (cgf X μ) =ᶠ[𝓝 v] fun t => A t / B t - C t ^ 2 := by
    filter_upwards [hmem] with t ht
    simpa only [A, B, C] using iteratedDeriv_two_cgf ht
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ, htwo.deriv_eq, deriv_cgf h]
  have hA : HasDerivAt A (μ[fun ω => X ω ^ 3 * Real.exp (v * X ω)]) v :=
    hasDerivAt_integral_pow_mul_exp_real h 2
  have hB : HasDerivAt B (μ[fun ω => X ω * Real.exp (v * X ω)]) v := hasDerivAt_mgf h
  have hB0 : B v ≠ 0 := (mgf_pos (interior_subset (s := integrableExpSet X μ) h)).ne'
  have hC : HasDerivAt C (iteratedDeriv 2 (cgf X μ) v) v := by
    have hd := ((analyticAt_cgf h).iterated_deriv 1).differentiableAt.hasDerivAt
    change HasDerivAt (deriv (cgf X μ)) (iteratedDeriv 2 (cgf X μ) v) v
    simpa only [C, show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero, Function.iterate_one] using hd
  have hC0' : iteratedDeriv 2 (cgf X μ) v = A v / B v - C v ^ 2 := htwo.self_of_nhds
  rw [hC0'] at hC
  have hmgf : mgf X μ v ≠ 0 := (mgf_pos (interior_subset (s := integrableExpSet X μ) h)).ne'
  have hcomm (x : ℝ) : v * x = x * v := mul_comm _ _
  convert ((hA.div hB hB0).sub (hC.pow 2)).deriv using 1
  all_goals
    simp only [A, B, C, deriv_cgf h, mul_comm]
    norm_num
    field_simp [hmgf]
    ring_nf
    simp only [hcomm]

private theorem row_mem_interior_integrableExpSet (q : ℝ≥0) (hq : q < 1) (θ : ℝ)
    (hθ : Real.exp θ * (tilt q * Real.exp 1) < 1) :
    θ ∈ interior (integrableExpSet (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure) := by
  have hc : Continuous (fun x : ℝ => Real.exp x * (tilt q * Real.exp 1)) := by fun_prop
  have hsmall := (hc.tendsto θ).eventually_lt_const hθ
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hsmall] with x hx
  change Integrable (fun k : ℕ => Real.exp (x * (k : ℝ))) (rowPMF q).toMeasure
  rw [integrable_pmf_iff]
  have hs := row_exp_summable q x hx
  apply hs.congr
  intro k
  rw [Real.norm_of_nonneg (by positivity), rowPMF_real q hq]
  ring

private theorem row_logTilt_mem_interior {p q : ℝ≥0} (hp0 : 0 < p) (hq0 : 0 < q)
    (hp1 : p < 1) (hq1 : q < 1) :
    logTilt p q ∈ interior (integrableExpSet (fun k : ℕ => (k : ℝ))
      (rowPMF q).toMeasure) := by
  apply row_mem_interior_integrableExpSet q hq1
  have hp : 0 < tilt p := tilt_pos hp0
  have hq : 0 < tilt q := tilt_pos hq0
  have ht := tilt_exp_lt_one hp1
  unfold logTilt
  rw [Real.exp_log (div_pos hp hq)]
  calc
    tilt p / tilt q * (tilt q * Real.exp 1) = tilt p * Real.exp 1 := by field_simp
    _ < 1 := ht


private theorem cgf_raw_moment (q : ℝ≥0) (θ : ℝ)
    (hmem : θ ∈ interior (integrableExpSet (fun k : ℕ => (k : ℝ))
      (rowPMF q).toMeasure))
    (hs : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (rowPMF q k).toReal))
    (d : ℕ) :
    (rowPMF q).toMeasure[fun k : ℕ => (k : ℝ) ^ d * Real.exp (θ * (k : ℝ))] /
        mgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure θ =
      stepRawMoment (tiltedStepLaw (rowPMF q) θ hs) d := by
  have hint (j : ℕ) : Integrable
      (fun k : ℕ => (k : ℝ) ^ j * Real.exp (θ * (k : ℝ))) (rowPMF q).toMeasure :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem j
  have heq (j : ℕ) :
      (rowPMF q).toMeasure[fun k : ℕ => (k : ℝ) ^ j * Real.exp (θ * (k : ℝ))] =
        ∑' k : ℕ, (k : ℝ) ^ j * Real.exp (θ * (k : ℝ)) * (rowPMF q k).toReal := by
    rw [PMF.integral_eq_tsum _ _ (hint j)]
    apply tsum_congr
    intro k
    simp only [smul_eq_mul]
    ring
  have hmgf : mgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure θ =
      tiltMass (rowPMF q) θ := by
    unfold mgf tiltMass
    rw [PMF.integral_eq_tsum _ _ (interior_subset (s := integrableExpSet (fun k : ℕ => (k : ℝ))
      (rowPMF q).toMeasure) hmem)]
    apply tsum_congr
    intro k
    simp only [smul_eq_mul]
    ring
  rw [heq, hmgf, stepRawMoment_tiltedStepLaw]

private theorem cgf_mean (q : ℝ≥0) (θ : ℝ)
    (hmem : θ ∈ interior (integrableExpSet (fun k : ℕ => (k : ℝ))
      (rowPMF q).toMeasure))
    (hs : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (rowPMF q k).toReal)) :
    deriv (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure) θ =
      stepMean (tiltedStepLaw (rowPMF q) θ hs) := by
  rw [deriv_cgf hmem, ← stepRawMoment_one]
  simpa only [pow_one] using cgf_raw_moment q θ hmem hs 1

private theorem realRow_third_cumulant_cgf {p q : ℝ≥0} (hp0 : 0 < p) (hq0 : 0 < q)
    (hp1 : p < 1) (hq1 : q < 1) (θ : ℝ)
    (hθ : θ = logTilt p q)
    (hs : Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (rowPMF q k).toReal)) :
    iteratedDeriv 3 (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure) θ =
      stepRawMoment (rowPMF p) 3 - 3 * stepMean (rowPMF p) * stepRawMoment (rowPMF p) 2 +
        2 * stepMean (rowPMF p) ^ 3 := by
  subst θ
  have hmem := row_logTilt_mem_interior hp0 hq0 hp1 hq1
  have h := iteratedDeriv_three_cgf (fun k : ℕ => (k : ℝ)) hmem
  rw [cgf_mean q _ hmem hs] at h
  simp only [cgf_raw_moment q _ hmem hs] at h
  rw [← rowPMF_eq_tilt hp0 hq0 hp1 hq1] at h
  exact h


private theorem odd_parameter_real (N A : ℕ) :
    ((parameter N A .odd : ℝ≥0) : ℝ) = (N : ℝ) / ((N : ℝ) + (A : ℝ)) := by
  simp [parameter]

private noncomputable def realRowLogTilt (q : ℝ≥0) (x : ℝ) : ℝ :=
  Real.log x - x - Real.log (tilt q)

private noncomputable def realRowVariance (x : ℝ) : ℝ := x / (1 - x) ^ 3

private theorem logTilt_real {x : ℝ} (hx : 0 < x) {q : ℝ≥0} (hq0 : 0 < q) :
    realRowLogTilt q x = logTilt (Real.toNNReal x) q := by
  have hqx : (0 : ℝ) < x := hx
  unfold realRowLogTilt logTilt tilt
  simp only [Real.coe_toNNReal _ hx.le]
  rw [Real.log_div (by positivity : x * Real.exp (-x) ≠ 0)
    (by positivity : (q : ℝ) * Real.exp (-(q : ℝ)) ≠ 0)]
  rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

private theorem realRow_second_cumulant {p : ℝ} {q : ℝ≥0}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (fun x => iteratedDeriv 2 (cgf (fun k : ℕ => (k : ℝ))
      (rowPMF q).toMeasure) (realRowLogTilt q x)) =ᶠ[𝓝 p] realRowVariance := by
  filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
  have hx0 : 0 < Real.toNNReal x := Real.toNNReal_pos.mpr hx.1
  have hx1 : Real.toNNReal x < 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_lt_toNNReal_iff (by norm_num) |>.mpr hx.2
  have hs := row_tilt_sum hx0 hq0 hx1 hq1
  rw [logTilt_real hx.1 hq0]
  have hmem := row_logTilt_mem_interior hx0 hq0 hx1 hq1
  rw [iteratedDeriv_two_cgf hmem, cgf_mean _ _ hmem hs, cgf_raw_moment _ _ hmem hs,
    ← rowPMF_eq_tilt hx0 hq0 hx1 hq1]
  change stepSecondMoment (rowPMF (Real.toNNReal x)) -
      stepMean (rowPMF (Real.toNNReal x)) ^ 2 = realRowVariance x
  rw [← stepVariance, ← variance, variance_eq hx1]
  simp only [realRowVariance, Real.coe_toNNReal _ hx.1.le]

private theorem rowRawThirdMoment_eq {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) :
    stepRawMoment (rowPMF p) 3 =
      ((p : ℝ) + 5 * (p : ℝ) ^ 2 - 2 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 4 + (p : ℝ) ^ 5) /
        (1 - (p : ℝ)) ^ 5 := by
  let q : ℝ≥0 := 1 / 2
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hp0R : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
  have hθ : HasDerivAt (realRowLogTilt q) ((p : ℝ)⁻¹ - 1) (p : ℝ) := by
    exact ((Real.hasDerivAt_log hp0R.ne').sub (hasDerivAt_id (p : ℝ))).sub_const _
  have hmem := row_logTilt_mem_interior hp0 hq0 hp1 hq1
  have hθeq : realRowLogTilt q (p : ℝ) = logTilt p q := by
    simpa only [Real.toNNReal_coe] using logTilt_real hp0R hq0
  rw [← hθeq] at hmem
  have hF : HasDerivAt (deriv^[2]
      (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure))
      (deriv (deriv^[2] (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure))
        (realRowLogTilt q (p : ℝ))) (realRowLogTilt q (p : ℝ)) :=
    ((analyticAt_cgf hmem).iterated_deriv 2).differentiableAt.hasDerivAt
  have hc := hF.comp (p : ℝ) hθ
  have hv : HasDerivAt realRowVariance
      ((1 + 2 * (p : ℝ)) / (1 - (p : ℝ)) ^ 4) (p : ℝ) := by
    have hd := ((hasDerivAt_const (p : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id (p : ℝ))).pow 3
    have hdiv := (hasDerivAt_id (p : ℝ)).div hd (by
      exact pow_ne_zero _ (sub_ne_zero.mpr hp1R.ne'))
    change HasDerivAt (fun x : ℝ => x / (1 - x) ^ 3)
      ((1 + 2 * (p : ℝ)) / (1 - (p : ℝ)) ^ 4) (p : ℝ)
    convert hdiv using 1
    case e'_8 =>
      funext x
      simp only [Pi.mul_apply, div_eq_mul_inv, id_eq]
      rfl
    case e'_9 =>
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      field_simp [hp0R.ne', sub_ne_zero.mpr hp1R.ne']
      ring_nf
  have heq := realRow_second_cumulant (q := q) hp0R hp1R hq0 hq1
  have hd : iteratedDeriv 3 (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure)
        (realRowLogTilt q (p : ℝ)) * ((p : ℝ)⁻¹ - 1) =
      (1 + 2 * (p : ℝ)) / (1 - (p : ℝ)) ^ 4 := by
    calc
      _ = deriv ((deriv^[2] (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure)) ∘
          realRowLogTilt q) (p : ℝ) := by
        simpa only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply'] using hc.deriv.symm
      _ = deriv (fun x => iteratedDeriv 2 (cgf (fun k : ℕ => (k : ℝ))
          (rowPMF q).toMeasure) (realRowLogTilt q x)) (p : ℝ) := by
        rw [Function.comp_def, iteratedDeriv_eq_iterate]
      _ = deriv realRowVariance (p : ℝ) := heq.deriv_eq
      _ = _ := hv.deriv
  have hden : (p : ℝ)⁻¹ - 1 ≠ 0 := by
    field_simp [hp0R.ne']
    exact div_ne_zero (sub_ne_zero.mpr hp1R.ne') hp0R.ne'
  have hcentral : iteratedDeriv 3 (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure)
      (realRowLogTilt q (p : ℝ)) = (p : ℝ) * (1 + 2 * (p : ℝ)) / (1 - (p : ℝ)) ^ 5 := by
    apply (mul_right_inj' hden).mp
    calc
      ((p : ℝ)⁻¹ - 1) * iteratedDeriv 3 (cgf (fun k : ℕ => (k : ℝ))
          (rowPMF q).toMeasure) (realRowLogTilt q (p : ℝ)) =
          iteratedDeriv 3 (cgf (fun k : ℕ => (k : ℝ)) (rowPMF q).toMeasure)
            (realRowLogTilt q (p : ℝ)) * ((p : ℝ)⁻¹ - 1) := mul_comm _ _
      _ = (1 + 2 * (p : ℝ)) / (1 - (p : ℝ)) ^ 4 := hd
      _ = ((p : ℝ)⁻¹ - 1) * ((p : ℝ) * (1 + 2 * (p : ℝ)) / (1 - (p : ℝ)) ^ 5) := by
        field_simp [hp0R.ne', sub_ne_zero.mpr hp1R.ne']
  have hs := row_tilt_sum hp0 hq0 hp1 hq1
  rw [hθeq] at hcentral
  have hthird := realRow_third_cumulant_cgf hp0 hq0 hp1 hq1 (logTilt p q) rfl hs
  have hraw2 : stepRawMoment (rowPMF p) 2 =
      (p : ℝ) / (1 - (p : ℝ)) ^ 3 + ((p : ℝ) / (1 - (p : ℝ))) ^ 2 := by
    have hv := variance_eq hp1
    unfold variance stepVariance at hv
    rw [rowPMF_mean p hp1, ← stepRawMoment_two] at hv
    linarith
  rw [hcentral, rowPMF_mean p hp1, hraw2] at hthird
  field_simp [hp0R.ne', sub_ne_zero.mpr hp1R.ne'] at hthird ⊢
  nlinarith [hthird]


private theorem zeroDensity_odd_parameter_ratio (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ))
      atTop (𝓝 1) ∧
    Tendsto (fun n => ((K n : ℝ) / (m n : ℝ)) /
      (1 - ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ))) atTop (𝓝 1) := by
  obtain ⟨hN, -, hm1⟩ := zeroDensity_count_data m K hKm hm hratio
  have hp : Tendsto (fun n => ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ))
      atTop (𝓝 1) := by
    have h := hN.div hm1 one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)] with n hkn hmn
    have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_pos_of_lt (hKm n))
    have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by positivity
    have hm' : (0 : ℝ) < m n := hmn
    simp only [odd_parameter_real, Nat.cast_add, Nat.cast_one]
    dsimp only [Pi.div_apply]
    change (((m n - K n : ℕ) : ℝ) / (m n : ℝ)) /
      ((((m n - K n : ℕ) : ℝ) + ((K n : ℝ) + 1)) / (m n : ℝ)) =
        ((m n - K n : ℕ) : ℝ) / (((m n - K n : ℕ) : ℝ) + ((K n : ℝ) + 1))
    have ha' : (0 : ℝ) < (K n : ℝ) + 1 := by positivity
    field_simp [hmn.ne', hn.ne', (add_pos hn ha').ne']
  refine ⟨hp, ?_⟩
  have hKA : Tendsto (fun n => (K n : ℝ) / ((K n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using (zeroDensity_AK_data m K hm hsqrt).inv₀ one_ne_zero
  have h := hKA.mul hm1
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)] with n hkn hmn
  have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
  have hm' : (0 : ℝ) < m n := hmn
  have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt (hKm n))
  have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by positivity
  simp only [odd_parameter_real, Nat.cast_add, Nat.cast_one]
  have ha' : (0 : ℝ) < (K n : ℝ) + 1 := by positivity
  field_simp [hk.ne', hm'.ne', hn.ne', ha.ne', (add_pos hn ha').ne'] ; ring_nf

private theorem zeroDensity_third_ratio (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => stepRawMoment (rowPMF (parameter (m n - K n) (K n + 1) .odd)) 3 /
      (3 * ((m n : ℝ) / (K n : ℝ)) ^ 5)) atTop (𝓝 1) := by
  obtain ⟨hp, hp1⟩ := zeroDensity_odd_parameter_ratio m K hKm hm hsqrt hratio
  have hv := zeroDensity_odd_variance_ratio m K hKm hm hsqrt hratio
  have hpoly : Tendsto (fun n =>
      (1 + 5 * ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ) -
        2 * ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ) ^ 2 -
        2 * ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ) ^ 3 +
        ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ) ^ 4) / 3) atTop (𝓝 1) := by
    convert (tendsto_const_nhds.add (hp.const_mul 5)).sub ((hp.pow 2).const_mul 2) |>.sub
      ((hp.pow 3).const_mul 2) |>.add (hp.pow 4) |>.div_const 3 using 1 ; norm_num
  have h := (hv.mul hpoly).mul (hp1.pow 2)
  norm_num at h
  apply h.congr'
  filter_upwards [(zeroDensity_K_top m K hm hsqrt).eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)] with n hkn hmn
  have hk : (0 : ℝ) < K n := by exact_mod_cast hkn
  have hm' : (0 : ℝ) < m n := hmn
  have hN : 0 < m n - K n := Nat.sub_pos_of_lt (hKm n)
  have hA : 0 < K n + 1 := by omega
  have hn : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K n + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  have hp' := parameter_lt_one hN hA .odd
  have hpR : ((parameter (m n - K n) (K n + 1) .odd : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hp'
  rw [rowRawThirdMoment_eq (parameter_pos hN hA .odd) hp', variance_eq hp']
  field_simp [hk.ne', hm'.ne', hn.ne', ha.ne', (add_pos hn ha).ne', sub_ne_zero.mpr hpR.ne']

end BGW.Multitype.TwoType.LongCycleFactorization
