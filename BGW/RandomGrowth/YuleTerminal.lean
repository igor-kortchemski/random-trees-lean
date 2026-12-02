/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.YuleMarginals
import BGW.Probability.IndependentPartialSums
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The terminal value of a Yule process

The normalized birth-time approximants have a measurable total terminal value on the holding-time
space. Almost surely it is the limit of the normalized Yule population in real time and has
exponential law of rate one. Composition with the individual-clock gaps transports these facts
to the individual-clock source.

Source: [Kortchemski2015], Proposition 1.3(iii).
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory Filter Set
open ProbabilityTheory
open BGW.Probability
open scoped Topology ENNReal BigOperators

/-- The measurable total terminal value on the holding-time space, defined as the `limUnder` of
the normalized birth-time approximants `(n + 1) * exp (-(lam * J_n))`. On the almost-sure event
where these approximants converge, it is their limit. A sequence with no finite limit receives the
fixed arbitrary real chosen by `limUnder`. The probabilistic interpretation requires `0 < lam`;
at `lam = 0` the approximants are `n + 1`, so the fallback is used on every path. -/
noncomputable def yuleTerminalValue (lam : ℝ) (ω : ℕ → ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ =>
    ((n : ℝ) + 1) * Real.exp (-(lam * RealWalk.partialSum ω n)))

/-- The holding-time terminal value is measurable, including on the exceptional paths where the
normalized birth-time approximants do not converge. -/
theorem measurable_yuleTerminalValue (lam : ℝ) :
    Measurable (yuleTerminalValue lam) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  exact (measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (RealWalk.measurable_partialSum n)).neg)).stronglyMeasurable

private theorem integral_expMeasure_eq_integral_Ioi {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ x, g x ∂expMeasure r) = ∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * g x := by
  change (∫ x, g x ∂volume.withDensity (exponentialPDF r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDF r)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  calc
    (∫ x, (exponentialPDF r x).toReal • g x) =
        ∫ x in Set.Ici 0, r * Real.exp (-(r * x)) * g x := by
      conv_rhs => rw [← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx)]
        simp only [smul_eq_mul]
        rw [exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le)]
      · have hxneg : x < 0 := lt_of_not_ge hx
        rw [exponentialPDF_of_neg hxneg]
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
    _ = _ := integral_Ici_eq_integral_Ioi

private theorem memLp_id_expMeasure {r : ℝ} (hr : 0 < r) : MemLp id 2 (expMeasure r) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact integrable_pow_of_integrable_exp_mul (X := id) (t := r / 2) (by positivity)
    (by simpa using (integral_exp_mul_expMeasure hr (by linarith : r / 2 < r)).1)
    (by simpa using (integral_exp_mul_expMeasure hr (by linarith : -(r / 2) < r)).1) 2

private theorem integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    (∫ x, x ∂expMeasure r) = 1 / r := by
  rw [show (∫ x, x ∂expMeasure r) = ∫ x, id x ∂expMeasure r from rfl,
    integral_expMeasure_eq_integral_Ioi hr]
  calc
    (∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * id x) =
        r * ∫ x in Set.Ioi 0, x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [id_eq]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    _ = r * ((1 / r) ^ (2 : ℝ) * Real.Gamma 2) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    _ = 1 / r := by
      rw [show Real.Gamma 2 = 1 by
        norm_num [Real.Gamma_add_one, Real.Gamma_one]]
      rw [Real.rpow_two]
      field_simp

private theorem integral_sq_expMeasure {r : ℝ} (hr : 0 < r) :
    (∫ x, x ^ 2 ∂expMeasure r) = 2 / r ^ 2 := by
  rw [integral_expMeasure_eq_integral_Ioi hr]
  calc
    (∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * x ^ 2) =
        r * ∫ x in Set.Ioi 0, x ^ ((3 : ℝ) - 1) * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
      ring
    _ = r * ((1 / r) ^ (3 : ℝ) * Real.Gamma 3) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    _ = 2 / r ^ 2 := by
      rw [show Real.Gamma 3 = 2 by
        norm_num [Real.Gamma_add_one, Real.Gamma_one]]
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp


/-- The independent centred holding-time series gives almost-sure convergence of the normalized
birth-time approximants to their defined terminal value, which is used to prove the real-time
convergence in [Kortchemski2015], Proposition 1.3(iii). The rate hypothesis fixes the probabilistic
domain; at `lam ≤ 0` the holding law is the zero measure and the conclusion is trivial. -/
theorem ae_tendsto_yuleTerminalValue (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂yuleHoldingLaw lam,
      Tendsto (fun n : ℕ =>
        ((n : ℝ) + 1) * Real.exp (-(lam * RealWalk.partialSum ω n))) atTop
        (𝓝 (yuleTerminalValue lam ω)) := by
  let P := yuleHoldingLaw lam
  let q : ℕ → ℝ := fun i => lam * ((i : ℝ) + 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ((i : ℝ) + 1)⁻¹ - lam * ω i
  let M : ℕ → (ℕ → ℝ) → ℝ := fun n ω => ∑ i ∈ Finset.range (n + 1), X i ω
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_yuleHoldingLaw lam hlam
  have hq (i : ℕ) : 0 < q i := mul_pos hlam (by positivity)
  have hm (i : ℕ) : StronglyMeasurable (X i) := by
    exact (measurable_const.sub
      (measurable_const.mul (measurable_pi_apply i))).stronglyMeasurable
  have hi : iIndepFun X P := by
    have h := (iIndepFun_yuleHoldingLaw lam hlam).comp
      (fun i x => ((i : ℝ) + 1)⁻¹ - lam * x) (fun i => by fun_prop)
    simpa only [X, P, Function.comp_def] using h

  have hcoord (i : ℕ) : MemLp (fun ω : ℕ → ℝ => ω i) 2 P := by
    have hmap : MemLp id 2 (P.map (fun ω : ℕ → ℝ => ω i)) := by
      rw [yuleHoldingLaw_map_eval lam hlam]
      exact memLp_id_expMeasure (hq i)
    simpa [Function.comp_def] using hmap.comp_of_map (measurable_pi_apply i).aemeasurable
  have hXmem (i : ℕ) : MemLp (X i) 2 P :=
    (memLp_const (((i : ℝ) + 1)⁻¹)).sub ((hcoord i).const_mul lam)
  have hmean (i : ℕ) : (∫ ω, ω i ∂P) = 1 / q i := by
    calc
      (∫ ω, ω i ∂P) = ∫ x, x ∂P.map (fun ω : ℕ → ℝ => ω i) :=
        (integral_map (μ := P) (φ := fun ω : ℕ → ℝ => ω i) (f := fun x : ℝ => x)
          (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 1 / q i := by rw [yuleHoldingLaw_map_eval lam hlam, integral_id_expMeasure (hq i)]
  have hsecond (i : ℕ) : (∫ ω, (ω i) ^ 2 ∂P) = 2 / q i ^ 2 := by
    calc
      (∫ ω, (ω i) ^ 2 ∂P) = ∫ x, x ^ 2 ∂P.map (fun ω : ℕ → ℝ => ω i) :=
        (integral_map (μ := P) (φ := fun ω : ℕ → ℝ => ω i) (f := fun x : ℝ => x ^ 2)
          (measurable_pi_apply i).aemeasurable (by fun_prop)).symm
      _ = 2 / q i ^ 2 := by rw [yuleHoldingLaw_map_eval lam hlam, integral_sq_expMeasure (hq i)]
  have hzero (i : ℕ) : (∫ ω, X i ω ∂P) = 0 := by
    have hy : Integrable (fun ω : ℕ → ℝ => ω i) P := (hcoord i).integrable (by norm_num)
    rw [show (fun ω => X i ω) = fun ω => ((i : ℝ) + 1)⁻¹ - lam * ω i from rfl,
      integral_sub (integrable_const _) (hy.const_mul lam), integral_const_mul, hmean,
      integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    dsimp [q]
    field_simp [ne_of_gt hlam]
    simp
  have hsecondX (i : ℕ) : (∫ ω, (X i ω) ^ 2 ∂P) = 1 / ((i : ℝ) + 1) ^ 2 := by
    have hy : Integrable (fun ω : ℕ → ℝ => ω i) P := (hcoord i).integrable (by norm_num)
    have hy2 : Integrable (fun ω : ℕ → ℝ => (ω i) ^ 2) P := (hcoord i).integrable_sq
    let a : ℝ := ((i : ℝ) + 1)⁻¹
    let b : ℝ := 2 * a * lam
    have hform : (fun ω => X i ω ^ 2) = fun ω =>
        a ^ 2 - b * ω i + lam ^ 2 * (ω i) ^ 2 := by
      funext ω
      dsimp [X, a, b]
      ring
    have hleft : Integrable (fun ω : ℕ → ℝ => a ^ 2 - b * ω i) P :=
      (integrable_const _).sub (hy.const_mul b)
    have hadd := integral_add hleft (hy2.const_mul (lam ^ 2))
    have hsub := integral_sub (integrable_const (a ^ 2)) (hy.const_mul b)
    rw [hform, hadd, hsub, integral_const_mul, integral_const_mul,
      hmean, hsecond, integral_const]
    dsimp [a, b, q]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    field_simp [ne_of_gt hlam]
    ring
  have hmart : Martingale M (Filtration.natural X hm) P :=
    martingale_centered_partialSums hm hi
      (fun i => (hXmem i).integrable (by norm_num)) hzero
  have hs : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
    simpa [Nat.cast_add, Nat.cast_one] using h
  let S : ℝ := ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2
  have hbdd (n : ℕ) : eLpNorm (M n) 1 P ≤ ↑(Real.toNNReal (Real.sqrt S)) := by
    have hMmem : MemLp (M n) 2 P := memLp_finsetSum _ (fun i _ => hXmem i)
    have hsum : (∑ i ∈ Finset.range (n + 1), 1 / ((i : ℝ) + 1) ^ 2) ≤ S :=
      hs.sum_le_tsum _ (fun i _ => by positivity)
    have hintegral : (∫ ω, ‖M n ω‖ ^ (2 : ℝ≥0∞).toReal ∂P) ≤ S := by
      rw [show (fun ω => ‖M n ω‖ ^ (2 : ℝ≥0∞).toReal) = fun ω => (M n ω) ^ 2 by
        funext ω
        simp [Real.norm_eq_abs, sq_abs]]
      rw [integral_partialSum_sq_eq_sum hXmem hi hzero]
      simpa only [hsecondX] using hsum
    have htwo : eLpNorm (M n) 2 P ≤ ENNReal.ofReal (Real.sqrt S) := by
      rw [hMmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      apply ENNReal.ofReal_le_ofReal
      have hnonneg : 0 ≤ ∫ ω, ‖M n ω‖ ^ (2 : ℝ≥0∞).toReal ∂P :=
        integral_nonneg (fun ω => by positivity)
      have hrpow := Real.rpow_le_rpow hnonneg hintegral
        (by positivity : 0 ≤ (2 : ℝ≥0∞).toReal⁻¹)
      simpa [Real.sqrt_eq_rpow] using hrpow
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans htwo
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hbdd] with ω hω
  rcases hω with ⟨c, hc⟩
  have hshift : Tendsto (fun n => ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 c) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [M] using hc
  have hcenter : Tendsto (fun n : ℕ =>
      (harmonic n : ℝ) - lam * RealWalk.partialSum ω n) atTop (𝓝 c) := by
    simpa [X, RealWalk.partialSum, harmonic, Finset.sum_sub_distrib, Finset.mul_sum] using hshift
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) - (harmonic n : ℝ)) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    simpa only [neg_sub] using Real.tendsto_harmonic_sub_log_add_one.neg
  have hcombined : Tendsto (fun n : ℕ =>
      Real.log ((n : ℝ) + 1) - lam * RealWalk.partialSum ω n) atTop
      (𝓝 (c - Real.eulerMascheroniConstant)) := by
    have h := hlog.add hcenter
    have heq : (fun n : ℕ =>
        (Real.log ((n : ℝ) + 1) - (harmonic n : ℝ)) +
          ((harmonic n : ℝ) - lam * RealWalk.partialSum ω n)) =
        (fun n : ℕ => Real.log ((n : ℝ) + 1) - lam * RealWalk.partialSum ω n) := by
      funext n
      ring
    rw [heq] at h
    simpa [sub_eq_add_neg, add_comm] using h
  have hnorm : Tendsto (fun n : ℕ =>
      ((n : ℝ) + 1) * Real.exp (-(lam * RealWalk.partialSum ω n))) atTop
      (𝓝 (Real.exp (c - Real.eulerMascheroniConstant))) := by
    apply (Real.continuous_exp.tendsto _).comp hcombined |>.congr'
    filter_upwards with n
    rw [← Real.exp_log (by positivity : 0 < (n : ℝ) + 1), ← Real.exp_add]
    apply congrArg Real.exp
    ring
  rw [yuleTerminalValue, hnorm.limUnder_eq]
  exact hnorm

private theorem tendsto_yulePopulation {ω : ℕ → ℝ}
    (hstrict : StrictMono (RealWalk.partialSum ω))
    (hbirth : Tendsto (RealWalk.partialSum ω) atTop atTop) :
    Tendsto (fun t : ℝ => yulePopulation ω t) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (RealWalk.partialSum ω k)] with t ht
  have hne : {n : ℕ | t < RealWalk.partialSum ω n}.Nonempty := by
    rcases ((tendsto_atTop.1 hbirth) (t + 1)).exists with ⟨n, hn⟩
    exact ⟨n, (lt_add_one t).trans_le hn⟩
  by_contra hnot
  have hlt : sInf {n : ℕ | t < RealWalk.partialSum ω n} < k := Nat.lt_of_not_ge hnot
  have hmem := Nat.sInf_mem hne
  have hle : RealWalk.partialSum ω (sInf {n : ℕ | t < RealWalk.partialSum ω n}) ≤ t :=
    (hstrict.monotone (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hlt))).trans ht
  exact (not_lt_of_ge hle) hmem

private theorem tendsto_normalized_population {lam : ℝ} {ω : ℕ → ℝ} {W : ℝ}
    (hlam : 0 < lam) (hstrict : StrictMono (RealWalk.partialSum ω))
    (hbirth : Tendsto (RealWalk.partialSum ω) atTop atTop)
    (hA : Tendsto (fun n : ℕ =>
      ((n : ℝ) + 1) * Real.exp (-(lam * RealWalk.partialSum ω n))) atTop (𝓝 W)) :
    Tendsto (fun t : ℝ =>
      Real.exp (-(lam * t)) * (yulePopulation ω t : ℝ)) atTop (𝓝 W) := by
  let A : ℕ → ℝ := fun n =>
    ((n : ℝ) + 1) * Real.exp (-(lam * RealWalk.partialSum ω n))
  let N : ℝ → ℕ := fun t => yulePopulation ω t
  have hN : Tendsto N atTop atTop := tendsto_yulePopulation hstrict hbirth
  have hpre : Tendsto (fun n => A (n - 1)) atTop (𝓝 W) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [A] using hA
  have hupper : Tendsto (fun t => A (N t - 1)) atTop (𝓝 W) := hpre.comp hN
  have hfrac : Tendsto (fun t => 1 / ((N t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  have hfactor : Tendsto (fun t => (N t : ℝ) / ((N t : ℝ) + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub hfrac
    have heq : (fun t => (N t : ℝ) / ((N t : ℝ) + 1)) =
        (fun t => 1 - 1 / ((N t : ℝ) + 1)) := by
      funext t
      have hn : (N t : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    simpa using h
  have hlower : Tendsto (fun t => A (N t) * ((N t : ℝ) / ((N t : ℝ) + 1))) atTop
      (𝓝 W) := by
    simpa using (hA.comp hN).mul hfactor
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [hN.eventually (eventually_ge_atTop 1)] with t ht
    have ht1 : 1 ≤ N t := ht
    have hi := (yulePopulation_eq_iff hstrict.monotone ht1).mp rfl
    have hexp : Real.exp (-(lam * RealWalk.partialSum ω (N t))) ≤
        Real.exp (-(lam * t)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    change A (N t) * ((N t : ℝ) / ((N t : ℝ) + 1)) ≤
      Real.exp (-(lam * t)) * (N t : ℝ)
    rw [show A (N t) * ((N t : ℝ) / ((N t : ℝ) + 1)) =
      (N t : ℝ) * Real.exp (-(lam * RealWalk.partialSum ω (N t))) by
        dsimp [A]
        have hn : (N t : ℝ) + 1 ≠ 0 := by positivity
        field_simp]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg (N t))
  · filter_upwards [hN.eventually (eventually_ge_atTop 1)] with t ht
    have ht1 : 1 ≤ N t := ht
    have hi := (yulePopulation_eq_iff hstrict.monotone ht1).mp rfl
    have hexp : Real.exp (-(lam * t)) ≤
        Real.exp (-(lam * RealWalk.partialSum ω (N t - 1))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hcast : ((N t - 1 : ℕ) : ℝ) + 1 = (N t : ℝ) := by
      rw [Nat.cast_sub ht1]
      norm_num
    change Real.exp (-(lam * t)) * (N t : ℝ) ≤ A (N t - 1)
    rw [show A (N t - 1) =
      (N t : ℝ) * Real.exp (-(lam * RealWalk.partialSum ω (N t - 1))) by
        dsimp [A]
        rw [hcast]]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg (N t))


/-- For real time tending to infinity, the exponentially normalized Yule population converges
almost surely to the terminal value. The time variable ranges over all `ℝ`; no discrete-time
restriction or eventual-negativity convention is involved. This is the real-time half of
[Kortchemski2015], Proposition 1.3(iii). The rate hypothesis fixes the probabilistic domain; at
`lam ≤ 0` the holding law is the zero measure and the conclusion is trivial. -/
theorem ae_tendsto_yulePopulation_terminalValue (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂yuleHoldingLaw lam,
      Tendsto (fun t : ℝ =>
        Real.exp (-(lam * t)) * (yulePopulation ω t : ℝ)) atTop
        (𝓝 (yuleTerminalValue lam ω)) := by
  filter_upwards [yule_strictMono_birthTimes lam hlam, yule_nonexplosion lam hlam,
    ae_tendsto_yuleTerminalValue lam hlam] with ω hstrict hbirth hA
  exact tendsto_normalized_population hlam hstrict hbirth hA


private theorem yulePopulation_pos {ω : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hbirth : Tendsto (RealWalk.partialSum ω) atTop atTop) : 0 < yulePopulation ω t := by
  apply Nat.pos_of_ne_zero
  intro hY
  have hne : {n : ℕ | t < RealWalk.partialSum ω n}.Nonempty := by
    rcases ((tendsto_atTop.1 hbirth) (t + 1)).exists with ⟨n, hn⟩
    exact ⟨n, (lt_add_one t).trans_le hn⟩
  have hmem := Nat.sInf_mem hne
  change t < RealWalk.partialSum ω (yulePopulation ω t) at hmem
  rw [hY] at hmem
  simp [RealWalk.partialSum] at hmem
  linarith

private theorem yuleNormalized_population_tail (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    (yuleHoldingLaw lam) {ω | x < Real.exp (-(lam * t)) * (yulePopulation ω t : ℝ)} =
      ENNReal.ofReal ((1 - Real.exp (-(lam * t))) ^
        Nat.floor (x * Real.exp (lam * t))) := by
  let P := yuleHoldingLaw lam
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_yuleHoldingLaw lam hlam
  let a : ℝ := Real.exp (-(lam * t))
  let r : ℝ := 1 - a
  let B : ℝ := x * Real.exp (lam * t)
  let N : ℕ := Nat.floor B
  let K : ℕ := N + 1
  have ha : 0 < a := Real.exp_pos _
  have haB : a * B = x := by
    dsimp [a, B]
    rw [show Real.exp (-(lam * t)) * (x * Real.exp (lam * t)) =
      x * (Real.exp (-(lam * t) + lam * t)) by rw [Real.exp_add]; ring]
    simp
  have hB : 0 ≤ B := by positivity
  have hevent : {ω | x < a * (yulePopulation ω t : ℝ)} = {ω | K ≤ yulePopulation ω t} := by
    ext ω
    constructor
    · intro h
      have hBY : B < (yulePopulation ω t : ℝ) := by
        by_contra hn
        have hle : (yulePopulation ω t : ℝ) ≤ B := le_of_not_gt hn
        have hle' := mul_le_mul_of_nonneg_left hle ha.le
        rw [haB] at hle'
        exact (not_le_of_gt h) hle'
      exact Nat.succ_le_iff.mpr ((Nat.floor_lt hB).mpr hBY)
    · intro h
      have hBY : B < (yulePopulation ω t : ℝ) :=
        (Nat.floor_lt hB).mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) h)
      have hlt := mul_lt_mul_of_pos_left hBY ha
      rw [haB] at hlt
      exact hlt
  have hpos : ∀ᵐ ω ∂P, 0 < yulePopulation ω t := by
    filter_upwards [yule_nonexplosion lam hlam] with ω hbirth
    exact yulePopulation_pos ht hbirth
  have hzero : P {ω | yulePopulation ω t = 0} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hpos] with ω hω
    omega
  have hUnion : {ω | yulePopulation ω t < K} =
      ⋃ k ∈ Finset.range K, {ω | yulePopulation ω t = k} := by
    ext ω
    simp
  have hmeas (k : ℕ) : MeasurableSet {ω | yulePopulation ω t = k} :=
    measurableSet_eq_fun (measurable_yulePopulation t) measurable_const
  have hdisj : PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k => {ω | yulePopulation ω t = k}) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    change yulePopulation ω t = i at hi
    change yulePopulation ω t = j at hj
    exact hij (hi.symm.trans hj)
  have hmass (k : ℕ) : P {ω | yulePopulation ω t = k + 1} =
      ENNReal.ofReal (a * r ^ k) := by
    rw [yuleHoldingLaw_yulePopulation_eq lam hlam ht (by omega : 1 ≤ k + 1)]
    congr 1
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hcdf : P {ω | yulePopulation ω t < K} = ENNReal.ofReal (1 - r ^ N) := by
    rw [hUnion, measure_biUnion_finset hdisj (fun k _ => hmeas k)]
    change (∑ k ∈ Finset.range (N + 1), P {ω | yulePopulation ω t = k}) = _
    rw [Finset.sum_range_succ', hzero, add_zero]
    simp_rw [hmass]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg ha.le (pow_nonneg hr0 k))]
    congr 1
    rw [← Finset.mul_sum]
    calc
      a * ∑ k ∈ Finset.range N, r ^ k = (∑ k ∈ Finset.range N, r ^ k) * (1 - r) := by
        dsimp [a]
        ring
      _ = -((∑ k ∈ Finset.range N, r ^ k) * (r - 1)) := by ring
      _ = -(r ^ N - 1) := by rw [geom_sum_mul]
      _ = 1 - r ^ N := by ring
  rw [show {ω | x < Real.exp (-(lam * t)) * (yulePopulation ω t : ℝ)} =
    {ω | K ≤ yulePopulation ω t} by simpa [a] using hevent]
  rw [show {ω | K ≤ yulePopulation ω t} = {ω | yulePopulation ω t < K}ᶜ by
    ext ω
    simp]
  rw [measure_compl (measurableSet_lt (measurable_yulePopulation t) measurable_const)
      (measure_ne_top _ _), measure_univ, hcdf, ← ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (pow_le_one₀ hr0 hr1))]
  congr 1
  simp [a, r, N, B]

private theorem tendsto_yule_tail_aux (lam : ℝ) (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-(lam * t))) ^
      Nat.floor (x * Real.exp (lam * t))) atTop (𝓝 (Real.exp (-max x 0))) := by
  let a : ℝ → ℝ := fun t => Real.exp (-(lam * t))
  let B : ℝ → ℝ := fun t => x * Real.exp (lam * t)
  let N : ℝ → ℕ := fun t => Nat.floor (B t)
  have htmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
    Tendsto.const_mul_atTop hlam tendsto_id
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -(lam * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp htmul
    simpa only [a, Function.comp_def] using Real.tendsto_exp_atBot.comp hneg
  rcases hx.eq_or_lt with hx0 | hxpos
  · subst x
    simp
  · have hBtop : Tendsto B atTop atTop := by
      have hexp : Tendsto (fun t : ℝ => Real.exp (lam * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp htmul
      simpa [B] using Tendsto.const_mul_atTop hxpos hexp
    have hNB : Tendsto (fun t => (N t : ℝ) / B t) atTop (𝓝 1) := by
      simpa only [N, B, Function.comp_def] using
        (tendsto_nat_floor_div_atTop (R := ℝ)).comp hBtop
    have haB (t : ℝ) : a t * B t = x := by
      dsimp [a, B]
      rw [show Real.exp (-(lam * t)) * (x * Real.exp (lam * t)) =
        x * (Real.exp (-(lam * t) + lam * t)) by rw [Real.exp_add]; ring]
      simp
    have haN : Tendsto (fun t => a t * (N t : ℝ)) atTop (𝓝 x) := by
      have hmul : Tendsto (fun t => x * ((N t : ℝ) / B t)) atTop (𝓝 (x * 1)) :=
        tendsto_const_nhds.mul hNB
      have hBne : ∀ᶠ t in atTop, B t ≠ 0 := by
        filter_upwards [hBtop.eventually (eventually_gt_atTop 0)] with t ht
        exact ne_of_gt ht
      have heq : (fun t => x * ((N t : ℝ) / B t)) =ᶠ[atTop]
          (fun t => a t * (N t : ℝ)) := by
        filter_upwards [hBne] with t ht
        field_simp
        linear_combination (N t : ℝ) * (haB t).symm
      simpa using hmul.congr' heq
    have hd : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1) 0 := by
      have hg : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      simpa using hg.log (by norm_num : (1 - (0 : ℝ)) ≠ 0)
    have haNE : Tendsto a atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha0
        (Eventually.of_forall fun t => by simp [a])
    have hloga : Tendsto (fun t => Real.log (1 - a t) / a t) atTop (𝓝 (-1)) := by
      simpa [slope_def_field, Function.comp_def, a] using hd.tendsto_slope.comp haNE
    have hlogpow : Tendsto (fun t => (N t : ℝ) * Real.log (1 - a t)) atTop
        (𝓝 (-x)) := by
      have hprod := haN.mul hloga
      have heq : (fun t => (a t * (N t : ℝ)) * (Real.log (1 - a t) / a t)) =
          (fun t => (N t : ℝ) * Real.log (1 - a t)) := by
        funext t
        have hane : a t ≠ 0 := by simp [a]
        field_simp
      rw [heq] at hprod
      simpa [mul_neg] using hprod
    have hlim := (Real.continuous_exp.tendsto _).comp hlogpow
    have hlim' : Tendsto (fun t => (1 - a t) ^ (N t : ℕ)) atTop
        (𝓝 (Real.exp (-x))) := by
      apply hlim.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hlt : a t < 1 := Real.exp_lt_one_iff.mpr (by
        nlinarith [mul_pos hlam ht])
      have hr : 0 < 1 - a t := sub_pos.mpr hlt
      change Real.exp ((N t : ℝ) * Real.log (1 - a t)) =
        (1 - a t) ^ (N t : ℕ)
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr]
      apply congrArg Real.exp
      ring
    simpa only [a, N, B, max_eq_left hxpos.le] using hlim'

private theorem ae_tendsto_tail_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {E : ℝ → ℝ≥0∞} (hX : ∀ n, Measurable (X n)) (hE : Continuous E)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (htail : ∀ y, Tendsto (fun n => P {ω | y < X n ω}) atTop (𝓝 (E y))) (x : ℝ) :
    P {ω | x < Z ω} = E x := by
  have hupper (δ : ℝ) (hδ : 0 < δ) : P {ω | x < Z ω} ≤ E (x - δ) := by
    let A : ℕ → Set Ω := fun N => ⋂ n ≥ N, {ω | x - δ < X n ω}
    have hsub : {ω | x < Z ω} ≤ᵐ[P] ⋃ N, A N := by
      filter_upwards [hconv] with ω hω hωx
      have hev : ∀ᶠ n in atTop, x - δ < X n ω :=
        hω.eventually (Ioi_mem_nhds (sub_lt_self x hδ |>.trans_le hωx.le))
      rcases eventually_atTop.1 hev with ⟨N, hN⟩
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun n =>
        Set.mem_iInter.mpr fun hn => hN n hn⟩
    have hmono : Monotone A := by
      intro M N hMN ω hω
      apply Set.mem_iInter.mpr
      intro n
      apply Set.mem_iInter.mpr
      intro hn
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hω n) (hMN.trans hn)
    have hA_le (N : ℕ) : P (A N) ≤ E (x - δ) := by
      apply ge_of_tendsto (htail (x - δ))
      filter_upwards [eventually_ge_atTop N] with n hn
      exact measure_mono (Set.iInter_subset_of_subset n (Set.iInter_subset_of_subset hn
        (fun ω hω => hω)))
    have hlim : Tendsto (fun N => P (A N)) atTop (𝓝 (P (⋃ N, A N))) := by
      simpa [Function.comp_def] using
        (tendsto_measure_iUnion_atTop (μ := P) (s := A) hmono)
    apply (measure_mono_ae hsub).trans
    exact le_of_tendsto hlim (Eventually.of_forall hA_le)
  have hlower (δ : ℝ) (hδ : 0 < δ) : E (x + δ) ≤ P {ω | x < Z ω} := by
    let Bs : ℕ → Set Ω := fun N => ⋃ n ≥ N, {ω | x + δ < X n ω}
    have hBm (N : ℕ) : MeasurableSet (Bs N) :=
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const (hX n)
    have hsub : (⋂ N, Bs N) ≤ᵐ[P] {ω | x < Z ω} := by
      filter_upwards [hconv] with ω hω hωB
      by_contra hnot
      have hev : ∀ᶠ n in atTop, X n ω < x + δ :=
        hω.eventually (Iio_mem_nhds ((le_of_not_gt hnot).trans_lt (lt_add_of_pos_right x hδ)))
      rcases eventually_atTop.1 hev with ⟨N, hN⟩
      have hs : ω ∈ ⋃ n ≥ N, {ω | x + δ < X n ω} := Set.mem_iInter.mp hωB N
      rcases Set.mem_iUnion.mp hs with ⟨n, hs⟩
      rcases Set.mem_iUnion.mp hs with ⟨hn, hns⟩
      exact (not_lt_of_ge (hN n hn).le) hns
    have hanti : Antitone Bs := by
      intro M N hMN ω hω
      rcases Set.mem_iUnion.mp hω with ⟨n, hs⟩
      rcases Set.mem_iUnion.mp hs with ⟨hn, hns⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hMN.trans hn, hns⟩⟩
    have hB_ge (N : ℕ) : E (x + δ) ≤ P (Bs N) := by
      apply le_of_tendsto (htail (x + δ))
      filter_upwards [eventually_ge_atTop N] with n hn
      exact measure_mono (Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset hn
        (fun ω hω => hω)))
    have hlim : Tendsto (fun N => P (Bs N)) atTop (𝓝 (P (⋂ N, Bs N))) := by
      simpa [Function.comp_def] using
        (tendsto_measure_iInter_atTop (μ := P) (s := Bs)
          (fun n => (hBm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩)
    exact (ge_of_tendsto hlim (Eventually.of_forall hB_ge)).trans (measure_mono_ae hsub)
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply le_antisymm
  · apply ge_of_tendsto ((hE.tendsto x).comp (by simpa using tendsto_const_nhds.sub hδ0))
    exact Eventually.of_forall fun n => hupper (δ n) (hδ n)
  · apply le_of_tendsto ((hE.tendsto x).comp (by simpa using tendsto_const_nhds.add hδ0))
    exact Eventually.of_forall fun n => hlower (δ n) (hδ n)

/-- The terminal value of the positive-rate holding-time construction has exponential law of rate
one. The proof identifies its upper tails from `yuleHoldingLaw_yulePopulation_eq`'s geometric time
marginals and the real-time convergence theorem. This is the distributional half of
[Kortchemski2015],
Proposition 1.3(iii). -/
theorem yuleHoldingLaw_map_yuleTerminalValue (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam).map (yuleTerminalValue lam) = expMeasure 1 := by
  let P := yuleHoldingLaw lam
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_yuleHoldingLaw lam hlam
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω =>
    Real.exp (-(lam * (n : ℝ))) * (yulePopulation ω (n : ℝ) : ℝ)
  let E : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-max x 0))
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_const.mul ((MeasurableEmbedding.natCast (α := ℝ)).measurable.comp
      (measurable_yulePopulation (n : ℝ)))
  have hE : Continuous E := by
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_neg.comp (continuous_id.max continuous_const)))
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop
      (𝓝 (yuleTerminalValue lam ω)) := by
    filter_upwards [ae_tendsto_yulePopulation_terminalValue lam hlam] with ω hω
    simpa only [X, Function.comp_def] using hω.comp tendsto_natCast_atTop_atTop
  have htail (x : ℝ) : Tendsto (fun n => P {ω | x < X n ω}) atTop (𝓝 (E x)) := by
    dsimp only [E]
    by_cases hx : 0 ≤ x
    · have hlim := ((ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_yule_tail_aux lam hlam hx)).comp tendsto_natCast_atTop_atTop
      apply hlim.congr'
      filter_upwards with n
      symm
      exact yuleNormalized_population_tail lam hlam (Nat.cast_nonneg n) hx
    · have hy : x < 0 := lt_of_not_ge hx
      have hevent (n : ℕ) : {ω | x < X n ω} = Set.univ := by
        apply Set.eq_univ_of_forall
        intro ω
        exact hy.trans_le (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      have hfun : (fun n => P {ω | x < X n ω}) = fun _ => 1 := by
        funext n
        rw [hevent n, measure_univ]
      rw [hfun]
      simp [max_eq_right hy.le]
  have hTails := ae_tendsto_tail_eq (P := P) (X := X)
    (Z := yuleTerminalValue lam) (E := E) hXm hE hconv htail
  have hEtail (x : ℝ) : E x = expMeasure 1 (Set.Ioi x) := by
    by_cases hx : 0 ≤ x
    · simp [E, max_eq_left hx, expMeasure_Ioi_of_nonneg one_pos hx]
    · have hy : x < 0 := lt_of_not_ge hx
      simp [E, max_eq_right hy.le, expMeasure_Ioi_of_neg one_pos hy]
  apply Measure.ext_of_Iic
  intro x
  calc
    (P.map (yuleTerminalValue lam)) (Set.Iic x) = P {ω | yuleTerminalValue lam ω ≤ x} :=
      Measure.map_apply (measurable_yuleTerminalValue lam) measurableSet_Iic
    _ = 1 - P {ω | x < yuleTerminalValue lam ω} := by
      rw [show {ω | yuleTerminalValue lam ω ≤ x} = {ω | x < yuleTerminalValue lam ω}ᶜ by
        ext ω
        simp]
      rw [measure_compl (measurableSet_lt measurable_const
        (measurable_yuleTerminalValue lam)) (measure_ne_top _ _), measure_univ]
    _ = 1 - E x := by rw [hTails x]
    _ = expMeasure 1 (Set.Iic x) := by
      rw [hEtail, ← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
        measure_univ]




/-- The terminal value transported to an individual-clock source path. It is literally the
holding-time terminal value of the gap sequence, not a second independent construction. On
nonconvergent gap paths it inherits the fixed `limUnder` fallback of the holding-time definition;
its probabilistic interpretation uses the positive-rate individual-clock source. -/
noncomputable def yuleClockTerminalValue (lam : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  yuleTerminalValue lam (fun n => yuleClockGap ξ n)

/-- The transported individual-clock terminal value is measurable. -/
theorem measurable_yuleClockTerminalValue (lam : ℝ) :
    Measurable (yuleClockTerminalValue lam) := by
  exact (measurable_yuleTerminalValue lam).comp
    (Measurable.of_eval fun n => measurable_yuleClockGap n)

/-- On the individual-clock source, the normalized real-time population converges almost surely
to the transported terminal value. The proof is the almost-everywhere transport of the
holding-time result through `yuleClockGap_sequence_law`'s whole gap-sequence law. -/
theorem ae_tendsto_yulePopulation_yuleClockTerminalValue (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ξ ∂yuleClockSourceLaw lam hlam,
      Tendsto (fun t : ℝ => Real.exp (-(lam * t)) *
        (yulePopulation (fun n => yuleClockGap ξ n) t : ℝ)) atTop
        (𝓝 (yuleClockTerminalValue lam ξ)) := by
  let G : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => yuleClockGap ξ n
  have hG : Measurable G := Measurable.of_eval fun n => measurable_yuleClockGap n
  have hmp : MeasurePreserving G (yuleClockSourceLaw lam hlam) (yuleHoldingLaw lam) :=
    ⟨hG, yuleClockGap_sequence_law lam hlam⟩
  simpa only [G, yuleClockTerminalValue] using hmp.quasiMeasurePreserving.ae
    (ae_tendsto_yulePopulation_terminalValue lam hlam)

/-- The transported individual-clock terminal value has exponential law of rate one. This is the
whole-measure transport of `yuleHoldingLaw_map_yuleTerminalValue` through
`yuleClockGap_sequence_law`. -/
theorem yuleClockSourceLaw_map_yuleClockTerminalValue
    (lam : ℝ) (hlam : 0 < lam) :
    (yuleClockSourceLaw lam hlam).map (yuleClockTerminalValue lam) = expMeasure 1 := by
  let G : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => yuleClockGap ξ n
  have hG : Measurable G := Measurable.of_eval fun n => measurable_yuleClockGap n
  change (yuleClockSourceLaw lam hlam).map
    (yuleTerminalValue lam ∘ G) = expMeasure 1
  rw [← Measure.map_map (measurable_yuleTerminalValue lam) hG,
    yuleClockGap_sequence_law lam hlam, yuleHoldingLaw_map_yuleTerminalValue lam hlam]

end BGW.RandomGrowth
