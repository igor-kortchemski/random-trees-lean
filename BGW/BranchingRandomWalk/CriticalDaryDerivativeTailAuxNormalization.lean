/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeTailAuxLogCoordinates
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
import BGW.BranchingRandomWalk.CriticalDaryDerivativeTailAuxCriticalWave
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normalization of the critical `d`-ary derivative Laplace transform

Implementation helpers for `CriticalDaryDerivativeTail`. Let `D` be the critical `d`-ary
derivative-martingale limit, `φ` its Laplace transform and `ρ = sharedShiftCriticalTilt d`. The
critical-wave asymptotics applied to `p = 1 - Φ` and `h = 1 - Γ` give a constant `c ≥ 0` with
`s⁻¹ E[1 - exp (-s D) (1 + s D)] → c` as `s ↓ 0` and
`|1 - φ(y) - c y log (1 / y)| ≤ C y` on `(0, 1]`. Along the generations,
`W_n → 0` and `D_n → D`
then turn the generation products `∏_{|u| = n} φ(s exp (ρ V(u)))` into `exp (-c ρ s D)` almost
surely (Biggins--Kyprianou, Proposition 13). Since these products have mean `φ(s)`, bounded
convergence gives `φ(s) = φ(c ρ s)`, and strict monotonicity of `φ` forces `c ρ = 1`. Hence the
normalized second-order Laplace remainder of `D` tends to `1 / ρ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace BGW.BranchingRandomWalk

variable (d : ℕ) (hd : 2 ≤ d)

open BGW.LocallyFinite

local notation "𝐏" => fieldLaw (sharedShiftCriticalDaryLaw d hd)
local notation "𝐃" => criticalDaryDerivativeMartingaleLimit d hd
local notation "ρ" => sharedShiftCriticalTilt d
local notation "φ" => criticalDaryDerivativeLaplace d hd

private theorem tilt_pos (hd : 2 ≤ d) : 0 < ρ := sharedShiftCriticalTilt_pos
    (CriticalDaryProgenyEstimatesAux.one_lt_toReal_natCast hd)

/-! ## Elementary estimates -/

private theorem mul_exp_neg_le_one (t : ℝ) : t * Real.exp (-t) ≤ 1 := by
  have h₁ := Real.add_one_le_exp t
  have h₂ : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-t)]

private theorem exp_neg_sub_le_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    Real.exp (-a - 2 * a ^ 2) ≤ 1 - a := by
  have h₁ : 0 < 1 - a := by linarith
  have h₂ := Real.add_one_le_exp (a / (1 - a))
  have h₃ : a / (1 - a) ≤ a + 2 * a ^ 2 := by
    rw [div_le_iff₀ h₁]
    nlinarith
  calc Real.exp (-a - 2 * a ^ 2) ≤ Real.exp (-(a / (1 - a))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (a / (1 - a)))⁻¹ := Real.exp_neg _
    _ ≤ (a / (1 - a) + 1)⁻¹ := inv_anti₀ (by positivity) h₂
    _ = 1 - a := by field_simp; ring

/-- A product `∏ (1 - aᵢ)` of factors with uniformly small nonnegative `aᵢ` tends to
`exp (-L)` when the sums `∑ aᵢ` tend to `L`. -/
private theorem tendsto_prod_one_sub {ι : Type*}
    (G : ℕ → Finset ι) (a : ι → ℝ) (M : ℕ → ℝ)
    (L : ℝ) (ha0 : ∀ i, 0 ≤ a i) (haM : ∀ n, ∀ i ∈ G n, a i ≤ M n)
    (hM : Tendsto M atTop (𝓝 0)) (hS : Tendsto (fun n => ∑ i ∈ G n, a i) atTop (𝓝 L)) :
    Tendsto (fun n => ∏ i ∈ G n, (1 - a i)) atTop (𝓝 (Real.exp (-L))) := by
  have hsq : Tendsto (fun n => ∑ i ∈ G n, a i ^ 2) atTop (𝓝 0) := by
    have hMS : Tendsto (fun n => M n * ∑ i ∈ G n, a i) atTop (𝓝 0) := by
      simpa using hM.mul hS
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMS
      (fun n => Finset.sum_nonneg fun i _ => sq_nonneg _) fun n => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (haM n i hi) (ha0 i)
  have hhalf : ∀ᶠ n in atTop, M n ≤ 1 / 2 :=
    (hM.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hup : Tendsto (fun n => Real.exp (-∑ i ∈ G n, a i)) atTop (𝓝 (Real.exp (-L))) :=
    (Real.continuous_exp.tendsto _).comp hS.neg
  have hlow : Tendsto (fun n => Real.exp (-∑ i ∈ G n, a i - 2 * ∑ i ∈ G n, a i ^ 2)) atTop
      (𝓝 (Real.exp (-L))) := by
    have h := (Real.continuous_exp.tendsto _).comp (hS.neg.sub (hsq.const_mul 2))
    simpa [Function.comp_def] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hhalf] with n hn
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi =>
      exp_neg_sub_le_one_sub (ha0 i) ((haM n i hi).trans hn)
  · filter_upwards [hhalf] with n hn
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i hi => ?_) fun i _ => ?_
    · linarith [(haM n i hi).trans hn]
    · linarith [Real.add_one_le_exp (-a i)]

/-! ## The Laplace expansion from the critical wave -/

private theorem integrable_exp_neg_mul {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω => Real.exp (-(s * 𝐃 ω))) 𝐏 := by
  refine Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul
    (measurable_criticalDaryDerivativeMartingaleLimit d hd)).neg).aestronglyMeasurable 1
    ((ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun ω hω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hs hω.le

private theorem integrable_mul_exp_neg_mul {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω => s * 𝐃 ω * Real.exp (-(s * 𝐃 ω))) 𝐏 := by
  refine Integrable.of_bound ((measurable_const.mul
    (measurable_criticalDaryDerivativeMartingaleLimit d hd)).mul (Real.measurable_exp.comp
    (measurable_const.mul
      (measurable_criticalDaryDerivativeMartingaleLimit d hd)).neg)).aestronglyMeasurable 1
    ((ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun ω hω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs hω.le) (Real.exp_pos _).le)]
  exact mul_exp_neg_le_one _

/-- The second-order Laplace remainder `E[1 - exp (-s D) (1 + s D)]`. -/
private def remainder (s : ℝ) : ℝ :=
  ∫ ω, (1 - Real.exp (-(s * 𝐃 ω)) * (1 + s * 𝐃 ω)) ∂𝐏

private theorem remainder_eq {s : ℝ} (hs : 0 ≤ s) :
    remainder d hd s = 1 - φ s - ∫ ω, s * 𝐃 ω * Real.exp (-(s * 𝐃 ω)) ∂𝐏 := by
  have h : remainder d hd s = ∫ ω, ((1 - Real.exp (-(s * 𝐃 ω))) -
      s * 𝐃 ω * Real.exp (-(s * 𝐃 ω))) ∂𝐏 :=
    integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have hi : Integrable (fun ω => 1 - Real.exp (-(s * 𝐃 ω))) 𝐏 :=
    (integrable_const 1).sub (integrable_exp_neg_mul d hd hs)
  rw [h, integral_sub hi (integrable_mul_exp_neg_mul d hd hs),
    integral_sub (integrable_const 1) (integrable_exp_neg_mul d hd hs)]
  simp [criticalDaryDerivativeLaplace]

/-- The critical-wave asymptotics give a nonnegative constant `c` with the first-order Laplace
remainder limit and the two-term expansion of `φ` at zero. -/
private theorem exists_laplace_expansion :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun s => remainder d hd s / s) (𝓝[>] 0) (𝓝 c) ∧
      ∃ C : ℝ, ∀ y : ℝ, 0 < y → y ≤ 1 →
        |1 - φ y - c * y * Real.log (1 / y)| ≤ C * y := by
  let p : ℝ → ℝ := fun u => 1 - criticalDaryLaplaceLog d hd u
  let h : ℝ → ℝ := fun u => 1 - criticalDaryLaplaceSmoothed d hd u
  have hp (u : ℝ) : HasDerivAt p
      ((p u - (d : ℝ) * h u + criticalDaryWaveNonlinearity d (h u)) / ρ) u :=
    ((hasDerivAt_criticalDaryLaplaceLog d hd u).const_sub 1).congr_deriv (by
      simp only [p, h, criticalDaryWaveNonlinearity]
      ring)
  have hh (u : ℝ) : HasDerivAt h ((ρ / ((d : ℝ) - 1)) * (p u - h u)) u :=
    ((hasDerivAt_criticalDaryLaplaceSmoothed d hd u).const_sub 1).congr_deriv (by
      simp only [p, h]
      ring)
  have h0 (u : ℝ) : 0 ≤ h u := sub_nonneg.mpr (criticalDaryLaplaceSmoothed_le_one d hd u)
  have hlim : Tendsto h atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_criticalDaryLaplaceSmoothed_atBot d hd)
  obtain ⟨A, hA, hE₁, C, hE₂⟩ :=
    criticalDaryWave_asymptotics d hd (tilt_pos d hd) (criticalDary_tilt_quadratic d)
      hp hh h0 hlim
  have hd' : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hnum : 0 ≤ ρ + (d : ℝ) - 1 := by linarith [tilt_pos d hd]
  refine ⟨(ρ + (d : ℝ) - 1) / ρ * A,
    mul_nonneg (div_nonneg hnum (tilt_pos d hd).le) hA, ?_, C, fun y hy hy1 => ?_⟩
  · have hrem (u : ℝ) : p u -
        (p u - (d : ℝ) * h u + criticalDaryWaveNonlinearity d (h u)) / ρ =
          remainder d hd (Real.exp u) := by
      have hderiv := criticalDaryLaplaceLog_deriv_eq_integral d hd u
      rw [remainder_eq d hd (Real.exp_pos u).le]
      simp only [p, h]
      have : (1 - criticalDaryLaplaceLog d hd u - (d : ℝ) *
          (1 - criticalDaryLaplaceSmoothed d hd u) +
          criticalDaryWaveNonlinearity d (1 - criticalDaryLaplaceSmoothed d hd u)) / ρ =
          -((criticalDaryLaplaceLog d hd u - criticalDaryLaplaceSmoothed d hd u ^ d) / ρ) := by
        simp only [criticalDaryWaveNonlinearity]
        ring
      rw [this, hderiv, neg_neg]
      rfl
    simp only [hrem] at hE₁
    have h₁ := hE₁.comp Real.tendsto_log_nhdsGT_zero
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, Real.exp_neg, Real.exp_log (mem_Ioi.mp hs)]
    rw [div_eq_mul_inv, mul_comm]
  · have key := hE₂ (Real.log y) (Real.log_nonpos hy.le hy1)
    simp only [p, criticalDaryLaplaceLog, Real.exp_neg, Real.exp_log hy] at key
    have heq : 1 - φ y - (ρ + (d : ℝ) - 1) / ρ * A * y * Real.log (1 / y) =
        y * ((y)⁻¹ * (1 - φ y) + (ρ + (d : ℝ) - 1) / ρ * A * Real.log y) := by
      rw [one_div, Real.log_inv]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos hy, mul_comm C]
    exact mul_le_mul_of_nonneg_left key hy.le

/-! ## The generation products -/

private theorem tendsto_sum_one_sub_laplace {c C s : ℝ} (hs : 0 < s)
    (hexp : ∀ y : ℝ, 0 < y → y ≤ 1 → |1 - φ y - c * y * Real.log (1 / y)| ≤ C * y)
    {ω : ReproductionField}
    (hW : Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (ρ * position 0 ω u)) atTop (𝓝 0))
    (hD : Tendsto (fun n => criticalDaryDerivativeMartingale d hd n ω) atTop (𝓝 (𝐃 ω))) :
    Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      (1 - φ (s * Real.exp (ρ * position 0 ω u)))) atTop (𝓝 (c * ρ * s * 𝐃 ω)) := by
  let W : ℕ → ℝ := fun n => ∑ u ∈ generation (tree ω) n, Real.exp (ρ * position 0 ω u)
  let y : Address → ℝ := fun u => s * Real.exp (ρ * position 0 ω u)
  have hy (u : Address) : 0 < y u := mul_pos hs (Real.exp_pos _)
  have hlin (n : ℕ) : ∑ u ∈ generation (tree ω) n, c * y u * Real.log (1 / y u) =
      c * ρ * s * criticalDaryDerivativeMartingale d hd n ω - c * s * Real.log s * W n := by
    have hterm (u : Address) : c * y u * Real.log (1 / y u) =
        c * ρ * s * (-(position 0 ω u * Real.exp (ρ * position 0 ω u))) -
          c * s * Real.log s * Real.exp (ρ * position 0 ω u) := by
      simp only [y]
      rw [one_div, Real.log_inv, Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
    rfl
  have hlinlim : Tendsto (fun n => c * ρ * s * criticalDaryDerivativeMartingale d hd n ω -
      c * s * Real.log s * W n) atTop (𝓝 (c * ρ * s * 𝐃 ω)) := by
    simpa using (hD.const_mul (c * ρ * s)).sub (hW.const_mul (c * s * Real.log s))
  have herr : Tendsto (fun n => C * s * W n) atTop (𝓝 0) := by
    simpa using hW.const_mul (C * s)
  have hsmall : ∀ᶠ n in atTop, s * W n ≤ 1 := by
    have h := (hW.const_mul s).eventually (gt_mem_nhds (show s * 0 < 1 by simp))
    exact h.mono fun _ h => h.le
  have hbound : ∀ᶠ n in atTop, |(∑ u ∈ generation (tree ω) n, (1 - φ (y u))) -
      (c * ρ * s * criticalDaryDerivativeMartingale d hd n ω - c * s * Real.log s * W n)| ≤
        C * s * W n := by
    filter_upwards [hsmall] with n hn
    rw [← hlin, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hCW : C * s * W n = ∑ u ∈ generation (tree ω) n, C * y u := by
      simp only [W, y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hCW]
    refine Finset.sum_le_sum fun u hu => hexp (y u) (hy u) ?_
    refine le_trans ?_ hn
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun v => Real.exp (ρ * position 0 ω v)) (fun _ _ => (Real.exp_pos _).le) hu) hs.le
  have hlo := hlinlim.sub herr
  have hhi := hlinlim.add herr
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hbound] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [hbound] with n hn
    linarith [(abs_le.mp hn).2]

private theorem ae_tendsto_prod_laplace {c C s : ℝ} (hs : 0 < s)
    (hexp : ∀ y : ℝ, 0 < y → y ≤ 1 → |1 - φ y - c * y * Real.log (1 / y)| ≤ C * y) :
    ∀ᵐ ω ∂𝐏, Tendsto (fun n => ∏ u ∈ generation (tree ω) n,
      φ (s * Real.exp (ρ * position 0 ω u))) atTop
        (𝓝 (Real.exp (-(c * ρ * s * 𝐃 ω)))) := by
  filter_upwards [ae_tendsto_criticalDaryAdditiveMartingale_zero d hd,
    ae_tendsto_criticalDaryDerivativeMartingale d hd] with ω hW hD
  let W : ℕ → ℝ := fun n => ∑ u ∈ generation (tree ω) n, Real.exp (ρ * position 0 ω u)
  have hW0 (n : ℕ) : 0 ≤ W n := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hcont : ContinuousWithinAt φ (Ici 0) 0 :=
    continuousOn_criticalDaryDerivativeLaplace d hd 0 (mem_Ici.mpr le_rfl)
  have hsW : Tendsto (fun n => s * W n) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hW.const_mul s,
      Eventually.of_forall fun n => mem_Ici.mpr (mul_nonneg hs.le (hW0 n))⟩
  have hM : Tendsto (fun n => 1 - φ (s * W n)) atTop (𝓝 0) := by
    have h := (hcont.tendsto.comp hsW).const_sub 1
    rw [criticalDaryDerivativeLaplace_zero d hd, sub_self] at h
    exact h
  have h := tendsto_prod_one_sub (fun n => generation (tree ω) n)
    (fun u => 1 - φ (s * Real.exp (ρ * position 0 ω u))) (fun n => 1 - φ (s * W n))
    (c * ρ * s * 𝐃 ω)
    (fun u => sub_nonneg.mpr (criticalDaryDerivativeLaplace_le_one d hd
      (mul_nonneg hs.le (Real.exp_pos _).le)))
    (fun n u hu => by
      refine sub_le_sub_left (antitoneOn_criticalDaryDerivativeLaplace d hd
        (mem_Ici.mpr (mul_nonneg hs.le (Real.exp_pos _).le))
        (mem_Ici.mpr (mul_nonneg hs.le (hW0 n))) ?_) 1
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun v => Real.exp (ρ * position 0 ω v)) (fun _ _ => (Real.exp_pos _).le) hu) hs.le)
    hM (tendsto_sum_one_sub_laplace d hd hs hexp hW hD)
  simpa only [sub_sub_cancel] using h

/-! ## The normalization `c ρ = 1` -/

private theorem laplace_eq_laplace_mul {c C s : ℝ} (hs : 0 < s)
    (hexp : ∀ y : ℝ, 0 < y → y ≤ 1 → |1 - φ y - c * y * Real.log (1 / y)| ≤ C * y) :
    φ s = φ (c * ρ * s) := by
  have h := tendsto_integral_of_dominated_convergence (μ := 𝐏) (fun _ => 1)
    (fun n =>
      (measurable_prod_generation_criticalDaryDerivativeLaplace d hd s n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall fun ω => by
      have h₀ : 0 ≤ ∏ u ∈ generation (tree ω) n,
        φ (s * Real.exp (ρ * position 0 ω u)) :=
        Finset.prod_nonneg fun _ _ => criticalDaryDerivativeLaplace_nonneg d hd _
      rw [Real.norm_eq_abs, abs_of_nonneg h₀]
      exact Finset.prod_le_one₀ (fun _ _ =>
        criticalDaryDerivativeLaplace_nonneg d hd _) fun _ _ =>
        criticalDaryDerivativeLaplace_le_one d hd (mul_nonneg hs.le (Real.exp_pos _).le))
    (ae_tendsto_prod_laplace d hd hs hexp)
  simp only [integral_prod_generation_criticalDaryDerivativeLaplace d hd hs.le] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

private theorem strictAntiOn_laplace : StrictAntiOn φ (Ici 0) := by
  intro s hs t ht hst
  have hint : Integrable (fun ω => Real.exp (-(s * 𝐃 ω)) - Real.exp (-(t * 𝐃 ω))) 𝐏 :=
    (integrable_exp_neg_mul d hd hs).sub (integrable_exp_neg_mul d hd ht)
  have hpos : ∀ᵐ ω ∂𝐏, 0 < Real.exp (-(s * 𝐃 ω)) - Real.exp (-(t * 𝐃 ω)) :=
    (ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun ω hω => sub_pos.mpr
      (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hst hω)))
  have hI : 0 < ∫ ω, (Real.exp (-(s * 𝐃 ω)) - Real.exp (-(t * 𝐃 ω))) ∂𝐏 := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hint]
    by_contra hzero
    have h0 : 𝐏 (Function.support fun ω =>
        Real.exp (-(s * 𝐃 ω)) - Real.exp (-(t * 𝐃 ω))) = 0 := by
      simpa using hzero
    have hnot := measure_eq_zero_iff_ae_notMem.mp h0
    obtain ⟨ω, hω₁, hω₂⟩ := (hpos.and hnot).exists
    exact hω₂ (Function.mem_support.mpr hω₁.ne')
  rw [integral_sub (integrable_exp_neg_mul d hd hs) (integrable_exp_neg_mul d hd ht)] at hI
  change ∫ ω, Real.exp (-(t * 𝐃 ω)) ∂𝐏 < ∫ ω, Real.exp (-(s * 𝐃 ω)) ∂𝐏
  linarith

/-- The normalized second-order Laplace remainder of the critical `d`-ary derivative-martingale
limit tends to `1/ρ` at zero from the right. Internally, the wave expansion has constant `c` and
strict monotonicity forces `c*ρ = 1`. -/
theorem tendsto_criticalDaryDerivativeLaplace_remainder (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun s : ℝ => (∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y))
      ∂(fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
        (criticalDaryDerivativeMartingaleLimit d hd)) / s)
      (𝓝[>] 0) (𝓝 (1 / sharedShiftCriticalTilt d)) := by
  obtain ⟨c, hc, hE₁, C, hE₂⟩ := exists_laplace_expansion d hd
  have hfix := laplace_eq_laplace_mul d hd one_pos hE₂
  rw [mul_one] at hfix
  have hcρ : c * sharedShiftCriticalTilt d = 1 := by
    have hcρ0 : 0 ≤ c * sharedShiftCriticalTilt d := mul_nonneg hc (tilt_pos d hd).le
    rcases lt_trichotomy (c * sharedShiftCriticalTilt d) 1 with hlt | heq | hgt
    · exact absurd hfix (strictAntiOn_laplace d hd (mem_Ici.mpr hcρ0) (mem_Ici.mpr zero_le_one)
        hlt).ne
    · exact heq
    · exact absurd hfix (strictAntiOn_laplace d hd (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hcρ0)
        hgt).ne'
  have hc' : c = 1 / sharedShiftCriticalTilt d := by
    field_simp [(tilt_pos d hd).ne']
    linarith
  rw [hc'] at hE₁
  refine hE₁.congr fun s => ?_
  rw [integral_map (measurable_criticalDaryDerivativeMartingaleLimit d hd).aemeasurable
    (by fun_prop : Continuous fun y : ℝ =>
      1 - Real.exp (-(s * y)) * (1 + s * y)).aestronglyMeasurable]
  rfl

end BGW.BranchingRandomWalk
