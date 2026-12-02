/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Derivatives and Cesàro means of coefficient series

Geometric majorants justify termwise differentiation. Abel summation controls the derivative
after a logarithmic change of scale from the Cesàro means of the coefficients.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BGW.Analysis.RegularVariation.WienerHopfTauberian

private theorem summable_succ_mul_pow {s : ℝ} (hs : ‖s‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * s ^ n) := by
  simpa only [add_mul, one_mul] using
    (hasSum_coe_mul_geometric_of_norm_lt_one hs).summable.add
      (summable_geometric_of_norm_lt_one hs)

/-- An at-most-linear coefficient sequence gives a summable power series inside the unit disk. -/
private theorem summable_linear_mul_pow {d : ℕ → ℝ} {C s : ℝ}
    (hd : ∀ n, ‖d n‖ ≤ C * ((n : ℝ) + 1)) (hs : ‖s‖ < 1) :
    Summable (fun n => d n * s ^ n) := by
  refine Summable.of_norm_bounded
    ((summable_succ_mul_pow (s := ‖s‖) (by simpa)).mul_left C) fun n => ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd n) (by positivity)

/-- Termwise differentiation of a series with coefficients divided by their degree. -/
theorem hasDerivAt_logCoefficients {d : ℕ → ℝ} {C s : ℝ}
    (hd : ∀ n, ‖d n‖ ≤ C * ((n : ℝ) + 1)) (hs : |s| < 1) :
    HasDerivAt (fun t => ∑' n : ℕ, d n / ((n : ℝ) + 1) * t ^ (n + 1))
      (∑' n : ℕ, d n * s ^ n) s := by
  let r := (|s| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg s]
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    dsimp [r]
    linarith
  have hsr : |s| < r := by dsimp [r]; linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => d n / ((n : ℝ) + 1) * y ^ (n + 1))
    (g' := fun n y => d n * y ^ n)
    ((summable_succ_mul_pow hr1).mul_left C) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y _ => ?_) (fun n y hy => ?_) (y₀ := 0) (abs_lt.mp (by simpa using hr0))
    (by simp) (abs_lt.mp hsr)
  · convert ((hasDerivAt_pow (n + 1) y).const_mul (d n / ((n : ℝ) + 1))) using 1
    push_cast
    field_simp
  · rw [norm_mul, norm_pow, Real.norm_eq_abs]
    have hC : 0 ≤ C := by simpa using (norm_nonneg (d 0)).trans (hd 0)
    exact (mul_le_mul_of_nonneg_right (hd n) (by positivity)).trans
      (by rw [mul_assoc]; gcongr; exact (abs_lt.mpr hy).le)

/-- The constant term and the shifted coefficient series recover the original power series. -/
theorem series_eq_zero_add_shift {d : ℕ → ℝ} {C s : ℝ}
    (hd : ∀ n, ‖d (n + 1)‖ ≤ C * ((n : ℝ) + 1)) (hs : ‖s‖ < 1) :
    (∑' n : ℕ, d n * s ^ n) = d 0 + s * ∑' n : ℕ, d (n + 1) * s ^ n := by
  have htail := (summable_linear_mul_pow hd hs).mul_left s
  have hs' : Summable (fun n : ℕ => d n * s ^ n) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [pow_succ', mul_left_comm] using htail
  rw [hs'.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, pow_succ', mul_left_comm (d (_ + 1)), tsum_mul_left]

/-- Termwise differentiation for a power series with bounded coefficients. -/
theorem hasDerivAt_coefficients {a : ℕ → ℝ} {C s : ℝ} (ha : ∀ n, ‖a n‖ ≤ C)
    (hs : |s| < 1) :
    HasDerivAt (fun t => ∑' n : ℕ, a n * t ^ n)
      (∑' n : ℕ, (((n : ℝ) + 1) * a (n + 1)) * s ^ n) s := by
  let d (n : ℕ) := ((n : ℝ) + 1) * a (n + 1)
  have hd (n : ℕ) : ‖d n‖ ≤ C * ((n : ℝ) + 1) := by
    dsimp only [d]
    rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_comm C]
    exact mul_le_mul_of_nonneg_left (ha _) (by positivity)
  have he (n : ℕ) : d n / ((n : ℝ) + 1) = a (n + 1) := by
    dsimp [d]
    field_simp
  apply ((hasDerivAt_logCoefficients hd hs).const_add (a 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2] with t ht
  have ht1 : ‖t‖ < 1 := by simpa [Real.norm_eq_abs] using abs_lt.mpr ht
  have ha' (n : ℕ) : ‖a (n + 1)‖ ≤ C * ((n : ℝ) + 1) :=
    (ha _).trans (le_mul_of_one_le_right ((norm_nonneg (a 0)).trans (ha 0)) (by simp))
  rw [series_eq_zero_add_shift ha' ht1]
  simp only [he, pow_succ', mul_left_comm (a (_ + 1)), tsum_mul_left]

private theorem weightedMean_tendsto_zero {ι : Type*} {l : Filter ι} {w : ι → ℕ → ℝ}
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (hw : ∀ᶠ s in l,
      (∀ n, 0 ≤ w s n) ∧ HasSum (w s) 1)
    (hsmall : ∀ n, Tendsto (fun s => w s n) l (𝓝 0)) :
    Tendsto (fun s => ∑' n, d n * w s n) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun s =>
    hr.trans_le (norm_nonneg _), fun ε hε => ?_⟩
  have hhalf : ‖(0 : ℝ)‖ < ε / 2 := by simpa using half_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.norm.eventually (gt_mem_nhds hhalf))
  have hfin : Tendsto (fun s => ∑ n ∈ Finset.range N, d n * w s n) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N)
      (fun n _ => (hsmall n).const_mul (d n))
  filter_upwards [hw, hfin.norm.eventually (gt_mem_nhds hhalf)] with s hs hfin'
  have htail : Summable (fun n => d (n + N) * w s (n + N)) := by
    apply Summable.of_norm_bounded
      ((hs.2.summable.comp_injective (add_left_injective N)).mul_left (ε / 2))
    intro n
    rw [norm_mul, Real.norm_of_nonneg (hs.1 (n + N))]
    exact mul_le_mul_of_nonneg_right (hN _ (by omega)).le (hs.1 _)
  have hwhole := (summable_nat_add_iff (f := fun n => d n * w s n) N).mp htail
  rw [← hwhole.sum_add_tsum_nat_add N]
  apply (norm_add_le _ _).trans_lt
  have hle : ‖∑' n, d (n + N) * w s (n + N)‖ ≤ ε / 2 := by
    have hws := hs.2.summable
    have htailW := hws.comp_injective (add_left_injective N)
    calc
      _ ≤ ∑' n, ‖d (n + N) * w s (n + N)‖ := norm_tsum_le_tsum_norm htail.norm
      _ ≤ ∑' n, (ε / 2) * w s (n + N) := htail.norm.tsum_le_tsum
        (fun n => by
          rw [norm_mul, Real.norm_of_nonneg (hs.1 (n + N))]
          exact mul_le_mul_of_nonneg_right (hN _ (by omega)).le (hs.1 _))
        (htailW.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left]
        have hsum := hws.sum_add_tsum_nat_add N
        rw [hs.2.tsum_eq] at hsum
        have hn := Finset.sum_nonneg (fun n (_ : n ∈ Finset.range N) => hs.1 n)
        nlinarith
  linarith

private theorem hasSum_geometricWeights {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (1 - s)^2 * (((n : ℝ) + 1) * s ^ n)) 1 := by
  have hn : ‖s‖ < 1 := by simpa [Real.norm_of_nonneg hs.1] using hs.2
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one hs.1 hs.2)).mul_left ((1 - s)^2)
  convert h using 1
  · ext n
    ring
  · have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
    field_simp
    ring

private theorem series_eq_mul_partialSums {d : ℕ → ℝ} {C s : ℝ}
    (hU : ∀ n, ‖∑ k ∈ Finset.range (n + 1), d k‖ ≤ C * ((n : ℝ) + 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∑' n, d n * s ^ n) = (1 - s) * ∑' n, (∑ k ∈ Finset.range (n + 1), d k) * s ^ n := by
  let U (n : ℕ) := ∑ k ∈ Finset.range n, d k
  have hnorm : ‖s‖ < 1 := by simpa [Real.norm_of_nonneg hs.1.le] using hs.2
  have hsum : Summable (fun n : ℕ => U (n + 1) * s ^ n) :=
    summable_linear_mul_pow hU hnorm
  have hprev : Summable (fun n : ℕ => U n * s ^ n) := by
    apply (summable_nat_add_iff 1).mp
    simpa [pow_succ, mul_assoc] using hsum.mul_right s
  have hprevEq : (∑' n : ℕ, U n * s ^ n) = (∑' n : ℕ, U (n + 1) * s ^ n) * s := by
    rw [hprev.tsum_eq_zero_add]
    simp [U, pow_succ, ← mul_assoc, tsum_mul_right]
  have hd (n : ℕ) : d n = U (n + 1) - U n := by simp [U, Finset.sum_range_succ]
  calc
    _ = ∑' n : ℕ, (U (n + 1) * s ^ n - U n * s ^ n) := by
      apply tsum_congr
      intro n
      rw [hd n, sub_mul]
    _ = _ := by
      change _ = (1 - s) * ∑' n : ℕ, U (n + 1) * s ^ n
      rw [hsum.tsum_sub hprev, hprevEq]
      ring

/-- The log-coefficient series at the geometric base `1 - exp (-t)`.

This returns zero on nonsummable input. The Cesàro premise of
`tendsto_logCoefficientSeries_increment` guarantees convergence for `t ≥ 0`. -/
noncomputable def logCoefficientSeries (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, c (n + 1) / ((n : ℝ) + 1) * (1 - Real.exp (-t)) ^ (n + 1)

/-- Vanishing Cesàro means force fixed increments of the log-coefficient series to vanish. -/
theorem tendsto_logCoefficientSeries_increment {c : ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ k ∈ Finset.range n, c (k + 1))
      atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun t => logCoefficientSeries c (t + z) - logCoefficientSeries c t)
      atTop (𝓝 0) := by
  let d (n : ℕ) := c (n + 1)
  let U (n : ℕ) := ∑ k ∈ Finset.range n, d k
  let e (n : ℕ) := U (n + 1) / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e, U, d, div_eq_inv_mul, Function.comp_def] using hc.comp (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto e he).subset_closedBall (0 : ℝ)
  have hbound (n : ℕ) : ‖U (n + 1)‖ ≤ C * ((n : ℝ) + 1) := by
    have h := hC (Set.mem_range_self n)
    rw [Metric.mem_closedBall, dist_zero_right] at h
    dsimp [e] at h
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)] at h
    exact (div_le_iff₀ (by positivity)).1 h
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (U 1)).trans (hbound 0)
  have hdbound (n : ℕ) : ‖d n‖ ≤ (2 * C) * ((n : ℝ) + 1) := by
    have hprev : ‖U n‖ ≤ C * (n : ℝ) := by
      cases n with
      | zero => simp [U]
      | succ n => simpa only [Nat.cast_succ] using hbound n
    have hdiff : d n = U (n + 1) - U n := by simp [U, Finset.sum_range_succ]
    rw [hdiff]
    exact (norm_sub_le _ _).trans (by linarith [hbound n, hprev])
  let S (t : ℝ) := 1 - Real.exp (-t)
  let g := logCoefficientSeries c
  have hS (t : ℝ) (ht : 0 < t) : S t ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)),
      sub_lt_self _ (Real.exp_pos _)⟩
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((1 - S t) * ∑' n : ℕ, d n * S t ^ n) t := by
    have hS' : HasDerivAt S (1 - S t) t := by
      have h := (((hasDerivAt_id t).neg.exp).const_sub 1)
      simpa [S] using h
    have habs : |S t| < 1 := by simpa [abs_of_pos (hS t ht).1] using (hS t ht).2
    change HasDerivAt (fun v => ∑' n : ℕ, d n / ((n : ℝ) + 1) * S v ^ (n + 1)) _ t
    simpa only [Function.comp_def, mul_comm] using
      (hasDerivAt_logCoefficients hdbound habs).comp t hS'
  have hm : Tendsto (fun t => ∑' n : ℕ,
      e n * ((1 - S t)^2 * (((n : ℝ) + 1) * S t ^ n))) atTop (𝓝 0) := by
    apply weightedMean_tendsto_zero he
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hs : S t ∈ Ico (0 : ℝ) 1 := ⟨(hS t ht).1.le, (hS t ht).2⟩
      exact ⟨fun n => mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
        (pow_nonneg hs.1 _)), hasSum_geometricWeights hs⟩
    · intro n
      have hexp := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hb : Tendsto S atTop (𝓝 1) := by simpa [S] using tendsto_const_nhds.sub hexp
      have hz : Tendsto (fun t => (1 - S t)^2) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hb).pow 2
      simpa using hz.mul ((hb.pow n).const_mul ((n : ℝ) + 1))
  have hderiv0 : Tendsto (deriv g) atTop (𝓝 0) := by
    apply hm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [(hderiv t ht).deriv, series_eq_mul_partialSums hbound (hS t ht), ← mul_assoc, ← pow_two,
      ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [e, U]
    field_simp
  change Tendsto (fun t => g (t + z) - g t) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun t =>
    hr.trans_le (norm_nonneg _), fun ε hε => ?_⟩
  let δ := ε / (|z| + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : ‖(0 : ℝ)‖ < δ := by simpa using hδ
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hderiv0.norm.eventually (gt_mem_nhds hδ'))
  let B := max T 1
  filter_upwards [eventually_ge_atTop (B + |z|)] with t ht
  have hx : t ∈ Ici B := by
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans ht
  have hy : t + z ∈ Ici B := by
    change B ≤ t + z
    linarith [neg_abs_le (z)]
  have hL := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Ici B)
    (fun v hv => (hderiv v (zero_lt_one.trans_le ((le_max_right _ _).trans hv))).differentiableAt)
    (fun v hv => (hT v ((le_max_left _ _).trans hv)).le) (convex_Ici B) hx hy
  refine hL.trans_lt ?_
  rw [add_sub_cancel_left, Real.norm_eq_abs]
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end BGW.Analysis.RegularVariation.WienerHopfTauberian
