/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Extension of the raw regularly varying sequence of [BertoinKortchemski2016] to the real
half-line. -/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Convolution Topology

namespace BGW.Probability.TimeChange.FosterEstimates

open BGW.Analysis.RegularVariation

private theorem complementary_floors {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hi : Irrational c) {n : ℕ} (hn : 0 < n) :
    ⌊c * n⌋₊ + ⌊(1 - c) * n⌋₊ + 1 = n := by
  let x := c * (n : ℝ)
  let y := (1 - c) * (n : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hxy : x + y = n := by dsimp [x, y]; ring
  have hxi : Irrational x := hi.mul_natCast hn.ne'
  have hf : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx)
    (Ne.symm (hxi.ne_nat ⌊x⌋₊))
  have h₁ : ((⌊x⌋₊ + ⌊y⌋₊ : ℕ) : ℝ) < n := by
    push_cast
    rw [← hxy]
    exact add_lt_add_of_lt_of_le hf (Nat.floor_le hy)
  have h₂ : (n : ℝ) < ((⌊x⌋₊ + ⌊y⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast
    rw [← hxy]
    linarith only [Nat.lt_floor_add_one x, Nat.lt_floor_add_one y]
  have ht₁ : ⌊x⌋₊ + ⌊y⌋₊ < n := by exact_mod_cast h₁
  have ht₂ : n < ⌊x⌋₊ + ⌊y⌋₊ + 2 := by exact_mod_cast h₂
  change ⌊x⌋₊ + ⌊y⌋₊ + 1 = n
  omega

private theorem eventually_complementary_floors_eq {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hi : Irrational c) :
    ∀ᶠ n : ℕ in atTop, ⌊c * (n + 1 : ℕ)⌋₊ = ⌊c * n⌋₊ ∨
      ⌊(1 - c) * (n + 1 : ℕ)⌋₊ = ⌊(1 - c) * n⌋₊ := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h₀ := complementary_floors hc hc' hi hn
  have h₁ := complementary_floors hc hc' hi (n := n + 1) (by omega)
  have hmono (r : ℝ) (hr : 0 ≤ r) : ⌊r * n⌋₊ ≤ ⌊r * (n + 1 : ℕ)⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hr)
  have h₂ := hmono c hc.le
  have h₃ := hmono (1 - c) (sub_nonneg.mpr hc'.le)
  omega

/-- Raw sequential regular variation already controls adjacent ratios. -/
private theorem tendsto_adjacent_rate_ratio {a : ℕ → ℝ} {γ : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (ha : ∀ n, 1 ≤ n → 0 < a n) :
    Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 1) := by
  obtain ⟨c, hi, hc, hc'⟩ := exists_irrational_btwn (show (0 : ℝ) < 1 by norm_num)
  let R (r : ℝ) (n : ℕ) := a ⌊r * n⌋₊ / a n
  have hlim (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n : ℕ => R r n / R r (n + 1)) atTop (𝓝 1) := by
    have ht : Tendsto (R r) atTop (𝓝 (r ^ γ)) := hrv r hr
    have hd := ht.div (ht.comp (tendsto_add_atTop_nat 1)) (Real.rpow_pos_of_pos hr γ).ne'
    change Tendsto (fun n : ℕ => R r n / R r (n + 1)) atTop (𝓝 (r ^ γ / r ^ γ)) at hd
    rwa [div_self (Real.rpow_pos_of_pos hr γ).ne'] at hd
  have heq (r : ℝ) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop,
      ⌊r * (n + 1 : ℕ)⌋₊ = ⌊r * n⌋₊ → R r n / R r (n + 1) = a (n + 1) / a n := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_nat_floor_mul_atTop r hr).eventually_ge_atTop 1] with n hn hf he
    dsimp [R]
    rw [he]
    field_simp [(ha n hn).ne', (ha (n + 1) (by omega)).ne', (ha _ hf).ne']
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := 1 - c
  have hd : 0 < d := sub_pos.mpr hc'
  filter_upwards [eventually_complementary_floors_eq hc hc' hi,
    heq c hc, heq d hd, Metric.tendsto_nhds.mp (hlim c hc) ε hε,
    Metric.tendsto_nhds.mp (hlim d hd) ε hε] with n h hcEq hdEq hcL hdL
  rcases h with h | h
  · exact (hcEq h) ▸ hcL
  · exact (hdEq h) ▸ hdL

private theorem tendsto_bounded_offset_ratio {a : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 1))
    (ha : ∀ n, 1 ≤ n → 0 < a n) (k : ℕ) :
    Tendsto (fun n : ℕ => a (n + k) / a n) atTop (𝓝 1) := by
  induction k with
  | zero =>
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [div_self (ha n hn).ne']
  | succ k ih =>
    have ht := (h.comp (tendsto_add_atTop_nat k)).mul ih
    rw [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (a (n + k + 1) / a (n + k)) * (a (n + k) / a n) =
      a (n + (k + 1)) / a n
    rw [Nat.add_assoc]
    field_simp [(ha (n + k) (by omega)).ne', (ha n hn).ne']

/-- The natural-floor extension is regularly varying without a monotonicity premise. -/
private theorem regVaryAtTop_floor_rate {a : ℕ → ℝ} {γ : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (ha : ∀ n, 1 ≤ n → 0 < a n) :
    IsRegVaryAtTop (fun x : ℝ => a ⌊x⌋₊) γ := by
  intro c hc
  let n (x : ℝ) := ⌊x⌋₊
  let m (x : ℝ) := ⌊c * (n x : ℝ)⌋₊
  let k (x : ℝ) := ⌊c * x⌋₊
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop
  have hm : Tendsto m atTop atTop := (tendsto_nat_floor_mul_atTop c hc).comp hn
  have hratio := (hrv c hc).comp hn
  have hm_pos : ∀ᶠ x in atTop, 1 ≤ m x := hm.eventually_ge_atTop 1
  obtain ⟨D, hD⟩ := exists_nat_gt c
  have hfl : ∀ᶠ x : ℝ in atTop, m x ≤ k x ∧ k x ≤ m x + D := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hnx := Nat.floor_le hx
    have hxn := Nat.lt_floor_add_one x
    have hm₀ : 0 ≤ c * (n x : ℝ) := by positivity
    constructor
    · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left hnx hc.le)
    · have hh : c * x < (m x : ℝ) + D + 1 := by
        have hmul := mul_lt_mul_of_pos_left hxn hc
        have hmf := Nat.lt_floor_add_one (c * (n x : ℝ))
        change c * x < (m x : ℝ) + D + 1
        change c * x < c * ((n x : ℝ) + 1) at hmul
        change c * (n x : ℝ) < (m x : ℝ) + 1 at hmf
        linarith only [hmul, hmf, hD]
      have ht : k x < m x + D + 1 := (Nat.floor_lt (mul_nonneg hc.le hx)).mpr
        (by push_cast; exact hh)
      omega
  have hkm : Tendsto (fun x : ℝ => a (k x) / a (m x)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hall : ∀ᶠ x : ℝ in atTop, ∀ j ∈ Iic D,
        dist (a (m x + j) / a (m x)) 1 < ε :=
      (finite_Iic D).eventually_all.mpr fun j _ =>
        Metric.tendsto_nhds.mp ((tendsto_bounded_offset_ratio
          (tendsto_adjacent_rate_ratio hrv ha) ha j).comp hm) ε hε
    filter_upwards [hall, hfl] with x hx hx'
    have h := hx (k x - m x) (show k x - m x ≤ D by omega)
    rw [Nat.add_sub_of_le hx'.1] at h
    exact h
  have h := hkm.mul hratio
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hm_pos, hn.eventually_ge_atTop 1] with x hmx hnx
  change (a (k x) / a (m x)) * (a (m x) / a (n x)) = a (k x) / a (n x)
  field_simp [(ha _ hmx).ne', (ha _ hnx).ne']

/-- Fixed-shift slow variation of a measurable log-scale is uniform on the unit interval. -/
private theorem eventually_uniform_log_shift (g : ℝ → ℝ) (hg : Measurable g)
    (hslow : ∀ y : ℝ, Tendsto (fun x : ℝ => g (x + y) - g x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, |y| ≤ 1 → |g (x + y) - g x| ≤ ε := by
  let J := Icc (-2 : ℝ) 2
  let μ := volume.restrict J
  have hμ : IsFiniteMeasure μ := ⟨by
    change volume.restrict J univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let B (x : ℝ) := {u | ε / 2 < |g (x + u) - g x|}
  have hB (x : ℝ) : MeasurableSet (B x) := by
    have hm : Measurable (fun u : ℝ => g (x + u) - g x) :=
      (hg.comp (measurable_const.add measurable_id)).sub measurable_const
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  let H (x : ℝ) := (B x).indicator (fun _ : ℝ => (1 : ℝ))
  have hH (x : ℝ) : Integrable (H x) μ := (integrable_const 1).indicator (hB x)
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := H) (f := fun _ : ℝ => (0 : ℝ)) (l := atTop) (fun _ => 1)
    (Eventually.of_forall fun x => (hH x).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun u => by
      by_cases hu : u ∈ B x <;> simp [H, hu]) (integrable_const 1) (ae_of_all _ fun u => by
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [Metric.tendsto_nhds.mp (hslow u) (ε / 2) (half_pos hε)] with x hx
      rw [Real.dist_eq, sub_zero] at hx
      have hu : u ∉ B x := not_lt_of_ge hx.le
      exact (indicator_of_notMem hu _).symm)
  have hsmall : ∀ᶠ x : ℝ in atTop, volume.real (B x ∩ J) < 1 / 2 := by
    have hlim' : Tendsto (fun x : ℝ => volume.real (B x ∩ J)) atTop (𝓝 0) := by
      have heq (x : ℝ) : μ.real (B x) = volume.real (B x ∩ J) :=
        measureReal_restrict_apply (hB x)
      simpa only [H, integral_indicator_const _ (hB _), smul_eq_mul, mul_one,
        heq, integral_zero] using hlim
    exact hlim'.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  filter_upwards [eventually_ge_atTop (N + 1)] with x hx y hy
  have hxy : N ≤ x + y := by linarith [(abs_le.mp hy).1]
  let A := (B x ∩ J) ∪ (fun z => z + -y) ⁻¹' (B (x + y) ∩ J)
  have hfin (s : ℝ) : volume (B s ∩ J) ≠ ⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono inter_subset_right)
  have hv : volume ((fun z : ℝ => z + -y) ⁻¹' (B (x + y) ∩ J)) =
      volume (B (x + y) ∩ J) := measure_preimage_add_right volume (-y) _
  have hfA : volume A ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hfin x, hv.symm ▸ hfin (x + y)⟩) (measure_union_le _ _)
  have hA : volume.real A < 1 := calc
    _ ≤ volume.real (B x ∩ J) + volume.real (B (x + y) ∩ J) := by
      have h := measureReal_union_le (μ := volume) (B x ∩ J)
        ((fun z : ℝ => z + -y) ⁻¹' (B (x + y) ∩ J))
      simpa only [A, measureReal_def, hv] using h
    _ < _ := by linarith [hN x (by linarith), hN _ hxy]
  have hgood : ∃ z ∈ Icc (-1 : ℝ) 1, z ∉ A := by
    by_contra! h
    have hle := measureReal_mono (μ := volume) (show Icc (-1 : ℝ) 1 ⊆ A from h) hfA
    rw [Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hle
    linarith
  obtain ⟨z, hz, hzA⟩ := hgood
  have hzJ : z ∈ J := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzyJ : z + -y ∈ J := ⟨by linarith [hz.1, (abs_le.mp hy).2],
    by linarith [hz.2, (abs_le.mp hy).1]⟩
  have h₁ : |g (x + z) - g x| ≤ ε / 2 :=
    le_of_not_gt fun h => hzA (Or.inl ⟨h, hzJ⟩)
  have h₂ : |g (x + y + (z + -y)) - g (x + y)| ≤ ε / 2 :=
    le_of_not_gt fun h => hzA (Or.inr ⟨h, hzyJ⟩)
  rw [show x + y + (z + -y) = x + z by ring] at h₂
  have h₃ := (abs_sub_le (g (x + y)) (g (x + z)) (g x))
  rw [abs_sub_comm (g (x + y)) (g (x + z))] at h₃
  linarith

private theorem tendsto_convolution_sub_integral_mul {g : ℝ → ℝ}
    (hg : LocallyIntegrable g) (hgm : Measurable g)
    (hslow : ∀ y : ℝ, Tendsto (fun x : ℝ => g (x + y) - g x) atTop (𝓝 0))
    {f : ℝ → ℝ} (hfc : Continuous f) (hf : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.closedBall (0 : ℝ) 1) :
    Tendsto (fun x => (f ⋆[lsmul ℝ ℝ, volume] g) x - (∫ t, f t) * g x) atTop (𝓝 0) := by
  have hi := hfc.integrable_of_hasCompactSupport hf (μ := volume)
  let C := max 1 (∫ t, ‖f t‖)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (2 * C)
  have he : 0 < e := div_pos hε (by positivity)
  filter_upwards [eventually_uniform_log_shift g hgm hslow he] with x hx
  have hfg := hf.convolutionExists_left (lsmul ℝ ℝ) hfc hg x
  have hcomp : Integrable (fun t => f t * g (x - t)) := hfg
  have hb (t : ℝ) : ‖f t * (g (x - t) - g x)‖ ≤ e * ‖f t‖ := by
    by_cases ht : t ∈ tsupport f
    · have ht' : |t| ≤ 1 := by simpa [Real.dist_eq] using hs ht
      have h := hx (-t) (by simpa only [abs_neg] using ht')
      rw [← sub_eq_add_neg] at h
      rw [norm_mul, mul_comm e, Real.norm_eq_abs (g (x - t) - g x)]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport ht]
  rw [Real.dist_eq, sub_zero]
  have heq : (f ⋆[lsmul ℝ ℝ, volume] g) x - (∫ t, f t) * g x =
      ∫ t, f t * (g (x - t) - g x) := by
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    rw [← integral_mul_const, ← integral_sub hcomp (hi.mul_const (g x))]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by simp [mul_sub]
  rw [heq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t, e * ‖f t‖ := norm_integral_le_of_norm_le (hi.norm.const_mul e) (ae_of_all _ hb)
    _ ≤ ε / 2 := by
      rw [integral_const_mul]
      have hC' : (∫ t, ‖f t‖) ≤ C := le_max_right _ _
      exact (mul_le_mul_of_nonneg_left hC' he.le).trans_eq (by
        dsimp [e]
        field_simp)
    _ < ε := half_lt_self hε

private theorem integral_deriv_eq_zero {f : ℝ → ℝ} (hf : HasCompactSupport f)
    (hd : ContDiff ℝ 1 f) : (∫ t, deriv f t) = 0 := by
  let u : ℝ → ℝ := fun _ => 1
  have hu : LocallyIntegrable u volume := continuous_const.locallyIntegrable
  have heq : (f ⋆[lsmul ℝ ℝ, volume] u) = fun _ => ∫ t, f t := by
    funext x
    simp [convolution_def, lsmul_apply, smul_eq_mul, u]
  have h := (hf.hasDerivAt_convolution_left (lsmul ℝ ℝ) hd hu 0).deriv
  rw [heq, deriv_const] at h
  simpa [convolution_def, lsmul_apply, smul_eq_mul, u] using h.symm

/-- A measurable, locally integrable log-scale with vanishing shifts admits a smooth equivalent. -/
private theorem exists_smooth_log_approximation {g : ℝ → ℝ}
    (hg : LocallyIntegrable g) (hgm : Measurable g)
    (hslow : ∀ y : ℝ, Tendsto (fun x : ℝ => g (x + y) - g x) atTop (𝓝 0)) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ 2 ℓ ∧
      Tendsto (fun x => ℓ x - g x) atTop (𝓝 0) ∧
      Tendsto (deriv ℓ) atTop (𝓝 0) ∧ Tendsto (deriv (deriv ℓ)) atTop (𝓝 0) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f := bump.normed volume
  have hf : HasCompactSupport f := bump.hasCompactSupport_normed
  have hs : tsupport f ⊆ Metric.closedBall (0 : ℝ) 1 := by
    rw [show tsupport f = Metric.closedBall (0 : ℝ) 1 from bump.tsupport_normed_eq]
  have hfd : ContDiff ℝ 2 f := bump.contDiff_normed
  have hfd₁ : ContDiff ℝ 1 f := hfd.of_le (by norm_num)
  have hg₁ : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hfd).2.2
  let ℓ := f ⋆[lsmul ℝ ℝ, volume] g
  have hℓ₁ : deriv ℓ = deriv f ⋆[lsmul ℝ ℝ, volume] g := by
    funext x
    exact (hf.hasDerivAt_convolution_left (lsmul ℝ ℝ) hfd₁ hg x).deriv
  have hℓ₂ : deriv (deriv ℓ) = deriv (deriv f) ⋆[lsmul ℝ ℝ, volume] g := by
    rw [hℓ₁]
    funext x
    exact (hf.deriv.hasDerivAt_convolution_left (lsmul ℝ ℝ) hg₁ hg x).deriv
  refine ⟨ℓ, hf.contDiff_convolution_left (lsmul ℝ ℝ) hfd hg, ?_, ?_, ?_⟩
  · have hIf : (∫ t, f t) = 1 := bump.integral_normed
    simpa only [ℓ, hIf, one_mul] using
      tendsto_convolution_sub_integral_mul hg hgm hslow hfd.continuous hf hs
  · rw [hℓ₁]
    simpa only [integral_deriv_eq_zero hf hfd₁, zero_mul, sub_zero] using
      tendsto_convolution_sub_integral_mul hg hgm hslow hg₁.continuous hf.deriv
        (tsupport_deriv_subset.trans hs)
  · rw [hℓ₂]
    simpa only [integral_deriv_eq_zero hf.deriv hg₁, zero_mul, sub_zero] using
      tendsto_convolution_sub_integral_mul hg hgm hslow hg₁.continuous_deriv_one hf.deriv.deriv
        (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hs))

/-- A raw regularly varying sequence has a smooth equivalent on the logarithmic scale. -/
public theorem exists_smooth_log_equivalent {a : ℕ → ℝ} {γ : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (ha : ∀ n, 1 ≤ n → 0 < a n) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ 2 ℓ ∧
      Tendsto (fun n : ℕ => Real.exp (γ * Real.log n + ℓ (Real.log n)) / a n)
        atTop (𝓝 1) ∧
      Tendsto (deriv ℓ) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv ℓ)) atTop (𝓝 0) := by
  let g (t : ℝ) := Real.log (a ⌊Real.exp t⌋₊) - γ * t
  have hg : Measurable g := by
    exact (Real.measurable_log.comp ((measurable_of_countable a).comp
      (Nat.measurable_floor.comp Real.continuous_exp.measurable))).sub
      (measurable_const.mul measurable_id)
  have hgi : LocallyIntegrable g := by
    apply locallyIntegrable_iff.mpr
    intro S hS
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
    let N := ⌊Real.exp R⌋₊
    let A := ∑ k ∈ Finset.range (N + 1), |Real.log (a k)|
    refine (integrableOn_const (C := A + |γ| * R) hS.measure_lt_top.ne enorm_ne_top).mono'
      hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
    have ht' : |t| ≤ R := by simpa [Real.dist_eq] using hR ht
    have hN : ⌊Real.exp t⌋₊ ≤ N :=
      Nat.floor_le_floor (Real.exp_le_exp.mpr ((le_abs_self _).trans ht'))
    have hA : |Real.log (a ⌊Real.exp t⌋₊)| ≤ A :=
      Finset.single_le_sum (fun k _ => abs_nonneg (Real.log (a k)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
    rw [Real.norm_eq_abs]
    change |Real.log (a ⌊Real.exp t⌋₊) - γ * t| ≤ _
    exact (abs_sub _ _).trans (add_le_add hA (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht' (abs_nonneg _)))
  have hslow (u : ℝ) : Tendsto (fun t => g (t + u) - g t) atTop (𝓝 0) := by
    have ht := ((regVaryAtTop_floor_rate hrv ha) (Real.exp u) (Real.exp_pos _)).comp
      Real.tendsto_exp_atTop
    have hl := (Real.continuousAt_log (Real.rpow_pos_of_pos (Real.exp_pos u) γ).ne').tendsto.comp ht
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp] at hl
    have h := hl.sub (tendsto_const_nhds (x := γ * u))
    rw [sub_self] at h
    refine h.congr' ?_
    have h₁ : ∀ᶠ t in atTop, 1 ≤ ⌊Real.exp t⌋₊ :=
      (tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop).eventually_ge_atTop 1
    have h₂ : ∀ᶠ t in atTop, 1 ≤ ⌊Real.exp u * Real.exp t⌋₊ :=
      (tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.const_mul_atTop
        (Real.exp_pos u))).eventually_ge_atTop 1
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    change Real.log (a ⌊Real.exp u * Real.exp t⌋₊ / a ⌊Real.exp t⌋₊) - γ * u = _
    rw [Real.log_div (ha _ ht₂).ne' (ha _ ht₁).ne']
    unfold g
    rw [Real.exp_add, mul_comm (Real.exp t)]
    ring
  obtain ⟨ℓ, hℓ, hequiv, hd₁, hd₂⟩ := exists_smooth_log_approximation hgi hg hslow
  refine ⟨ℓ, hℓ, ?_, hd₁, hd₂⟩
  have hh := Real.continuous_exp.continuousAt.tendsto.comp
    (hequiv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  rw [Real.exp_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.exp (ℓ (Real.log n) - g (Real.log n)) = _
  unfold g
  rw [Real.exp_log hn', Nat.floor_natCast]
  rw [show ℓ (Real.log n) - (Real.log (a n) - γ * Real.log n) =
    (γ * Real.log n + ℓ (Real.log n)) - Real.log (a n) by ring,
    Real.exp_sub, Real.exp_log (ha n hn)]

/-- A smooth log-scale with limiting slope in `(0,1)` has a positive affine prefix patch
and an eventual supporting tangent whose slope is bounded below relative to the scale. -/
public theorem exists_patched_log_scale (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hd : Tendsto (deriv h) atTop (𝓝 α)) (hd' : Tendsto (deriv (deriv h)) atTop (𝓝 0)) :
    ∃ F : ℝ → ℝ, (∀ x, 0 ≤ x → 0 < F x) ∧ MonotoneOn F (Ici 0) ∧
      (∀ᶠ x in atTop, F x = Real.exp (h (Real.log x))) ∧
      ∀ᶠ x : ℝ in atTop, ∃ s : ℝ, 0 ≤ s ∧ α / 2 * F x ≤ s * x ∧
        ∀ y, 0 ≤ y → F y - F x ≤ s * (y - x) := by
  let f (x : ℝ) := Real.exp (h (Real.log x))
  have h₁ : Differentiable ℝ h := hh.differentiable (by norm_num)
  have h₂ : Differentiable ℝ (deriv h) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hh).2.2.differentiable (by norm_num)
  have hf (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (f x * deriv h (Real.log x) / x) x := by
    have ht := ((h₁ (Real.log x)).hasDerivAt.comp x (Real.hasDerivAt_log hx.ne')).exp
    change HasDerivAt f (f x * (deriv h (Real.log x) * x⁻¹)) x at ht
    simpa only [div_eq_mul_inv, mul_assoc] using ht
  have hf₂ (x : ℝ) (hx : 0 < x) :
      HasDerivAt (deriv f) (f x * (deriv (deriv h) (Real.log x) +
        deriv h (Real.log x) ^ 2 - deriv h (Real.log x)) / x ^ 2) x := by
    have hlog := (h₂ (Real.log x)).hasDerivAt.comp x (Real.hasDerivAt_log hx.ne')
    have hprod := (hf x hx).mul hlog
    have hdiv := hprod.div (hasDerivAt_id x) hx.ne'
    change HasDerivAt (fun y => f y * deriv h (Real.log y) / y)
      (((f x * deriv h (Real.log x) / x * deriv h (Real.log x) +
          f x * (deriv (deriv h) (Real.log x) * x⁻¹)) * x -
        f x * deriv h (Real.log x) * 1) / x ^ 2) x at hdiv
    have hform : HasDerivAt (fun y => f y * deriv h (Real.log y) / y)
        (f x * (deriv (deriv h) (Real.log x) +
          deriv h (Real.log x) ^ 2 - deriv h (Real.log x)) / x ^ 2) x := by
      convert hdiv using 1
      field_simp
      ring
    exact hform.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hf y hy).deriv)
  let ε := α * (1 - α) / 8
  have hε : 0 < ε := div_pos (mul_pos hα (sub_pos.mpr hα')) (by norm_num)
  have hlimits : ∀ᶠ t : ℝ in atTop, α / 2 < deriv h t ∧
      deriv h t < (1 + α) / 2 ∧ deriv (deriv h) t < ε :=
    (hd.eventually (Ioi_mem_nhds (half_lt_self hα))).and
      ((hd.eventually (Iio_mem_nhds (by linarith))).and (hd'.eventually (Iio_mem_nhds hε)))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlimits
  let L := max 1 (Real.exp T)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hdata (x : ℝ) (hx : L ≤ x) :
      0 < deriv f x ∧ α / 2 * f x ≤ deriv f x * x ∧ deriv f x * x < f x ∧
        deriv (deriv f) x ≤ 0 := by
    have hx' := hL.trans_le hx
    have hT' := hT _ ((Real.le_log_iff_exp_le hx').mpr ((le_max_right _ _).trans hx))
    obtain ⟨hl, hu, hdd⟩ := hT'
    have hf0 : 0 < f x := Real.exp_pos _
    have hl' : 0 < deriv h (Real.log x) := (half_pos hα).trans hl
    have hu' : deriv h (Real.log x) < 1 := hu.trans (by linarith)
    have hdform : deriv f x * x = f x * deriv h (Real.log x) := by
      rw [(hf x hx').deriv, div_mul_cancel₀ _ hx'.ne']
    refine ⟨by rw [(hf x hx').deriv]; positivity, ?_, ?_, ?_⟩
    · rw [hdform, mul_comm (α / 2)]
      exact mul_le_mul_of_nonneg_left hl.le hf0.le
    · rw [hdform]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hu' hf0
    · rw [(hf₂ x hx').deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      apply mul_nonpos_of_nonneg_of_nonpos hf0.le
      have hhlo : α / 2 * ((1 - α) / 2) ≤
          deriv h (Real.log x) * (1 - deriv h (Real.log x)) :=
        mul_le_mul hl.le (by linarith) (by positivity) hl'.le
      dsimp [ε] at hdd
      nlinarith only [hhlo, hdd, mul_pos hα (sub_pos.mpr hα')]
  have hfD (x : ℝ) (hx : x ∈ Ici L) : DifferentiableAt ℝ f x :=
    (hf x (hL.trans_le hx)).differentiableAt
  have hconc : ConcaveOn ℝ (Ici L) f := concaveOn_of_deriv2_nonpos' (convex_Ici L)
    (fun x hx => (hfD x hx).differentiableWithinAt)
    (fun x hx => (hf₂ x (hL.trans_le hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdata x hx).2.2.2)
  have hfanti := hconc.antitoneOn_deriv hfD
  have hfmono : MonotoneOn f (Ici L) := by
    have hdiff : DifferentiableOn ℝ f (Ici L) :=
      fun x hx => (hfD x hx).differentiableWithinAt
    exact monotoneOn_of_deriv_nonneg (convex_Ici L) hdiff.continuousOn
      (hdiff.mono interior_subset) (fun x hx => (hdata x (interior_subset hx)).1.le)
  have htangent {x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
      f y - f x ≤ deriv f x * (y - x) := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have h := hconc.slope_le_deriv hx hy hxy (hfD x hx)
      rw [slope_def_field] at h
      exact (div_le_iff₀ (sub_pos.mpr hxy)).mp h
    · simp
    · have h := hconc.deriv_le_slope hy hx hyx (hfD x hx)
      rw [slope_def_field] at h
      have ht := (le_div_iff₀ (sub_pos.mpr hyx)).mp h
      linarith only [ht]
  let F (x : ℝ) := if L ≤ x then f x else f L + deriv f L * (x - L)
  have hFP (x : ℝ) (hx : 0 ≤ x) : 0 < F x := by
    dsimp [F]
    split_ifs
    · exact Real.exp_pos _
    · have h₀ := (hdata L le_rfl).2.2.1
      nlinarith only [h₀, mul_nonneg (hdata L le_rfl).1.le hx]
  have hFM : MonotoneOn F (Ici 0) := by
    intro x _ y _ hxy
    by_cases hx : L ≤ x
    · simp only [F, ite_eq_left hx, ite_eq_left (hx.trans hxy)]
      exact hfmono hx (hx.trans hxy) hxy
    · by_cases hy : L ≤ y
      · rw [show F x = f L + deriv f L * (x - L) by simp [F, hx],
          show F y = f y by simp [F, hy]]
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hdata L le_rfl).1.le
          (sub_nonpos.mpr (le_of_not_ge hx)))).trans (hfmono le_rfl hy hy)
      · simp only [F, ite_eq_right hx, ite_eq_right hy]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _)
          (hdata L le_rfl).1.le) _
  refine ⟨F, hFP, hFM, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop L] with x hx
    simp [F, f, hx]
  · filter_upwards [eventually_ge_atTop L] with x hx
    refine ⟨deriv f x, (hdata x hx).1.le, ?_, fun y _ => ?_⟩
    · simpa only [F, ite_eq_left hx] using (hdata x hx).2.1
    · by_cases hy : L ≤ y
      · simpa only [F, ite_eq_left hx, ite_eq_left hy] using htangent hx hy
      · simp only [F, ite_eq_right hy, ite_eq_left hx]
        have h := htangent hx le_rfl
        have h' := mul_le_mul_of_nonpos_right (hfanti le_rfl hx hx)
          (sub_nonpos.mpr (le_of_not_ge hy))
        linarith only [h, h']

end BGW.Probability.TimeChange.FosterEstimates
