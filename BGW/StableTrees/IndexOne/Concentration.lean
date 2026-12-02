/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.LatticeConcentration
public import BGW.StableTrees.IndexOne.Tail

import BGW.StableTrees.IndexOne.ConcentrationAux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy-scale concentration for index-one walks

Uniform Fourier-integral and atom bounds at the exact non-strict-tail normalization of an
index-one integer step law, together with the two identifying scale asymptotics. The bounds
cover every sample size comparable to the scaling index within the stated factor-three range.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne

open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.RandomWalk
open scoped BigOperators

/-- A pointwise Cauchy-envelope estimate on the centered angular interval bounds the normalized
integral by `D*π/A`. The factor `2*π` is the exact change from period to angular frequency. -/
private theorem intervalIntegral_le_of_cauchy_weight
    (f : ℝ → ℝ) (hf : Continuous f) {A D : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D)
    (hbound : ∀ t : ℝ, |t| ≤ Real.pi →
      f t * (1 + (A * t / (2 * Real.pi)) ^ 2) ≤ D) :
    (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, f t) ≤ D * Real.pi / A := by
  have hg : Continuous (fun t : ℝ => D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) := by
    have hi : Continuous (fun t : ℝ => 1 + (A * t / (2 * Real.pi)) ^ 2) := by fun_prop
    exact continuous_const.mul (hi.inv₀ (fun t => ne_of_gt (by positivity)))
  have hmono : (∫ t in -Real.pi..Real.pi, f t) ≤
      ∫ t in -Real.pi..Real.pi, D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro t ht
    have hh := hbound t (abs_le.mpr ht)
    exact (le_div_iff₀ (by positivity : 0 < 1 + (A * t / (2 * Real.pi)) ^ 2)).mpr hh
  have hc : A / (2 * Real.pi) ≠ 0 := div_ne_zero hA.ne' Real.two_pi_pos.ne'
  have hi : (∫ t in -Real.pi..Real.pi, D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) =
      D * ((2 * Real.pi) * A⁻¹ *
        (Real.arctan (A / 2) - Real.arctan (-(A / 2)))) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ => (1 + y ^ 2)⁻¹) hc (a := -Real.pi) (b := Real.pi)
    rw [integral_inv_one_add_sq] at hsub
    rw [show (fun t : ℝ => (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) =
      (fun y : ℝ => (1 + y ^ 2)⁻¹) ∘ (fun t : ℝ => (A / (2 * Real.pi)) * t) by
        funext t
        simp only [Function.comp_apply]
        congr 2
        ring]
    change D * (∫ t in -Real.pi..Real.pi,
      (1 + (A / (2 * Real.pi) * t) ^ 2)⁻¹) = _
    rw [hsub]
    congr 2
    field_simp [hA.ne', Real.two_pi_pos.ne']
    congr 1 <;> field_simp [Real.pi_ne_zero]
  calc
    (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi, f t) ≤
        (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi,
          D * (1 + (A * t / (2 * Real.pi)) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 * Real.pi)⁻¹ * (D * ((2 * Real.pi) * A⁻¹ *
        (Real.arctan (A / 2) - Real.arctan (-(A / 2))))) := by rw [hi]
    _ ≤ (2 * Real.pi)⁻¹ * (D * ((2 * Real.pi) * A⁻¹ * Real.pi)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
      apply mul_le_mul_of_nonneg_left _ hD
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2 * Real.pi) * A⁻¹)
      linarith [Real.arctan_lt_pi_div_two (A / 2),
        Real.neg_pi_div_two_lt_arctan (-(A / 2))]
    _ = D * Real.pi / A := by field_simp [hA.ne', Real.two_pi_pos.ne']

/-- Powers of a nonnegative modulus are controlled by an exponential of its square defect,
including the cases `r = 0`, `j = 0`, and `r = 1`. -/
private theorem pow_le_exp_sq_defect {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    r ^ j ≤ Real.exp (-((j : ℝ) / 2) * (1 - r ^ 2)) := by
  by_cases hzero : r = 0
  · subst r
    cases j with
    | zero => simp
    | succ j => simpa using (Real.exp_pos (-(((j + 1 : ℕ) : ℝ) / 2))).le
  have hr0 : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
  have hh := Real.log_le_sub_one_of_pos (sq_pos_of_pos hr0)
  rw [Real.log_pow] at hh
  have hlog : Real.log r ≤ -(1 - r ^ 2) / 2 := by norm_num at hh; linarith
  calc
    r ^ j = Real.exp ((j : ℝ) * Real.log r) := by rw [Real.exp_nat_mul, Real.exp_log hr0]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
      nlinarith)

/-- A nonnegative exponential controls each polynomial with the corresponding factorial
constant, including `s = 0` and `q = 0`. -/
private theorem pow_mul_exp_neg_le_factorial {s : ℝ} (hs : 0 ≤ s) (q : ℕ) :
    s ^ q * Real.exp (-s) ≤ (q.factorial : ℝ) := by
  have hh := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp s hs q)
    (Real.exp_pos (-s)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  have hfac : 0 < (q.factorial : ℝ) := by positivity
  have heq : s ^ q / (q.factorial : ℝ) * Real.exp (-s) =
      (s ^ q * Real.exp (-s)) / (q.factorial : ℝ) := by ring
  rw [heq] at hh
  exact (div_le_iff₀ hfac).mp hh |>.trans_eq (one_mul _)

/-- Square-root exponential decay gives a uniform Cauchy envelope at scale `n*l²`. -/
private theorem cauchy_weight_of_sqrt_decay {n l κ x b : ℝ}
    (hn : 0 ≤ n) (hl : 0 ≤ l) (hκ : 0 < κ)
    (hb : b ≤ Real.exp (-κ * l * Real.sqrt (n * |x|))) :
    b * (1 + (n * l ^ 2 * x) ^ 2) ≤ 1 + 24 / κ ^ 4 := by
  let s := κ * l * Real.sqrt (n * |x|)
  have hs : 0 ≤ s := by positivity
  have hs4 : s ^ 4 = κ ^ 4 * (n * l ^ 2 * x) ^ 2 := by
    calc
      _ = κ ^ 4 * l ^ 4 * ((Real.sqrt (n * |x|)) ^ 2) ^ 2 := by dsimp [s]; ring
      _ = _ := by rw [Real.sq_sqrt (by positivity), mul_pow, sq_abs]; ring
  have hpoly := pow_mul_exp_neg_le_factorial hs 4
  norm_num at hpoly
  have hscaled : (n * l ^ 2 * x) ^ 2 * Real.exp (-s) ≤ 24 / κ ^ 4 := by
    calc
      _ = (s ^ 4 * Real.exp (-s)) / κ ^ 4 := by rw [hs4]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hpoly (by positivity)
  have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb' : b ≤ Real.exp (-s) := by simpa [s, neg_mul] using hb
  have hh := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 1 + (n * l ^ 2 * x) ^ 2 by positivity)
  nlinarith

/-- Linear exponential decay `b ≤ exp(-β * n)` gives a uniform Cauchy envelope for
`0 ≤ l ≤ 1` and `|x| ≤ 1`. -/
private theorem cauchy_weight_of_linear_decay {n l β x b : ℝ}
    (hn : 0 ≤ n) (hl : 0 ≤ l) (hl1 : l ≤ 1) (hβ : 0 < β) (hx : |x| ≤ 1)
    (hb : b ≤ Real.exp (-β * n)) :
    b * (1 + (n * l ^ 2 * x) ^ 2) ≤ 1 + 2 / β ^ 2 := by
  have hl2 : l ^ 2 ≤ 1 := by nlinarith
  have habs : |n * l ^ 2 * x| ≤ n := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ n * l ^ 2)]
    calc
      n * l ^ 2 * |x| ≤ n * 1 * 1 := by gcongr
      _ = n := by ring
  have hsq : (n * l ^ 2 * x) ^ 2 ≤ n ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hn).mpr habs
  have hpoly := pow_mul_exp_neg_le_factorial (show 0 ≤ β * n by positivity) 2
  norm_num at hpoly
  have hscaled : n ^ 2 * Real.exp (-(β * n)) ≤ 2 / β ^ 2 := by
    calc
      _ = ((β * n) ^ 2 * Real.exp (-(β * n))) / β ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hpoly (by positivity)
  have hexp : Real.exp (-(β * n)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hβ.le hn))
  have hb' : b ≤ Real.exp (-(β * n)) := by simpa only [neg_mul] using hb
  calc
    _ ≤ Real.exp (-(β * n)) * (1 + (n * l ^ 2 * x) ^ 2) :=
      mul_le_mul_of_nonneg_right hb' (by positivity)
    _ ≤ Real.exp (-(β * n)) * (1 + n ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ _ := by nlinarith

private theorem nonstrict_tail_pos_of_indexOne {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (x : ℝ) : 0 < ν.real {z : ℤ | x ≤ (z : ℝ)} := by
  apply (hν.tail_pos x).trans_le
  exact measureReal_mono (fun z hz => show x ≤ (z : ℝ) from hz.le) (measure_ne_top ν _)

/-- The exact tail-normalized scale is sublinear in `n`; finiteness of the first step moment is
obtained from `IsIndexOneStepLaw`. No local atom hypothesis is required. -/
theorem IsIndexOneStepLaw.tendsto_scale_div_nat
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0) := by
  have hat := hν.tendsto_scale_atTop ha
  have hmoment : Tendsto (fun n : ℕ => ∫ z : ℤ,
      if a n ≤ (z : ℝ) then (z : ℝ) else 0 ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun (n : ℕ) (z : ℤ) => if a n ≤ (z : ℝ) then (z : ℝ) else 0)
      (f := fun _ : ℤ => (0 : ℝ)) (fun z : ℤ => |(z : ℝ)|) (fun _ =>
        (measurable_of_countable _).aestronglyMeasurable) hν.integrable.norm (fun n =>
        ae_of_all _ (fun z => by by_cases hz : a n ≤ (z : ℝ) <;> simp [hz]))
        (ae_of_all _ (fun z => by
          apply tendsto_const_nhds.congr'
          filter_upwards [hat.eventually_gt_atTop (z : ℝ)] with n hn
          simp [not_le.mpr hn]))
    simpa only [integral_zero] using h
  have hprod : Tendsto (fun n : ℕ => a n * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hmoment
    · filter_upwards [hat.eventually_ge_atTop 0] with n hn
      exact mul_nonneg hn measureReal_nonneg
    · filter_upwards [hat.eventually_ge_atTop 0] with n hn
      rw [show (fun z : ℤ => if a n ≤ (z : ℝ) then (z : ℝ) else 0) =
        {z : ℤ | a n ≤ (z : ℝ)}.indicator (fun z => (z : ℝ)) by
          funext z; simp [Set.indicator]]
      rw [integral_indicator MeasurableSet.of_discrete]
      calc
        a n * ν.real {z : ℤ | a n ≤ (z : ℝ)} =
            ∫ z in {z : ℤ | a n ≤ (z : ℝ)}, a n ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in {z : ℤ | a n ≤ (z : ℝ)}, (z : ℝ) ∂ν := by
          exact setIntegral_mono_on (integrable_const _) hν.integrable.integrableOn
            MeasurableSet.of_discrete (fun z hz => hz)
  have hdiv := hprod.div ha one_ne_zero
  apply (show Tendsto (fun n : ℕ => (a n * ν.real {z : ℤ | a n ≤ (z : ℝ)}) /
      ((n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})) atTop (𝓝 0) by
    simpa only [Pi.div_def, zero_div] using hdiv).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have ht : ν.real {z : ℤ | a n ≤ (z : ℝ)} ≠ 0 :=
    (nonstrict_tail_pos_of_indexOne hν (a n)).ne'
  field_simp

/-- Every exactly tail-normalized scale is asymptotic to `n*L(a n)` for every positive,
measurable slowly varying local model. -/
theorem IsIndexOneStepLaw.tendsto_scale_div_nat_mul
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => a n / ((n : ℝ) * L (a n))) atTop (𝓝 1) := by
  have hat := hν.tendsto_scale_atTop ha
  have htail := (nonstrictTail_div_local_tendsto_one ν hpos hLmeas hLsv hlocal).comp hat
  have hprod := ha.mul ((tendsto_const_nhds (x := (1 : ℝ))).div htail one_ne_zero)
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hprod (by norm_num)
  simp only [Function.comp_def, Pi.div_def, one_div, one_mul, div_one] at hinv
  apply hinv.congr'
  filter_upwards [hat.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n han hn
  have hT := (nonstrict_tail_pos_of_indexOne hν (a n)).ne'
  have hLa := (hpos _ han).ne'
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  field_simp [hT, hLa, han.ne', hnR.ne']

/-- Potter comparison `L v / L u ≤ C * (v/u) ^ (1/2 : ℝ)` for `N ≤ u ≤ v`, followed by
the scale asymptotic, yields square-root exponential decay in the middle-frequency region.
The intended regime is `N > 0`. For `N ≤ 0` the hypothesis also constrains `u ≤ 0`, where
`L` is unconstrained, which only strengthens it. The premise `hn` is redundant because
`hscale` and `hA` imply it. Both are retained in this verbatim donor statement. -/
private theorem berger_middle_decay {L : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 < x → 0 < L x) {c C N A : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hA : 0 < A)
    (hpot : ∀ u v : ℝ, N ≤ u → u ≤ v → L v / L u ≤ C * (v / u) ^ (1 / 2 : ℝ))
    {n j : ℕ} (hn : 0 < n) (hnj : n ≤ 3 * j) (hscale : A / 2 ≤ (n : ℝ) * L A)
    {x r : ℝ} (hr : 0 ≤ r) (hx : 0 < |x|) (hxa : 1 / A ≤ |x|)
    (hxN : N ≤ 1 / |x|) (hdef : c * |x| * L (1 / |x|) ≤ 1 - r ^ 2) :
    r ^ j ≤ Real.exp (-(c / (12 * C)) * Real.sqrt (A * |x|)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hua : 1 / |x| ≤ A := (div_le_iff₀ hx).mpr
    (by have := (div_le_iff₀ hA).mp hxa; nlinarith)
  have hLu : 0 < L (1 / |x|) := hpos _ (by positivity)
  have hLA : 0 < L A := hpos _ hA
  have hdef0 : 0 ≤ 1 - r ^ 2 :=
    (by positivity : 0 ≤ c * |x| * L (1 / |x|)).trans hdef
  have hp := hpot (1 / |x|) A hxN hua
  have hdiv : A / (1 / |x|) = A * |x| := by simp [div_eq_mul_inv]
  rw [hdiv, ← Real.sqrt_eq_rpow] at hp
  have hcomp : L A ≤ C * Real.sqrt (A * |x|) * L (1 / |x|) :=
    (div_le_iff₀ hLu).mp hp
  have hs : (Real.sqrt (A * |x|)) ^ 2 = A * |x| := Real.sq_sqrt (by positivity)
  have he : c / (12 * C) * Real.sqrt (A * |x|) ≤
      (j : ℝ) / 2 * (1 - r ^ 2) := by
    calc
      _ = A / 2 * (c / (6 * C * A) * Real.sqrt (A * |x|)) := by
        field_simp
        ring
      _ ≤ ((n : ℝ) * L A) * (c / (6 * C * A) * Real.sqrt (A * |x|)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = c / (6 * C) * ((n : ℝ) / A) * Real.sqrt (A * |x|) * L A := by
        field_simp
      _ ≤ c / (6 * C) * ((n : ℝ) / A) * Real.sqrt (A * |x|) *
          (C * Real.sqrt (A * |x|) * L (1 / |x|)) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = (n : ℝ) / 6 * (c * |x| * L (1 / |x|)) := by
        calc
          _ = c / (6 * C) * ((n : ℝ) / A) * C * L (1 / |x|) *
              (Real.sqrt (A * |x|)) ^ 2 := by ring
          _ = _ := by rw [hs]; field_simp
      _ ≤ (n : ℝ) / 6 * (1 - r ^ 2) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      _ ≤ (j : ℝ) / 2 * (1 - r ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hdef0
        have hh : (n : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hnj
        linarith
  exact (pow_le_exp_sq_defect hr j).trans (Real.exp_le_exp.mpr (by linarith))

example : (0 : ℝ) ^ 0 ≤ Real.exp (-((0 : ℕ) / 2) * (1 - (0 : ℝ) ^ 2)) :=
  pow_le_exp_sq_defect le_rfl 0

example : (0 : ℝ) ^ 1 ≤ Real.exp (-((1 : ℕ) / 2) * (1 - (0 : ℝ) ^ 2)) :=
  pow_le_exp_sq_defect le_rfl 1

example : (1 : ℝ) ^ 3 ≤ Real.exp (-((3 : ℕ) / 2) * (1 - (1 : ℝ) ^ 2)) :=
  pow_le_exp_sq_defect zero_le_one 3

example : (0 : ℝ) ^ 0 * Real.exp (-0) ≤ (Nat.factorial 0 : ℝ) :=
  pow_mul_exp_neg_le_factorial le_rfl 0

example : (0 : ℝ) ^ 1 ≤
    Real.exp (-(1 / (12 * 1)) * Real.sqrt (1 * |(1 : ℝ)|)) := by
  have hpot : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      (1 : ℝ) / 1 ≤ 1 * (v / u) ^ (1 / 2 : ℝ) := by
    intro u v hu huv
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have hge : 1 ≤ v / u := (one_le_div₀ hu0).mpr huv
    simpa using Real.one_le_rpow hge (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h := berger_middle_decay (L := fun _ => (1 : ℝ)) (fun _ _ => one_pos)
    (c := 1) (C := 1) (N := 1) (A := 1) one_pos one_pos one_pos hpot
    (n := 1) (j := 1) one_pos (by norm_num) (by norm_num) (r := 0) le_rfl
    (x := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

private theorem slow_potter_upper_half {L : ℝ → ℝ} (hmeas : Measurable L)
    (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hL : SlowlyVarying L) :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ u v : ℝ, N ≤ u → u ≤ v →
      L v / L u ≤ C * (v / u) ^ (1 / 2 : ℝ) := by
  obtain ⟨T, _, hp, hT⟩ := SlowVariation.slow_log_potter hmeas
    (fun x hx => (hpos x hx).le) hL (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨Real.exp (1 / 2 : ℝ), Real.exp T, Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro x y hx hxy
  have hx0 : 0 < x := (Real.exp_pos T).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hyx0 : 0 < y / x := div_pos hy0 hx0
  have ht : T ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hr : 0 ≤ Real.log (y / x) := Real.log_nonneg ((one_le_div₀ hx0).2 hxy)
  have hlogx : Real.exp (Real.log x) = x := Real.exp_log hx0
  have hexpy : Real.exp (Real.log x + Real.log (y / x)) = y := by
    rw [Real.exp_add, hlogx, Real.exp_log hyx0, mul_div_cancel₀ _ hx0.ne']
  have hLx : 0 < L x := hpos _ hx0
  have hLy : 0 < L y := hpos _ hy0
  have heq : L y / L x = Real.exp (Real.log (L y) - Real.log (L x)) := by
    rw [Real.exp_sub, Real.exp_log hLy, Real.exp_log hLx]
  have hh := abs_le.1 (hT (Real.log x) ht (Real.log (y / x)) hr)
  simp only [hexpy, hlogx] at hh
  rw [heq]
  calc
    Real.exp (Real.log (L y) - Real.log (L x)) ≤
        Real.exp ((1 / 2 : ℝ) * (Real.log (y / x) + 1)) := Real.exp_le_exp.2 hh.2
    _ = Real.exp (1 / 2 : ℝ) * (y / x) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hyx0, ← Real.exp_add]
      congr 1
      ring

private theorem consecutive_positive_atoms_of_local (ν : Measure ℤ) {L : ℝ → ℝ}
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1)) :
    ∃ a : ℤ, 0 < ν.real {a} ∧ 0 < ν.real {a + 1} := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlocal.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hpos (n : ℕ) (hn : K ≤ n) : 0 < ν.real {z : ℤ | z = (n : ℤ)} := by
    have hr := hK n hn
    have hne : ν.real {z : ℤ | z = (n : ℤ)} ≠ 0 := by
      intro hz
      rw [hz, zero_div] at hr
      exact (lt_irrefl _ hr)
    exact lt_of_le_of_ne measureReal_nonneg hne.symm
  refine ⟨(K : ℤ), ?_, ?_⟩
  · simpa only [Set.ofPred_eq_eq_singleton] using hpos K le_rfl
  · simpa only [Set.ofPred_eq_eq_singleton, Nat.cast_add, Nat.cast_one] using
      hpos (K + 1) (Nat.le_succ K)

/-- The normalized angular Fourier integral is uniformly `B/a n` for all `j` with `n ≤ 3*j`, with
a positive constant and a threshold at least one. The proof uses the three frequency regions.
The positive `-1` atom is redundant but retained. In particular `a n > 0` for `n ≥ M`. -/
theorem cauchy_integerCharFun_integral_bound
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1})
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    ∃ B : ℝ, 0 < B ∧ ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, M ≤ n →
      ∀ j : ℕ, n ≤ 3 * j →
        (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi,
          ‖integerCharFun ν t‖ ^ j) ≤ B / a n := by
  obtain ⟨c, hc, x₀, hx₀, hsmall⟩ := integerCharFun_smallFrequency ν hpos hLmeas hLsv
    hlocal hminus
  obtain ⟨C, N, hC, hN, hpot⟩ := slow_potter_upper_half hLmeas hpos hLsv
  let δ := min x₀ (min (1 / N) (1 / 2))
  have hδ : 0 < δ := lt_min hx₀ (lt_min (by positivity) (by norm_num))
  have hδx₀ : δ ≤ x₀ := min_le_left _ _
  have hδN : δ ≤ 1 / N := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨K, hKa, hKb⟩ := consecutive_positive_atoms_of_local ν hlocal
  obtain ⟨ρ, hρ0, hρ1, hgap⟩ := integerCharFun_spectralGap ν hKa hKb δ hδ
  have hρsq : ρ ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ hρ0 zero_le_one).mpr hρ1
  let κ := c / (12 * C)
  let β := (1 - ρ ^ 2) / 6
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  let D := 2 + (1 + 24 / κ ^ 4) + (1 + 2 / β ^ 2)
  have hDm : 1 + 24 / κ ^ 4 ≤ D := by
    have hh : 0 ≤ 2 / β ^ 2 := by positivity
    dsimp [D]
    linarith
  have hDo : 1 + 2 / β ^ 2 ≤ D := by
    have hh : 0 ≤ 24 / κ ^ 4 := by positivity
    dsimp [D]
    linarith
  have hD2 : 2 ≤ D := by
    have hh : 0 ≤ 2 / β ^ 2 := by positivity
    have hh' : 0 ≤ 24 / κ ^ 4 := by positivity
    dsimp [D]
    linarith
  have hat := hν.tendsto_scale_atTop ha
  have hsub := hν.tendsto_scale_div_nat ha
  have hscale := hν.tendsto_scale_div_nat_mul hpos hLmeas hLsv hlocal ha
  have hevent : ∀ᶠ n : ℕ in atTop,
      0 < a n ∧ a n / 2 ≤ (n : ℝ) * L (a n) ∧ a n ≤ (n : ℝ) := by
    filter_upwards [hat.eventually_gt_atTop 0,
      hscale.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      hsub.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_gt_atTop 0] with n han hsc hsn hn
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hLa : 0 < L (a n) := hpos _ han
    refine ⟨han, ?_, ?_⟩
    · have hh := (div_lt_iff₀ (mul_pos hnR hLa)).mp hsc
      nlinarith
    · have hh := (div_lt_iff₀ hnR).mp hsn
      simpa using hh.le
  obtain ⟨K', hK'⟩ := eventually_atTop.mp hevent
  refine ⟨D * Real.pi, by positivity, max K' 1, le_max_right _ _, ?_⟩
  intro n hn j hnj
  have hn0 : 0 < n := (le_max_right K' 1).trans hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  obtain ⟨ha0, hascale, han⟩ := hK' n ((le_max_left K' 1).trans hn)
  have hcont : Continuous (integerCharFun ν) := by
    unfold integerCharFun
    exact continuous_charFun
  apply intervalIntegral_le_of_cauchy_weight
    (fun t => ‖integerCharFun ν t‖ ^ j) (hcont.norm.pow j) ha0 (by linarith : 0 ≤ D)
  intro t ht
  let x := t / (2 * Real.pi)
  have htx : 2 * Real.pi * x = t := by dsimp [x]; field_simp [Real.two_pi_pos.ne']
  have ht' : |2 * Real.pi * x| ≤ Real.pi := by rwa [htx]
  have hxb : |x| ≤ 1 / 2 := by
    calc
      |x| = |2 * Real.pi * x| / (2 * Real.pi) := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        field_simp [Real.two_pi_pos.ne']
      _ ≤ Real.pi / (2 * Real.pi) :=
        div_le_div_of_nonneg_right ht' (by positivity)
      _ = 1 / 2 := by field_simp [Real.two_pi_pos.ne']
  rw [← htx]
  have hr0 : 0 ≤ ‖integerCharFun ν (2 * Real.pi * x)‖ := norm_nonneg _
  have hr1 : ‖integerCharFun ν (2 * Real.pi * x)‖ ≤ 1 := by
    simpa [integerCharFun] using
      (norm_charFun_le_one (μ := Measure.map (fun z : ℤ => (z : ℝ)) ν) (2 * Real.pi * x))
  by_cases hnear : |x| ≤ 1 / a n
  · have hnx : a n * |x| ≤ 1 := by
      have hh := (le_div_iff₀ ha0).mp hnear
      nlinarith
    have habs : |a n * x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ha0.le]
      simpa only [abs_of_nonneg (abs_nonneg x)] using hnx
    have hsq : (a n * x) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr habs
    have hp : ‖integerCharFun ν (2 * Real.pi * x)‖ ^ j ≤ 1 := pow_le_one₀ hr0 hr1
    have hh := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ 1 + (a n * (2 * Real.pi * x) / (2 * Real.pi)) ^ 2 by positivity)
    have hxweight : a n * (2 * Real.pi * x) / (2 * Real.pi) = a n * x := by
      field_simp [Real.two_pi_pos.ne']
    rw [hxweight] at hh
    rw [hxweight]
    calc
      _ ≤ 1 * (1 + (a n * x) ^ 2) := hh
      _ ≤ 2 := by nlinarith only [hsq]
      _ ≤ D := hD2
  · have hx : 0 < |x| := (by positivity : (0 : ℝ) < 1 / a n).trans (lt_of_not_ge hnear)
    by_cases hmiddle : |x| ≤ δ
    · have hxN : N ≤ 1 / |x| := (le_div_iff₀ hx).mpr (by
        have hh := (le_div_iff₀ hN).mp (hmiddle.trans hδN)
        nlinarith)
      have hdec := berger_middle_decay hpos hc hC ha0 hpot hn0 hnj hascale hr0 hx
        (le_of_not_ge hnear) hxN (hsmall x hx (hmiddle.trans hδx₀))
      have hw := cauchy_weight_of_sqrt_decay (n := a n) (l := 1) (κ := κ)
        (x := x) (b := ‖integerCharFun ν (2 * Real.pi * x)‖ ^ j)
        ha0.le zero_le_one hκ (by simpa [κ] using hdec)
      have hweight := hw.trans hDm
      have hxweight : a n * (2 * Real.pi * x) / (2 * Real.pi) = a n * x := by
        field_simp [Real.two_pi_pos.ne']
      rw [hxweight]
      simpa only [one_pow, mul_one] using hweight
    · have hrgap := hgap x (le_of_not_ge hmiddle) hxb
      have hdec : ‖integerCharFun ν (2 * Real.pi * x)‖ ^ j ≤
          Real.exp (-β * (n : ℝ)) := by
        calc
          _ ≤ ρ ^ j := pow_le_pow_left₀ hr0 hrgap j
          _ ≤ Real.exp (-((j : ℝ) / 2) * (1 - ρ ^ 2)) := pow_le_exp_sq_defect hρ0 j
          _ ≤ _ := Real.exp_le_exp.mpr (by
            have hnjR : (n : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hnj
            have hh := mul_le_mul_of_nonneg_right hnjR (sub_nonneg.mpr hρsq.le)
            dsimp [β]
            nlinarith)
      let l := Real.sqrt (a n / (n : ℝ))
      have hl0 : 0 ≤ l := Real.sqrt_nonneg _
      have hl1 : l ≤ 1 := by
        dsimp [l]
        rw [Real.sqrt_le_one]
        exact (div_le_iff₀ hnR).mpr (by simpa using han)
      have hnl : (n : ℝ) * l ^ 2 = a n := by
        dsimp [l]
        rw [Real.sq_sqrt (div_nonneg ha0.le hnR.le)]
        field_simp
      have hw := cauchy_weight_of_linear_decay (n := (n : ℝ)) (l := l) (β := β)
        (x := x) (b := ‖integerCharFun ν (2 * Real.pi * x)‖ ^ j) hnR.le hl0 hl1 hβ
        (hxb.trans (by norm_num)) hdec
      rw [hnl] at hw
      have hweight := hw.trans hDo
      have hxweight : a n * (2 * Real.pi * x) / (2 * Real.pi) = a n * x := by
        field_simp [Real.two_pi_pos.ne']
      rwa [hxweight]

/-- Every integer atom of the index-one walk has uniform Cauchy-scale upper bound `C/a n`.
Span one is derived from the local model, not assumed. The positive `-1` atom is redundant
but retained. In particular `a n > 0` for `n ≥ N`. -/
theorem IsIndexOneStepLaw.intWalk_concentration_scale
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1})
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ j : ℕ, n ≤ 3 * j → 3 * j ≤ 3 * n →
        ∀ z : ℤ, intWalkProb ν j z ≤ C / a n := by
  obtain ⟨C, hC, N, hN, hbound⟩ := cauchy_integerCharFun_integral_bound hν hpos hLmeas
    hLsv hlocal hminus ha
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn j hnj hjn z
  exact (intWalk_atom_le_integral_norm_integerCharFun ν j z).trans
    (hbound n hn j hnj)

/-- Product-measure form for `j` i.i.d. `ν`-steps: the measure is
`(Measure.pi fun _ : Fin j => ν).real {ω | ∑ i, ω i = z}`. The endpoint `z` is arbitrary,
and the positive constant and sample-size range are `n ≤ 3*j ≤ 3*n`, `N ≤ n`. The positive
`-1` atom is redundant but retained. -/
theorem IsIndexOneStepLaw.pi_sum_concentration_scale
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1})
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ j : ℕ, n ≤ 3 * j → 3 * j ≤ 3 * n →
        ∀ z : ℤ, (Measure.pi fun _ : Fin j => ν).real
          {ω | ∑ i, ω i = z} ≤ C / a n := by
  obtain ⟨C, hC, N, hN, hbound⟩ := hν.intWalk_concentration_scale hpos hLmeas hLsv
    hlocal hminus ha
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn j hnj hjn z
  have heq : (Measure.pi fun _ : Fin j => ν).real {ω | ∑ i, ω i = z} =
      intWalkProb ν j z := by
    rw [intWalkProb, measureReal_def, measureReal_def, ← map_sum_pi_eq_intWalk ν j,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    rfl
  rw [heq]
  exact hbound n hn j hnj hjn z

end BGW.StableTrees.IndexOne
