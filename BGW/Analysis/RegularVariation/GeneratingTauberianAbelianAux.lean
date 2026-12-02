/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.SlowVariation

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Abelian estimates for ordinary generating functions

Integration over the natural-floor intervals gives a geometric series with an exponential
kernel. Uniform convergence and Potter bounds control its slowly varying coefficients.
-/

@[expose] public section

open Filter MeasureTheory Set Function
open BGW.Analysis.RegularVariation.SlowVariation
open scoped Topology

namespace BGW.Analysis.RegularVariation.WienerHopfTauberian

/-- Slow variation also applies along varying scales tending to a positive constant. -/
theorem tendsto_slow_ratio {h y : ℝ → ℝ} (hmeas : Measurable h)
    (hnn : ∀ x, 0 < x → 0 ≤ h x) (hh : SlowlyVarying h) {a : ℝ} (ha : 0 < a)
    (hy : Tendsto (fun x => y x / x) atTop (𝓝 a)) :
    Tendsto (fun x => h (y x) / h x) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨X, hX⟩ := slow_uniform_convergence hmeas hnn hh (a := a / 2) (b := 2 * a)
    (half_pos ha) (by linarith) hε
  have hc : Icc (a / 2) (2 * a) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hy.eventually hc, eventually_ge_atTop X, eventually_gt_atTop (0 : ℝ)]
    with x hx hXx hx0
  simpa [Real.dist_eq, div_mul_cancel₀ _ hx0.ne'] using hX x hXx (y x / x) hx

private theorem slow_potter_half {h : ℝ → ℝ} (hmeas : Measurable h)
    (hnn : ∀ x, 0 < x → 0 ≤ h x) (hh : SlowlyVarying h) :
    ∃ X ≥ 1, ∀ x ≥ X, ∀ y ≥ X, 0 < h x ∧
      h y / h x ≤ Real.exp (1 / 2) * ((y / x) ^ (1 / 2 : ℝ) + (y / x) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨T, _, hp, hT⟩ := slow_log_potter hmeas hnn hh
    (show 0 < (1 / 2 : ℝ) by norm_num)
  refine ⟨max 1 (Real.exp T), le_max_left _ _, ?_⟩
  intro x hx y hy
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hy0 : 0 < y := zero_lt_one.trans_le ((le_max_left _ _).trans hy)
  have hTx := (Real.le_log_iff_exp_le hx0).2 ((le_max_right _ _).trans hx)
  have hTy := (Real.le_log_iff_exp_le hy0).2 ((le_max_right _ _).trans hy)
  have hpx : 0 < h x := by simpa [Real.exp_log hx0] using hp (Real.log x) hTx
  have hpy : 0 < h y := by simpa [Real.exp_log hy0] using hp (Real.log y) hTy
  have heq : h y / h x = Real.exp (Real.log (h y) - Real.log (h x)) := by
    rw [Real.exp_sub, Real.exp_log hpx, Real.exp_log hpy]
  refine ⟨hpx, ?_⟩
  rw [heq]
  rcases le_total x y with hxy | hyx
  · have hdiff := hT (Real.log x) hTx (Real.log y - Real.log x)
      (sub_nonneg.mpr (Real.log_le_log hx0 hxy))
    simp only [add_sub_cancel, Real.exp_log hx0, Real.exp_log hy0] at hdiff
    have hlog : Real.log (h y) - Real.log (h x) ≤
        1 / 2 + Real.log (y / x) * (1 / 2) := by
      rw [Real.log_div hy0.ne' hx0.ne']
      linarith [(abs_le.mp hdiff).2]
    apply (Real.exp_le_exp.mpr hlog).trans
    rw [Real.exp_add, ← Real.rpow_def_of_pos (div_pos hy0 hx0)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hdiff := hT (Real.log y) hTy (Real.log x - Real.log y)
      (sub_nonneg.mpr (Real.log_le_log hy0 hyx))
    simp only [add_sub_cancel, Real.exp_log hx0, Real.exp_log hy0] at hdiff
    have hlog : Real.log (h y) - Real.log (h x) ≤
        1 / 2 + Real.log (y / x) * (-(1 / 2)) := by
      rw [Real.log_div hy0.ne' hx0.ne']
      linarith [(abs_le.mp hdiff).1]
    apply (Real.exp_le_exp.mpr hlog).trans
    rw [Real.exp_add, ← Real.rpow_def_of_pos (div_pos hy0 hx0)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

private theorem exp_floor_integral {c : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t => c ⌊t * x⌋₊ * Real.exp (-t)) (Ioi (0 : ℝ))) :
    (∫ t in Ioi (0 : ℝ), c ⌊t * x⌋₊ * Real.exp (-t)) =
      (1 - Real.exp (-1 / x)) * ∑' n : ℕ, c n * Real.exp (-1 / x) ^ n := by
  let I (n : ℕ) := Ico ((n : ℝ) / x) (((n : ℝ) + 1) / x)
  have hI (t : ℝ) (n : ℕ) : t ∈ I n ↔ 0 ≤ t ∧ ⌊t * x⌋₊ = n := by
    constructor
    · intro ht
      have ht0 : 0 ≤ t := (by positivity : 0 ≤ (n : ℝ) / x).trans ht.1
      refine ⟨ht0, (Nat.floor_eq_iff (mul_nonneg ht0 hx.le)).2 ⟨?_, ?_⟩⟩
      · exact (div_le_iff₀ hx).1 ht.1
      · exact (lt_div_iff₀ hx).1 ht.2
    · rintro ⟨ht0, hn⟩
      have hn' := (Nat.floor_eq_iff (mul_nonneg ht0 hx.le)).1 hn
      exact ⟨(div_le_iff₀ hx).2 hn'.1, (lt_div_iff₀ hx).2 hn'.2⟩
  have hu : (⋃ n, I n) = Ici (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, hI, mem_Ici]
    exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨_, ht, rfl⟩⟩
  have hd : Pairwise (Disjoint on I) := by
    intro m n hmn
    exact Set.disjoint_left.2 fun t htm htn =>
      hmn (((hI t m).1 htm).2.symm.trans ((hI t n).1 htn).2)
  have hfi : IntegrableOn (fun t => c ⌊t * x⌋₊ * Real.exp (-t)) (⋃ n, I n) :=
    hu.symm ▸ Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  rw [← integral_Ici_eq_integral_Ioi, ← hu, integral_iUnion (fun _ => measurableSet_Ico) hd hfi,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [setIntegral_congr_fun measurableSet_Ico
    (fun t ht => by rw [((hI t n).1 ht).2]), integral_const_mul]
  have hexp (b : ℝ) : (∫ t in Ici b, Real.exp (-t)) = Real.exp (-b) := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) b
  rw [← intervalIntegral.integral_Ici_sub_Ici
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (by simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) ((n : ℝ) / x)))
    (div_le_div_of_nonneg_right (by linarith) hx.le), hexp, hexp]
  have hpow : Real.exp (-((n : ℝ) / x)) = Real.exp (-1 / x) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [show -(((n : ℝ) + 1) / x) = -((n : ℝ) / x) + (-1 / x) by ring,
    Real.exp_add, hpow]
  ring

/-- With the exponential base, integration of the scaled coefficient step function gives
the normalized Abelian limit for slowly varying coefficients. -/
theorem tendsto_exponential_series_div {c : ℕ → ℝ} {h : ℝ → ℝ}
    (hmeas : Measurable h) (hnn : ∀ x, 0 < x → 0 ≤ h x) (hh : SlowlyVarying h)
    (hc : Tendsto (fun n : ℕ => c n / h n) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-1 / x)) *
      (∑' n : ℕ, c n * Real.exp (-1 / x) ^ n) / h x) atTop (𝓝 1) := by
  let f (x t : ℝ) := (c ⌊t * x⌋₊ / h x) * Real.exp (-t)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hfm (x : ℝ) : AEStronglyMeasurable (f x) μ := by
    exact (((measurable_of_countable c).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const x))).div_const (h x) |>.mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  have hpt : ∀ᵐ t ∂μ, Tendsto (fun x => f x t) atTop (𝓝 (Real.exp (-t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hfloor : Tendsto (fun x : ℝ => ⌊t * x⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ht0)
    have hratio := tendsto_nat_floor_mul_div_atTop (R := ℝ) ht0.le
    have hslow := tendsto_slow_ratio hmeas hnn hh ht0 hratio
    have hpos : ∀ᶠ n : ℕ in atTop, h n ≠ 0 := by
      filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with n hn he
      simp [he] at hn
    apply (show Tendsto (fun x : ℝ => (c ⌊t * x⌋₊ / h ⌊t * x⌋₊) *
        (h ⌊t * x⌋₊ / h x) * Real.exp (-t)) atTop (𝓝 (Real.exp (-t))) by
      simpa using ((hc.comp hfloor).mul hslow).mul_const (Real.exp (-t))).congr'
    filter_upwards [hfloor.eventually hpos] with x hx
    dsimp [f]
    rw [div_mul_div_cancel₀ hx]
  obtain ⟨X, hX, hp⟩ := slow_potter_half hmeas hnn hh
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hc.norm.eventually (gt_mem_nhds (show ‖(1 : ℝ)‖ < 2 by norm_num)))
  obtain ⟨M, hM⟩ := exists_nat_ge X
  let B := max N (max M 1)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ n < B, |c n| ≤ K := by
    refine ⟨∑ n ∈ Finset.range B, |c n|, fun n hn => ?_⟩
    exact Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_range.mpr hn)
  let C := 4 * Real.exp (1 / 2) + |K| * (B : ℝ) ^ (1 / 2 : ℝ)
  let b (t : ℝ) := C * (t ^ (1 / 2 : ℝ) * Real.exp (-t) +
    t ^ (-(1 / 2) : ℝ) * Real.exp (-t))
  have hbint : Integrable b μ := by
    apply Integrable.const_mul _ C
    apply Integrable.add
    · simpa [μ, IntegrableOn] using integrableOn_rpow_mul_exp_neg_rpow
        (s := (1 / 2 : ℝ)) (p := 1) (by norm_num) one_pos
    · simpa [μ, IntegrableOn] using integrableOn_rpow_mul_exp_neg_rpow
        (s := (-(1 / 2) : ℝ)) (p := 1) (by norm_num) one_pos
  have hbound : ∀ᶠ x in atTop, ∀ᵐ t ∂μ, ‖f x t‖ ≤ b t := by
    have hgrow := slow_rpow_mul_tendsto_atTop hmeas hnn hh (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [eventually_ge_atTop X, hgrow.eventually_ge_atTop 1] with x hx hg
    have hx0 := zero_lt_one.trans_le (hX.trans hx)
    have hhx := (hp x hx x hx).1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    let n := ⌊t * x⌋₊
    change ‖(c n / h x) * Real.exp (-t)‖ ≤ b t
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [b]
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    by_cases hn : B ≤ n
    · have hnX : X ≤ n := hM.trans (by exact_mod_cast
        (le_trans (le_trans (le_max_left M 1) (le_max_right N (max M 1))) hn))
      have hnc : 0 < (n : ℝ) := by linarith [hX]
      have hhcn := (hp _ hnX _ hnX).1
      have hnx : (n : ℝ) / x ≤ t :=
        (div_le_iff₀ hx0).2 (Nat.floor_le (mul_nonneg ht0.le hx0.le))
      have hn1 : (1 : ℝ) ≤ n := hX.trans hnX
      have hnt : t / 2 ≤ (n : ℝ) / x := by
        have := Nat.lt_floor_add_one (t * x)
        rw [div_le_div_iff₀ (by norm_num) hx0]
        change t * x ≤ (n : ℝ) * 2
        linarith
      have hratio1 := Real.rpow_le_rpow (div_nonneg hnc.le hx0.le) hnx
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hratio2 : ((n : ℝ) / x) ^ (-(1 / 2) : ℝ) ≤
          2 * t ^ (-(1 / 2) : ℝ) := by
        calc
          _ ≤ (t / 2) ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hnt (by norm_num)
          _ = t ^ (-(1 / 2) : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow ht0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              div_inv_eq_mul]
          _ ≤ _ := by
            rw [mul_comm 2]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      rw [← div_mul_div_cancel₀ hhcn.ne', abs_mul,
        abs_of_nonneg (div_nonneg hhcn.le hhx.le)]
      have hboundc := (hN n ((le_max_left _ _).trans hn)).le
      have hpot := (hp x hx n hnX).2
      have hexp : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
      have hc1 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
      have hc2 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
      calc
        _ ≤ 2 * (h n / h x) := mul_le_mul_of_nonneg_right hboundc (by positivity)
        _ ≤ 2 * (Real.exp (1 / 2) *
            (t ^ (1 / 2 : ℝ) + 2 * t ^ (-(1 / 2) : ℝ))) := by
          gcongr
          exact hpot.trans (mul_le_mul_of_nonneg_left (add_le_add hratio1 hratio2) hexp)
        _ ≤ _ := by
          have hK0 : 0 ≤ |K| * (B : ℝ) ^ (1 / 2 : ℝ) := by positivity
          dsimp [C]
          nlinarith
    · have hnt : t * x < B := (Nat.lt_floor_add_one (t * x)).trans_le
        (by exact_mod_cast (show n + 1 ≤ B by omega))
      have hpow : x ^ (1 / 2 : ℝ) ≤ (B : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) := by
        have hxt : x ≤ (B : ℝ) / t :=
          ((lt_div_iff₀ ht0).2 (by simpa [mul_comm] using hnt)).le
        have he := Real.rpow_le_rpow hx0.le hxt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) ht0.le]
        exact he
      have hinv : (h x)⁻¹ ≤ x ^ (1 / 2 : ℝ) :=
        (inv_le_iff_one_le_mul₀ hhx).2 (by simpa [mul_comm] using hg)
      rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hhx.le)]
      calc
        _ ≤ |K| * ((B : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul ((hK n (lt_of_not_ge hn)).trans (le_abs_self _))
            (hinv.trans hpow) (by positivity) (abs_nonneg _)
        _ ≤ _ := by
          have hc0 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
          have hc1 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
          have hc2 : 0 ≤ |K| * (B : ℝ) ^ (1 / 2 : ℝ) := by positivity
          dsimp [C]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlim := tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall hfm) hbound hbint hpt
  have he : (∫ t in Ioi (0 : ℝ), Real.exp (-t)) = 1 := by
    simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  change Tendsto (fun x => ∫ t, f x t ∂μ) atTop
    (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-t))) at hlim
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hfx := hbint.mono' (hfm x) hx
  have hEq := exp_floor_integral (c := fun n => c n / h x) hx0 hfx
  simp only [f, μ, hEq]
  rw [mul_div_assoc, div_eq_mul_inv (∑' n : ℕ, c n * Real.exp (-1 / x) ^ n),
    ← tsum_mul_right]
  congr 1
  apply tsum_congr
  intro n
  ring

end BGW.Analysis.RegularVariation.WienerHopfTauberian
