/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompoundPoisson.Transforms
public import BGW.Probability.LaplaceContinuity
public import BGW.StableTrees.IndexOne.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncation of the index-one Lévy kernel

This file introduces the cutoffs of the index-one Lévy measure and its exact compensating
shifts, proves the finite-measure support property, converts between
uncompensated and compensated truncated kernels, and passes to the cutoff limit.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BGW.StableTrees.IndexOne

open BGW.Probability

noncomputable section

/-- The sequential cutoff `ε_n = 1/((n : ℝ) + 1)`, hence `ε₀ = 1`. -/
noncomputable def truncLevel (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma truncLevel_pos (n : ℕ) : 0 < truncLevel n := by
  exact Nat.one_div_pos_of_nat

private lemma integrableOn_one_div_sq {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Ioi ε) := by
  have hp : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hε
  apply hp.congr_fun
  · intro x hx
    dsimp only
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (hε.trans hx).le,
      Real.rpow_natCast]
    simp [one_div]
  · exact measurableSet_Ioi

/-- The truncated index-one Lévy measure `1_{x > ε_n} x^{-2} dx`, packaged
with its finiteness proof. Its mass is `1/ε_n = n + 1`. -/
noncomputable def levyOneTrunc (n : ℕ) : FiniteMeasure ℝ :=
  ⟨(volume.restrict (Ioi (truncLevel n))).withDensity
      (fun x : ℝ => ENNReal.ofReal (1 / x ^ 2)),
    isFiniteMeasure_withDensity_ofReal (by
      exact (integrableOn_one_div_sq (truncLevel_pos n)).hasFiniteIntegral)⟩

/-- The exact compensating shift
`d_n = log ε_n + γ_E - 1`; in particular `d₀ = γ_E - 1`. -/
noncomputable def truncShift (n : ℕ) : ℝ :=
  Real.log (truncLevel n) + Real.eulerMascheroniConstant - 1

/-- The truncated law charges no negative jump, as the Laplace transform formula
`BGW.Probability.integral_exp_neg_mul_compoundPoissonShift` requires. -/
theorem levyOneTrunc_Iio_zero (n : ℕ) :
    (levyOneTrunc n : Measure ℝ) (Iio 0) = 0 := by
  change (((volume.restrict (Ioi (truncLevel n))).withDensity
    (fun x : ℝ => ENNReal.ofReal (1 / x ^ 2))) (Iio 0)) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  apply setLIntegral_measure_zero
  rw [Measure.restrict_apply measurableSet_Iio]
  have hempty : Iio (0 : ℝ) ∩ Ioi (truncLevel n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx0 : x < 0 := hx.1
    have hxε : truncLevel n < x := hx.2
    linarith [truncLevel_pos n]
  rw [hempty, measure_empty]

/-- On `(ε,∞)`, both the uncompensated and cutoff-compensated kernels
are integrable, and their difference produces exactly `s log ε`. The hypotheses
`0 < ε ≤ 1` are essential to the compensation interval `(ε,1]`. -/
theorem integral_exp_sub_one_Ioi_eq {ε s : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (Real.exp (-(s * x)) - 1) / x ^ 2) (Ioi ε) ∧
    IntegrableOn (fun x : ℝ =>
      (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) / x ^ 2) (Ioi ε) ∧
    (∫ x in Ioi ε, (Real.exp (-(s * x)) - 1) / x ^ 2) =
      (∫ x in Ioi ε,
        (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) / x ^ 2) +
        s * Real.log ε := by
  let u : ℝ → ℝ := fun x => (Real.exp (-(s * x)) - 1) / x ^ 2
  let k : ℝ → ℝ := fun x =>
    (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) / x ^ 2
  let c : ℝ → ℝ := fun x => (if x ≤ 1 then s * x else 0) / x ^ 2
  have hk : IntegrableOn k (Ioi ε) := by
    simpa only [k] using
      (integral_levyKernel hs).1.mono_set (Ioi_subset_Ioi hε.le)
  have hcIoc : IntegrableOn c (Ioc ε 1) := by
    have hc : ContinuousOn (fun x : ℝ => s * x / x ^ 2) (Icc ε 1) := by
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact pow_ne_zero _ (ne_of_gt (hε.trans_le hx.1))
    have hc' : ContinuousOn c (Icc ε 1) := hc.congr fun x hx => by
      simp [c, hx.2]
    exact hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcIoi : IntegrableOn c (Ioi 1) := by
    apply integrableOn_zero.congr_fun
    · intro x hx
      simp [c, not_le.mpr hx]
    · exact measurableSet_Ioi
  have hc : IntegrableOn c (Ioi ε) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε1, integrableOn_union]
    exact ⟨hcIoc, hcIoi⟩
  have hu : IntegrableOn u (Ioi ε) := by
    apply (hk.sub hc).congr_fun
    · intro x _
      dsimp [u, k, c]
      split_ifs <;> ring
    · exact measurableSet_Ioi
  have hcint : (∫ x in Ioi ε, c x) = -(s * Real.log ε) := by
    calc
      (∫ x in Ioi ε, c x) = ∫ x in Ioc ε 1, c x := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (s := Ioc ε 1) (t := Ioi ε) measurableSet_Ioi (fun x hx => hx.1) (by
            intro x hx
            have hx1 : 1 < x := by
              by_contra h
              exact hx.2 ⟨hx.1, le_of_not_gt h⟩
            simp [c, not_le.mpr hx1])]
      _ = ∫ x in Ioc ε 1, s * (1 / x) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        simp only [c, hx.2, ↓reduceIte]
        field_simp [ne_of_gt (hε.trans hx.1)]
      _ = s * ∫ x in Ioc ε 1, 1 / x := by rw [integral_const_mul]
      _ = s * ∫ x in ε..1, 1 / x := by rw [intervalIntegral.integral_of_le hε1]
      _ = s * Real.log (1 / ε) := by rw [integral_one_div_of_pos hε zero_lt_one]
      _ = -(s * Real.log ε) := by
        rw [Real.log_div (by norm_num) hε.ne', Real.log_one]
        ring
  have hid : (∫ x in Ioi ε, u x) = (∫ x in Ioi ε, k x) + s * Real.log ε := by
    calc
      (∫ x in Ioi ε, u x) = ∫ x in Ioi ε, k x - c x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        dsimp [u, k, c]
        split_ifs <;> ring
      _ = (∫ x in Ioi ε, k x) - ∫ x in Ioi ε, c x := integral_sub hk hc
      _ = (∫ x in Ioi ε, k x) + s * Real.log ε := by rw [hcint]; ring
  exact ⟨by simpa only [u] using hu, by simpa only [k] using hk,
    by simpa only [u, k] using hid⟩

/-- The truncated compensated integrals converge to the explicit
compensated kernel integral `s log s + (γ_E - 1)s`. -/
theorem tendsto_integral_levyKernel_Ioi {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => ∫ x in Ioi (truncLevel n),
      (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) / x ^ 2) atTop
      (𝓝 (s * Real.log s + (Real.eulerMascheroniConstant - 1) * s)) := by
  have hanti : Antitone truncLevel := by
    intro m n hmn
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hmono : Monotone (fun n : ℕ => Ioi (truncLevel n)) := by
    intro m n hmn x hx
    exact (hanti hmn).trans_lt hx
  have hunion : (⋃ n : ℕ, Ioi (truncLevel n)) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      exact (truncLevel_pos n).trans hn
    · intro hx
      exact exists_nat_one_div_lt hx
  have hfi : IntegrableOn (fun x : ℝ =>
      (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) / x ^ 2)
      (⋃ n : ℕ, Ioi (truncLevel n)) := by
    rw [hunion]
    exact (integral_levyKernel hs).1
  have hlim := tendsto_setIntegral_of_monotone (fun _ : ℕ => measurableSet_Ioi) hmono hfi
  rw [hunion, (integral_levyKernel hs).2] at hlim
  exact hlim

private lemma truncLevel_le_one (n : ℕ) : truncLevel n ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
  norm_num

private lemma integral_exp_sub_one_levyOneTrunc (n : ℕ) (s : ℝ) :
    (∫ x, (Real.exp (-(s * x)) - 1) ∂(levyOneTrunc n : Measure ℝ)) =
      ∫ x in Ioi (truncLevel n), (Real.exp (-(s * x)) - 1) / x ^ 2 := by
  change (∫ x, (Real.exp (-(s * x)) - 1) ∂
    ((volume.restrict (Ioi (truncLevel n))).withDensity
      (fun x : ℝ => ENNReal.ofReal (1 / x ^ 2)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := (truncLevel_pos n).trans hx
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / x ^ 2)]
  simp only [smul_eq_mul]
  ring

/-- Exact normalized Laplace exponent of the translated compound-Poisson
approximant. The `s log ε_n` and `-s log ε_n` terms cancel, leaving no extra drift. -/
theorem integral_exp_neg_mul_approx (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x, Real.exp (-(s * x))
        ∂(compoundPoissonShift (levyOneTrunc n) (truncShift n) : Measure ℝ) =
      Real.exp ((∫ x in Ioi (truncLevel n),
        (Real.exp (-(s * x)) - 1 + (if x ≤ 1 then s * x else 0)) / x ^ 2) -
          (Real.eulerMascheroniConstant - 1) * s) := by
  rw [integral_exp_neg_mul_compoundPoissonShift _
    (levyOneTrunc_Iio_zero n) _ hs.le]
  rw [integral_exp_sub_one_levyOneTrunc]
  rw [(integral_exp_sub_one_Ioi_eq (truncLevel_pos n) (truncLevel_le_one n) hs).2.2]
  congr 1
  simp only [truncShift]
  ring

/-- The approximants' Laplace transforms converge to the
index-one normalization `exp (s log s)`. -/
theorem tendsto_integral_exp_neg_mul_approx {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-(s * x))
      ∂(compoundPoissonShift (levyOneTrunc n) (truncShift n) : Measure ℝ)) atTop
      (𝓝 (Real.exp (s * Real.log s))) := by
  have hlim := (tendsto_integral_levyKernel_Ioi hs).sub_const
    ((Real.eulerMascheroniConstant - 1) * s)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlim
  have hval : s * Real.log s + (Real.eulerMascheroniConstant - 1) * s -
      (Real.eulerMascheroniConstant - 1) * s = s * Real.log s := by ring
  rw [hval] at hexp
  apply hexp.congr'
  filter_upwards [Filter.Eventually.of_forall (fun n : ℕ => integral_exp_neg_mul_approx n hs)]
    with n hn
  exact hn.symm

/-- Analytic existence route: some probability law `Q` is the weak limit of
all shifted compound-Poisson approximants and has the required Laplace integrability
and transform for every positive `s`. No offspring or tree premise occurs. -/
theorem exists_tendsto_compoundPoissonShift_levyOne :
    ∃ Q : ProbabilityMeasure ℝ,
      Tendsto (fun n : ℕ => compoundPoissonShift (levyOneTrunc n) (truncShift n))
        atTop (𝓝 Q) ∧
      ∀ s : ℝ, 0 < s →
        Integrable (fun x : ℝ => Real.exp (-s * x)) (Q : Measure ℝ) ∧
        ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s * Real.log s) := by
  refine exists_tendsto_of_exponential_laplace_limit
    (fun s : ℝ => s * Real.log s) (by simp) ?_
    (fun n => compoundPoissonShift (levyOneTrunc n) (truncShift n)) ?_
  · exact (Real.continuous_exp.comp Real.continuous_mul_log).continuousAt.continuousWithinAt
  · intro s hs
    simpa only [neg_mul] using tendsto_integral_exp_neg_mul_approx hs

end
end BGW.StableTrees.IndexOne
