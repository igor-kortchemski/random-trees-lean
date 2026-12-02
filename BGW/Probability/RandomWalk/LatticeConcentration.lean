/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.SlowVariation
public import BGW.Probability.RandomWalk.FourierInversion
public import BGW.Probability.RandomWalk.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Lattice concentration estimates

An inversion bound for convolution atoms, a span-one criterion for arbitrary integer measures,
and small-frequency and spectral-gap estimates for integer probability measures. Angular
frequencies are used for inversion; the last two results use period coordinates converted by
`t = 2 * π * x`.
-/

@[expose] public section

namespace BGW.Probability.RandomWalk

open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open scoped ComplexConjugate

private theorem continuous_integerCharFun (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Continuous (integerCharFun ν) := by
  unfold integerCharFun
  exact continuous_charFun

private theorem integer_defect_nonneg (k : ℤ) (t : ℝ) :
    0 ≤ 1 - (Complex.exp (t * (k : ℝ) * Complex.I)).re := by
  simpa [Complex.exp_re] using Real.cos_le_one (t * (k : ℝ))

private theorem integrable_integer_defect {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν]
    (f : α → ℤ) (t : ℝ) :
    Integrable (fun a => 1 - (Complex.exp (t * (f a : ℝ) * Complex.I)).re) ν := by
  refine (integrable_const (2 : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ ?_)
  intro a
  rw [Real.norm_eq_abs]
  calc
    |1 - (Complex.exp (t * (f a : ℝ) * Complex.I)).re| ≤
        |(1 : ℝ)| + |(Complex.exp (t * (f a : ℝ) * Complex.I)).re| := abs_sub _ _
    _ ≤ 1 + ‖Complex.exp (t * (f a : ℝ) * Complex.I)‖ := by
      simpa only [abs_one] using add_le_add (le_refl (1 : ℝ))
        (Complex.abs_re_le_norm (Complex.exp (t * (f a : ℝ) * Complex.I)))
    _ = 2 := by norm_num [Complex.norm_exp, Complex.mul_re]

private theorem integerCharacter_sub (a b : ℤ) (t : ℝ) :
    Complex.exp (t * ((a - b : ℤ) : ℝ) * Complex.I) =
      Complex.exp (t * (a : ℝ) * Complex.I) *
        conj (Complex.exp (t * (b : ℝ) * Complex.I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_I]
  ring

private theorem integerCharFun_symmetrization (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (t : ℝ) :
    1 - ‖integerCharFun ν t‖ ^ 2 =
      ∫ p : ℤ × ℤ, 1 - (Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)).re
        ∂ν.prod ν := by
  have hfg : Integrable (fun p : ℤ × ℤ =>
      Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)) (ν.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun p => by simp [Complex.norm_exp, Complex.mul_re])
  have hid : (∫ p : ℤ × ℤ, Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I)
      ∂ν.prod ν) = integerCharFun ν t * conj (integerCharFun ν t) := by
    simp_rw [integerCharacter_sub]
    rw [integerCharFun_apply]
    exact (integral_prod_mul (μ := ν) (ν := ν)
      (fun k : ℤ => Complex.exp (t * (k : ℝ) * Complex.I))
      (fun k : ℤ => conj (Complex.exp (t * (k : ℝ) * Complex.I)))).trans
      (by rw [integral_conj])
  change 1 - ‖integerCharFun ν t‖ ^ 2 =
    ∫ p : ℤ × ℤ, 1 - RCLike.re (Complex.exp (t * ((p.1 - p.2 : ℤ) : ℝ) * Complex.I))
      ∂ν.prod ν
  rw [integral_sub (integrable_const _) hfg.re, integral_const, integral_re hfg, hid,
    Complex.mul_conj']
  simp [← Complex.ofReal_pow]

private theorem integer_defect_atom_pair_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a b : ℤ) (t : ℝ) :
    ν.real {a} * ν.real {b} *
        (1 - (Complex.exp (t * ((a - b : ℤ) : ℝ) * Complex.I)).re) ≤
      1 - ‖integerCharFun ν t‖ ^ 2 := by
  have hh := setIntegral_le_integral (s := {(a, b)})
    (integrable_integer_defect (ν.prod ν) (fun p : ℤ × ℤ => p.1 - p.2) t)
    (ae_of_all _ (fun p => integer_defect_nonneg (p.1 - p.2) t))
  rw [integral_singleton] at hh
  have hm : (ν.prod ν).real {(a, b)} = ν.real {a} * ν.real {b} := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  rw [hm] at hh
  simpa only [smul_eq_mul, integerCharFun_symmetrization] using hh

private theorem integer_defect_minus_one_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (t : ℝ) :
    ν.real {-1} * (∫ k : ℤ,
      1 - (Complex.exp (t * ((k + 1 : ℤ) : ℝ) * Complex.I)).re ∂ν) ≤
      1 - ‖integerCharFun ν t‖ ^ 2 := by
  have hpair := integrable_integer_defect (ν.prod ν) (fun p : ℤ × ℤ => p.1 - p.2) t
  have hslice (a : ℤ) :
      ν.real {-1} * (1 - (Complex.exp (t * ((a + 1 : ℤ) : ℝ) * Complex.I)).re) ≤
        ∫ b : ℤ, 1 - (Complex.exp (t * ((a - b : ℤ) : ℝ) * Complex.I)).re ∂ν := by
    have hh := setIntegral_le_integral (s := {-1})
      (integrable_integer_defect ν (fun b : ℤ => a - b) t)
      (ae_of_all _ (fun b => integer_defect_nonneg (a - b) t))
    rw [integral_singleton] at hh
    simpa only [sub_neg_eq_add, smul_eq_mul, measureReal_def] using hh
  rw [integerCharFun_symmetrization, integral_prod _ hpair, ← integral_const_mul]
  exact integral_mono
    ((integrable_integer_defect ν (fun k : ℤ => k + 1) t).const_mul (ν.real {-1}))
    hpair.integral_prod_left hslice

private theorem sum_mass_integer_defect_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (s : Finset ℕ) (t : ℝ) :
    ∑ k ∈ s, ν.real {(k : ℤ)} *
        (1 - (Complex.exp (t * (((k + 1 : ℕ) : ℤ) : ℝ) * Complex.I)).re) ≤
      ∫ k : ℤ, 1 - (Complex.exp (t * ((k + 1 : ℤ) : ℝ) * Complex.I)).re ∂ν := by
  let S : Finset ℤ := s.map Nat.castEmbedding
  have hfi := integrable_integer_defect ν (fun k : ℤ => k + 1) t
  have hh := setIntegral_le_integral (s := (S : Set ℤ)) hfi
    (ae_of_all _ (fun k => integer_defect_nonneg (k + 1) t))
  rw [setIntegral_finset S hfi.integrableOn] at hh
  simpa only [S, Finset.sum_map, Function.Embedding.coeFn_mk, smul_eq_mul,
    Nat.castEmbedding_apply, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
    measureReal_def] using hh

private theorem integer_character_re (k : ℤ) (x : ℝ) :
    (Complex.exp ((2 * Real.pi * x) * (k : ℝ) * Complex.I)).re =
      Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  simp [Complex.exp_re]
  ring_nf

private theorem integer_character_quadratic_lower (k : ℤ) (x : ℝ) (hk : 0 ≤ (k : ℝ))
    (hkx : (k : ℝ) * |x| ≤ 1 / 2) :
    8 * (k : ℝ) ^ 2 * x ^ 2 ≤
      1 - (Complex.exp ((2 * Real.pi * x) * (k : ℝ) * Complex.I)).re := by
  have harg : |2 * Real.pi * (k : ℝ) * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (k : ℝ))]
    nlinarith [Real.pi_pos]
  have hh := Real.cos_le_one_sub_mul_cos_sq harg
  have heq : 2 / Real.pi ^ 2 * (2 * Real.pi * (k : ℝ) * x) ^ 2 =
      8 * (k : ℝ) ^ 2 * x ^ 2 := by field_simp; ring
  rw [heq] at hh
  rw [integer_character_re]
  linarith

/-- Every convolution atom is bounded by the normalized angular integral of the corresponding
power of the integer characteristic function. The empty walk is included. -/
theorem intWalk_atom_le_integral_norm_integerCharFun
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (j : ℕ) (z : ℤ) :
    intWalkProb ν j z ≤ (2 * Real.pi)⁻¹ *
      ∫ t in -Real.pi..Real.pi, ‖integerCharFun ν t‖ ^ j := by
  have h := atom_eq_intervalIntegral_integerCharFun (intWalk ν j) z
  have hle := intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ =>
    Complex.exp (-(z : ℝ) * t * Complex.I) * integerCharFun (intWalk ν j) t)
    (μ := volume) (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos])
  rw [← h] at hle
  simp_rw [integerCharFun_intWalk, norm_mul, norm_pow] at hle
  have hexp (t : ℝ) : ‖Complex.exp (-(z : ℝ) * t * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  simp_rw [hexp, one_mul] at hle
  have hleft : ‖((2 * Real.pi : ℝ) : ℂ)‖ *
      ‖((((intWalk ν j) {z}).toReal : ℝ) : ℂ)‖ =
      (2 * Real.pi) * intWalkProb ν j z := by
    simp [intWalkProb, measureReal_def, Real.norm_eq_abs, abs_of_nonneg]
  rw [hleft] at hle
  calc
    intWalkProb ν j z = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * intWalkProb ν j z) := by
      field_simp [Real.two_pi_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- A local atom asymptotic forces span one via two consecutive eventually positive atoms.
No tail, slow-variation, positivity, or probability-measure hypothesis is needed. -/
theorem hasSpan_one_of_local
    (ν : Measure ℤ) {L : ℝ → ℝ}
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1)) :
    HasSpan ν 1 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlocal.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hpos (n : ℕ) (hn : K ≤ n) : 0 < ν.real {z : ℤ | z = (n : ℤ)} := by
    have hr := hK n hn
    have hne : ν.real {z : ℤ | z = (n : ℤ)} ≠ 0 := by
      intro hz
      rw [hz, zero_div] at hr
      exact (lt_irrefl _ hr)
    exact lt_of_le_of_ne measureReal_nonneg hne.symm
  have hK0 : 0 < ν.real {(K : ℤ)} := by
    simpa only [Set.ofPred_eq_eq_singleton] using hpos K le_rfl
  have hK1 : 0 < ν.real {(K : ℤ) + 1} := by
    simpa only [Set.ofPred_eq_eq_singleton, Nat.cast_add, Nat.cast_one] using
      hpos (K + 1) (Nat.le_succ K)
  refine ⟨zero_lt_one, ⟨(K : ℤ), by simp⟩, ?_⟩
  intro d hd
  obtain ⟨b, hb⟩ := hd
  rw [ae_iff_of_countable] at hb
  have hneK : ν {(K : ℤ)} ≠ 0 := by
    intro hz
    have hzero : ν.real {(K : ℤ)} = 0 := by simp [measureReal_def, hz]
    exact hK0.ne' hzero
  have hneK1 : ν {(K : ℤ) + 1} ≠ 0 := by
    intro hz
    have hzero : ν.real {(K : ℤ) + 1} = 0 := by simp [measureReal_def, hz]
    exact hK1.ne' hzero
  have hdK := hb (K : ℤ) hneK
  have hdK1 := hb ((K : ℤ) + 1) hneK1
  have hd1 : (d : ℤ) ∣ 1 := by
    have hh := dvd_sub hdK1 hdK
    convert hh using 1
    ring
  have hd1' := Int.eq_one_of_dvd_one (by positivity) hd1
  have hdNat : d = 1 := by exact_mod_cast hd1'
  simp [hdNat]

private theorem integer_block_term_lower (ν : Measure ℤ)
    {L : ℝ → ℝ} {z x : ℝ} {k : ℕ}
    (hcompare : L z / 2 ≤ L k) (hmass : L k / 2 ≤ (k : ℝ) ^ 2 * ν.real {(k : ℤ)})
    (hphase : ((k : ℝ) + 1) * |x| ≤ 1 / 2) :
    2 * L z * x ^ 2 ≤ ν.real {(k : ℤ)} *
      (1 - (Complex.exp ((2 * Real.pi * x) * (((k + 1 : ℕ) : ℤ) : ℝ) * Complex.I)).re) := by
  have hk0 : 0 ≤ (((k + 1 : ℕ) : ℤ) : ℝ) := by positivity
  have hquad := integer_character_quadratic_lower ((k + 1 : ℕ) : ℤ) x hk0
    (by simpa using hphase)
  push_cast at hquad
  have hkpow : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  calc
    2 * L z * x ^ 2 ≤ 4 * L k * x ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hcompare (sq_nonneg x)]
    _ ≤ 8 * x ^ 2 * ((k : ℝ) ^ 2 * ν.real {(k : ℤ)}) := by
      nlinarith [mul_le_mul_of_nonneg_left hmass (show 0 ≤ 8 * x ^ 2 by positivity)]
    _ ≤ 8 * x ^ 2 * (((k : ℝ) + 1) ^ 2 * ν.real {(k : ℤ)}) := by
      gcongr
    _ = ν.real {(k : ℤ)} * (8 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hquad
        (show 0 ≤ ν.real {(k : ℤ)} from measureReal_nonneg)
      convert hh using 1; norm_cast

private theorem integer_block_sum_lower (ν : Measure ℤ)
    {L : ℝ → ℝ} {d : ℕ} {z x : ℝ}
    (hcompare : ∀ k ∈ Finset.Ico d (d + d), L z / 2 ≤ L k)
    (hmass : ∀ k ∈ Finset.Ico d (d + d), L k / 2 ≤ (k : ℝ) ^ 2 * ν.real {(k : ℤ)})
    (hphase : ∀ k ∈ Finset.Ico d (d + d), ((k : ℝ) + 1) * |x| ≤ 1 / 2) :
    (d : ℝ) * (2 * L z * x ^ 2) ≤
      ∑ k ∈ Finset.Ico d (d + d), ν.real {(k : ℤ)} *
        (1 - (Complex.exp ((2 * Real.pi * x) * (((k + 1 : ℕ) : ℤ) : ℝ) * Complex.I)).re) := by
  calc
    (d : ℝ) * (2 * L z * x ^ 2) = ∑ _k ∈ Finset.Ico d (d + d), 2 * L z * x ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun k hk =>
      integer_block_term_lower ν (hcompare k hk) (hmass k hk) (hphase k hk))

private theorem integer_block_defect_lower (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {L : ℝ → ℝ} {d : ℕ} {z x : ℝ}
    (hcompare : ∀ k ∈ Finset.Ico d (d + d), L z / 2 ≤ L k)
    (hmass : ∀ k ∈ Finset.Ico d (d + d), L k / 2 ≤ (k : ℝ) ^ 2 * ν.real {(k : ℤ)})
    (hphase : ∀ k ∈ Finset.Ico d (d + d), ((k : ℝ) + 1) * |x| ≤ 1 / 2) :
    (d : ℝ) * (2 * L z * x ^ 2) ≤
      ∫ k : ℤ, 1 - (Complex.exp ((2 * Real.pi * x) * ((k + 1 : ℤ) : ℝ) * Complex.I)).re
        ∂ν := by
  have hh := sum_mass_integer_defect_le ν (Finset.Ico d (d + d)) (2 * Real.pi * x)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hh
  exact (integer_block_sum_lower ν hcompare hmass hphase).trans hh

/-- In period coordinate `x`, a Cauchy local atom model gives the lower bound
`c * |x| * L (1/|x|)` on the squared-modulus defect `1 - ‖φ(2πx)‖ ^ 2` for
`0 < |x| ≤ x₀`. The angular frequency is `2*π*x`. The positive `-1` atom is redundant but
retained. -/
theorem integerCharFun_smallFrequency
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1}) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < |x| → |x| ≤ x₀ →
      c * |x| * L (1 / |x|) ≤
        1 - ‖integerCharFun ν (2 * Real.pi * x)‖ ^ 2 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlocal.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨X, hUC⟩ := SlowVariation.slow_uniform_convergence hLmeas
    (fun x hx => (hpos x hx).le) hLsv (a := (1 / 16 : ℝ)) (b := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := exists_nat_ge X
  let R : ℝ := max (16 * ((K : ℝ) + 1)) (max (N : ℝ) 16)
  have hRK : 16 * ((K : ℝ) + 1) ≤ R := le_max_left _ _
  have hRN : (N : ℝ) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR16 : (16 : ℝ) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 < R := by linarith
  refine ⟨ν.real {-1} / 8, by positivity, 1 / R, by positivity, ?_⟩
  intro x hx hxb
  let z : ℝ := 1 / |x|
  have hzR : R ≤ z := (le_div_iff₀ hx).mpr (by
    have hh := (le_div_iff₀ hR).mp hxb
    nlinarith)
  have hz16 : 16 ≤ z := hR16.trans hzR
  have hz0 : 0 < z := by linarith
  have hLz : 0 < L z := hpos _ hz0
  have hzN : (N : ℝ) ≤ z := hRN.trans hzR
  let d := ⌊z / 8⌋₊
  have hdhi : (d : ℝ) ≤ z / 8 := Nat.floor_le (by positivity)
  have hdlo : z / 16 ≤ (d : ℝ) := by
    have hh := Nat.lt_floor_add_one (z / 8)
    change z / 8 < (d : ℝ) + 1 at hh
    linarith
  have hdK : K ≤ d := by
    have hh : (K : ℝ) ≤ d := by linarith
    exact_mod_cast hh
  have hd0 : 0 < (d : ℝ) := by linarith
  have hklo (k : ℕ) (hk : k ∈ Finset.Ico d (d + d)) :
      (d : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
  have hkhi (k : ℕ) (hk : k ∈ Finset.Ico d (d + d)) :
      (k : ℝ) ≤ z / 4 := by
    have hh : (k : ℝ) < (d : ℝ) + d := by exact_mod_cast (Finset.mem_Ico.mp hk).2
    linarith
  have hcomp (k : ℕ) (hk : k ∈ Finset.Ico d (d + d)) : L z / 2 ≤ L k := by
    have hc : (k : ℝ) / z ∈ Set.Icc (1 / 16 : ℝ) (1 / 4) := by
      constructor
      · apply (le_div_iff₀ hz0).mpr
        linarith [hklo k hk]
      · exact (div_le_iff₀ hz0).mpr (by linarith [hkhi k hk])
    have hh := (abs_lt.mp (hUC z (hN.trans hzN) ((k : ℝ) / z) hc)).1
    rw [div_mul_cancel₀ _ hz0.ne'] at hh
    have hr : (1 / 2 : ℝ) ≤ L k / L z := by linarith
    have hh := (le_div_iff₀ hLz).mp hr
    linarith
  have hmass (k : ℕ) (hk : k ∈ Finset.Ico d (d + d)) :
      L k / 2 ≤ (k : ℝ) ^ 2 * ν.real {(k : ℤ)} := by
    have hk0 : 0 < (k : ℝ) := hd0.trans_le (hklo k hk)
    have hden : 0 < L k / (k : ℝ) ^ 2 := div_pos (hpos _ hk0) (sq_pos_of_pos hk0)
    have hh := mul_le_mul_of_nonneg_left
      ((lt_div_iff₀ hden).mp (hK k (hdK.trans (Finset.mem_Ico.mp hk).1))).le
      (sq_nonneg (k : ℝ))
    have heq : (k : ℝ) ^ 2 * ((1 / 2) * (L k / (k : ℝ) ^ 2)) = L k / 2 := by
      field_simp
    simpa only [Set.ofPred_eq_eq_singleton] using heq ▸ hh
  have hphase (k : ℕ) (hk : k ∈ Finset.Ico d (d + d)) :
      ((k : ℝ) + 1) * |x| ≤ 1 / 2 := by
    have hk1 : 1 ≤ (k : ℝ) := by linarith [hklo k hk]
    have htwo : (k : ℝ) + 1 ≤ 2 * k := by linarith
    have hkz : (2 : ℝ) * (k : ℝ) ≤ z / 2 := by linarith [hkhi k hk]
    have hh := mul_le_mul_of_nonneg_right (htwo.trans hkz) hx.le
    have hzx : z * |x| = 1 := div_mul_cancel₀ _ hx.ne'
    dsimp [z] at hzx
    nlinarith
  have hblock := integer_block_defect_lower ν hcomp hmass hphase
  have hlast : |x| * L z / 8 ≤ (d : ℝ) * (2 * L z * x ^ 2) := by
    calc
      |x| * L z / 8 = (z / 16) * (2 * L z * x ^ 2) := by
        rw [← sq_abs x]
        dsimp [z]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdlo (by positivity)
  calc
    ν.real {-1} / 8 * |x| * L (1 / |x|) = ν.real {-1} * (|x| * L z / 8) := by ring
    _ ≤ ν.real {-1} * (∫ k : ℤ,
        1 - (Complex.exp ((2 * Real.pi * x) * ((k + 1 : ℤ) : ℝ) * Complex.I)).re ∂ν) :=
      mul_le_mul_of_nonneg_left (hlast.trans hblock) hminus.le
    _ ≤ _ := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        integer_defect_minus_one_le ν (2 * Real.pi * x)

private theorem integerCharFun_norm_lt_one (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {a : ℤ} (ha : 0 < ν.real {a}) (hb : 0 < ν.real {a + 1})
    {x : ℝ} (hx : x ≠ 0) (hbound : |x| ≤ 1 / 2) :
    ‖integerCharFun ν (2 * Real.pi * x)‖ < 1 := by
  have harglo : -(2 * Real.pi) < 2 * Real.pi * x := by
    have := (abs_le.mp hbound).1
    nlinarith [Real.pi_pos]
  have harghi : 2 * Real.pi * x < 2 * Real.pi := by
    have := (abs_le.mp hbound).2
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi * x) < 1 := lt_of_le_of_ne (Real.cos_le_one _) (by
    intro heq
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt harglo harghi).mp heq
    exact hx ((mul_eq_zero.mp hz).resolve_left (by positivity)))
  have hh := integer_defect_atom_pair_le ν a (a + 1) (2 * Real.pi * x)
  have heq : a - (a + 1) = -1 := by ring
  rw [heq] at hh
  have hre : (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * (((-1 : ℤ)) : ℝ) * Complex.I)).re =
      Real.cos (2 * Real.pi * ((-1 : ℤ) : ℝ) * x) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using integer_character_re (-1) x
  rw [hre] at hh
  have hc : Real.cos (2 * Real.pi * ((-1 : ℤ) : ℝ) * x) = Real.cos (2 * Real.pi * x) := by
    simp [mul_neg, neg_mul]
  rw [hc] at hh
  have hp := mul_pos (mul_pos ha hb) (sub_pos.mpr hcos)
  have hn := norm_nonneg (integerCharFun ν (2 * Real.pi * x))
  nlinarith

/-- Two consecutive positive atoms give a uniform modulus gap away from the origin in the
centered period interval. The empty frequency region has the explicit witness `ρ = 0`. -/
theorem integerCharFun_spectralGap
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {a : ℤ} (ha : 0 < ν.real {a}) (hb : 0 < ν.real {a + 1})
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 / 2 →
      ‖integerCharFun ν (2 * Real.pi * x)‖ ≤ ρ := by
  let s : Set ℝ := {x | δ ≤ |x|} ∩ Set.Icc (-(1 / 2)) (1 / 2)
  have hs : IsCompact s := isCompact_Icc.inter_left (isClosed_le continuous_const continuous_abs)
  have hf : Continuous (fun x : ℝ => ‖integerCharFun ν (2 * Real.pi * x)‖) :=
    ((continuous_integerCharFun ν).comp (by fun_prop)).norm
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne hf.continuousOn
    have hx0 : x ≠ 0 := by
      intro hz
      have hh := hδ.trans_le hx.1
      simp [hz] at hh
    refine ⟨_, norm_nonneg _, integerCharFun_norm_lt_one ν ha hb hx0 (abs_le.mpr hx.2), ?_⟩
    intro y hy hyb
    exact hmax ⟨hy, abs_le.mp hyb⟩
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro x hx hxb
    exact (hne ⟨x, hx, abs_le.mp hxb⟩).elim

end BGW.Probability.RandomWalk
