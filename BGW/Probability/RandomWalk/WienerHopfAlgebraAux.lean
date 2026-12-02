/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The coefficient recurrence for Wiener–Hopf factors

Formal differentiation of a convolution factorization recovers the derivative of each factor
by restricting to the positive or negative half-line.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BGW.Probability.RandomWalk.WienerHopfTauberian

/-- Convolution makes finite measures on `ℤ` a commutative semiring with unit `Measure.dirac 0`.
This instance supplies the formal power-series proof. -/
private noncomputable local instance : CommSemiring (FiniteMeasure ℤ) where
  __ := (inferInstance : AddCommMonoid (FiniteMeasure ℤ))
  one := ⟨Measure.dirac 0, inferInstance⟩
  mul a b := ⟨(a : Measure ℤ) ∗ (b : Measure ℤ), inferInstance⟩
  zero_mul a := FiniteMeasure.toMeasure_injective (Measure.zero_conv _)
  mul_zero a := FiniteMeasure.toMeasure_injective (Measure.conv_zero _)
  one_mul a := FiniteMeasure.toMeasure_injective (Measure.dirac_zero_conv _)
  mul_one a := FiniteMeasure.toMeasure_injective (Measure.conv_dirac_zero _)
  mul_assoc a b c := FiniteMeasure.toMeasure_injective (Measure.conv_assoc _ _ _)
  mul_comm a b := FiniteMeasure.toMeasure_injective (Measure.conv_comm _ _)
  left_distrib a b c := FiniteMeasure.toMeasure_injective (Measure.conv_add _ _ _)
  right_distrib a b c := FiniteMeasure.toMeasure_injective (Measure.add_conv _ _ _)

private theorem restrict_eq_self {m : FiniteMeasure ℤ} {S : Set ℤ}
    (hm : (m : Measure ℤ) Sᶜ = 0) : m.restrict S = m := by
  apply FiniteMeasure.toMeasure_injective
  change (m : Measure ℤ).restrict S = m
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hm)

private theorem conv_nonneg_support {a b : FiniteMeasure ℤ}
    (ha : (a : Measure ℤ) (Iio 0) = 0) (hb : (b : Measure ℤ) (Iio 0) = 0) :
    ((a * b : FiniteMeasure ℤ) : Measure ℤ) (Iio 0) = 0 := by
  change ((a : Measure ℤ) ∗ (b : Measure ℤ)) (Iio 0) = 0
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
  apply measure_mono_null
    (t := (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) _ (measure_union_null ?_ ?_)
  · intro p hp
    change p.1 + p.2 < 0 at hp
    change (p.1 < 0 ∧ p.2 ∈ univ) ∨ (p.1 ∈ univ ∧ p.2 < 0)
    by_cases h : p.1 < 0
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, by omega⟩
  · simp [Measure.prod_prod, ha]
  · simp [Measure.prod_prod, hb]

private theorem conv_neg_support {a b : FiniteMeasure ℤ}
    (ha : (a : Measure ℤ) (Ioi 0) = 0) (hb : (b : Measure ℤ) (Ici 0) = 0) :
    ((a * b : FiniteMeasure ℤ) : Measure ℤ) (Ici 0) = 0 := by
  change ((a : Measure ℤ) ∗ (b : Measure ℤ)) (Ici 0) = 0
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ici]
  apply measure_mono_null
    (t := (Ioi 0 ×ˢ univ) ∪ (univ ×ˢ Ici 0)) _ (measure_union_null ?_ ?_)
  · intro p hp
    change 0 ≤ p.1 + p.2 at hp
    change (0 < p.1 ∧ p.2 ∈ univ) ∨ (p.1 ∈ univ ∧ 0 ≤ p.2)
    by_cases h : 0 < p.1
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, by omega⟩
  · simp [Measure.prod_prod, ha]
  · simp [Measure.prod_prod, hb]

private theorem coeff_mul_split {α : Type*} [Semiring α] (F G : PowerSeries α)
    (hG : PowerSeries.coeff 0 G = 1) (n : ℕ) :
    PowerSeries.coeff n (F * G) = (∑ k ∈ Finset.range n,
      PowerSeries.coeff k F * PowerSeries.coeff (n - k) G) + PowerSeries.coeff n F := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, hG, mul_one]

private theorem coeff_deriv_eq_geometric_mul (μ : FiniteMeasure ℤ) :
    PowerSeries.derivative (PowerSeries.mk fun n => μ ^ n) =
      (PowerSeries.mk fun n => μ ^ n) * (PowerSeries.mk fun n => μ ^ (n + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  simp_rw [← pow_add]
  have he (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : i + (n - i + 1) = n + 1 := by
    rw [Finset.mem_range] at hi
    omega
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun k => μ ^ k) (he i hi))]
  simp [mul_comm, nsmul_eq_mul]

private theorem deriv_factors {A B Cp Cm R : PowerSeries (FiniteMeasure ℤ)}
    (hA0 : PowerSeries.coeff 0 A = 1) (hB0 : PowerSeries.coeff 0 B = 1)
    (hR : A * B = R) (hD : PowerSeries.derivative R = R * (Cp + Cm))
    (hap : ∀ n, ((PowerSeries.coeff n (PowerSeries.derivative A) : FiniteMeasure ℤ) :
      Measure ℤ) (Iio 0) = 0)
    (hbp : ∀ n, ((PowerSeries.coeff n (PowerSeries.derivative B) : FiniteMeasure ℤ) :
      Measure ℤ) (Ici 0) = 0)
    (hac : ∀ n, ((PowerSeries.coeff n (A * Cp) : FiniteMeasure ℤ) : Measure ℤ) (Iio 0) = 0)
    (hbc : ∀ n, ((PowerSeries.coeff n (B * Cm) : FiniteMeasure ℤ) : Measure ℤ) (Ici 0) = 0) :
    PowerSeries.derivative A = A * Cp := by
  have he : PowerSeries.derivative A * B + PowerSeries.derivative B * A =
      (A * Cp) * B + (B * Cm) * A := by
    have hd := PowerSeries.derivative.leibniz A B
    rw [hR, hD] at hd
    simpa only [← hR, smul_eq_mul, mul_add, mul_left_comm, mul_comm, mul_assoc, add_comm] using
      hd.symm
  have step (n : ℕ) :
      PowerSeries.coeff n (PowerSeries.derivative A) = PowerSeries.coeff n (A * Cp) ∧
        PowerSeries.coeff n (PowerSeries.derivative B) = PowerSeries.coeff n (B * Cm) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hel := congrArg (PowerSeries.coeff n) he
      simp only [map_add, coeff_mul_split _ _ hA0, coeff_mul_split _ _ hB0] at hel
      have eA : (∑ k ∈ Finset.range n, PowerSeries.coeff k (PowerSeries.derivative A) *
          PowerSeries.coeff (n - k) B) =
          ∑ k ∈ Finset.range n, PowerSeries.coeff k (A * Cp) *
            PowerSeries.coeff (n - k) B :=
        Finset.sum_congr rfl fun k hk =>
          congrArg (· * PowerSeries.coeff (n - k) B) (ih k (Finset.mem_range.mp hk)).1
      have eB : (∑ k ∈ Finset.range n, PowerSeries.coeff k (PowerSeries.derivative B) *
          PowerSeries.coeff (n - k) A) =
          ∑ k ∈ Finset.range n, PowerSeries.coeff k (B * Cm) *
            PowerSeries.coeff (n - k) A :=
        Finset.sum_congr rfl fun k hk =>
          congrArg (· * PowerSeries.coeff (n - k) A) (ih k (Finset.mem_range.mp hk)).2
      rw [eA, eB] at hel
      have hh : PowerSeries.coeff n (PowerSeries.derivative A) +
          PowerSeries.coeff n (PowerSeries.derivative B) =
          PowerSeries.coeff n (A * Cp) + PowerSeries.coeff n (B * Cm) := by
        apply FiniteMeasure.eq_of_forall_apply_eq
        intro S _
        have h := congrArg (fun m : FiniteMeasure ℤ => (m S : NNReal)) hel
        simp only [FiniteMeasure.coeFn_add, Pi.add_apply] at h ⊢
        let u := (∑ k ∈ Finset.range n, PowerSeries.coeff k (A * Cp) *
          PowerSeries.coeff (n - k) B : FiniteMeasure ℤ) S
        let v := (∑ k ∈ Finset.range n, PowerSeries.coeff k (B * Cm) *
          PowerSeries.coeff (n - k) A : FiniteMeasure ℤ) S
        apply add_left_cancel (a := u + v)
        convert h using 1 <;> dsimp only [u, v] <;> ac_rfl
      have hpos {p q : FiniteMeasure ℤ} (hp : (p : Measure ℤ) (Iio 0) = 0)
          (hq : (q : Measure ℤ) (Ici 0) = 0) : (p + q).restrict (Ici 0) = p := by
        have hpr := restrict_eq_self (m := p) (S := Ici 0) (by simpa using hp)
        apply FiniteMeasure.toMeasure_injective
        change ((p : Measure ℤ) + (q : Measure ℤ)).restrict _ = _
        rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hq, add_zero]
        exact congrArg FiniteMeasure.toMeasure hpr
      have hneg {p q : FiniteMeasure ℤ} (hp : (p : Measure ℤ) (Iio 0) = 0)
          (hq : (q : Measure ℤ) (Ici 0) = 0) : (p + q).restrict (Iio 0) = q := by
        have hqr := restrict_eq_self (m := q) (S := Iio 0) (by simpa using hq)
        apply FiniteMeasure.toMeasure_injective
        change ((p : Measure ℤ) + (q : Measure ℤ)).restrict _ = _
        rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hp, zero_add]
        exact congrArg FiniteMeasure.toMeasure hqr
      exact ⟨by
        simpa only [hpos (hap n) (hbp n), hpos (hac n) (hbc n)] using
          congrArg (fun m => m.restrict (Ici 0)) hh, by
        simpa only [hneg (hap n) (hbp n), hneg (hac n) (hbc n)] using
          congrArg (fun m => m.restrict (Iio 0)) hh⟩
  exact PowerSeries.ext fun n => (step n).1

/-- Half-line support makes the convolution factorization determine the entrance recurrence. -/
theorem entrance_coefficients {a b r : ℕ → FiniteMeasure ℤ} {μ : FiniteMeasure ℤ}
    (ha0 : (a 0 : Measure ℤ) = Measure.dirac 0) (hb0 : (b 0 : Measure ℤ) = Measure.dirac 0)
    (ha : ∀ n, (a n : Measure ℤ) (Iio 0) = 0)
    (hb : ∀ n, (b (n + 1) : Measure ℤ) (Ici 0) = 0)
    (hr : ∀ n, (r (n + 1) : Measure ℤ) = (r n : Measure ℤ) ∗ (μ : Measure ℤ))
    (hf : ∀ n, (r n : Measure ℤ) = ∑ p ∈ Finset.antidiagonal n,
      (a p.1 : Measure ℤ) ∗ (b p.2 : Measure ℤ)) (n : ℕ) :
    ((n : ℝ) + 1) * (a (n + 1) : Measure ℤ).real univ =
      ∑ p ∈ Finset.antidiagonal n, (a p.1 : Measure ℤ).real univ *
        (r (p.2 + 1) : Measure ℤ).real (Ici 0) := by
  let A := PowerSeries.mk a
  let B := PowerSeries.mk b
  let R := PowerSeries.mk r
  let Cp := PowerSeries.mk fun n => (r (n + 1)).restrict (Ici 0)
  let Cm := PowerSeries.mk fun n => (r (n + 1)).restrict (Iio 0)
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    rw [PowerSeries.coeff_mk]
    exact FiniteMeasure.toMeasure_injective ha0
  have hB0 : PowerSeries.coeff 0 B = 1 := by
    rw [PowerSeries.coeff_mk]
    exact FiniteMeasure.toMeasure_injective hb0
  have hR : A * B = R := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mul]
    simp only [A, B, R, PowerSeries.coeff_mk]
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_sum]
    exact (hf k).symm
  have hr0 : (r 0 : Measure ℤ) = Measure.dirac 0 := by
    simpa [ha0, hb0] using hf 0
  have hrpow (n : ℕ) : r n = μ ^ n := by
    induction n with
    | zero => exact FiniteMeasure.toMeasure_injective hr0
    | succ n ih =>
      rw [pow_succ, ← ih]
      exact FiniteMeasure.toMeasure_injective (hr n)
  have hCpCm : Cp + Cm = PowerSeries.mk fun n => r (n + 1) := by
    apply PowerSeries.ext
    intro k
    simp only [map_add, PowerSeries.coeff_mk, Cp, Cm]
    apply FiniteMeasure.toMeasure_injective
    change (r (k + 1) : Measure ℤ).restrict (Ici 0) +
      (r (k + 1) : Measure ℤ).restrict (Iio 0) = (r (k + 1) : Measure ℤ)
    simpa only [compl_Ici] using
      Measure.restrict_add_restrict_compl (μ := (r (k + 1) : Measure ℤ))
        (s := Ici (0 : ℤ)) measurableSet_Ici
  have hD : PowerSeries.derivative R = R * (Cp + Cm) := by
    rw [hCpCm]
    change PowerSeries.derivative (PowerSeries.mk r) =
      PowerSeries.mk r * PowerSeries.mk (fun k => r (k + 1))
    rw [show r = fun k => μ ^ k from funext hrpow]
    exact coeff_deriv_eq_geometric_mul μ
  have hdA : PowerSeries.derivative A = A * Cp := by
    apply deriv_factors hA0 hB0 hR hD
    · intro k
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, ← Nat.cast_succ, ← nsmul_eq_mul']
      rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ha, smul_zero]
    · intro k
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, ← Nat.cast_succ, ← nsmul_eq_mul']
      rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, hb, smul_zero]
    · intro k
      rw [PowerSeries.coeff_mul]
      simp only [A, Cp, PowerSeries.coeff_mk, FiniteMeasure.toMeasure_sum]
      rw [Measure.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro p _
      apply conv_nonneg_support (ha _)
      change ((r (p.2 + 1) : Measure ℤ).restrict (Ici 0)) (Iio 0) = 0
      simp [Measure.restrict_apply measurableSet_Iio, Iio_disjoint_Ici le_rfl |>.inter_eq]
    · intro k
      rw [PowerSeries.coeff_mul]
      simp only [B, Cm, PowerSeries.coeff_mk, FiniteMeasure.toMeasure_sum]
      rw [Measure.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro p _
      apply conv_neg_support
      · cases hp : p.1 with
        | zero => simp [hb0]
        | succ i => exact measure_mono_null (Ioi_subset_Ici_self) (by simpa [hp] using hb i)
      · change ((r (p.2 + 1) : Measure ℤ).restrict (Iio 0)) (Ici 0) = 0
        simp [Measure.restrict_apply measurableSet_Ici, (Iio_disjoint_Ici le_rfl).symm.inter_eq]
  have h := congrArg (fun F : PowerSeries (FiniteMeasure ℤ) =>
    ((PowerSeries.coeff n F : FiniteMeasure ℤ) : Measure ℤ).real univ) hdA
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, A, Cp,
    PowerSeries.coeff_mk] at h
  rw [← Nat.cast_succ, ← nsmul_eq_mul', FiniteMeasure.toMeasure_smul,
    measureReal_def, Measure.smul_apply, nsmul_eq_mul, ENNReal.toReal_mul] at h
  have hmass (p : ℕ × ℕ) : ((a p.1 : Measure ℤ) ∗
      ((r (p.2 + 1) : Measure ℤ).restrict (Ici 0))).real univ =
        (a p.1 : Measure ℤ).real univ * (r (p.2 + 1) : Measure ℤ).real (Ici 0) := by
    rw [Measure.conv, measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.restrict_apply_univ]
    rfl
  rw [ENNReal.toReal_natCast, Nat.cast_succ] at h
  refine h.trans ?_
  rw [FiniteMeasure.toMeasure_sum, measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun p _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun p _ => hmass p

end BGW.Probability.RandomWalk.WienerHopfTauberian
