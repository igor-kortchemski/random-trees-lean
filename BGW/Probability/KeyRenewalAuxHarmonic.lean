/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-! # Bounded harmonic functions for the renewal equation -/

open MeasureTheory Filter Set
open scoped MeasureTheory

namespace BGW.Probability.KeyRenewalAuxHarmonic

private theorem integrable_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ (by simpa using hb))

private theorem square_integral_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (hf : Integrable f ν) (hf₂ : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  let c := ∫ x, f x ∂ν
  have h := integral_nonneg (μ := ν) (f := fun x => (f x - c) ^ 2)
    (fun x => sq_nonneg _)
  have heq (x : ℝ) : (f x - c) ^ 2 = f x ^ 2 - (2 * c) * f x + c ^ 2 := by ring
  simp_rw [heq] at h
  have hadd := integral_add (hf₂.sub (hf.const_mul (2 * c))) (integrable_const (c ^ 2))
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub hf₂ (hf.const_mul (2 * c)), integral_const_mul, integral_const] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at h
  change 0 ≤ (∫ x, f x ^ 2 ∂ν) - 2 * c * c + c ^ 2 at h
  change c ^ 2 ≤ _
  nlinarith

private noncomputable def variance (ν : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, (f (x - y) - f x) ^ 2 ∂ν

private theorem sq_sub_bound {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |(a - b) ^ 2| ≤ (C + C) ^ 2 := by
  have h := (abs_sub _ _).trans (add_le_add ha hb)
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (a - b)]
  nlinarith [abs_nonneg (a - b)]

/-- Jensen's inequality makes the mean squared one-step difference subharmonic. -/
private theorem variance_subharmonic (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hb : ∀ x, |f x| ≤ C)
    (hh : ∀ x, (∫ y, f (x - y) ∂ν) = f x) (x : ℝ) :
    variance ν f x ≤ ∫ z, variance ν f (x - z) ∂ν := by
  let d (y z : ℝ) := f (x - y - z) - f (x - z)
  have hd (y : ℝ) : Integrable (d y) ν := by
    apply Integrable.sub <;> exact integrable_bounded (by fun_prop) (fun _ => hb _)
  have hd₂ (y : ℝ) : Integrable (fun z => d y z ^ 2) ν :=
    integrable_bounded (by fun_prop) (fun _ => sq_sub_bound (hb _) (hb _))
  have hprod : Integrable (Function.uncurry fun y z => d y z ^ 2) (ν.prod ν) :=
    integrable_bounded (by unfold Function.uncurry d; fun_prop)
      (fun _ => sq_sub_bound (hb _) (hb _))
  have hleft : Integrable (fun y => (f (x - y) - f x) ^ 2) ν :=
    integrable_bounded (by fun_prop) (fun _ => sq_sub_bound (hb _) (hb _))
  calc
    variance ν f x ≤ ∫ y, ∫ z, d y z ^ 2 ∂ν ∂ν := by
      apply integral_mono hleft hprod.integral_prod_left
      intro y
      have h := square_integral_le ν (d y) (hd y) (hd₂ y)
      have heq : (∫ z, d y z ∂ν) = f (x - y) - f x := by
        apply (integral_sub (integrable_bounded (by fun_prop) (fun _ => hb _))
          (integrable_bounded (by fun_prop) (fun _ => hb _))).trans
        rw [hh, hh]
      rwa [heq] at h
    _ = ∫ z, ∫ y, d y z ^ 2 ∂ν ∂ν := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [d, sub_right_comm x y z]

/-- Iterating subharmonicity would make the second moments grow if the variance were positive. -/
private theorem variance_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hb : ∀ x, |f x| ≤ C)
    (hh : ∀ x, (∫ y, f (x - y) ∂ν) = f x) (x : ℝ) :
    variance ν f x = 0 := by
  have hfint (x : ℝ) : Integrable (fun y => f (x - y)) ν :=
    integrable_bounded (by fun_prop) (fun _ => hb _)
  have hf₂ (x : ℝ) : Integrable (fun y => f (x - y) ^ 2) ν := by
    apply integrable_bounded (C := C ^ 2) (by fun_prop)
    intro y
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f (x - y))]
    nlinarith [hb (x - y), abs_nonneg (f (x - y))]
  have hV (x : ℝ) : variance ν f x + f x ^ 2 = ∫ y, f (x - y) ^ 2 ∂ν := by
    unfold variance
    have heq (y : ℝ) :
        (f (x - y) - f x) ^ 2 = f (x - y) ^ 2 - (2 * f x) * f (x - y) + f x ^ 2 := by
      ring
    simp_rw [heq]
    have hadd := integral_add ((hf₂ x).sub ((hfint x).const_mul (2 * f x)))
      (integrable_const (f x ^ 2))
    simp only [Pi.sub_apply] at hadd
    rw [hadd, integral_sub (hf₂ x) ((hfint x).const_mul (2 * f x)), integral_const_mul,
      integral_const, hh]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  have hVn (x : ℝ) : 0 ≤ variance ν f x := integral_nonneg fun _ => sq_nonneg _
  have hVb (x : ℝ) : |variance ν f x| ≤ (C + C) ^ 2 := by
    rw [abs_of_nonneg (hVn x)]
    calc
      _ ≤ ∫ _ : ℝ, (C + C) ^ 2 ∂ν := integral_mono
        (integrable_bounded (by fun_prop) (fun _ => sq_sub_bound (hb _) (hb _)))
        (integrable_const _) (fun y => (le_abs_self _).trans (sq_sub_bound (hb _) (hb _)))
      _ = _ := by simp
  have hVm : Measurable (variance ν f) :=
    (show Measurable (Function.uncurry fun x y : ℝ => (f (x - y) - f x) ^ 2) from
      by unfold Function.uncurry; fun_prop).stronglyMeasurable.integral_prod_right.measurable
  have hVi (x : ℝ) : Integrable (fun z => variance ν f (x - z)) ν :=
    integrable_bounded (hVm.comp (by fun_prop)) (fun _ => hVb _)
  have hiter (n : ℕ) (x : ℝ) : f x ^ 2 + (n : ℝ) * variance ν f x ≤ C ^ 2 := by
    induction n generalizing x with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [← sq_abs (f x)]
        nlinarith [hb x, abs_nonneg (f x)]
    | succ n ih =>
        have hi : (∫ z, f (x - z) ^ 2 + (n : ℝ) * variance ν f (x - z) ∂ν) ≤ C ^ 2 := by
          simpa using integral_mono ((hf₂ x).add ((hVi x).const_mul (n : ℝ)))
            (integrable_const (C ^ 2)) (fun z => ih (x - z))
        rw [integral_add (hf₂ x) ((hVi x).const_mul (n : ℝ)), integral_const_mul, ← hV] at hi
        have hle := mul_le_mul_of_nonneg_left (variance_subharmonic ν f hf C hb hh x)
          (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        rw [Nat.cast_succ]
        linarith
  by_contra hne
  have hp : 0 < variance ν f x := lt_of_le_of_ne (hVn x) (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / variance ν f x)
  have hgt := (div_lt_iff₀ hp).mp hn
  linarith [hiter n x, sq_nonneg (f x)]

private theorem harmonic_constant (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0)
    (hn : ∀ h : ℝ, 0 < h → 0 < ν (range (fun n : ℕ => (n : ℝ) * h))ᶜ)
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hb : ∀ x, |f x| ≤ C)
    (hh : ∀ x, (∫ y, f (x - y) ∂ν) = f x) :
    ∀ x, f x = f 0 := by
  let G : AddSubgroup ℝ :=
    { carrier := {y | ∀ x, f (x - y) = f x}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb x
        rw [sub_add_eq_sub_sub, hb, ha]
      neg_mem' := by
        intro a ha x
        simpa [sub_neg_eq_add] using (ha (x + a)).symm }
  have hclosed : IsClosed (G : Set ℝ) := by
    change IsClosed {y | ∀ x, f (x - y) = f x}
    rw [show {y | ∀ x, f (x - y) = f x} = ⋂ x, {y | f (x - y) = f x} by ext; simp]
    exact isClosed_iInter fun x => isClosed_eq (hf.comp (continuous_const.sub continuous_id))
      continuous_const
  have hs : ν.support ⊆ G := by
    intro y hy x
    have hi : Integrable (fun z => (f (x - z) - f x) ^ 2) ν :=
      integrable_bounded (by fun_prop) (fun _ => sq_sub_bound (hb _) (hb _))
    have hv : ∀ᵐ z ∂ν, (f (x - z) - f x) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp
        (variance_eq_zero ν f hf C hb hh x)
    have hset : {z | f (x - z) = f x} ∈ ae ν :=
      hv.mono fun z hz => by
        have h : (f (x - z) - f x) ^ 2 = 0 := hz
        exact sub_eq_zero.mp (by nlinarith)
    exact ν.support_subset_of_isClosed
      (isClosed_eq (hf.comp (continuous_const.sub continuous_id)) continuous_const) hset hy
  have hG : ∀ᵐ y ∂ν, y ∈ G := (show ∀ᵐ y ∂ν, y ∈ ν.support from ν.support_mem_ae).mono hs
  have hpos : ∀ᵐ y ∂ν, 0 < y := hν
  rcases G.dense_or_isCyclic with hd | hd
  · have hall : (G : Set ℝ) = univ := by rw [← hclosed.closure_eq, hd.closure_eq]
    intro x
    have hx : x ∈ G := by rw [show x ∈ G ↔ x ∈ (G : Set ℝ) from Iff.rfl, hall]; trivial
    exact (by simpa using hx x : f 0 = f x).symm
  · exfalso
    obtain ⟨a, ha⟩ := G.isAddCyclic_iff_exists_zmultiples_eq_top.mp hd
    have hm (y : ℝ) (hy : y ∈ G) : ∃ n : ℤ, (n : ℝ) * a = y := by
      have hy' : y ∈ AddSubgroup.zmultiples a := ha.symm ▸ hy
      obtain ⟨n, hn'⟩ := hy'
      exact ⟨n, by simpa [zsmul_eq_mul] using hn'⟩
    have hane : (a : ℝ) ≠ 0 := by
      intro haz
      obtain ⟨y, hy, hyp⟩ := (hG.and hpos).exists
      obtain ⟨n, hn'⟩ := hm y hy
      simp [haz] at hn'
      linarith
    have habs : 0 < |(a : ℝ)| := abs_pos.mpr hane
    have hgrid : ∀ᵐ y ∂ν, y ∈ range (fun n : ℕ => (n : ℝ) * |(a : ℝ)|) := by
      filter_upwards [hG, hpos] with y hy hyp
      obtain ⟨n, hn'⟩ := hm y hy
      refine ⟨n.natAbs, ?_⟩
      change (n.natAbs : ℝ) * |a| = y
      rw [Nat.cast_natAbs, Int.cast_abs, ← abs_mul, hn', abs_of_pos hyp]
    exact (hn _ habs).ne' hgrid

end BGW.Probability.KeyRenewalAuxHarmonic
