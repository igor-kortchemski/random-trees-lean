/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.FukNagaev

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Narrow checks for the non-asymptotic Fuk–Nagaev core

These examples instantiate the generic estimates on finite Dirac laws. The only project import
is the home module; the Dirac API is imported directly from Mathlib. The nonzero-length helper
examples use the core's optimizing exponential parameter and prove the remaining scalar comparison.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

noncomputable section

example :
    let ν : Measure ℤ := (1 / 10 : ℝ≥0∞) • dirac (-1 : ℤ) +
      (4 / 5 : ℝ≥0∞) • dirac (0 : ℤ) + (1 / 10 : ℝ≥0∞) • dirac (1 : ℤ)
    let E : Set (Fin 1 → ℤ) := {x | 1 ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ 10}
    0 < (Measure.pi fun _ : Fin 1 => ν).real E ∧
      (Measure.pi fun _ : Fin 1 => ν).real E ≤
        Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) ∧
      Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) < 1 := by
  dsimp only
  let ν : Measure ℤ := (1 / 10 : ℝ≥0∞) • dirac (-1 : ℤ) +
    (4 / 5 : ℝ≥0∞) • dirac (0 : ℤ) + (1 / 10 : ℝ≥0∞) • dirac (1 : ℤ)
  let E : Set (Fin 1 → ℤ) := {x | 1 ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ 10}
  change 0 < (Measure.pi fun _ : Fin 1 => ν).real E ∧
    (Measure.pi fun _ : Fin 1 => ν).real E ≤
      Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) ∧
    Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) < 1
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.add_apply, Measure.smul_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  let _ : IsProbabilityMeasure ν := hprob
  have hν : ν {z | z < -1} = 0 := by
    simp [ν, Measure.add_apply, Measure.smul_apply]
  have hInt (f : ℤ → ℝ) (a : ℤ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable f (c • dirac a) := (integrable_dirac (by simp)).smul_measure hc
  have hβ : (0 : ℝ) = ∫ z, if (z : ℝ) ≤ 10 then (z : ℝ) else 0 ∂ν := by
    dsimp [ν]
    rw [integral_add_measure
      (integrable_add_measure.2 ⟨hInt _ (-1) _ (by simp), hInt _ 0 _ (by finiteness)⟩)
      (hInt _ 1 _ (by finiteness)),
      integral_add_measure (hInt _ (-1) _ (by finiteness)) (hInt _ 0 _ (by finiteness))]
    norm_num
  have hVmoment :
      (∫ z, if (z : ℝ) ≤ 10 then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (0 + 1 : ℝ) ^ 2 ≤ 16 / 5 := by
    dsimp [ν]
    rw [integral_add_measure
      (integrable_add_measure.2 ⟨hInt _ (-1) _ (by simp), hInt _ 0 _ (by finiteness)⟩)
      (hInt _ 1 _ (by finiteness)),
      integral_add_measure (hInt _ (-1) _ (by finiteness)) (hInt _ 0 _ (by finiteness))]
    norm_num
  have hcore := fukNagaev_truncated_le ν hν 10 1 (16 / 5) 0 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hVmoment
  have hbound :
      (Measure.pi fun _ : Fin 1 => ν).real E ≤
        Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) := by
    convert hcore using 1 <;> norm_num [E, div_eq_mul_inv]
  have hmap : (Measure.pi fun _ : Fin 1 => ν).map (fun x => x 0) = ν :=
    (measurePreserving_eval (μ := fun _ : Fin 1 => ν) 0).map_eq
  let S : Set ℤ := {z | 1 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 10}
  have hE : E = (fun x : Fin 1 → ℤ => x 0) ⁻¹' S := rfl
  have heval : (Measure.pi fun _ : Fin 1 => ν).real E = 1 / 10 := by
    rw [hE, ← map_measureReal_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hmap]
    norm_num [ν, S, Measure.real, Measure.add_apply, Measure.smul_apply]
  have hexp : Real.exp 1 < 3 := by
    have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have hlog : 1 < Real.log (71 / 16 : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    exact hexp.trans (by norm_num)
  have hnum : Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 71 / 16), ← Real.exp_add,
      Real.exp_lt_one_iff]
    nlinarith
  exact ⟨by rw [heval]; norm_num, hbound, hnum⟩


example :
    let ν : Measure ℤ := (1 / 10 : ℝ≥0∞) • dirac (-1 : ℤ) +
      (4 / 5 : ℝ≥0∞) • dirac (0 : ℤ) + (1 / 10 : ℝ≥0∞) • dirac (1 : ℤ)
    (Measure.pi fun _ : Fin 0 => ν).real
      {x | 1 ≤ (∑ i, (x i : ℝ)) - (0 : ℝ) * 0 ∧ ∀ i, (x i : ℝ) ≤ 10} = 0 := by
  dsimp only
  let ν : Measure ℤ := (1 / 10 : ℝ≥0∞) • dirac (-1 : ℤ) +
    (4 / 5 : ℝ≥0∞) • dirac (0 : ℤ) + (1 / 10 : ℝ≥0∞) • dirac (1 : ℤ)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.add_apply, Measure.smul_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  let _ : IsProbabilityMeasure ν := hprob
  have hν : ν {z | z < -1} = 0 := by
    simp [ν, Measure.add_apply, Measure.smul_apply]
  have hInt (f : ℤ → ℝ) (a : ℤ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable f (c • dirac a) := (integrable_dirac (by simp)).smul_measure hc
  have hβ : (0 : ℝ) = ∫ z, if (z : ℝ) ≤ 10 then (z : ℝ) else 0 ∂ν := by
    dsimp [ν]
    rw [integral_add_measure
      (integrable_add_measure.2 ⟨hInt _ (-1) _ (by finiteness), hInt _ 0 _ (by finiteness)⟩)
      (hInt _ 1 _ (by finiteness)),
      integral_add_measure (hInt _ (-1) _ (by finiteness)) (hInt _ 0 _ (by finiteness))]
    norm_num
  have hVmoment :
      (∫ z, if (z : ℝ) ≤ 10 then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (0 + 1 : ℝ) ^ 2 ≤ 16 / 5 := by
    dsimp [ν]
    rw [integral_add_measure
      (integrable_add_measure.2 ⟨hInt _ (-1) _ (by finiteness), hInt _ 0 _ (by finiteness)⟩)
      (hInt _ 1 _ (by finiteness)),
      integral_add_measure (hInt _ (-1) _ (by finiteness)) (hInt _ 0 _ (by finiteness))]
    norm_num
  have _hcore := fukNagaev_truncated_le ν hν 10 1 (16 / 5) 0 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hVmoment
  have hempty : {x : Fin 0 → ℤ |
      1 ≤ (∑ i, (x i : ℝ)) - (0 : ℝ) * 0 ∧ ∀ i, (x i : ℝ) ≤ 10} = ∅ := by
    ext x
    simp
  rw [hempty, measureReal_empty]

example :
    let ν : Measure ℤ := (1 / 2 : ℝ≥0∞) • dirac (1 : ℤ) +
      (1 / 2 : ℝ≥0∞) • dirac (3 : ℤ)
    (Measure.pi fun _ : Fin 0 => ν).real
      {x | 1 ≤ (∑ i, (x i : ℝ)) - (0 : ℝ) * (1 / 2) ∧ ∀ i, (x i : ℝ) ≤ 1} = 0 := by
  dsimp only
  let ν : Measure ℤ := (1 / 2 : ℝ≥0∞) • dirac (1 : ℤ) +
    (1 / 2 : ℝ≥0∞) • dirac (3 : ℤ)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.add_apply, Measure.smul_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  let _ : IsProbabilityMeasure ν := hprob
  have hν : ν {z | z < -1} = 0 := by
    simp [ν, Measure.add_apply, Measure.smul_apply]
  have hInt (f : ℤ → ℝ) (a : ℤ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable f (c • dirac a) := (integrable_dirac (by simp)).smul_measure hc
  have hβ : (1 / 2 : ℝ) = ∫ z, if (z : ℝ) ≤ 1 then (z : ℝ) else 0 ∂ν := by
    dsimp [ν]
    rw [integral_add_measure (hInt _ 1 _ (by finiteness)) (hInt _ 3 _ (by finiteness))]
    norm_num
  have hVmoment :
      (∫ z, if (z : ℝ) ≤ 1 then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (1 / 2 + 1 : ℝ) ^ 2 ≤ 21 / 4 := by
    dsimp [ν]
    rw [integral_add_measure (hInt _ 1 _ (by finiteness)) (hInt _ 3 _ (by finiteness))]
    norm_num
  have _hcore := fukNagaev_truncated_le ν hν 1 1 (21 / 4) (1 / 2) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hVmoment
  have hempty : {x : Fin 0 → ℤ |
      1 ≤ (∑ i, (x i : ℝ)) - (0 : ℝ) * (1 / 2) ∧ ∀ i, (x i : ℝ) ≤ 1} = ∅ := by
    ext x
    simp
  rw [hempty, measureReal_empty]

example :
    let ν : Measure ℤ := (1 / 2 : ℝ≥0∞) • dirac (1 : ℤ) +
      (1 / 2 : ℝ≥0∞) • dirac (3 : ℤ)
    (Measure.pi fun _ : Fin 2 => ν).real
      {x | 1 ≤ (∑ i, (x i : ℝ)) - (2 : ℝ) * (1 / 2) ∧ ∀ i, (x i : ℝ) ≤ 1} ≤
      Real.exp (1 / 2) * (1 + 1 * 2 / ((2 : ℝ) * (21 / 4))) ^ (-1 / 2 : ℝ) := by
  dsimp only
  let ν : Measure ℤ := (1 / 2 : ℝ≥0∞) • dirac (1 : ℤ) +
    (1 / 2 : ℝ≥0∞) • dirac (3 : ℤ)
  change (Measure.pi fun _ : Fin 2 => ν).real
    {x | 1 ≤ (∑ i, (x i : ℝ)) - (2 : ℝ) * (1 / 2) ∧ ∀ i, (x i : ℝ) ≤ 1} ≤
    Real.exp (1 / 2) * (1 + 1 * 2 / ((2 : ℝ) * (21 / 4))) ^ (-1 / 2 : ℝ)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.add_apply, Measure.smul_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  let _ : IsProbabilityMeasure ν := hprob
  have hν : ν {z | z < -1} = 0 := by
    simp [ν, Measure.add_apply, Measure.smul_apply]
  have hInt (f : ℤ → ℝ) (a : ℤ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable f (c • dirac a) := (integrable_dirac (by simp)).smul_measure hc
  have hβ : (1 / 2 : ℝ) = ∫ z, if (z : ℝ) ≤ 1 then (z : ℝ) else 0 ∂ν := by
    dsimp [ν]
    rw [integral_add_measure (hInt _ 1 _ (by finiteness)) (hInt _ 3 _ (by finiteness))]
    norm_num
  have hVmoment :
      (∫ z, if (z : ℝ) ≤ 1 then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (1 / 2 + 1 : ℝ) ^ 2 ≤ 21 / 4 := by
    dsimp [ν]
    rw [integral_add_measure (hInt _ 1 _ (by finiteness)) (hInt _ 3 _ (by finiteness))]
    norm_num
  let B : ℝ := 1 + 1
  let R : ℝ := 1 * B / ((2 : ℝ) * (21 / 4))
  let t : ℝ := Real.log (1 + R) / B
  let A : ℝ := (Real.exp (t * B) - 1 - t * B) / B ^ 2
  let I : ℝ := ∫ z, if (z : ℝ) ≤ 1 then
      Real.exp (t * (((z : ℝ) + 1) - (1 / 2 + 1)))
      else Real.exp (t * (1 - (1 / 2 + 1))) ∂ν
  have hB : 0 < B := by norm_num [B]
  have hR : 0 < R := by norm_num [R, B]
  have ht : 0 < t := by
    apply div_pos _ hB
    apply Real.log_pos
    linarith
  have hA : 0 ≤ A := by
    apply div_nonneg _ (sq_nonneg B)
    linarith [Real.add_one_le_exp (t * B)]
  have hI0 : 0 ≤ I := by
    apply integral_nonneg
    intro z
    dsimp [I]
    split_ifs <;> positivity
  have hmgf : I ≤ 1 + A *
      ((∫ z, if (z : ℝ) ≤ 1 then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (1 / 2 + 1) ^ 2) := by
    simpa only [I, A, B] using
      (truncatedStep_mgf_le_bennett ν hν 1 (1 / 2) t (by norm_num) hβ ht.le)
  have hbase : I ≤ 1 + A * (21 / 4) := by
    apply hmgf.trans
    have hmul := mul_le_mul_of_nonneg_left hVmoment hA
    linarith
  have hprod : (Measure.pi fun _ : Fin 2 => ν).real
      {x | 1 ≤ (∑ i, (x i : ℝ)) - (2 : ℝ) * (1 / 2) ∧ ∀ i, (x i : ℝ) ≤ 1} ≤
      Real.exp (-t * 1) * I ^ 2 := by
    simpa only [I, Nat.cast_ofNat, Nat.cast_one] using pi_truncatedSum_ge_le ν 1 (1 / 2) 1 t 2 ht.le
  have hcomp := hprod.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hI0 hbase 2) (Real.exp_nonneg _))
  have htB : t * B = Real.log (1 + R) := by
    dsimp [t]
    field_simp [hB.ne']
  have hres : Real.exp (t * B) - 1 - t * B ≤ R := by
    rw [htB, Real.exp_log (by linarith : 0 < 1 + R)]
    linarith
  have hAle : A ≤ R / B ^ 2 := by
    exact div_le_div_of_nonneg_right hres (sq_nonneg B)
  have hjexp : (2 : ℝ) * R * (21 / 4) / B ^ 2 ≤ 1 / B := by
    norm_num [R, B]
  have hneg : Real.exp (-t * 1) = (1 + R) ^ (-(1 / B)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + R)]
    congr 1
    dsimp [t]
    ring
  refine hcomp.trans ?_
  calc
    Real.exp (-t * 1) * (1 + A * (21 / 4)) ^ 2 ≤
        Real.exp (-t * 1) * (Real.exp (A * (21 / 4))) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ (by positivity) _ 2
      linarith [Real.add_one_le_exp (A * (21 / 4))]
    _ = Real.exp (-t * 1) * Real.exp ((2 : ℝ) * (A * (21 / 4))) := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ Real.exp (-t * 1) * Real.exp ((2 : ℝ) * R * (21 / 4) / B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hAle
        (by positivity : 0 ≤ (2 : ℝ) * (21 / 4))
      calc
        (2 : ℝ) * (A * (21 / 4)) = (2 : ℝ) * (21 / 4) * A := by ring
        _ ≤ (2 : ℝ) * (21 / 4) * (R / B ^ 2) := hmul
        _ = (2 : ℝ) * R * (21 / 4) / B ^ 2 := by ring
    _ ≤ Real.exp (-t * 1) * Real.exp (1 / B) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hjexp) (Real.exp_nonneg _)
    _ = Real.exp (1 / 2) * (1 + 1 * 2 / ((2 : ℝ) * (21 / 4))) ^ (-1 / 2 : ℝ) := by
      rw [hneg, mul_comm]
      norm_num [B, R]

example :
    let ν : Measure ℤ := (1 / 10 : ℝ≥0∞) • dirac (-1 : ℤ) +
      (4 / 5 : ℝ≥0∞) • dirac (0 : ℤ) + (1 / 10 : ℝ≥0∞) • dirac (1 : ℤ)
    (Measure.pi fun _ : Fin 1 => ν).real
      {x | 1 ≤ (∑ i, (x i : ℝ)) - (1 : ℝ) * 0 ∧ ∀ i, (x i : ℝ) ≤ 10} ≤
      Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) := by
  dsimp only
  let ν : Measure ℤ := (1 / 10 : ℝ≥0∞) • dirac (-1 : ℤ) +
    (4 / 5 : ℝ≥0∞) • dirac (0 : ℤ) + (1 / 10 : ℝ≥0∞) • dirac (1 : ℤ)
  change (Measure.pi fun _ : Fin 1 => ν).real
    {x | 1 ≤ (∑ i, (x i : ℝ)) - (1 : ℝ) * 0 ∧ ∀ i, (x i : ℝ) ≤ 10} ≤
    Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.add_apply, Measure.smul_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  let _ : IsProbabilityMeasure ν := hprob
  have hν : ν {z | z < -1} = 0 := by
    simp [ν, Measure.add_apply, Measure.smul_apply]
  have hInt (f : ℤ → ℝ) (a : ℤ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable f (c • dirac a) := (integrable_dirac (by simp)).smul_measure hc
  have hβ : (0 : ℝ) = ∫ z, if (z : ℝ) ≤ 10 then (z : ℝ) else 0 ∂ν := by
    dsimp [ν]
    rw [integral_add_measure
      (integrable_add_measure.2 ⟨hInt _ (-1) _ (by finiteness), hInt _ 0 _ (by finiteness)⟩)
      (hInt _ 1 _ (by finiteness)),
      integral_add_measure (hInt _ (-1) _ (by finiteness)) (hInt _ 0 _ (by finiteness))]
    norm_num
  have hVmoment :
      (∫ z, if (z : ℝ) ≤ 10 then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (0 + 1 : ℝ) ^ 2 ≤ 16 / 5 := by
    dsimp [ν]
    rw [integral_add_measure
      (integrable_add_measure.2 ⟨hInt _ (-1) _ (by finiteness), hInt _ 0 _ (by finiteness)⟩)
      (hInt _ 1 _ (by finiteness)),
      integral_add_measure (hInt _ (-1) _ (by finiteness)) (hInt _ 0 _ (by finiteness))]
    norm_num
  let B : ℝ := 10 + 1
  let R : ℝ := 1 * B / ((1 : ℝ) * (16 / 5))
  let t : ℝ := Real.log (1 + R) / B
  let A : ℝ := (Real.exp (t * B) - 1 - t * B) / B ^ 2
  let I : ℝ := ∫ z, if (z : ℝ) ≤ 10 then Real.exp (t * (((z : ℝ) + 1) - (0 + 1)))
      else Real.exp (t * (1 - (0 + 1))) ∂ν
  have hB : 0 < B := by norm_num [B]
  have hR : 0 < R := by norm_num [R, B]
  have ht : 0 < t := by
    apply div_pos _ hB
    apply Real.log_pos
    linarith
  have hA : 0 ≤ A := by
    apply div_nonneg _ (sq_nonneg B)
    linarith [Real.add_one_le_exp (t * B)]
  have hI0 : 0 ≤ I := by
    apply integral_nonneg
    intro z
    dsimp [I]
    split_ifs <;> positivity
  have hmgf : I ≤ 1 + A *
      ((∫ z, if (z : ℝ) ≤ 10 then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (0 + 1) ^ 2) := by
    simpa only [I, A, B] using
      (truncatedStep_mgf_le_bennett ν hν 10 0 t (by norm_num) hβ ht.le)
  have hbase : I ≤ 1 + A * (16 / 5) := by
    apply hmgf.trans
    have hmul := mul_le_mul_of_nonneg_left hVmoment hA
    linarith
  have hprod : (Measure.pi fun _ : Fin 1 => ν).real
      {x | 1 ≤ (∑ i, (x i : ℝ)) - (1 : ℝ) * 0 ∧ ∀ i, (x i : ℝ) ≤ 10} ≤
      Real.exp (-t * 1) * I ^ 1 := by
    simpa only [I, Nat.cast_ofNat, Nat.cast_one] using
      pi_truncatedSum_ge_le ν 10 0 1 t 1 ht.le
  have hcomp := hprod.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hI0 hbase 1) (Real.exp_nonneg _))
  have htB : t * B = Real.log (1 + R) := by
    dsimp [t]
    field_simp [hB.ne']
  have hres : Real.exp (t * B) - 1 - t * B ≤ R := by
    rw [htB, Real.exp_log (by linarith : 0 < 1 + R)]
    linarith
  have hAle : A ≤ R / B ^ 2 := by
    exact div_le_div_of_nonneg_right hres (sq_nonneg B)
  have hjexp : (1 : ℝ) * R * (16 / 5) / B ^ 2 ≤ 1 / B := by
    norm_num [R, B]
  have hneg : Real.exp (-t * 1) = (1 + R) ^ (-(1 / B)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + R)]
    congr 1
    dsimp [t]
    ring
  refine hcomp.trans ?_
  calc
    Real.exp (-t * 1) * (1 + A * (16 / 5)) ^ 1 ≤
        Real.exp (-t * 1) * (Real.exp (A * (16 / 5))) ^ 1 := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ (by positivity) _ 1
      linarith [Real.add_one_le_exp (A * (16 / 5))]
    _ = Real.exp (-t * 1) * Real.exp ((1 : ℝ) * (A * (16 / 5))) := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ Real.exp (-t * 1) * Real.exp ((1 : ℝ) * R * (16 / 5) / B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hAle
        (by positivity : 0 ≤ (1 : ℝ) * (16 / 5))
      calc
        (1 : ℝ) * (A * (16 / 5)) = (1 : ℝ) * (16 / 5) * A := by ring
        _ ≤ (1 : ℝ) * (16 / 5) * (R / B ^ 2) := hmul
        _ = (1 : ℝ) * R * (16 / 5) / B ^ 2 := by ring
    _ ≤ Real.exp (-t * 1) * Real.exp (1 / B) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hjexp) (Real.exp_nonneg _)
    _ = Real.exp (1 / 11) * (71 / 16 : ℝ) ^ (-1 / 11 : ℝ) := by
      rw [hneg, mul_comm]
      norm_num [B, R, div_eq_mul_inv]

end

end BGW.Probability.OneLargeJump
