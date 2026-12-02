/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.FukNagaev
public import BGW.StableTrees.IndexOne.Witness

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Narrow checks for the index-one Fuk–Nagaev adapter

The examples specialize the cumulative-tail estimate to the explicit witness, construct a
nonempty endpoint range and a final bound strictly below one, treat the zero product length, and
exercise the strict-tail and moment interfaces.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne

open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.QuantileInversion
open scoped BigOperators ENNReal

noncomputable section

#check IsIndexOneStepLaw.scaledTail_slowlyVarying
#check IsIndexOneStepLaw.scaledTail_potter_bound

example : ∀ (c K : ℝ) (N : ℕ), 0 < c → 0 < K →
    (∀ n : ℕ, N ≤ n → ∀ j : ℕ, j ≤ n → ∀ z y : ℝ,
      K * tailQuantile (stepLaw indexOneWitness) n ≤ z →
        tailQuantile (stepLaw indexOneWitness) n ≤ y → y ≤ z →
        (Measure.pi fun _ : Fin j => stepLaw indexOneWitness).real
          {x | z ≤ (∑ i, (x i : ℝ)) - (j : ℝ) *
            truncMean (stepLaw indexOneWitness)
              (tailQuantile (stepLaw indexOneWitness) n) ∧
            ∀ i, (x i : ℝ) ≤ y} ≤
          Real.exp (z / y) *
            (1 + c * z / ((n : ℝ) * y *
              (stepLaw indexOneWitness).real {z : ℤ | y < (z : ℝ)})) ^
                (-(z / (2 * y)))) →
    ∃ n ≥ N, ∃ z y : ℝ, 0 < z ∧ 0 < y ∧
      K * tailQuantile (stepLaw indexOneWitness) n ≤ z ∧
      tailQuantile (stepLaw indexOneWitness) n ≤ y ∧ y ≤ z := by
  intro c K N hc hK hf
  let ν : Measure ℤ := stepLaw indexOneWitness
  let hν : IsIndexOneStepLaw ν := indexOneWitness_isIndexOneStepLaw
  let a : ℕ → ℝ := tailQuantile ν
  have hq : Tendsto a atTop atTop := tailQuantile_tendsto_atTop one_pos hν.tail
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (hq.eventually_gt_atTop 0)
  let n := max N Q
  let y := a n
  let z := (K + 1) * a n
  have hnN : N ≤ n := le_max_left _ _
  have ha0 : 0 < a n := hQ n (le_max_right _ _)
  have hKz : K * a n ≤ z := by dsimp [z]; nlinarith
  have hyz : y ≤ z := by dsimp [y, z]; nlinarith
  have _hbound := hf n hnN 0 (Nat.zero_le n) z y hKz le_rfl hyz
  exact ⟨n, hnN, z, y, by positivity, by positivity, hKz, le_rfl, hyz⟩

example : ∃ n : ℕ, ∃ z y : ℝ,
    (Measure.pi fun _ : Fin 1 => stepLaw indexOneWitness).real
      {x | z ≤ (∑ i, (x i : ℝ)) - (1 : ℝ) * truncMean (stepLaw indexOneWitness)
        (tailQuantile (stepLaw indexOneWitness) n) ∧ ∀ i, (x i : ℝ) ≤ y} < 1 := by
  let ν : Measure ℤ := stepLaw indexOneWitness
  let hν : IsIndexOneStepLaw ν := indexOneWitness_isIndexOneStepLaw
  let a : ℕ → ℝ := tailQuantile ν
  have ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1) :=
    tendsto_mul_tail_tailQuantile ν hν
  obtain ⟨c, hc, K, hK, N, hf⟩ := hν.fukNagaev ha
  have hq : Tendsto a atTop atTop := tailQuantile_tendsto_atTop one_pos hν.tail
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (hq.eventually_gt_atTop 0)
  let n := max N (max Q 1)
  let y := a n
  let T := ν.real {z : ℤ | y < (z : ℝ)}
  let c' := c / ((n : ℝ) * T)
  let u := max 1 (max K ((Real.exp 2 - 1) / c' + 1))
  let z := u * y
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := (le_max_right Q 1).trans (le_max_right N (max Q 1))
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have ha0 : 0 < a n := hQ n ((le_max_left Q 1).trans (le_max_right _ _))
  have hy0 : 0 < y := ha0
  have hT : 0 < T := hν.tail_pos y
  have hc' : 0 < c' := by dsimp [c']; positivity
  have huK : K ≤ u := (le_max_left K _).trans (le_max_right 1 _)
  have hu1 : 1 ≤ u := le_max_left 1 _
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have huratio : (Real.exp 2 - 1) / c' + 1 ≤ u :=
    (le_max_right K _).trans (le_max_right 1 _)
  have hKz : K * a n ≤ z := by
    dsimp [z, y]
    exact mul_le_mul_of_nonneg_right huK ha0.le
  have hyz : y ≤ z := by
    dsimp [z]
    calc
      y = 1 * y := (one_mul y).symm
      _ ≤ u * y := mul_le_mul_of_nonneg_right hu1 hy0.le
  have hbound := hf n hnN 1 hn1 z y hKz le_rfl hyz
  have hzy : z / y = u := by dsimp [z]; field_simp [hy0.ne']
  have hden : c * z / ((n : ℝ) * y * T) = c' * u := by
    dsimp [c', z]
    field_simp [hn0.ne', hy0.ne', hT.ne']
  have hexponent : z / (2 * y) = u / 2 := by
    calc
      z / (2 * y) = (z / y) / 2 := by ring
      _ = u / 2 := by rw [hzy]
  have hexp : 0 < Real.exp 2 := Real.exp_pos _
  have hcu : Real.exp 2 < 1 + c' * u := by
    have hmul := mul_le_mul_of_nonneg_left huratio hc'.le
    have hid : c' * ((Real.exp 2 - 1) / c') = Real.exp 2 - 1 := by
      field_simp [hc'.ne']
    nlinarith
  have hlog : 2 < Real.log (1 + c' * u) := by
    have hlogmono := Real.strictMonoOn_log (Set.mem_Ioi.mpr hexp)
      (Set.mem_Ioi.mpr (by positivity : 0 < 1 + c' * u)) hcu
    simpa only [Real.log_exp] using hlogmono
  have hfinal : Real.exp u * (1 + c' * u) ^ (-(u / 2)) < 1 := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + c' * u), ← Real.exp_add,
      Real.exp_lt_one_iff]
    have hmul := mul_lt_mul_of_pos_left hlog (half_pos hu0)
    nlinarith
  refine ⟨n, z, y, ?_⟩
  change (Measure.pi fun _ : Fin 1 => ν).real
    {x | z ≤ (∑ i, (x i : ℝ)) - (1 : ℝ) * truncMean ν (a n) ∧
      ∀ i, (x i : ℝ) ≤ y} < 1
  calc
    _ ≤ Real.exp (z / y) * (1 + c * z / ((n : ℝ) * y * T)) ^ (-(z / (2 * y))) := by
      simpa only [Nat.cast_one] using hbound
    _ = Real.exp u * (1 + c' * u) ^ (-(u / 2)) := by rw [hzy, hden, hexponent]
    _ < 1 := hfinal

example : ∃ n : ℕ, ∃ z y : ℝ,
    (Measure.pi fun _ : Fin 0 => stepLaw indexOneWitness).real
      {x | z ≤ (∑ i, (x i : ℝ)) - (0 : ℝ) * truncMean (stepLaw indexOneWitness)
        (tailQuantile (stepLaw indexOneWitness) n) ∧ ∀ i, (x i : ℝ) ≤ y} = 0 := by
  let ν : Measure ℤ := stepLaw indexOneWitness
  let hν : IsIndexOneStepLaw ν := indexOneWitness_isIndexOneStepLaw
  let a : ℕ → ℝ := tailQuantile ν
  have ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1) :=
    tendsto_mul_tail_tailQuantile ν hν
  obtain ⟨c, hc, K, hK, N, hf⟩ := hν.fukNagaev ha
  have hq : Tendsto a atTop atTop := tailQuantile_tendsto_atTop one_pos hν.tail
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (hq.eventually_gt_atTop 0)
  let n := max N Q
  let y := a n
  let z := (K + 1) * a n
  have hnN : N ≤ n := le_max_left _ _
  have ha0 : 0 < a n := hQ n (le_max_right _ _)
  have hKz : K * a n ≤ z := by dsimp [z]; nlinarith
  have hyz : y ≤ z := by dsimp [y, z]; nlinarith
  have _hbound := hf n hnN 0 (Nat.zero_le n) z y hKz le_rfl hyz
  have hz0 : 0 < z := by positivity
  have hempty : {x : Fin 0 → ℤ | z ≤ (∑ i, (x i : ℝ)) -
      (0 : ℝ) * truncMean ν (a n) ∧ ∀ i, (x i : ℝ) ≤ y} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hzle : z ≤ 0 := by simpa using hx.1
    exact (not_le.mpr hz0) hzle
  refine ⟨n, z, y, ?_⟩
  change (Measure.pi fun _ : Fin 0 => ν).real {x : Fin 0 → ℤ |
    z ≤ (∑ i, (x i : ℝ)) - (0 : ℝ) * truncMean ν (a n) ∧ ∀ i, (x i : ℝ) ≤ y} = 0
  rw [hempty, measureReal_empty]

example {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) :
    SlowlyVarying (fun x : ℝ => x * ν.real {z : ℤ | x < (z : ℝ)}) :=
  hν.scaledTail_slowlyVarying

example {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {x y : ℝ} :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ (R ≤ x → x ≤ y →
      C⁻¹ * (y / x) ^ (-(1 / 2 : ℝ)) ≤
        (y * ν.real {z : ℤ | y < (z : ℝ)}) /
          (x * ν.real {z : ℤ | x < (z : ℝ)}) ∧
      (y * ν.real {z : ℤ | y < (z : ℝ)}) /
          (x * ν.real {z : ℤ | x < (z : ℝ)}) ≤
        C * (y / x) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, R, hC, hR, hp⟩ := hν.scaledTail_potter_bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  exact ⟨C, R, hC, hR, fun hx hxy => hp x y hx hxy⟩

example : ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ y : ℝ, A ≤ y →
    truncMean (stepLaw indexOneWitness) y - truncMean (stepLaw indexOneWitness) y ≤
      C * (y * (stepLaw indexOneWitness).real {z : ℤ | y < (z : ℝ)}) *
        Real.sqrt (y / y) := by
  obtain ⟨C, A, hC, hA, h⟩ := indexOneWitness_isIndexOneStepLaw.truncMean_sub_le_annular
  exact ⟨C, A, hC, hA, fun y hy => h y y hy le_rfl⟩

example : ∃ D₀ A : ℝ, 0 < D₀ ∧ 1 ≤ A ∧ ∀ y : ℝ, A ≤ y →
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0
      ∂(stepLaw indexOneWitness)) ≤
      D₀ * y * (y * (stepLaw indexOneWitness).real {z : ℤ | y < (z : ℝ)}) :=
  indexOneWitness_isIndexOneStepLaw.truncSecondMoment_le

example {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν) :
    ∃ D₀ A : ℝ, 0 < D₀ ∧ 1 ≤ A ∧ ∀ y : ℝ, A ≤ y → ∀ β : ℝ,
      (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
          1 + (β + 1) ^ 2 ≤
        D₀ * y * (y * ν.real {z : ℤ | y < (z : ℝ)}) + 1 + (β + 1) ^ 2 := by
  obtain ⟨D₀, A, hD₀, hA, h⟩ := hν.truncSecondMoment_le
  refine ⟨D₀, A, hD₀, hA, fun y hy β => ?_⟩
  exact add_le_add (add_le_add (h y hy) le_rfl) le_rfl

end

end BGW.StableTrees.IndexOne
