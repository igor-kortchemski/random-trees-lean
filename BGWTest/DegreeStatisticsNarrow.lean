/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.BridgeStatistics
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-!
# Narrow checks for degree statistics

These examples check the maximum, second maximum, first-maximum deletion, leaf conventions,
negative rotation control, and exact conditional-law values from hand computation.
-/

@[expose] public section

namespace BGWTest

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open BGW BGW.Probability.WordStatistics
open BGW.LocallyFinite

noncomputable section

example : listMaxDegree ([] : List ℕ) = 0 := by decide
example : listSecondMaxDegree ([] : List ℕ) = 0 := by decide
example (d : ℕ) : listMaxDegree [d] = d := by simp [listMaxDegree]
example (d : ℕ) : listSecondMaxDegree [d] = 0 := listSecondMaxDegree_singleton d
example : listMaxDegree [3, 1, 3] = 3 := by decide
example : listSecondMaxDegree [3, 1, 3] = 3 := by decide
example : deleteMaxCounts [3, 1, 3] = [1, 3] := by decide
example : deleteMaxCounts [2, 4, 1, 4, 3] = [2, 1, 4, 3] := by decide
example : deleteMaxCounts ([2, 4, 1, 4, 3].rotate 2) = [1, 3, 2, 4] := by decide
example : ¬([2, 1, 4, 3] ~r [1, 3, 2, 4]) := by decide
example : deletedMaximumWord [2, 0, 0] = [-1, -1] := by decide
example : (deletedMaximumWord [2, 0, 0]).sum = -2 := by decide
example : (listMaxDegree [2, 0, 0] : ℤ) = -(deletedMaximumWord [2, 0, 0]).sum := by decide
example : PlaneTree.maxDegree PlaneTree.leaf = 0 := by decide
example : PlaneTree.secondMaxDegree PlaneTree.leaf = 0 := by decide
example : deletedMaximumWord PlaneTree.leaf.degrees = [] := by decide
example : PlaneTree.leaf.degrees = [0] := by decide
example : PlaneTree.leaf.increments = [-1] := by decide

private def boundedVector {n k : ℕ} (ω : Fin n → Fin (k + 1)) : Fin n → ℕ :=
  fun i => ω i

private theorem boundedVector_injective {n k : ℕ} :
    Function.Injective (boundedVector (n := n) (k := k)) := by
  intro ω τ h
  funext i
  exact Fin.ext (congrFun h i)

private theorem pi_apply_bounded (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n k : ℕ} (hμ : ∀ d, k < d → μ {d} = 0) (A : Set (Fin n → ℕ)) :
    Measure.pi (fun _ : Fin n => μ) A =
      ∑' ω : Fin n → Fin (k + 1),
        Set.indicator A (fun ω => ∏ i, μ {ω i}) (boundedVector ω) := by
  rw [BGW.pi_eq_tsum_indicator]
  rw [← (boundedVector_injective (n := n) (k := k)).tsum_eq]
  intro ω hω
  have hle : ∀ i, ω i ≤ k := by
    intro i
    by_contra hi
    have hki : k < ω i := Nat.lt_of_not_ge hi
    have hprod : ∏ j, μ {ω j} = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hμ _ hki)
    exact hω (by simp [hprod])
  exact ⟨fun i => ⟨ω i, Nat.lt_succ_of_le (hle i)⟩, rfl⟩

private noncomputable def uniform012 : Measure ℕ :=
  (3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private instance : IsProbabilityMeasure uniform012 := ⟨by
  norm_num [uniform012, Measure.smul_apply, smul_eq_mul]
  calc
    (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
⟩

private theorem dirac_zero_vanishes_above_zero {d : ℕ} (hd : 0 < d) :
    Measure.dirac 0 {d} = 0 := by
  have hd0 : d ≠ 0 := by omega
  simp [hd0]

private theorem dirac_one_vanishes_above_one {d : ℕ} (hd : 1 < d) :
    Measure.dirac 1 {d} = 0 := by
  have hd1 : d ≠ 1 := by omega
  simp [hd1]

private theorem uniform012_apply_fin (d : Fin 3) : uniform012 {d.val} = (3 : ℝ≥0∞)⁻¹ := by
  fin_cases d <;> simp [uniform012, smul_eq_mul]

private theorem uniform012_vanishes_above_two {d : ℕ} (hd : 2 < d) :
    uniform012 {d} = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  have hd2 : d ≠ 2 := by omega
  simp [uniform012, smul_eq_mul, hd0, hd1, hd2]

example (k l : ℕ) :
    (bienaymeLaw (Measure.dirac 1))[|sizeEvent 2] (finiteDegreePairEvent {(k, l)}) = 0 ∧
      (Measure.pi fun _ : Fin 2 => Measure.dirac 1)[|countBridges 2]
        {ω | (listMaxDegree (List.ofFn ω), listSecondMaxDegree (List.ofFn ω)) ∈
          ({(k, l)} : Set (ℕ × ℕ))} = 0 := by
  rw [conditioned_degree_pair_event]
  have hmass : Measure.pi (fun _ : Fin 2 => Measure.dirac 1) (countBridges 2) = 0 := by
    rw [pi_apply_bounded (Measure.dirac 1) (k := 1)
      (fun _ h => dirac_one_vanishes_above_one h)]
    simp [boundedVector, countBridges]
    intro i hi
    generalize h0 : i 0 = a
    generalize h1 : i 1 = b
    fin_cases a <;> fin_cases b <;> simp_all
  rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hmass]
  simp


example :
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1] (finiteDegreePairEvent {(0, 0)}) = 1 ∧
      (Measure.pi fun _ : Fin 1 => Measure.dirac 0)[|countBridges 1]
        {ω | (listMaxDegree (List.ofFn ω), listSecondMaxDegree (List.ofFn ω)) ∈
          ({(0, 0)} : Set (ℕ × ℕ))} = 1 := by
  rw [conditioned_degree_pair_event]
  have hmass : Measure.pi (fun _ : Fin 1 => Measure.dirac 0) (countBridges 1) = 1 := by
    rw [pi_apply_bounded (Measure.dirac 0) (fun _ h => dirac_zero_vanishes_above_zero h)]
    simp [boundedVector, countBridges]
  have hinter : Measure.pi (fun _ : Fin 1 => Measure.dirac 0)
      (countBridges 1 ∩ {ω | (listMaxDegree (List.ofFn ω),
        listSecondMaxDegree (List.ofFn ω)) ∈ ({(0, 0)} : Set (ℕ × ℕ))}) = 1 := by
    rw [pi_apply_bounded (Measure.dirac 0) (fun _ h => dirac_zero_vanishes_above_zero h)]
    simp [boundedVector, countBridges, listMaxDegree, listSecondMaxDegree]
  rw [ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, hmass, hinter]
  simp

private theorem card_bridge_bounded5 :
    (Finset.univ.filter fun ω : Fin 5 → Fin 3 =>
      (ω 0 : ℕ) + ((ω 1 : ℕ) + ((ω 2 : ℕ) + ((ω 3 : ℕ) + (ω 4 : ℕ)))) = 4).card =
    45 := by
  decide

private theorem card_pair_bounded5 :
    (Finset.univ.filter fun ω : Fin 5 → Fin 3 =>
      (ω 0 : ℕ) + ((ω 1 : ℕ) + ((ω 2 : ℕ) + ((ω 3 : ℕ) + (ω 4 : ℕ)))) = 4 ∧
        max (ω 0 : ℕ)
          (max (ω 1 : ℕ) (max (ω 2 : ℕ) (max (ω 3 : ℕ) (ω 4 : ℕ)))) = 2 ∧
          ([(ω 0 : ℕ), (ω 1 : ℕ), (ω 2 : ℕ), (ω 3 : ℕ), (ω 4 : ℕ)].erase
            (max (ω 0 : ℕ) (max (ω 1 : ℕ) (max (ω 2 : ℕ)
              (max (ω 3 : ℕ) (ω 4 : ℕ)))))).toFinset.sup id = 2).card = 10 := by
  decide

example :
    (bienaymeLaw uniform012)[|sizeEvent 5] (finiteDegreePairEvent {(2, 2)}) = 2 / 9 ∧
      (Measure.pi fun _ : Fin 5 => uniform012)[|countBridges 5]
        {ω | (listMaxDegree (List.ofFn ω), listSecondMaxDegree (List.ofFn ω)) ∈
          ({(2, 2)} : Set (ℕ × ℕ))} = 2 / 9 := by
  rw [conditioned_degree_pair_event]
  have hmass : Measure.pi (fun _ : Fin 5 => uniform012) (countBridges 5) = 45 / 3 ^ 5 := by
    rw [pi_apply_bounded uniform012 (fun _ h => uniform012_vanishes_above_two h)]
    simp [uniform012_apply_fin, boundedVector, countBridges, Set.indicator_apply,
      Fin.sum_univ_succ, Finset.prod_const, tsum_fintype]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_bridge_bounded5]
    simp only [div_eq_mul_inv]
    rw [← ENNReal.inv_pow]
    norm_num
  have hinter : Measure.pi (fun _ : Fin 5 => uniform012)
      (countBridges 5 ∩ {ω | (listMaxDegree (List.ofFn ω),
        listSecondMaxDegree (List.ofFn ω)) ∈ ({(2, 2)} : Set (ℕ × ℕ))}) = 10 / 3 ^ 5 := by
    rw [pi_apply_bounded uniform012 (fun _ h => uniform012_vanishes_above_two h)]
    simp [uniform012_apply_fin, boundedVector, countBridges, Set.indicator_apply,
      Fin.sum_univ_succ, Finset.prod_const, tsum_fintype, listMaxDegree, listSecondMaxDegree]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_pair_bounded5]
    simp only [div_eq_mul_inv]
    rw [← ENNReal.inv_pow]
    norm_num
  rw [ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, hmass, hinter]
  simp only [and_self]
  calc
    (45 / 3 ^ 5 : ℝ≥0∞)⁻¹ * (10 / 3 ^ 5) = (243 / 45) * (10 / 243) := by
      norm_num only [Nat.reducePow]
      rw [ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num))]
    _ = (243 * 10) / (45 * 243) := by
      symm
      exact ENNReal.mul_div_mul_comm (Or.inl (by norm_num)) (Or.inl (by norm_num))
    _ = 2 / 9 := by
      apply (ENNReal.div_eq_div_iff (a := (9 : ℝ≥0∞)) (b := (45 * 243 : ℝ≥0∞))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      norm_num


/-! ## v2 test -/

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (A : Set ℕ) :
    (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ A}) =
      (Measure.pi fun _ : Fin 0 => μ)[|countBridges 0]
        {ω | listMaxDegree (List.ofFn ω) ∈ A} :=
  conditioned_maxDegree_event μ A

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (A : Set ℕ) :
    (bienaymeLaw μ)[|sizeEvent 0]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.secondMaxDegree t ∈ A}) =
      (Measure.pi fun _ : Fin 0 => μ)[|countBridges 0]
        {ω | listSecondMaxDegree (List.ofFn ω) ∈ A} :=
  conditioned_secondMaxDegree_event μ A

example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (_hn : n ≠ 0) (A : Set ℕ) :
    (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ A}) =
      (Measure.pi fun _ : Fin n => μ)[|countBridges n]
        {ω | listMaxDegree (List.ofFn ω) ∈ A} :=
  conditioned_maxDegree_event μ A

example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (_hn : n ≠ 0) (A : Set ℕ) :
    (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.secondMaxDegree t ∈ A}) =
      (Measure.pi fun _ : Fin n => μ)[|countBridges n]
        {ω | listSecondMaxDegree (List.ofFn ω) ∈ A} :=
  conditioned_secondMaxDegree_event μ A


end

end BGWTest
