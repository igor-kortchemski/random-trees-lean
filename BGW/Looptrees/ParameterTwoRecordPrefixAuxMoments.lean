/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Private moments of finite weighted Poisson sums

Factorial moments give the mean and variance of one Poisson variable; independent coordinates
then give the corresponding formulas for every finite weighted sum.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private theorem poisson_nat_moments (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) ∧
      (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r ∧
      Var[(fun n : ℕ => (n : ℝ)); poissonMeasure r] = r := by
  let w (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial
  have hsum : HasSum w 1 := hasSum_one_poissonMeasure r
  have hrec (n : ℕ) : w (n + 1) * (n + 1 : ℕ) = (r : ℝ) * w n := by
    simp only [w, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
  have hfirst : HasSum (fun n => w n * (n : ℝ)) (r : ℝ) := by
    have ht : HasSum (fun n : ℕ => w (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
      simpa only [hrec, mul_one] using hsum.mul_left (r : ℝ)
    simpa only [Nat.cast_zero, mul_zero, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ)) ht
  have hfalling : HasSum (fun n => w n * (n : ℝ) * ((n : ℝ) - 1)) ((r : ℝ) ^ 2) := by
    have heq (n : ℕ) :
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) =
          (r : ℝ) * (w n * (n : ℝ)) := by
      rw [hrec, Nat.cast_succ, add_sub_cancel_right, mul_assoc]
    have ht : HasSum (fun n : ℕ =>
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) ((r : ℝ) ^ 2) := by
      simpa only [heq, pow_two] using hfirst.mul_left (r : ℝ)
    simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ) * ((n : ℝ) - 1)) ht
  have hcenter : HasSum (fun n => w n * ((n : ℝ) - (r : ℝ)) ^ 2) (r : ℝ) := by
    convert (hfalling.add (hfirst.mul_left (1 - 2 * (r : ℝ)))).add
      (hsum.mul_left ((r : ℝ) ^ 2)) using 1
    · ext n
      ring
    · ring
  have hsquare : HasSum (fun n => w n * (n : ℝ) ^ 2) ((r : ℝ) ^ 2 + r) := by
    convert hfalling.add hfirst using 1
    ext n
    ring
  have hmean : (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r := by
    rw [integral_poissonMeasure]
    exact hfirst.tsum_eq
  have hsq : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (_ : ℝ)), w] using hsquare.summable
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hsq
  have hcint : (∫ n : ℕ, ((n : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r) = r := by
    rw [integral_poissonMeasure]
    exact hcenter.tsum_eq
  refine ⟨hmem, hmean, ?_⟩
  rw [variance_eq_integral hmem.aemeasurable, hmean]
  exact hcint

private theorem poisson_weightedSum_moments {k : ℕ} (r : Fin k → ℝ≥0) (w : Fin k → ℝ) :
    MemLp (fun n : Fin k → ℕ => ∑ i, w i * (n i : ℝ)) 2
        (Measure.pi (fun i => poissonMeasure (r i))) ∧
      (∫ n : Fin k → ℕ, (∑ i, w i * (n i : ℝ))
        ∂Measure.pi (fun i => poissonMeasure (r i))) = ∑ i, w i * (r i : ℝ) ∧
      Var[(fun n : Fin k → ℕ => ∑ i, w i * (n i : ℝ));
        Measure.pi (fun i => poissonMeasure (r i))] = ∑ i, w i ^ 2 * (r i : ℝ) := by
  let X (i : Fin k) (n : ℕ) : ℝ := w i * (n : ℝ)
  have hX (i : Fin k) : MemLp (X i) 2 (poissonMeasure (r i)) ∧
      (∫ n, X i n ∂poissonMeasure (r i)) = w i * (r i : ℝ) ∧
      Var[X i; poissonMeasure (r i)] = w i ^ 2 * (r i : ℝ) := by
    obtain ⟨hm, hi, hv⟩ := poisson_nat_moments (r i)
    refine ⟨hm.const_mul (w i), ?_, ?_⟩
    · simpa only [X, integral_const_mul] using congrArg (fun x => w i * x) hi
    · change Var[(fun n : ℕ => w i * (n : ℝ)); poissonMeasure (r i)] = _
      rw [variance_const_mul, hv]
  have hm (i : Fin k) : MemLp (fun n : Fin k → ℕ => X i (n i)) 2
      (Measure.pi (fun i => poissonMeasure (r i))) :=
    (hX i).1.comp_measurePreserving (measurePreserving_eval _ i)
  have hmem : MemLp (fun n : Fin k → ℕ => ∑ i, w i * (n i : ℝ)) 2
      (Measure.pi (fun i => poissonMeasure (r i))) := by
    simpa only [X] using memLp_finsetSum Finset.univ (fun i _ => hm i)
  have hi : (∫ n : Fin k → ℕ, (∑ i, w i * (n i : ℝ))
      ∂Measure.pi (fun i => poissonMeasure (r i))) = ∑ i, w i * (r i : ℝ) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      change (∫ n, X i (n i) ∂Measure.pi (fun i => poissonMeasure (r i))) = _
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete (f := X i)).aestronglyMeasurable,
        (measurePreserving_eval (fun i => poissonMeasure (r i)) i).map_eq]
      exact (hX i).2.1
    · intro i _
      exact (hm i).integrable (by norm_num)
  refine ⟨hmem, hi, ?_⟩
  have hv := variance_sum_pi (X := X) (fun i => (hX i).1)
  rw [show (fun n : Fin k → ℕ => ∑ i, w i * (n i : ℝ)) =
    ∑ i, fun n => X i (n i) by funext n; simp [X, Finset.sum_apply]]
  rw [hv]
  exact Finset.sum_congr rfl (fun i _ => (hX i).2.2)


private theorem moments_of_map_eq {Ω ρ : Type*} [MeasurableSpace Ω] [MeasurableSpace ρ]
    {P : Measure Ω} {Q : Measure ρ}
    {F : Ω → ℝ} {S : ρ → ℝ} (hF : Measurable F) (hS : Measurable S)
    (hmap : P.map F = Q.map S) (hm : MemLp S 2 Q) :
    MemLp F 2 P ∧ (∫ ω, F ω ∂P) = ∫ x, S x ∂Q ∧ Var[F; P] = Var[S; Q] := by
  have hmS : MemLp id 2 (Q.map S) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hS.aemeasurable).2 (by simpa using hm)
  have hmF : MemLp id 2 (P.map F) := hmap.symm ▸ hmS
  have hmem : MemLp F 2 P := by
    have h := (memLp_map_measure_iff aestronglyMeasurable_id hF.aemeasurable).1 hmF
    simpa only [Function.comp_def, id_eq] using h
  have hi : (∫ ω, F ω ∂P) = ∫ x, S x ∂Q := by
    calc
      _ = ∫ x, id x ∂P.map F := (integral_map hF.aemeasurable
        aestronglyMeasurable_id).symm
      _ = ∫ x, id x ∂Q.map S := by rw [hmap]
      _ = _ := integral_map hS.aemeasurable aestronglyMeasurable_id
  have hv : Var[F; P] = Var[S; Q] := by
    rw [← variance_id_map hF.aemeasurable, ← variance_id_map hS.aemeasurable, hmap]
  exact ⟨hmem, hi, hv⟩

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
