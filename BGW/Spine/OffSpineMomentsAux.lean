/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.GenerationSizeBias
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic

/-!
# Auxiliary off-spine concentration estimates

Finite-product exponential moments for the natural-valued off-spine generation law.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.OffSpineAux

open BGW BGW.StableTrees

private theorem pi_natSum_chernoff {g : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hzero : ν {0} = 0) {s b : ℝ} (hs : 0 ≤ s) :
    ((Measure.pi fun _ : Fin g => ν).map
      (fun x : Fin g → ℕ => ∑ i, (x i - 1))).real {k | (k : ℝ) ≤ b} ≤
        Real.exp (s * b) *
          (∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂ν) ^ g := by
  let P : Measure (Fin g → ℕ) := Measure.pi fun _ => ν
  let X : (Fin g → ℕ) → ℝ := fun x => ∑ i, ((x i : ℝ) - 1)
  let N : (Fin g → ℕ) → ℕ := fun x => ∑ i, (x i - 1)
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hXN : ∀ᵐ x ∂P, ((N x : ℕ) : ℝ) = X x := by
    have hi : ∀ i : Fin g, ∀ᵐ x ∂P, x i ≠ 0 := by
      intro i
      change ∀ᵐ x ∂(Measure.pi fun _ : Fin g => ν), x i ≠ 0
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin g => ν) (i := i)).eventually (show ∀ᵐ y : ℕ ∂ν, y ≠ 0 from by
          rw [ae_iff]
          simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using hzero)
    filter_upwards [eventually_all.2 hi] with x hx
    dsimp [N, X]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Nat.cast_one] using Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (hx i))
  have hset : N ⁻¹' {k : ℕ | (k : ℝ) ≤ b} =ᵐ[P] {x | X x ≤ b} := by
    filter_upwards [hXN] with x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hx]
  have hInt : Integrable (fun x => Real.exp (-s * X x)) P := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (s * g))
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hx : -(g : ℝ) ≤ X x := by
      dsimp [X]
      calc
        -(g : ℝ) = ∑ _i : Fin g, (-1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have : (0 : ℝ) ≤ x i := Nat.cast_nonneg _
          linarith
    nlinarith
  have hch := ProbabilityTheory.measure_le_le_exp_mul_mgf
    (μ := P) (X := X) b (neg_nonpos.mpr hs) hInt
  have hmgf : mgf X P (-s) =
      (∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂ν) ^ g := by
    rw [mgf]
    have heq : (fun x => Real.exp (-s * X x)) = fun x =>
        ∏ i : Fin g, Real.exp (-s * ((x i : ℝ) - 1)) := by
      funext x
      dsimp [X]
      rw [Finset.mul_sum, Real.exp_sum]
    rw [heq]
    change (∫ x : Fin g → ℕ, ∏ i : Fin g, Real.exp (-s * ((x i : ℝ) - 1))
      ∂(Measure.pi fun _ : Fin g => ν)) = _
    simpa using (integral_fintype_prod_eq_pow (ι := Fin g) (μ := ν)
      (fun k : ℕ => Real.exp (-s * ((k : ℝ) - 1))))
  calc
    ((Measure.pi fun _ : Fin g => ν).map N).real {k | (k : ℝ) ≤ b} =
        P.real (N ⁻¹' {k : ℕ | (k : ℝ) ≤ b}) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    _ = P.real {x | X x ≤ b} := by rw [measureReal_def, measureReal_def, measure_congr hset]
    _ ≤ Real.exp (-(-s) * b) * mgf X P (-s) := hch
    _ = Real.exp (s * b) *
        (∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂ν) ^ g := by rw [hmgf, neg_neg]

end BGW.Spine.OffSpineAux
