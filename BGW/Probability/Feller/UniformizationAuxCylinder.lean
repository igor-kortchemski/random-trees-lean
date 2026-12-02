/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationAuxCylinderChain
import all BGW.Probability.Feller.UniformizationAuxCylinderClock
import all BGW.Probability.Feller.UniformizationAuxClock
import all BGW.Probability.Feller.UniformizationAuxChain
import all BGW.Probability.Feller.UniformizationAuxKernel
import all BGW.Probability.Feller.UniformizationAuxSemigroup
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Averaging finite chain cylinders

The ordered tests are evaluated at successive discrete increments of the chain. After averaging
each increment against its Poisson law, the same nested expression uses the exponential operators.
-/

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal NNReal ZeroAtInfty

namespace BGW.Probability.Feller.UniformizationAux


private noncomputable def nestedCylinder {ι : Type*}
    (op : ι → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) :
    (n : ℕ) → (Fin (n + 1) → ι) → (Fin (n + 1) → C₀(ℝ, ℝ)) → C₀(ℝ, ℝ)
  | 0, d, f => op (d 0) (f 0)
  | n + 1, d, f => op (d 0) (f 0 * nestedCylinder op n (Fin.tail d) (Fin.tail f))

private theorem norm_nestedCylinder_le {ι : Type*}
    (op : ι → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) (hop : ∀ i, ‖op i‖ ≤ 1)
    (n : ℕ) (d : Fin (n + 1) → ι) (f : Fin (n + 1) → C₀(ℝ, ℝ)) :
    ‖nestedCylinder op n d f‖ ≤ ∏ i, ‖f i‖ := by
  induction n with
  | zero => simpa [nestedCylinder] using (op (d 0)).le_of_opNorm_le (hop (d 0)) (f 0)
  | succ n ih =>
      rw [nestedCylinder, Fin.prod_univ_succ]
      calc
        _ ≤ ‖f 0 * nestedCylinder op n (Fin.tail d) (Fin.tail f)‖ := by
          simpa only [one_mul] using (op (d 0)).le_of_opNorm_le (hop (d 0)) _
        _ ≤ ‖f 0‖ * ‖nestedCylinder op n (Fin.tail d) (Fin.tail f)‖ := norm_mul_le _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (Fin.tail d) (Fin.tail f)) (norm_nonneg _)

private theorem integral_chain_cylinder_weight (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (x : ℝ) (n m : ℕ) (d : Fin (n + 1) → ℕ) (f : Fin (n + 1) → C₀(ℝ, ℝ))
    (W : (Finset.Iic m → ℝ) → ℝ) (hW : Measurable W) (C : ℝ)
    (hC : ∀ u, ‖W u‖ ≤ C) :
    (∫ z, W (frestrictLe m z) * (∏ i, f i (z (m + Fin.partialSum d i.succ)))
      ∂chainLaw K x) =
      ∫ z, W (frestrictLe m z) *
        nestedCylinder (fun j => integralC0Map K F hF ^ j) n d f (z m) ∂chainLaw K x := by
  induction n generalizing m C with
  | zero =>
      simpa [nestedCylinder, Fin.partialSum_succ'] using
        integral_chain_weight_add K F hF x m (d 0) W hW C hC (f 0)
  | succ n ih =>
      let a := m + d 0
      let hma : m ≤ a := Nat.le_add_right m (d 0)
      let V : (Finset.Iic a → ℝ) → ℝ := fun u =>
        W (frestrictLe₂ (π := fun _ : ℕ => ℝ) hma u) * f 0 (u ⟨a, by simp⟩)
      have hV : Measurable V := (hW.comp (measurable_frestrictLe₂ hma)).mul
        ((map_continuous (f 0)).measurable.comp (measurable_pi_apply _))
      have hCV (u : Finset.Iic a → ℝ) : ‖V u‖ ≤ C * ‖f 0‖ := by
        dsimp only [V]
        rw [norm_mul]
        exact mul_le_mul (hC _) (norm_apply_le _ _) (norm_nonneg _)
          ((norm_nonneg _).trans (hC (frestrictLe₂ (π := fun _ : ℕ => ℝ) hma u)))
      have hsplit (z : ℕ → ℝ) :
          W (frestrictLe m z) * (∏ i, f i (z (m + Fin.partialSum d i.succ))) =
            V (frestrictLe a z) * (∏ i, Fin.tail f i
              (z (a + Fin.partialSum (Fin.tail d) i.succ))) := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.partialSum_succ', Fin.partialSum_zero, add_zero, ← add_assoc]
        rw [← mul_assoc]
        rfl
      simp_rw [hsplit, ih a (Fin.tail d) (Fin.tail f) V hV (C * ‖f 0‖) hCV]
      change (∫ z, (W (frestrictLe m z) * f 0 (z a)) *
        nestedCylinder (fun j => integralC0Map K F hF ^ j) n (Fin.tail d) (Fin.tail f) (z a)
        ∂chainLaw K x) = _
      simp only [mul_assoc, ← ZeroAtInftyContinuousMap.mul_apply, nestedCylinder]
      exact integral_chain_weight_add K F hF x m (d 0) W hW C hC _

private theorem integral_chain_cylinder (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (x : ℝ) (n : ℕ) (d : Fin (n + 1) → ℕ) (f : Fin (n + 1) → C₀(ℝ, ℝ)) :
    (∫ z, (∏ i, f i (z (Fin.partialSum d i.succ))) ∂chainLaw K x) =
      nestedCylinder (fun j => integralC0Map K F hF ^ j) n d f x := by
  calc
    _ = ∫ z, nestedCylinder (fun j => integralC0Map K F hF ^ j) n d f (z 0)
        ∂chainLaw K x := by
      simpa only [zero_add, one_mul] using
        integral_chain_cylinder_weight K F hF x n 0 d f (fun _ => 1) measurable_const 1
          (fun _ => norm_one.le)
    _ = _ := integral_chain_eval_zero K _ x

private theorem pow_contraction (L : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ))
    (hL : ‖L‖ ≤ 1) (m : ℕ) : ‖L ^ m‖ ≤ 1 := by
  induction m with
  | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
      rw [pow_succ]
      calc
        ‖L ^ m * L‖ ≤ ‖L ^ m‖ * ‖L‖ :=
          ContinuousLinearMap.opNorm_comp_le (L ^ m) L
        _ ≤ 1 * 1 := mul_le_mul ih hL (norm_nonneg L) zero_le_one
        _ = 1 := one_mul 1

private theorem integral_poisson_pow (L : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ))
    (hL : ‖L‖ ≤ 1) (rate t : ℝ≥0) (f : C₀(ℝ, ℝ)) :
    (∫ j, (L ^ (j : ℕ)) f ∂poissonMeasure (rate * t)) = jumpExp L rate t f := by
  have hint : Integrable (fun j : ℕ => (L ^ j) f) (poissonMeasure (rate * t)) :=
    Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun j => by
        simpa only [one_mul] using (L ^ j).le_of_opNorm_le (pow_contraction L hL j) f)
  apply (hasSum_integral_poissonMeasure hint).unique
  simpa only [NNReal.coe_mul, neg_mul] using (hasSum_jumpExp_apply L rate t f)

private theorem integral_nestedCylinder (L : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ))
    (hL : ‖L‖ ≤ 1) (rate : ℝ≥0) (n : ℕ) (t : Fin (n + 1) → ℝ≥0)
    (f : Fin (n + 1) → C₀(ℝ, ℝ)) :
    (∫ d, nestedCylinder (fun j : ℕ => L ^ j) n d f
      ∂Measure.pi (fun i => poissonMeasure (rate * t i))) =
      nestedCylinder (fun s : ℝ≥0 => jumpExp L rate s) n t f := by
  induction n with
  | zero =>
      let _ : Unique (Fin 1) := ⟨⟨0⟩, fun i => Fin.ext (by omega)⟩
      have h := (measurePreserving_piUnique (fun i => poissonMeasure (rate * t i))).integral_comp'
        (fun j : ℕ => (L ^ j) (f 0))
      change (∫ d : Fin 1 → ℕ, (L ^ d 0) (f 0)
        ∂Measure.pi (fun i => poissonMeasure (rate * t i))) =
        ∫ j, (L ^ j) (f 0) ∂poissonMeasure (rate * t 0) at h
      exact h.trans (integral_poisson_pow L hL rate (t 0) (f 0))
  | succ n ih =>
      let μ := poissonMeasure (rate * t 0)
      let ν := Measure.pi (fun i => poissonMeasure (rate * Fin.tail t i))
      let H := fun d => nestedCylinder (fun j : ℕ => L ^ j) n d (Fin.tail f)
      let M (j : ℕ) := (L ^ j).comp (ContinuousLinearMap.mul ℝ _ (f 0))
      have he := (measurePreserving_piFinSuccAbove
        (fun i => poissonMeasure (rate * t i)) 0).symm
      have hsplit : (∫ d, nestedCylinder (fun j : ℕ => L ^ j) (n + 1) d f
          ∂Measure.pi (fun i => poissonMeasure (rate * t i))) =
          ∫ p : ℕ × (Fin (n + 1) → ℕ), M p.1 (H p.2) ∂μ.prod ν := by
        rw [← he.integral_comp']
        congr 1
      have hnorm := norm_nestedCylinder_le (fun j : ℕ => L ^ j) (pow_contraction L hL)
      have hH : Integrable H ν := Integrable.of_bound
        StronglyMeasurable.of_discrete.aestronglyMeasurable (∏ i, ‖Fin.tail f i‖)
        (ae_of_all _ fun d => hnorm n d (Fin.tail f))
      have hprod : Integrable (fun p : ℕ × (Fin (n + 1) → ℕ) => M p.1 (H p.2))
          (μ.prod ν) := by
        apply Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
          (∏ i, ‖f i‖)
        exact ae_of_all _ fun p => hnorm (n + 1) (Fin.cons p.1 p.2) f
      rw [hsplit, integral_prod _ hprod]
      have hIH : (∫ p, H p ∂ν) =
          nestedCylinder (fun s : ℝ≥0 => jumpExp L rate s) n (Fin.tail t) (Fin.tail f) :=
        ih (Fin.tail t) (Fin.tail f)
      simp_rw [show ∀ j, (∫ p, M j (H p) ∂ν) = M j (∫ p, H p ∂ν) from
        fun j => (M j).integral_comp_comm hH, hIH]
      exact integral_poisson_pow L hL rate (t 0) _

private def orderedCylinderGap {k : ℕ} (s : ℝ≥0) (t : Fin k → ℝ≥0) (i : Fin k) :
    ℝ≥0 := t i - if hi : i.val = 0 then s else t ⟨i.val - 1, by omega⟩

private theorem poisson_scaled_timeGap {k : ℕ} (rate : ℝ≥0) (t : Fin k → ℝ≥0)
    (ht : Monotone t) (i : Fin k) :
    (poissonCylinderTimeGap (fun j => ((rate * t j : ℝ≥0) : ℝ)) i).toNNReal =
      rate * orderedCylinderGap 0 t i := by
  have h (j : Fin k) (hj : j ≤ i) :
      (rate : ℝ) * (t i : ℝ) - (rate : ℝ) * (t j : ℝ) =
        ((rate * (t i - t j) : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_sub (ht hj), mul_sub]
  unfold poissonCylinderTimeGap orderedCylinderGap previous
  split_ifs
  · rw [sub_zero, tsub_zero, Real.toNNReal_coe]
  · dsimp only
    rw [NNReal.coe_mul, NNReal.coe_mul, h _ (Nat.sub_le _ _), Real.toNNReal_coe]

private theorem integral_counted_chain_cylinder (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (rate : ℝ≥0) (x : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    (f : Fin (n + 1) → C₀(ℝ, ℝ)) :
    (∫ w : (ℕ → ℝ) × (ℕ → ℝ), ∏ i, f i (w.1 (clockCount w.2
        ((rate : ℝ) * (t i : ℝ)))) ∂(chainLaw K x).prod clockLaw) =
      nestedCylinder (fun s : ℝ≥0 => jumpExp (integralC0Map K F hF) rate s) n
        (orderedCylinderGap 0 t) f x := by
  let _ := chainLaw_isProbabilityMeasure K x
  let _ : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  let t' : Fin (n + 1) → ℝ≥0 := fun i => rate * t i
  let Q : (ℕ → ℝ) → Fin (n + 1) → ℕ := fun clock i => clockCount clock (t' i)
  let G : (ℕ → ℝ) × (Fin (n + 1) → ℕ) → ℝ := fun p => ∏ i, f i (p.1 (p.2 i))
  have hQ : Measurable Q := Measurable.of_eval fun i => measurable_clockCount (t' i)
  have hG : Measurable G := measurable_from_prod_countable_left fun q =>
    Finset.measurable_prod _ fun i _ =>
      (map_continuous (f i)).measurable.comp (measurable_pi_apply (q i))
  have hbound (p : (ℕ → ℝ) × (Fin (n + 1) → ℕ)) : ‖G p‖ ≤ ∏ i, ‖f i‖ := by
    rw [show ‖G p‖ = ∏ i, ‖f i (p.1 (p.2 i))‖ by
      simp only [G, Real.norm_eq_abs, Finset.abs_prod]]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_apply_le _ _
  have hint : Integrable (fun w : (ℕ → ℝ) × (ℕ → ℝ) => G (w.1, Q w.2))
      ((chainLaw K x).prod clockLaw) :=
    have hm := hG.comp (measurable_fst.prodMk (hQ.comp measurable_snd))
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun w => hbound (w.1, Q w.2))
  let H := fun q : Fin (n + 1) → ℕ => ∫ z, G (z, q) ∂chainLaw K x
  change (∫ w, G (w.1, Q w.2) ∂(chainLaw K x).prod clockLaw) = _
  rw [integral_prod_symm _ hint]
  change (∫ clock, H (Q clock) ∂clockLaw) = _
  rw [← integral_map hQ.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable]
  have hmono : Monotone t' := fun _ _ hij => mul_le_mul_of_nonneg_left (ht hij) zero_le
  change (∫ q, H q ∂clockLaw.map Q) = _
  rw [show clockLaw.map Q = _ from map_clockCount_cylinder t' hmono, poissonCylinderLaw,
    integral_map (measurable_of_countable _).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable]
  simp_rw [show (fun i => poissonMeasure
      (poissonCylinderTimeGap (fun j => (t' j : ℝ)) i).toNNReal) =
      (fun i => poissonMeasure (rate * orderedCylinderGap 0 t i)) from
    funext fun i => congrArg poissonMeasure (poisson_scaled_timeGap rate t ht i)]
  let L := integralC0Map K F hF
  have hL : ‖L‖ ≤ 1 := integralC0Map_norm_le K F hF
  let g := fun d => nestedCylinder (fun j : ℕ => L ^ j) n d f
  let ν := Measure.pi (fun i => poissonMeasure (rate * orderedCylinderGap 0 t i))
  change (∫ d, H (fun i => Fin.partialSum d i.succ) ∂ν) = _
  simp_rw [show ∀ d, H (fun i => Fin.partialSum d i.succ) = g d x from
    fun d => integral_chain_cylinder K F hF x n d f]
  let ev : C₀(ℝ, ℝ) →L[ℝ] ℝ :=
    (LinearMap.mkContinuous
      { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      1 fun f => by
        change ‖f x‖ ≤ 1 * ‖f‖
        rw [one_mul]
        exact norm_apply_le f x)
  have hg : Integrable g ν :=
    Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable _
      (ae_of_all _ fun d =>
        norm_nestedCylinder_le (fun j : ℕ => L ^ j) (pow_contraction L hL) n d f)
  change (∫ d, ev (g d) ∂ν) = _
  rw [ev.integral_comp_comm hg]
  exact congrArg ev (integral_nestedCylinder L hL rate n (orderedCylinderGap 0 t) f)

end BGW.Probability.Feller.UniformizationAux
