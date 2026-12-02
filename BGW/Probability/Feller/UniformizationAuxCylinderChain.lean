/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationAuxChain
import all BGW.Probability.Feller.UniformizationAuxKernel

/-!
# Conditional coordinate expectations for uniformization

A bounded measurable function of the chain up to step `m` can be held fixed while a test
at step `m + d` is integrated with the `d`th power of the kernel operator.
-/

open MeasureTheory ProbabilityTheory Preorder
open scoped ZeroAtInfty

namespace BGW.Probability.Feller.UniformizationAux

private theorem norm_apply_le (f : C₀(ℝ, ℝ)) (x : ℝ) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm x

private theorem integral_chain_weight_succ (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (x : ℝ) (n : ℕ) (W : (Finset.Iic n → ℝ) → ℝ) (hW : Measurable W)
    (C : ℝ) (hC : ∀ u, ‖W u‖ ≤ C) (f : C₀(ℝ, ℝ)) :
    (∫ z, W (frestrictLe n z) * f (z (n + 1)) ∂chainLaw K x) =
      ∫ z, W (frestrictLe n z) * integralC0Map K F hF f (z n) ∂chainLaw K x := by
  let _ := chainLaw_isProbabilityMeasure K x
  let κ := fun m : ℕ => K.comap (fun u : Finset.Iic m → ℝ => u ⟨m, by simp⟩)
    (measurable_pi_apply _)
  let pair : (ℕ → ℝ) → ((Finset.Iic n → ℝ) × ℝ) := fun z =>
    (frestrictLe n z, z (n + 1))
  let μ := (chainLaw K x).map (frestrictLe n)
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hjoint : (chainLaw K x).map pair = μ ⊗ₘ κ n :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hm : Measurable (fun p : (Finset.Iic n → ℝ) × ℝ => W p.1 * f p.2) :=
    (hW.comp measurable_fst).mul ((map_continuous f).measurable.comp measurable_snd)
  have hint : Integrable (fun p : (Finset.Iic n → ℝ) × ℝ => W p.1 * f p.2)
      (μ ⊗ₘ κ n) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (C * ‖f‖)
    exact ae_of_all _ fun p => by
      rw [norm_mul]
      exact mul_le_mul (hC p.1) (norm_apply_le f p.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hC p.1))
  have hp : Measurable pair := by
    exact (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  calc
    _ = ∫ p, W p.1 * f p.2 ∂(chainLaw K x).map pair :=
      (integral_map hp.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ u, ∫ y, W u * f y ∂κ n u ∂μ := by
      rw [hjoint, Measure.integral_compProd hint]
    _ = ∫ u, W u * integralC0Map K F hF f (u ⟨n, by simp⟩) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun u => by
        dsimp only
        rw [integral_const_mul, integralC0Map_apply]
        rfl
    _ = _ := by
      rw [integral_map (measurable_frestrictLe n).aemeasurable
        ((hW.mul ((map_continuous (integralC0Map K F hF f)).measurable.comp
          (measurable_pi_apply _))).aestronglyMeasurable)]
      rfl

private theorem integral_chain_weight_add (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (x : ℝ) (n d : ℕ) (W : (Finset.Iic n → ℝ) → ℝ) (hW : Measurable W)
    (C : ℝ) (hC : ∀ u, ‖W u‖ ≤ C) (f : C₀(ℝ, ℝ)) :
    (∫ z, W (frestrictLe n z) * f (z (n + d)) ∂chainLaw K x) =
      ∫ z, W (frestrictLe n z) * ((integralC0Map K F hF ^ d) f) (z n) ∂chainLaw K x := by
  induction d generalizing f with
  | zero => rw [Nat.add_zero, pow_zero]; rfl
  | succ d ih =>
      let h : n ≤ n + d := Nat.le_add_right n d
      let restrict : (Finset.Iic (n + d) → ℝ) → (Finset.Iic n → ℝ) :=
        frestrictLe₂ (π := fun _ : ℕ => ℝ) h
      have hstep := integral_chain_weight_succ K F hF x (n + d)
        (W ∘ restrict) (hW.comp (measurable_frestrictLe₂ h)) C
        (fun u => hC (restrict u)) f
      rw [Nat.add_succ, pow_succ]
      exact hstep.trans (ih (integralC0Map K F hF f))

end BGW.Probability.Feller.UniformizationAux
