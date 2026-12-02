/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationAuxKernel
import BGW.Probability.RealWalk

/-!
# Private trajectory expectations for uniformization

Iterates of the kernel operator compute coordinate expectations of the canonical history-independent
chain. This is the chain half of the identification with the operator-exponential semigroup.
-/

open MeasureTheory ProbabilityTheory
open scoped ZeroAtInfty

namespace BGW.Probability.Feller.UniformizationAux

private noncomputable def chainLaw (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    Measure (ℕ → ℝ) :=
  Kernel.trajMeasure (Measure.dirac x) (fun n =>
    K.comap (fun u : Π _i : Finset.Iic n, ℝ => u ⟨n, by simp⟩)
      (measurable_pi_apply _))

private theorem chainLaw_isProbabilityMeasure (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (x : ℝ) : IsProbabilityMeasure (chainLaw K x) := by
  unfold chainLaw
  infer_instance

private theorem chainLaw_map_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    (chainLaw K x).map (fun z => z 0) = Measure.dirac x := by
  let κ := fun n : ℕ => K.comap (fun u : Π _i : Finset.Iic n, ℝ => u ⟨n, by simp⟩)
    (measurable_pi_apply _)
  have hrestrict := Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ => ℝ) (κ := κ) 0 0
    (fun _ : Finset.Iic (0 : ℕ) => x)
  rw [Kernel.partialTraj_self, Kernel.id_apply] at hrestrict
  have heval : Measure.map (fun z : ℕ → ℝ => z 0)
      (Kernel.traj κ 0 (fun _ : Finset.Iic (0 : ℕ) => x)) = Measure.dirac x := by
    rw [show (fun z : ℕ → ℝ => z 0) =
      (fun u : Π _i : Finset.Iic 0, ℝ => u ⟨0, by simp⟩) ∘
        Preorder.frestrictLe 0 by rfl]
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hrestrict, Measure.map_dirac]
  unfold chainLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop)]
  simp only [Measure.map_dirac]
  rw [Measure.dirac_bind (Kernel.measurable _), Kernel.map_apply]
  change Measure.map (fun z : ℕ → ℝ => z 0)
    (Kernel.traj κ 0 (fun _ : Finset.Iic (0 : ℕ) => x)) = Measure.dirac x
  exact heval
  all_goals fun_prop

private theorem integrable_chain_eval (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (f : C₀(ℝ, ℝ)) (x : ℝ) (n : ℕ) :
    Integrable (fun chain : ℕ → ℝ => f (chain n)) (chainLaw K x) := by
  let _ := chainLaw_isProbabilityMeasure K x
  apply Integrable.of_bound
    (((map_continuous f).measurable.comp (measurable_pi_apply n)).aestronglyMeasurable) ‖f‖
  filter_upwards [] with chain
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm (chain n)

private theorem integral_chain_eval_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (f : C₀(ℝ, ℝ)) (x : ℝ) : ∫ chain, f (chain 0) ∂chainLaw K x = f x := by
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (map_continuous f).measurable.aestronglyMeasurable, chainLaw_map_zero, integral_dirac]

private theorem integral_chain_eval (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (f : C₀(ℝ, ℝ)) (x : ℝ) (n : ℕ) :
    ∫ chain, f (chain n) ∂chainLaw K x = (integralC0Map K F hF ^ n) f x := by
  let _ := chainLaw_isProbabilityMeasure K x
  induction n generalizing f with
  | zero => rw [pow_zero]; exact integral_chain_eval_zero K f x
  | succ n ih =>
      let κ := fun m : ℕ => K.comap (fun u : Π _i : Finset.Iic m, ℝ => u ⟨m, by simp⟩)
        (measurable_pi_apply _)
      let last : (Π _i : Finset.Iic n, ℝ) → ℝ := fun u => u ⟨n, by simp⟩
      let pair : (ℕ → ℝ) → ((Π _i : Finset.Iic n, ℝ) × ℝ) := fun z =>
        (Preorder.frestrictLe n z, z (n + 1))
      have hjoint : (chainLaw K x).map pair =
          ((chainLaw K x).map (Preorder.frestrictLe n)) ⊗ₘ κ n := by
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
      have hpair : Measurable pair := by fun_prop
      have hprod : Integrable (fun z : (Π _i : Finset.Iic n, ℝ) × ℝ => f z.2)
          (((chainLaw K x).map (Preorder.frestrictLe n)) ⊗ₘ κ n) := by
        apply Integrable.of_bound
          (((map_continuous f).measurable.comp measurable_snd).aestronglyMeasurable) ‖f‖
        filter_upwards [] with z
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact f.toBCF.norm_coe_le_norm z.2
      calc
        ∫ chain, f (chain (n + 1)) ∂chainLaw K x =
            ∫ z, f z.2 ∂(chainLaw K x).map pair := by
          rw [integral_map (f := fun z : (Π _i : Finset.Iic n, ℝ) × ℝ => f z.2)
            hpair.aemeasurable
            ((map_continuous f).measurable.comp measurable_snd).aestronglyMeasurable]
        _ = ∫ z, f z.2 ∂((chainLaw K x).map (Preorder.frestrictLe n)) ⊗ₘ κ n := by
          rw [hjoint]
        _ = ∫ u, ∫ y, f y ∂κ n u ∂(chainLaw K x).map (Preorder.frestrictLe n) :=
          Measure.integral_compProd hprod
        _ = ∫ u, integralC0Map K F hF f (last u)
            ∂(chainLaw K x).map (Preorder.frestrictLe n) := by
          apply integral_congr_ae
          filter_upwards [] with u
          rw [integralC0Map_apply]
          rfl
        _ = ∫ chain, integralC0Map K F hF f (chain n) ∂chainLaw K x := by
          rw [integral_map (f := fun u : Π _i : Finset.Iic n, ℝ =>
            integralC0Map K F hF f (last u)) (by fun_prop)
            ((map_continuous (integralC0Map K F hF f)).measurable.comp
              (show Measurable last by unfold last; fun_prop)).aestronglyMeasurable]
          rfl
        _ = (integralC0Map K F hF ^ n) (integralC0Map K F hF f) x := ih _
        _ = (integralC0Map K F hF ^ (n + 1)) f x := by
          rw [pow_succ]
          rfl

end BGW.Probability.Feller.UniformizationAux
