/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.Uniformization
import all BGW.Probability.JumpHold
import BGW.Probability.CompetingClocksAuxLaw

/-!
# Latent accepted and padded destination steps

The Boolean coordinate distinguishes a destination accepted from the original jump kernel from a
padding self-loop. In particular, an accepted destination equal to the current state is retained.
-/

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.JumpHold (lastStateKernel map_initialState)

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

local instance markovLastState (K : Kernel E E) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (lastStateKernel K n) := by
  unfold lastStateKernel
  infer_instance

private theorem map_chain_of_map_kernel (K : Kernel E E) [IsMarkovKernel K]
    [MeasurableSingletonClass F] (L : Kernel F F) [IsMarkovKernel L]
    (x : E) (f : E → F) (hf : Measurable f)
    (hKL : ∀ y, (K y).map f = L (f y)) :
    (Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x) (lastStateKernel K)).map
        (fun z i => f (z i)) =
      Kernel.trajMeasure (X := fun _ => F) (Measure.dirac (f x)) (lastStateKernel L) := by
  let μ := Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x) (lastStateKernel K)
  let Y (z : ℕ → E) (i : ℕ) := f (z i)
  have hY : Measurable Y := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hzero : ∀ᵐ z ∂μ, Y z 0 = f x := by
    have he : μ.map (fun z => z 0) = Measure.dirac x := map_initialState K x
    have hy : μ.map (fun z => Y z 0) = Measure.dirac (f x) := by
      rw [show (fun z => Y z 0) = f ∘ fun z => z 0 from rfl,
        ← Measure.map_map hf (measurable_pi_apply 0), he, Measure.map_dirac' hf]
    have hid : ∀ᵐ y ∂μ.map (fun z => Y z 0), y = f x := by
      rw [hy, ae_dirac_eq]
      simp
    exact (ae_map_iff (Measurable.eval hY).aemeasurable (measurableSet_singleton _)).mp hid
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ Y hY
    (f x) hzero
  intro i
  let g (p : Finset.Iic i → E) (j : Finset.Iic i) := f (p j)
  have hg : Measurable g := Measurable.of_eval fun j => hf.comp (measurable_pi_apply j)
  have hpair : μ.map (fun z => (frestrictLe i z, z (i + 1))) =
      μ.map (frestrictLe i) ⊗ₘ lastStateKernel K i :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hm : Measurable (fun z : ℕ → E => (frestrictLe i z, z (i + 1))) :=
    (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  change μ.map ((Prod.map g f) ∘ fun z => (frestrictLe i z, z (i + 1))) =
    μ.map (g ∘ frestrictLe i) ⊗ₘ lastStateKernel L i
  rw [← Measure.map_map (hg.prodMap hf) hm, hpair,
    ← Measure.map_map hg (measurable_frestrictLe _)]
  ext s hs
  rw [Measure.map_apply (hg.prodMap hf) hs,
    Measure.compProd_apply ((hg.prodMap hf) hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  apply lintegral_congr
  intro p
  change K (p ⟨i, by simp⟩) (f ⁻¹' (Prod.mk (g p) ⁻¹' s)) =
    L (f (p ⟨i, by simp⟩)) (Prod.mk (g p) ⁻¹' s)
  rw [← hKL, Measure.map_apply hf (measurable_prodMk_left hs)]

private theorem measurable_smul_measure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {w : α → ℝ≥0∞} {μ : α → Measure β}
    (hw : Measurable w) (hμ : Measurable μ) : Measurable (fun x => w x • μ x) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp hμ)

/-- The latent step kernel: accepted jumps carry their acceptance mark; padding is marked false. -/
private noncomputable def markedKernel (J : Kernel ℝ ℝ) (C : ℝ≥0∞) :
    Kernel ℝ (Bool × ℝ) where
  toFun y := (C⁻¹ • J y).map (fun r => (true, r)) +
    ((1 - C⁻¹ * J y Set.univ) • Measure.dirac y).map (fun r => (false, r))
  measurable' := by
    have hacc : Measurable (fun y : ℝ => (J y).map (fun r => (true, r))) := by
      have h : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
      have heq : (fun y : ℝ => (J y).map (fun r => (true, r))) =
          J.map (fun r => (true, r)) := by
        funext y
        exact (Kernel.map_apply J h y).symm
      rw [heq]
      exact Kernel.measurable _
    have hpad : Measurable (fun y : ℝ =>
        (Measure.dirac y).map (fun r => (false, r))) := by
      simpa only [Measure.map_dirac, Function.comp_def] using
        (Measure.measurable_dirac.comp (measurable_const.prodMk measurable_id) :
          Measurable (fun y : ℝ => Measure.dirac (false, y)))
    have hq : Measurable (fun y : ℝ => J y Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp (Kernel.measurable J)
    have hacc' : Measurable (fun y : ℝ => (C⁻¹ • J y).map (fun r => (true, r))) := by
      have htrue : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
      have heq : (fun y : ℝ => (C⁻¹ • J y).map (fun r => (true, r))) =
          fun y => C⁻¹ • (J y).map (fun r => (true, r)) := by
        funext y
        exact Measure.map_smul _ htrue.aemeasurable
      rw [heq]
      exact measurable_smul_measure measurable_const hacc
    have hpad' : Measurable (fun y : ℝ =>
        ((1 - C⁻¹ * J y Set.univ) • Measure.dirac y).map (fun r => (false, r))) := by
      have hfalse : Measurable (fun r : ℝ => (false, r)) := measurable_const.prodMk measurable_id
      have heq : (fun y : ℝ =>
          ((1 - C⁻¹ * J y Set.univ) • Measure.dirac y).map (fun r => (false, r))) =
          fun y => (1 - C⁻¹ * J y Set.univ) •
            (Measure.dirac y).map (fun r => (false, r)) := by
        funext y
        exact Measure.map_smul _ hfalse.aemeasurable
      rw [heq]
      exact measurable_smul_measure
        (measurable_const.sub (measurable_const.mul hq)) hpad
    exact hacc'.add hpad'

private theorem isMarkovKernel_markedKernel (J : Kernel ℝ ℝ) {C : ℝ≥0∞}
    (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤) (hq : ∀ y, J y Set.univ ≤ C) :
    IsMarkovKernel (markedKernel J C) := by
  constructor
  intro y
  constructor
  change ((C⁻¹ • J y).map (fun r => (true, r)) +
    ((1 - C⁻¹ * J y Set.univ) • Measure.dirac y).map (fun r => (false, r))) Set.univ = 1
  have htrue : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
  have hfalse : Measurable (fun r : ℝ => (false, r)) := measurable_const.prodMk measurable_id
  rw [Measure.add_apply, Measure.map_apply htrue MeasurableSet.univ,
    Measure.map_apply hfalse MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hle : C⁻¹ * J y Set.univ ≤ 1 := by
    calc
      C⁻¹ * J y Set.univ ≤ C⁻¹ * C := by gcongr; exact hq y
      _ = 1 := ENNReal.inv_mul_cancel hC₀ hCtop
  exact add_tsub_cancel_of_le hle

private theorem markedKernel_map_snd (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (y : ℝ) :
    (markedKernel J C y).map Prod.snd = C⁻¹ • J y +
      (1 - C⁻¹ * J y Set.univ) • Measure.dirac y := by
  change ((C⁻¹ • J y).map (fun r => (true, r)) +
    ((1 - C⁻¹ * J y Set.univ) • Measure.dirac y).map (fun r => (false, r))).map Prod.snd = _
  rw [Measure.map_add _ _ measurable_snd]
  have htrue : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
  have hfalse : Measurable (fun r : ℝ => (false, r)) := measurable_const.prodMk measurable_id
  rw [Measure.map_map measurable_snd htrue, Measure.map_map measurable_snd hfalse]
  simp only [Function.comp_def, Measure.map_id']

end BGW.Probability.Feller.UniformizationJumpHoldAux
