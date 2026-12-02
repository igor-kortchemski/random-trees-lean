/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange

/-!
# Trimmed marked-law bridges for tilted spinal changes

The field marginals of a marked law, trimmed to generation and upper-line σ-fields, are read as
trimmed pushforwards, and a joint law factors through its conditional distribution.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BGW.BranchingRandomWalk

private theorem tsc_markedGenerationMeasure_eq (Q : Measure CriticalMarkedField) (n : ℕ) :
    criticalMarkedGenerationMeasure Q n =
      (Q.map Prod.fst).trim (criticalGenerationMeasurableSpace_le n) := rfl

private theorem tsc_markedUpperLineMeasure_eq (Q : Measure CriticalMarkedField) (L x : ℝ) :
    criticalMarkedUpperLineMeasure Q L x =
      (Q.map Prod.fst).trim (criticalUpperLineMeasurableSpace_le L x) := rfl

private theorem tsc_condDistrib_jointLaw {M D A : Type*} [MeasurableSpace M]
    [MeasurableSpace D] [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] (μ : Measure M) [IsProbabilityMeasure μ] (X : M → D) (Y : M → A)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    μ.map (fun m => (X m, Y m)) = (μ.map X).bind (fun z =>
      (ProbabilityTheory.condDistrib Y X μ z).map (fun a => (z, a))) := by
  let _ : IsMarkovKernel (ProbabilityTheory.condDistrib Y X μ) := inferInstance
  have hcomp := ProbabilityTheory.compProd_map_condDistrib (μ := μ) (X := X) (Y := Y) hX hY
  rw [← hcomp]
  ext s hs
  have hmap : AEMeasurable (fun z =>
      (ProbabilityTheory.condDistrib Y X μ z).map (fun a => (z, a))) (μ.map X) := by
    apply Measurable.aemeasurable
    apply Measure.measurable_of_measurable_coe _ fun t ht => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left ht]
    exact Kernel.measurable_kernel_prodMk_left ht
  rw [Measure.bind_apply hs hmap, Measure.compProd_apply hs]
  exact lintegral_congr fun z => (Measure.map_apply measurable_prodMk_left hs).symm

end BGW.BranchingRandomWalk
