/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
public import BGW.Probability.Levy.CadlagLaw
public import BGW.Skorokhod.DLoc
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Private measurable kernels for translated Lévy restrictions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Levy.LevyFellerConstruction

open BGW.Skorokhod BGW.Probability.Feller

private noncomputable def pathKernel {T : ℝ≥0} (μ : ProbabilityMeasure DLoc)
    (F : ℝ × DLoc → D (T : ℝ) ℝ) : Kernel ℝ (D (T : ℝ) ℝ) :=
  (Kernel.id ×ₖ Kernel.const ℝ (μ : Measure DLoc)).map F

private theorem pathKernel_apply {T : ℝ≥0} (μ : ProbabilityMeasure DLoc)
    (F : ℝ × DLoc → D (T : ℝ) ℝ) (hF : Measurable F) (x : ℝ) :
    pathKernel μ F x = (μ : Measure DLoc).map (fun p => F (x, p)) := by
  rw [pathKernel, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
  rfl

private noncomputable def pathProbability {T : ℝ≥0} (μ : ProbabilityMeasure DLoc)
    (F : ℝ × DLoc → D (T : ℝ) ℝ) (hF : Measurable F) (x : ℝ) :
    ProbabilityMeasure (D (T : ℝ) ℝ) :=
  ⟨pathKernel μ F x, by rw [pathKernel_apply μ F hF]; infer_instance⟩

private theorem pathProbability_apply {T : ℝ≥0} (μ : ProbabilityMeasure DLoc)
    (F : ℝ × DLoc → D (T : ℝ) ℝ) (hF : Measurable F) (x : ℝ) :
    (pathProbability μ F hF x : Measure (D (T : ℝ) ℝ)) =
      (μ : Measure DLoc).map (fun p => F (x, p)) :=
  pathKernel_apply μ F hF x

private theorem measurable_pathProbability {T : ℝ≥0} (μ : ProbabilityMeasure DLoc)
    (F : ℝ × DLoc → D (T : ℝ) ℝ) (hF : Measurable F) :
    Measurable (pathProbability μ F hF) := by
  exact (pathKernel μ F).measurable.subtype_mk

private theorem pathProbability_start {T : ℝ≥0} (μ : ProbabilityMeasure DLoc)
    (F : ℝ × DLoc → D (T : ℝ) ℝ) (hF : Measurable F)
    (hzero : (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0)
    (hstart : ∀ x p, F (x, p) ⟨0, le_rfl, T.coe_nonneg⟩ = x + p.1 0) (x : ℝ) :
    ((pathProbability μ F hF x : Measure (D (T : ℝ) ℝ)).map
      (fun p => p ⟨0, le_rfl, T.coe_nonneg⟩)) = Measure.dirac x := by
  have hm : Measurable (fun p : D (T : ℝ) ℝ => p ⟨0, le_rfl, T.coe_nonneg⟩) :=
    BGW.Skorokhod.measurable_eval _
  rw [pathProbability_apply μ F hF]
  erw [Measure.map_map hm (hF.comp measurable_prodMk_left)]
  have hcongr : (fun p : D (T : ℝ) ℝ => p ⟨0, le_rfl, T.coe_nonneg⟩) ∘ F ∘
      Prod.mk x =ᵐ[(μ : Measure DLoc)] (fun p => x + p.1 0) := by
    filter_upwards [] with p
    exact hstart x p
  rw [Measure.map_congr hcongr]
  have hev : Measurable (fun p : DLoc => x + p.1 0) :=
    measurable_const.add (DLoc.measurable_eval 0)
  erw [← Measure.map_map (measurable_const.add measurable_id) (DLoc.measurable_eval 0)]
  rw [hzero]
  simp

end BGW.Probability.Levy.LevyFellerConstruction
