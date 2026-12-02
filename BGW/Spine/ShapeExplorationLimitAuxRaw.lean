/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.ExplorationAvoidance
import all BGW.Spine.ShapeLocalLimitAux
import all BGW.Spine.ShapeExplorationLimitAuxSupport
import all BGW.Spine.ShapeExplorationLimitAuxMeasurable
import all BGW.Spine.ShapeExplorationLimitAuxVarying

/-!
# Explored-shape convergence through raw representatives

The cleaned raw marked-tree laws supplied by the whole-shape local limit carry the bounded
continuous-function topology of the raw metric product space. Applying the varying-map theorem
there and then pushing through `pointedShape` requires no additional quotient topology.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped Topology unitInterval

namespace BGW.Spine

private theorem tendsto_findOfind_shapeLaw_aux
    (hfinite : ∀ n : ℕ, ∀ᵐ q ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure,
      PointedFiniteVertices q)
    (hsize : ∀ n : ℕ, ∀ᵐ q ∂(scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure,
      pointedSize q = n + 1) :
    Tendsto (fun n : ℕ => (scaledUniformEdgeOrderPoissonShapeLaw n).map
      (pointedFindOFind ((n + 1) / 2) (n / 2))) atTop
      (𝓝 (poissonOnePointedUnitIidEdgeMarkLaw.map pointedFindOFindInfty)) := by
  let _ : MetricSpace (EdgeMarkedTree ℝ) := TopologicalSpace.metrizableSpaceMetric _
  let μ : ℕ → ProbabilityMeasure (PointedEdgeMarkedTree ℝ) :=
    scaledUniformEdgeOrderPoissonShapeLaw
  let ν : ProbabilityMeasure (PointedEdgeMarkedTree ℝ) :=
    poissonOnePointedUnitIidEdgeMarkLaw
  have hμ : ∀ n, (μ n).toMeasure =
      Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
        (fun T => open scoped Classical in
          if hT : FiniteVertices T then
            Measure.map
              (fun ℓ : PlaneEdgeMarks ℝ => pointedShape (T, fun u => ℓ (u.map Nat.pred)))
              (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
          else 0) := by
    intro n
    rfl
  have hν : ν.toMeasure = Measure.map
      (fun x : EdgeMarkedTree unitInterval => pointedShape (x.1, fun u => (x.2 u : ℝ)))
      ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])).prod unitIidEdgeMarkLaw.toMeasure) := by
    rfl
  let src : ℕ → ProbabilityMeasure (EdgeMarkedTree ℝ) := fun n =>
    ⟨cleanedPoissonSource n, isProbabilityMeasure_cleanedPoissonSource μ hμ n⟩
  let tgt : ProbabilityMeasure (EdgeMarkedTree ℝ) :=
    ⟨cleanedPoissonTarget, isProbabilityMeasure_cleanedPoissonTarget⟩
  let G : ℕ → EdgeMarkedTree ℝ → Prop := fun n x =>
    (PointedFiniteVertices (pointedShape x) ∧ pointedSize (pointedShape x) = n + 1) ∧
      GenuineLabelsDistinct x
  have hG (n : ℕ) : ∀ᵐ x ∂(src n).toMeasure, G n x := by
    have hp : ∀ᵐ q ∂(μ n).toMeasure,
        StableBallSize n q ∧ pointedGenuineLabelsDistinct q := by
      filter_upwards [hfinite n, hsize n,
        ae_genuineLabelsDistinct_scaledUniformEdgeOrderPoissonShapeLaw n] with q hfin hsz hd
      exact ⟨stableBallSize_iff.mpr ⟨hfin, hsz⟩, hd⟩
    change ∀ᵐ x ∂cleanedPoissonSource n, G n x
    have hset : MeasurableSet {q : PointedEdgeMarkedTree ℝ |
        StableBallSize n q ∧ pointedGenuineLabelsDistinct q} :=
      (measurableSet_stableBallSize n).inter measurableSet_pointedGenuineLabelsDistinct
    rw [← map_cleanedPoissonSource μ hμ n, MeasureTheory.ae_map_iff
      measurable_pointedShape.aemeasurable hset] at hp
    simpa only [G, pointedGenuineLabelsDistinct_shape, stableBallSize_iff] using hp
  have htarget : ∀ᵐ q₀ ∂ν.toMeasure,
      PointedOneEnded q₀ ∧ PointedNoInfiniteIncreasingPath q₀ ∧
      PointedNoInfiniteDecreasingPath q₀ ∧ pointedGenuineLabelsDistinct q₀ := by
    change ∀ᵐ q₀ ∂(pointedUnitIidEdgeMarkLaw poissonOneTreeLaw).toMeasure, _
    rw [pointedUnitIidEdgeMarkLaw_eq_map_shape]
    change ∀ᵐ q₀ ∂Measure.map pointedShape
      (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure, _
    rw [MeasureTheory.ae_map_iff measurable_pointedShape.aemeasurable
      measurableSet_pointedLimitGood]
    filter_upwards [ae_findOfind_total_poissonOne] with x hx
    exact ⟨(pointedOneEnded_shape x).mpr hx.1,
      (pointedNoInfiniteIncreasingPath_shape x).mpr hx.2.1,
      (pointedNoInfiniteDecreasingPath_shape x).mpr hx.2.2.1,
      (pointedGenuineLabelsDistinct_shape x).mpr hx.2.2.2⟩
  have htargetRaw : ∀ᵐ x₀ ∂tgt.toMeasure,
      PointedOneEnded (pointedShape x₀) ∧
      PointedNoInfiniteIncreasingPath (pointedShape x₀) ∧
      PointedNoInfiniteDecreasingPath (pointedShape x₀) ∧
        pointedGenuineLabelsDistinct (pointedShape x₀) := by
    change ∀ᵐ x₀ ∂cleanedPoissonTarget, _
    rw [← map_cleanedPoissonTarget ν hν, MeasureTheory.ae_map_iff
      measurable_pointedShape.aemeasurable measurableSet_pointedLimitGood] at htarget
    exact htarget
  have hraw := tendsto_cleanedPoissonSource μ hμ
  let f : ℕ → EdgeMarkedTree ℝ → PointedEVTree := fun n x =>
    pointedFindOFind ((n + 1) / 2) (n / 2) (pointedShape x)
  let g : EdgeMarkedTree ℝ → PointedEVTree := fun x =>
    pointedFindOFindInfty (pointedShape x)
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_pointedFindOFind_aux ((n + 1) / 2) (n / 2)).comp measurable_pointedShape
  have hg : Measurable g := measurable_pointedFindOFindInfty_aux.comp measurable_pointedShape
  have hout : Tendsto (fun n => (src n).map (f n)) atTop (𝓝 (tgt.map g)) := by
    apply tendsto_map_of_ae_tendsto_of_good hraw (f := f) (g := g) (G := G)
      (fun n => (hf n).aemeasurable) hg.aemeasurable hG
    filter_upwards [htargetRaw] with x₀ hx₀
    intro x r hr hgood hx
    apply tendsto_pointedFindOFind_of_tendsto
      (continuous_pointedShape.continuousAt.tendsto.comp hx) hx₀.1 hx₀.2.1
      hx₀.2.2.1 hx₀.2.2.2
      (fun n => (hgood n).1.1)
      (fun n => (pointedGenuineLabelsDistinct_shape (x n)).mpr (hgood n).2)
    · apply tendsto_atTop.mpr
      intro m
      filter_upwards [tendsto_atTop.1 hr (2 * m)] with n hn
      omega
    · apply tendsto_atTop.mpr
      intro m
      filter_upwards [tendsto_atTop.1 hr (2 * m)] with n hn
      omega
    · intro n
      change (r n + 1) / 2 + r n / 2 + 1 ≤ pointedSize (pointedShape (x n))
      rw [(hgood n).1.2]
      omega
  have hsrcmap (n : ℕ) : (src n).map (f n) =
      (μ n).map (pointedFindOFind ((n + 1) / 2) (n / 2)) := by
    apply Subtype.ext
    change Measure.map (f n) (cleanedPoissonSource n) = Measure.map
      (pointedFindOFind ((n + 1) / 2) (n / 2))
      ((μ n).toMeasure)
    rw [← map_cleanedPoissonSource μ hμ n, Measure.map_map
      (measurable_pointedFindOFind_aux ((n + 1) / 2) (n / 2)) measurable_pointedShape]
    rfl
  have htgtmap : tgt.map g = ν.map pointedFindOFindInfty := by
    apply Subtype.ext
    change Measure.map g cleanedPoissonTarget =
      Measure.map pointedFindOFindInfty ν.toMeasure
    rw [← map_cleanedPoissonTarget ν hν,
      Measure.map_map measurable_pointedFindOFindInfty_aux measurable_pointedShape]
    rfl
  simpa only [μ, ν, hsrcmap, htgtmap] using hout

end BGW.Spine

end
