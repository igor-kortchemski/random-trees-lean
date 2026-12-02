/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.Exploration
public import BGW.Spine.OneEnded
public import BGW.Spine.ShapeLocalLimit
import all BGW.Spine.ExplorationAvoidanceAux
import all BGW.Spine.ExplorationAvoidanceAuxMeasurable

/-!
# Almost-sure avoidance for the Find and OFind explorations

Independent unit edge marks, viewed as real marks, almost surely exclude infinite injective
paths whose successive genuine edge labels are strictly increasing or strictly decreasing.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped Topology unitInterval

namespace BGW.Spine

/-- Pair a locally finite tree law with independent unit real marks, obtained by coercing the
existing independent `unitInterval` mark field coordinatewise. -/
def unitIidRealEdgeMarkedLaw (P : ProbabilityMeasure Tree) :
    ProbabilityMeasure (EdgeMarkedTree ℝ) :=
  (unitIidEdgeMarkedLaw P).map (fun x => (x.1, fun u => (x.2 u : ℝ)))

/-- The unit-interval-to-real coercion of marked trees is measurable. -/
private theorem measurable_unitIntervalToRealEdgeMarks :
    Measurable (fun x : EdgeMarkedTree unitInterval =>
      (x.1, fun u => (x.2 u : ℝ))) := by
  apply Measurable.prodMk measurable_fst
  exact measurable_pi_iff.mpr fun u =>
    measurable_subtype_coe.comp ((measurable_pi_iff.mp measurable_id u).comp measurable_snd)

/-- The pointed independent real-unit-mark law is the raw real law pushed through shape. -/
theorem pointedUnitIidEdgeMarkLaw_eq_map_shape (P : ProbabilityMeasure Tree) :
    pointedUnitIidEdgeMarkLaw P = (unitIidRealEdgeMarkedLaw P).map pointedShape := by
  apply Subtype.ext
  change Measure.map (fun x : EdgeMarkedTree unitInterval =>
      pointedShape (x.1, fun u => (x.2 u : ℝ))) (unitIidEdgeMarkedLaw P).toMeasure =
    Measure.map pointedShape (Measure.map (fun x : EdgeMarkedTree unitInterval =>
      (x.1, fun u => (x.2 u : ℝ))) (unitIidEdgeMarkedLaw P).toMeasure)
  rw [Measure.map_map measurable_pointedShape measurable_unitIntervalToRealEdgeMarks]
  rfl

private def forgetJointSpine (w : (Tree × (ℕ → ℕ)) × EdgeMarks unitInterval) :
    EdgeMarkedTree ℝ :=
  (w.1.1, fun u => (w.2 u : ℝ))

private theorem measurable_forgetJointSpine : Measurable forgetJointSpine := by
  apply Measurable.prodMk (measurable_fst.comp measurable_fst)
  exact measurable_pi_iff.mpr fun u =>
    measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_snd)

private theorem ae_forgetJointSpine (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (A : EdgeMarkedTree ℝ → Prop) (hA : MeasurableSet {x | A x})
    (h : ∀ᵐ w ∂(jointLaw μ hm0 hmfin).prod unitIidEdgeMarkLaw.toMeasure,
      A (forgetJointSpine w)) :
    ∀ᵐ x ∂(unitIidRealEdgeMarkedLaw
      ⟨treeLaw μ hm0 hmfin, inferInstance⟩).toMeasure, A x := by
  let C := fun x : EdgeMarkedTree unitInterval => (x.1, fun u => (x.2 u : ℝ))
  let F : (Tree × (ℕ → ℕ)) × EdgeMarks unitInterval → EdgeMarkedTree unitInterval :=
    Prod.map (Prod.fst : Tree × (ℕ → ℕ) → Tree) (id : EdgeMarks unitInterval → _)
  have hC : Measurable C := measurable_unitIntervalToRealEdgeMarks
  have hF : Measurable F := measurable_fst.prodMap measurable_id
  have hprod : ((jointLaw μ hm0 hmfin).map Prod.fst).prod unitIidEdgeMarkLaw.toMeasure =
      Measure.map F ((jointLaw μ hm0 hmfin).prod unitIidEdgeMarkLaw.toMeasure) := by
    calc
      _ = ((jointLaw μ hm0 hmfin).map Prod.fst).prod
          (unitIidEdgeMarkLaw.toMeasure.map id) := by rw [Measure.map_id]
      _ = _ := by simpa only [F] using (Measure.map_prod_map
        (jointLaw μ hm0 hmfin) unitIidEdgeMarkLaw.toMeasure measurable_fst measurable_id)
  change ∀ᵐ x ∂Measure.map C ((treeLaw μ hm0 hmfin).prod
    unitIidEdgeMarkLaw.toMeasure), A x
  rw [treeLaw, hprod, Measure.map_map hC hF]
  change ∀ᵐ x ∂Measure.map forgetJointSpine
    ((jointLaw μ hm0 hmfin).prod unitIidEdgeMarkLaw.toMeasure), A x
  exact (ae_map_iff measurable_forgetJointSpine.aemeasurable hA).mpr h

private theorem poissonOne_apply_one_ne_one : poissonMeasure 1 {1} ≠ 1 := by
  simp [poissonMeasure_singleton]

private theorem ae_noMonotone_unitIidRealEdgeMarkedLaw :
    ∀ᵐ x ∂(unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure,
      NoInfiniteIncreasingPath x ∧ NoInfiniteDecreasingPath x := by
  have hm0 : offspringMean (poissonMeasure 1) ≠ 0 := by simp [offspringMean_poisson_one]
  have hmfin : offspringMean (poissonMeasure 1) ≠ ⊤ := by simp [offspringMean_poisson_one]
  have hm : offspringMean (poissonMeasure 1) ≤ 1 := by simp [offspringMean_poisson_one]
  have hnone := ae_noMonotone_jointLaw (poissonMeasure 1) hm0 hmfin hm
    poissonOne_apply_one_ne_one
  have hmeas := measurableSet_noInfiniteIncreasingPath.inter
    measurableSet_noInfiniteDecreasingPath
  exact ae_forgetJointSpine (poissonMeasure 1) hm0 hmfin _ hmeas hnone

/-- Almost surely, the iid real-unit-marked Poisson(1) Kesten tree has no infinite increasing
path. [FerayKortchemski2019] condition (I) holds almost surely. -/
theorem ae_noInfiniteIncreasingPath_unitIidEdgeMarks :
    ∀ᵐ x ∂(unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure,
      NoInfiniteIncreasingPath x := by
  exact ae_noMonotone_unitIidRealEdgeMarkedLaw.mono fun _ h => h.1

/-- Almost surely, the iid real-unit-marked Poisson(1) Kesten tree has no infinite decreasing
path. [FerayKortchemski2019] condition (D) holds almost surely. -/
theorem ae_noInfiniteDecreasingPath_unitIidEdgeMarks :
    ∀ᵐ x ∂(unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure,
      NoInfiniteDecreasingPath x := by
  exact ae_noMonotone_unitIidRealEdgeMarkedLaw.mono fun _ h => h.2

/-- The raw Poisson(1) Kesten target almost surely supplies all non-probabilistic limit
hypotheses for termination: one end, both path exclusions, and distinct genuine labels. On this
event,
the termination theorems and genuine-label distinctness imply a unique terminating greedy
endpoint from each present vertex; the step functions themselves are total by definition. -/
theorem ae_findOfind_total_poissonOne :
    ∀ᵐ x ∂(unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure,
      OneEnded x.1 ∧ NoInfiniteIncreasingPath x ∧ NoInfiniteDecreasingPath x ∧
        GenuineLabelsDistinct x := by
  have hm0 : offspringMean (poissonMeasure 1) ≠ 0 := by simp [offspringMean_poisson_one]
  have hmfin : offspringMean (poissonMeasure 1) ≠ ⊤ := by simp [offspringMean_poisson_one]
  have hm : offspringMean (poissonMeasure 1) ≤ 1 := by simp [offspringMean_poisson_one]
  have hpaths := ae_noMonotone_jointLaw (poissonMeasure 1) hm0 hmfin hm
    poissonOne_apply_one_ne_one
  have hone := ae_oneEnded_treeLaw (poissonMeasure 1) hm0 hmfin hm
    poissonOne_apply_one_ne_one
  rw [treeLaw, ae_map_iff measurable_fst.aemeasurable measurableSet_oneEnded] at hone
  have hone' := (MeasureTheory.measurePreserving_fst
    (μ := jointLaw (poissonMeasure 1) hm0 hmfin)
    (ν := unitIidEdgeMarkLaw.toMeasure)).quasiMeasurePreserving.ae hone
  have hdistinct := (MeasureTheory.measurePreserving_snd
    (μ := jointLaw (poissonMeasure 1) hm0 hmfin)
    (ν := unitIidEdgeMarkLaw.toMeasure)).quasiMeasurePreserving.ae
      ae_pairwise_ne_unitIidEdgeMarkLaw
  have hmeas := (measurableSet_oneEnded.preimage measurable_fst).inter
    (measurableSet_noInfiniteIncreasingPath.inter
      (measurableSet_noInfiniteDecreasingPath.inter measurableSet_rawGenuineLabelsDistinct))
  apply ae_forgetJointSpine (poissonMeasure 1) hm0 hmfin _ hmeas
  filter_upwards [hpaths, hone', hdistinct] with w hp he hd
  refine ⟨he, hp.1, hp.2, ?_⟩
  intro u v hu hv hpu hpv huv heq
  exact hd u v huv (Subtype.ext heq)

end BGW.Spine

end
