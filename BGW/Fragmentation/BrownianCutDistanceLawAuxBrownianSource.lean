/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs

/-!
# Deterministic properties of the Brownian horizon matrices
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

private theorem brownianMass_antitone (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i : ℕ) :
    Antitone (brownianCutMass e v points i) := by
  intro s t hst
  exact measureReal_mono (connectedComponentIn_mono _
    (compl_subset_compl.mpr (geometricRain_mono _ _ _ _ hst)))

private theorem brownianMass_nonneg (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i : ℕ) (s : ℝ) :
    0 ≤ brownianCutMass e v points i s := measureReal_nonneg

private theorem brownianMass_le_one (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i : ℕ) (s : ℝ) :
    brownianCutMass e v points i s ≤ 1 := by
  unfold brownianCutMass fullComponentMass
  exact (measureReal_mono (subset_univ _)).trans (by simp)

private theorem integrableOn_brownianMass (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i : ℕ) (T : ℝ≥0) :
    IntegrableOn (brownianCutMass e v points i) (Ioc 0 (T : ℝ)) := by
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    ((brownianMass_antitone e v points i).measurable.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_of_nonneg (brownianMass_nonneg e v points i s)]
    exact brownianMass_le_one e v points i s

/-- Every truncated entry vanishes at horizon zero, compatibly with
`horizonRainMeasure_zero`. -/
theorem brownianTruncatedCutMatrix_zero (k : ℕ) (e : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) (i j : Fin (k + 2)) :
    brownianTruncatedCutMatrix k 0 e v points i j = 0 := by
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j <;> simp [brownianTruncatedCutMatrix]
  · refine Fin.cases ?_ (fun b => ?_) j <;> simp [brownianTruncatedCutMatrix]

/-- Each truncated entry increases with the horizon on one coherent rain; nested rains use
`horizonRainMeasure_mono`. -/
theorem brownianTruncatedCutMatrix_mono (k : ℕ) (e : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) (i j : Fin (k + 2)) :
    Monotone (fun T => brownianTruncatedCutMatrix k T e v points i j) := by
  have hroot (a : Fin (k + 1)) :
      Monotone fun T : ℝ≥0 => ∫ s in Ioc 0 (T : ℝ), brownianCutMass e v points a.val s := by
    intro S T hST
    exact setIntegral_mono_set (integrableOn_brownianMass e v points _ _)
      (ae_of_all _ (brownianMass_nonneg e v points _))
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hST)))
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact monotone_const
    · simpa only [brownianTruncatedCutMatrix, Fin.cases_zero, Fin.cases_succ] using hroot b
  · refine Fin.cases ?_ (fun b => ?_) j
    · simpa only [brownianTruncatedCutMatrix, Fin.cases_zero, Fin.cases_succ] using hroot a
    · intro S T hST
      simp only [brownianTruncatedCutMatrix, Fin.cases_succ]
      refine setIntegral_mono_set
        (((integrableOn_brownianMass e v points a.val T).add
          (integrableOn_brownianMass e v points b.val T)).mono_set
            (fun _ hs => hs.1)) ?_ ?_
      · exact ae_of_all _ fun s => add_nonneg
          (brownianMass_nonneg e v points _ s) (brownianMass_nonneg e v points _ s)
      · exact Filter.Eventually.of_forall fun _ hs =>
          ⟨Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hST) hs.1, hs.2⟩

end

end BGW.Fragmentation
