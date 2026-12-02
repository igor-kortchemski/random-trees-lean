/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedCayley
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedContour

/-!
# Unrooted Cayley distance matrices from sampled-distance continuity
-/

@[expose] public section

namespace BGW.Fragmentation

open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.FiniteTree BGW.MetricMeasure BGW.Probability
open BGW.Fragmentation.BrownianCutDistanceLaw.Annealed
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

private local instance iidPlaneMeasurableSpace : MeasurableSpace PlaneTree := ⊤

private def scaledPlaneSpace (n : ℕ) (t : PlaneTree) : RootedCompactMeasuredSpace :=
  (rootedCompactMeasuredSpace t).scale (cayleyDivisor n)⁻¹ (inv_pos.mpr (cayleyDivisor_pos n))

private def planeSpaceLaw (n : ℕ) : ProbabilityMeasure MeasuredGHSpace :=
  (poissonPlaneLaw n).map (fun t => toMeasuredGHSpace (scaledPlaneSpace n t).space)

private theorem tendsto_planeSpaceLaw :
    Tendsto planeSpaceLaw atTop
      (𝓝 (VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot)) := by
  have hr : ∀ r > 0, Tendsto (fun n =>
    (poissonPlaneLaw n).toMeasure.real {t | r < cayleyDivisor n / (t.size : ℝ)})
      atTop (𝓝 0) := by
    intro r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_cayleyDivisor_ratio.eventually_lt_const hr] with n hn
    symm
    rw [measureReal_def]
    have hz : (poissonPlaneLaw n).toMeasure {t | r < cayleyDivisor n / (t.size : ℝ)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_poissonPlaneLaw_size n] with t ht
      rw [ht]
      exact not_lt_of_ge hn.le
    rw [hz, ENNReal.toReal_zero]
  have h := FiniteTree.tendsto_rooted_laws_of_contour poissonPlaneLaw (fun _ t => t) cayleyDivisor
    cayleyDivisor_pos tendsto_cayleyDivisor (fun _ => measurable_from_top)
    (fun _ => measurable_from_top) hr tendsto_poissonPlaneLaw_contour
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    RootedMeasuredGHSpace.continuous_forgetRoot
  have hlim : (VervaatBridge.law.map codedExcursion).map Coding.rootedMeasuredGHSpace =
      VervaatBridge.treeLaw := by
    rw [VervaatBridge.treeLaw_eq_map]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map Coding.measurable_rootedMeasuredGHSpace
      (continuous_const_smul (2 : ℝ)).measurable
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, planeSpaceLaw]
  rw [Measure.map_map RootedMeasuredGHSpace.measurable_forgetRoot measurable_from_top]
  rfl

private theorem fixedPlaneIIDLaw (m n : ℕ) (t : PlaneTree) :
    (Measure.pi (fun _ : Fin m => (volume : Measure unitInterval))).map
      (fun v => planeMarkedMatrix (n + 1) (k := m) some (t, v)) =
      (MeasuredGHSpace.sampledDistanceLaw m
        (toMeasuredGHSpace (scaledPlaneSpace n t).space)).toMeasure := by
  let c : Set.Ioi (0 : ℝ) := ⟨(cayleyDivisor n)⁻¹, inv_pos.mpr (cayleyDivisor_pos n)⟩
  let s : unitInterval → ScaledMetric c t.Vertex :=
    ScaledMetric.toScaled c ∘ sampleVertex t
  have hs : Measurable s := (ScaledMetric.measurable_toScaled c).comp (measurable_sampleVertex t)
  have he : (volume : Measure unitInterval).map s =
      (scaledPlaneSpace n t).space.law.toMeasure := by
    change (volume : Measure unitInterval).map s =
      (mass t).toMeasure.map (ScaledMetric.toScaled c)
    rw [← map_sampleVertex_volume, Measure.map_map (ScaledMetric.measurable_toScaled c)
      (measurable_sampleVertex t)]
  let μ : Measure (ScaledMetric c t.Vertex) := (scaledPlaneSpace n t).space.law.toMeasure
  let D := distanceMatrix (X := ScaledMetric c t.Vertex) m
  let S (v : Fin m → unitInterval) (i : Fin m) := s (v i)
  let ν := Measure.pi (fun _ : Fin m => (volume : Measure unitInterval))
  have hS : Measurable S := Measurable.of_eval fun l => hs.comp (measurable_pi_apply l)
  have hp : ν.map S = Measure.pi (fun _ : Fin m => μ) :=
    (Measure.pi_map_pi (μ := fun _ : Fin m => (volume : Measure unitInterval))
      (f := fun _ => s) (fun _ => hs.aemeasurable)).trans (congrArg Measure.pi (funext fun _ => he))
  change ν.map _ = (Measure.pi (fun _ : Fin m => μ)).map D
  rw [← hp, Measure.map_map (continuous_distanceMatrix m).measurable hS]
  congr 1
  funext v i j
  change dist (sampleVertex t (v i)) (sampleVertex t (v j)) / cayleyDivisor n =
    dist (s (v i)) (s (v j))
  rw [div_eq_inv_mul]
  exact (ScaledMetric.dist_toScaled c _ _).symm

private theorem sampledKernel_measurable (m : ℕ) :
    Measurable (fun X => (MeasuredGHSpace.sampledDistanceLaw m X).toMeasure) := by
  let : MeasurableSpace (ProbabilityMeasure (Fin m → Fin m → ℝ)) := borel _
  let : BorelSpace (ProbabilityMeasure (Fin m → Fin m → ℝ)) := ⟨rfl⟩
  exact measurable_weakLaw_toMeasure.comp (MeasuredGHSpace.measurable_sampledDistanceLaw m)

private theorem cayleyIID_eq_bind (m n : ℕ) :
    ((cayleyMarkedInputLaw (Nat.zero_lt_succ n) m).map
      (fun x => show Fin m → Fin m → ℝ from cayleyIIDInputMatrix x)).toMeasure =
      (planeSpaceLaw n).toMeasure.bind
        (fun X => (MeasuredGHSpace.sampledDistanceLaw m X).toMeasure) := by
  change (cayleyMarkedInputLaw (Nat.zero_lt_succ n) m).toMeasure.map
    (fun x => show Fin m → Fin m → ℝ from cayleyIIDInputMatrix x) = _
  rw [show (fun x : CayleyMarkedInput (n + 1) m => cayleyIIDInputMatrix x) =
      (fun x i j => scaledCayleyDistance x.1 ((some i).elim ⟨0, Nat.succ_pos n⟩ x.2.1)
        ((some j).elim ⟨0, Nat.succ_pos n⟩ x.2.1)) from rfl, cayleyMatrixLaw_eq_plane,
    ← poissonPlaneLaw_toMeasure, planeSpaceLaw, ProbabilityMeasure.toMeasure_map,
    Measure.bind_map measurable_from_top.aemeasurable (sampledKernel_measurable m).aemeasurable]
  ext1 A hA
  have hF := measurable_planeMarkedMatrix (n + 1) (k := m) some
  have hX : Measurable (fun t : PlaneTree => (MeasuredGHSpace.sampledDistanceLaw m
      (toMeasuredGHSpace (scaledPlaneSpace n t).space)).toMeasure) := measurable_from_top
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA),
    Measure.bind_apply hA hX.aemeasurable]
  apply lintegral_congr
  intro t
  rw [← fixedPlaneIIDLaw]
  have hFt : Measurable (fun v => planeMarkedMatrix (n + 1) (k := m) some (t, v)) :=
    hF.comp measurable_prodMk_left
  exact (Measure.map_apply hFt hA).symm

private theorem tendsto_cayleyIIDInputMatrix_pi (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (cayleyMarkedInputLaw (Nat.zero_lt_succ n) (m + 1)).map
        (fun x => show Fin (m + 1) → Fin (m + 1) → ℝ from cayleyIIDInputMatrix x)) atTop
      (𝓝 (brownianMarkCoordinatesLaw.map (fun z =>
        show Fin (m + 1) → Fin (m + 1) → ℝ from brownianShiftedInputMatrix m z.1 z.2))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  let L := MeasuredGHSpace.sampledDistanceLaw (m + 1)
  let g (X : MeasuredGHSpace) := (L X).toFiniteMeasure.testAgainstNN f
  have hg : Continuous g := (ProbabilityMeasure.continuous_testAgainstNN_eval f).comp
    (MeasuredGHSpace.continuous_sampledDistanceLaw (m + 1))
  obtain ⟨C, hbound⟩ := f.isBounded_range.bddAbove
  have hC (X : MeasuredGHSpace) : g X ≤ C := by
    calc
      g X ≤ (L X).toFiniteMeasure.testAgainstNN
          (BoundedContinuousFunction.const _ C) :=
        FiniteMeasure.testAgainstNN_mono _ fun x => hbound (mem_range_self x)
      _ = C := by rw [FiniteMeasure.testAgainstNN_const, ProbabilityMeasure.mass_toFiniteMeasure,
        mul_one]
  let G : MeasuredGHSpace →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * C)
    (fun X Y => by
      change |(g X : ℝ) - (g Y : ℝ)| ≤ 2 * C
      have hX : (g X : ℝ) ≤ C := hC X
      have hY : (g Y : ℝ) ≤ C := hC Y
      exact abs_le.mpr ⟨by linarith [(g X).coe_nonneg, hY],
        by linarith [(g Y).coe_nonneg, hX]⟩)
  have h := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp tendsto_planeSpaceLaw G
  have hG (X : MeasuredGHSpace) : (G X : ℝ≥0∞) = ∫⁻ D, f D ∂(L X).toMeasure :=
    FiniteMeasure.testAgainstNN_coe_eq
  simp_rw [hG] at h
  let I (μ : Measure (Fin (m + 1) → Fin (m + 1) → ℝ)) := ∫⁻ D, f D ∂μ
  have hbind (μ : Measure MeasuredGHSpace) : (∫⁻ X, I (L X).toMeasure ∂μ) =
      I (μ.bind (fun X => (L X).toMeasure)) :=
    (Measure.lintegral_bind (sampledKernel_measurable (m + 1)).aemeasurable
      f.continuous.measurable.coe_nnreal_ennreal.aemeasurable).symm
  have hlim := (hbind (VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot).toMeasure).trans
    (congrArg I (brownianShiftedInputMatrix_law_eq_sampled m)).symm
  have hseq (n : ℕ) := (hbind (planeSpaceLaw n).toMeasure).trans
    (congrArg I (cayleyIID_eq_bind (m + 1) n)).symm
  exact (h.congr' (Eventually.of_forall hseq)).trans (le_of_eq (congrArg nhds hlim))

/-- The unrooted GHP contour limit and iid sampled-distance continuity give the all-iid
ordinary matrix limit. -/
theorem tendsto_cayleyIIDInputMatrix_law (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (cayleyMarkedInputLaw (Nat.zero_lt_succ n) (m + 1)).map cayleyIIDInputMatrix) atTop
      (𝓝 (brownianMarkCoordinatesLaw.map (fun z => brownianShiftedInputMatrix m z.1 z.2))) := by
  exact tendsto_cayleyIIDInputMatrix_pi m

end

end BGW.Fragmentation
