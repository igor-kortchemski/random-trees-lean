/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedRooted
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedIID

/-!
# Annealed input laws and finite stick coordinates
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability

open scoped ENNReal BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Annealed rerooting for every finite marked matrix. In this law the original CRT root
can serve as one more iid mass mark, with all entries taken jointly. -/
theorem brownianRootedInputMatrix_law_eq_shifted (m : ℕ) :
    brownianMarkCoordinatesLaw.map (fun z => brownianRootedInputMatrix m z.1 z.2) =
      brownianMarkCoordinatesLaw.map (fun z => brownianShiftedInputMatrix m z.1 z.2) := by
  have hroot := tendsto_cayleyRootedInputMatrix_law m
  simp only [cayleyRootedInputMatrix_law_eq_iid] at hroot
  let F (n : ℕ) : ProbabilityMeasure (Fin (m + 1) → Fin (m + 1) → ℝ) :=
    (cayleyMarkedInputLaw (Nat.succ_pos n) (m + 1)).map (fun x => cayleyIIDInputMatrix x)
  let R : ProbabilityMeasure (Fin (m + 1) → Fin (m + 1) → ℝ) :=
    brownianMarkCoordinatesLaw.map (fun z => brownianRootedInputMatrix m z.1 z.2)
  let S : ProbabilityMeasure (Fin (m + 1) → Fin (m + 1) → ℝ) :=
    brownianMarkCoordinatesLaw.map (fun z => brownianShiftedInputMatrix m z.1 z.2)
  have he : R = S := tendsto_nhds_unique (show Tendsto F atTop (𝓝 R) from hroot)
    (show Tendsto F atTop (𝓝 S) from tendsto_cayleyIIDInputMatrix_law m)
  exact he

/-- Finite marked-matrix rerooting gives the Brownian stick marginal by cylinders. -/
theorem brownianRootedStickSequence_law :
    brownianMarkCoordinatesLaw.toMeasure.map (fun z => codedStickLengths z.1 z.2) =
      brownianSampledStickLaw := by
  let L := brownianMarkCoordinatesLaw.toMeasure.map (fun z => codedStickLengths z.1 z.2)
  let N := (VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot).toMeasure
  have := isProbabilityMeasure_brownianSampledStickLaw
  have hprefix (m : ℕ) :
      L.map (fun ℓ (i : Fin m) => ℓ i) =
        brownianSampledStickLaw.map (fun ℓ (i : Fin m) => ℓ i) := by
    let π : (ℕ → ℝ) → Fin m → ℝ := fun ℓ i => ℓ i
    let S : (Fin (m + 1) → Fin (m + 1) → ℝ) → Fin m → ℝ := stickCoordinates
    let R (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) : Fin (m + 1) → Fin (m + 1) → ℝ :=
      brownianRootedInputMatrix m z.1 z.2
    let T (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) : Fin (m + 1) → Fin (m + 1) → ℝ :=
      brownianShiftedInputMatrix m z.1 z.2
    have hπ : Measurable π := by fun_prop
    have hS : Measurable S := (continuous_stickCoordinates m).measurable
    have hR : Measurable R := measurable_brownianRootedInputMatrix m
    have hcomp : π ∘ (fun z => codedStickLengths z.1 z.2) = S ∘ R := by
      funext z i
      exact sampledStickSequence_prefix (codedMarks z.1 z.2) m i
    have hr : brownianMarkCoordinatesLaw.toMeasure.map R =
        brownianMarkCoordinatesLaw.toMeasure.map T :=
      congrArg ProbabilityMeasure.toMeasure (brownianRootedInputMatrix_law_eq_shifted m)
    have hB := brownianShiftedInputMatrix_law_eq_sampled m
    change brownianMarkCoordinatesLaw.toMeasure.map T =
      N.bind (fun X => (MeasuredGHSpace.sampledDistanceLaw (m + 1) X).toMeasure) at hB
    have hsample : Measurable
        (fun X => (MeasuredGHSpace.sampledDistanceLaw (m + 1) X).toMeasure) := by
      let : MeasurableSpace (ProbabilityMeasure (Fin (m + 1) → Fin (m + 1) → ℝ)) :=
        borel _
      let : BorelSpace (ProbabilityMeasure (Fin (m + 1) → Fin (m + 1) → ℝ)) := ⟨rfl⟩
      exact BrownianCutDistanceLaw.Annealed.measurable_weakLaw_toMeasure.comp
        (MeasuredGHSpace.measurable_sampledDistanceLaw (m + 1))
    change L.map π = _
    unfold L
    rw [Measure.map_map hπ measurable_codedStickLengths, hcomp, ← Measure.map_map hS hR,
      hr, hB, Measure.map_bind hsample.aemeasurable hS.aemeasurable,
      brownianSampledStickLaw_eq,
      Measure.map_bind measurable_sampledStickLaw.aemeasurable hπ.aemeasurable]
    congr 1
    funext X
    exact (congrArg ProbabilityMeasure.toMeasure (sampledStickLaw_prefix X m)).symm
  change L = _
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro U hU
    obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders U).mp hU
    let m := I.sup id + 1
    let π : (ℕ → ℝ) → Fin m → ℝ := fun ℓ i => ℓ i
    let f : (Fin m → ℝ) → I → ℝ := fun x j =>
      x ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)⟩
    have hπ : Measurable π := by fun_prop
    have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
    have hcyl : cylinder (α := fun _ : ℕ => ℝ) I A = π ⁻¹' (f ⁻¹' A) := rfl
    rw [hcyl, ← Measure.map_apply hπ (hf hA), ← Measure.map_apply hπ (hf hA)]
    exact congrArg (fun μ : Measure (Fin m → ℝ) => μ (f ⁻¹' A)) (hprefix m)
  · exact measure_univ.trans measure_univ.symm

end

end BGW.Fragmentation
