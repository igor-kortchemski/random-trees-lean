/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.MeasuredGHMetric
public import BGW.MetricMeasure.SampledDistanceLaw
import all BGW.MetricMeasure.SampledReconstructionAuxProbability
import BGW.MetricMeasure.GHPFiniteApproximation
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Canonical finite measured models of distance matrices

Shifted distance rows in a lifted finite sup-norm space provide a canonical compact metric model.
Uniform labels retain multiplicities. The construction is Lipschitz in the matrix and converges
to the original space along almost every infinite full-support sample.
-/

open Filter Function MeasureTheory ProbabilityTheory Metric Set TopologicalSpace
open scoped Topology BigOperators BoundedContinuousFunction

universe u

namespace SampledReconstruction

open BGW.MetricMeasure

/-- Shifted distance rows, whose sup distance recovers a genuine distance matrix. -/
private def sampleRow (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Fin (n + 1) → ℝ := fun j ↦ D i j - D 0 j

/-- Shiftedrows embedded in a universe-polymorphic sup-norm space. -/
private def modelRow (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ULift.{u} (Fin (n + 1) → ℝ) := ULift.up (sampleRow n D i)

/-- The finite range of shifted rows. -/
private abbrev modelCarrier (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) : Type u :=
  ↥(Set.range (modelRow.{u} n D))

/-- The canonical inclusion of a label into its finite measured model. -/
private def modelPoint (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    modelCarrier.{u} n D := ⟨modelRow n D i, Set.mem_range_self i⟩

private noncomputable def modelLaw (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ProbabilityMeasure (modelCarrier.{u} n D) := (uniformFin n).map (modelPoint n D)

/-- The canonical compact measured space represented by a finite matrix. -/
private noncomputable def sampleModel (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    CompactMeasuredSpace.{u} := by
  let _ : Nonempty (modelCarrier.{u} n D) := ⟨modelPoint n D 0⟩
  let _ : CompactSpace (modelCarrier.{u} n D) := Finite.compactSpace
  exact CompactMeasuredSpace.of (modelCarrier n D) (modelLaw n D)

private theorem sampleModel_law (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (sampleModel.{u} n D).law = modelLaw n D := rfl

/-- The corresponding point of the measured-GH quotient. -/
private noncomputable def sampleClass (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    MeasuredGHSpace.{u} := toMeasuredGHSpace (sampleModel n D)

private theorem dist_sampleRow (n : ℕ) {X : Type*} [PseudoMetricSpace X]
    (v : Fin (n + 1) → X) (i j : Fin (n + 1)) :
    dist (sampleRow n (distanceMatrix (n + 1) v) i)
      (sampleRow n (distanceMatrix (n + 1) v) j) = dist (v i) (v j) := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro k
    simp only [sampleRow, distanceMatrix, Real.dist_eq]
    calc
      |(dist (v i) (v k) - dist (v 0) (v k)) -
        (dist (v j) (v k) - dist (v 0) (v k))| =
          |dist (v i) (v k) - dist (v j) (v k)| := by ring_nf
      _ ≤ dist (v i) (v j) := abs_dist_sub_le _ _ _
  · calc
      dist (v i) (v j) = dist
        (sampleRow n (distanceMatrix (n + 1) v) i j)
        (sampleRow n (distanceMatrix (n + 1) v) j j) := by
          simp [sampleRow, distanceMatrix, abs_of_nonneg dist_nonneg]
      _ ≤ _ := dist_le_pi_dist _ _ j

private theorem dist_modelRow (n : ℕ) {X : Type*} [PseudoMetricSpace X]
    (v : Fin (n + 1) → X) (i j : Fin (n + 1)) :
    dist (modelRow.{u} n (distanceMatrix (n + 1) v) i)
      (modelRow.{u} n (distanceMatrix (n + 1) v) j) = dist (v i) (v j) :=
  dist_sampleRow n v i j

private theorem dist_modelRow_le (n : ℕ) (D E : Fin (n + 1) → Fin (n + 1) → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j, dist (D i j) (E i j) ≤ δ) (i : Fin (n + 1)) :
    dist (modelRow.{u} n D i) (modelRow.{u} n E i) ≤ 2 * δ := by
  change dist (sampleRow n D i) (sampleRow n E i) ≤ 2 * δ
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) hδ)]
  intro j
  have h0 := h 0 j
  have hij := h i j
  simp only [sampleRow, Real.dist_eq] at hij h0 ⊢
  calc
    |(D i j - D 0 j) - (E i j - E 0 j)| =
      |(D i j - E i j) - (D 0 j - E 0 j)| := by ring_nf
    _ ≤ |D i j - E i j| + |D 0 j - E 0 j| := abs_sub _ _
    _ ≤ 2 * δ := by linarith

private theorem modelLaw_map_val (n : ℕ) (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (modelLaw.{u} n D : Measure (modelCarrier n D)).map Subtype.val =
      (empiricalLaw n (modelRow.{u} n D) : Measure _) := by
  change (((uniformFin n : ProbabilityMeasure _) : Measure _).map (modelPoint n D)).map
    Subtype.val = ((uniformFin n : ProbabilityMeasure _) : Measure _).map (modelRow n D)
  rw [Measure.map_map measurable_subtype_coe (by fun_prop)]
  rfl

private theorem ghpDistance_sampleModel_le (n : ℕ) (D E : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ghpDistance ((sampleModel.{u} n D).law : Measure (sampleModel.{u} n D))
      ((sampleModel.{u} n E).law : Measure (sampleModel.{u} n E)) ≤ 4 * dist D E := by
  change ghpDistance (modelLaw.{u} n D : Measure (modelCarrier n D))
    (modelLaw.{u} n E : Measure (modelCarrier n E)) ≤ 4 * dist D E
  let δ := dist D E
  have hδ : 0 ≤ δ := dist_nonneg
  have hentry (i j : Fin (n + 1)) : dist (D i j) (E i j) ≤ δ :=
    (dist_le_pi_dist (D i) (E i) j).trans (dist_le_pi_dist D E i)
  have hpoint (i : Fin (n + 1)) : dist (modelRow.{u} n D i) (modelRow.{u} n E i) ≤ 2 * δ :=
    dist_modelRow_le.{u} n D E hδ hentry i
  have hP : levyProkhorovDist
      (empiricalLaw n (modelRow.{u} n D) : Measure (ULift.{u} (Fin (n + 1) → ℝ)))
      (empiricalLaw n (modelRow.{u} n E) : Measure (ULift.{u} (Fin (n + 1) → ℝ))) ≤ 2 * δ := by
    exact levyProkhorovDist_map_le_of_dist_le (uniformFin n : Measure _)
      (by fun_prop) (by fun_prop) (mul_nonneg (by norm_num) hδ) hpoint
  have hH : hausdorffDist (Set.range (modelRow.{u} n D)) (Set.range (modelRow.{u} n E)) ≤
      2 * δ := by
    apply hausdorffDist_le_of_mem_dist (mul_nonneg (by norm_num) hδ)
    · rintro _ ⟨i, rfl⟩
      exact ⟨modelRow n E i, ⟨i, rfl⟩, hpoint i⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨modelRow n D i, ⟨i, rfl⟩, by rw [dist_comm]; exact hpoint i⟩
  have hG := ghpDistance_le_of_isometries
    (modelLaw.{u} n D : Measure (modelCarrier n D))
    (modelLaw.{u} n E : Measure (modelCarrier n E))
    (ULift.{u} (Fin (n + 1) → ℝ)) Subtype.val Subtype.val isometry_subtype_coe isometry_subtype_coe
  have hD := modelLaw_map_val.{u} n D
  have hE := modelLaw_map_val.{u} n E
  have hb : borel (ULift.{u} (Fin (n + 1) → ℝ)) =
      (inferInstance : MeasurableSpace (ULift.{u} (Fin (n + 1) → ℝ))) :=
    BorelSpace.measurable_eq.symm
  rw [hb] at hG
  simp only [hD, hE, Subtype.range_coe] at hG
  apply hG.trans
  calc
    _ ≤ 2 * δ + 2 * δ := add_le_add hP hH
    _ = 4 * dist D E := by dsimp [δ]; ring

/-- The canonical quotient model is Lipschitz in its finite matrix. -/
private theorem lipschitz_sampleClass (n : ℕ) : LipschitzWith 4 (sampleClass.{u} n) := by
  apply LipschitzWith.of_dist_le_mul
  intro D E
  change ghpDistance ((sampleModel.{u} n D).law : Measure (sampleModel.{u} n D))
    ((sampleModel.{u} n E).law : Measure (sampleModel.{u} n E)) ≤ 4 * dist D E
  exact ghpDistance_sampleModel_le n D E

/-- Choose a sampled preimage of each row in a genuine finite model. -/
private noncomputable def modelToSample (n : ℕ) {X : Type*} [PseudoMetricSpace X]
    (v : Fin (n + 1) → X) (z : modelCarrier.{u} n (distanceMatrix (n + 1) v)) : X :=
  v (Classical.choose z.property)

private theorem modelToSample_isometry (n : ℕ) {X : Type*} [PseudoMetricSpace X]
    (v : Fin (n + 1) → X) : Isometry (modelToSample.{u} n v) := by
  apply Isometry.of_dist_eq
  intro z w
  have hz := Classical.choose_spec z.property
  have hw := Classical.choose_spec w.property
  calc
    dist (modelToSample.{u} n v z) (modelToSample.{u} n v w) =
        dist (modelRow.{u} n (distanceMatrix (n + 1) v) (Classical.choose z.property))
          (modelRow.{u} n (distanceMatrix (n + 1) v) (Classical.choose w.property)) :=
      (dist_modelRow.{u} n v _ _).symm
    _ = dist z w := by change dist _ _ = dist z.val w.val; rw [hz, hw]

private theorem modelToSample_point (n : ℕ) {X : Type*} [MetricSpace X]
    (v : Fin (n + 1) → X) (i : Fin (n + 1)) :
    modelToSample.{u} n v (modelPoint n (distanceMatrix (n + 1) v) i) = v i := by
  let z := modelPoint.{u} n (distanceMatrix (n + 1) v) i
  change v (Classical.choose z.property) = v i
  have hz := Classical.choose_spec z.property
  apply eq_of_dist_eq_zero
  rw [← dist_modelRow.{u} n v (Classical.choose z.property) i]
  change dist (modelRow n (distanceMatrix (n + 1) v) (Classical.choose z.property))
    (modelRow n (distanceMatrix (n + 1) v) i) = 0
  rw [hz]
  change dist z.val z.val = 0
  exact dist_self _

private theorem modelLaw_map_modelToSample (n : ℕ) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (v : Fin (n + 1) → X) :
    (modelLaw.{u} n (distanceMatrix (n + 1) v) :
      Measure (modelCarrier n (distanceMatrix (n + 1) v))).map (modelToSample n v) =
      (empiricalLaw n v : Measure X) := by
  change (((uniformFin n : ProbabilityMeasure _) : Measure _).map
    (modelPoint n (distanceMatrix (n + 1) v))).map (modelToSample n v) =
      ((uniformFin n : ProbabilityMeasure _) : Measure _).map v
  rw [Measure.map_map (modelToSample_isometry.{u} n v).continuous.measurable (by fun_prop)]
  congr 1
  funext i
  exact modelToSample_point.{u} n v i

private theorem range_modelToSample (n : ℕ) {X : Type*} [MetricSpace X]
    (v : Fin (n + 1) → X) : Set.range (modelToSample.{u} n v) = Set.range v := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨Classical.choose z.property, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨modelPoint n (distanceMatrix (n + 1) v) i, modelToSample_point n v i⟩

private theorem hausdorff_range_prefix_tendsto {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (v : ℕ → X) (hv : DenseRange v) :
    Filter.Tendsto (fun n ↦ hausdorffDist Set.univ
      (Set.range fun i : Fin (n + 1) ↦ v i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs, q, hq, hclose⟩ := exists_finite_measurable_net (X := X)
    (show 0 < ε / 4 by positivity)
  choose idx hidx using fun y : ↥s ↦ hv.exists_dist_lt y.1 (show 0 < ε / 4 by positivity)
  let N := s.attach.sup idx
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt
    (hausdorffDist_le_of_mem_dist (show 0 ≤ ε / 2 by positivity) ?mel ?mer)
    (show ε / 2 < ε by linarith)
  case mel =>
    intro x _
    let y : ↥s := q x
    have hNy : idx y ≤ N :=
    Finset.le_sup (f := idx) (s := s.attach) (by simp : y ∈ s.attach)
    have hin : idx y < n + 1 := by omega
    refine ⟨v (idx y), ⟨⟨idx y, hin⟩, rfl⟩, ?_⟩
    calc
      dist x (v (idx y)) ≤ dist x y.1 + dist y.1 (v (idx y)) := dist_triangle _ _ _
      _ ≤ ε / 2 := (add_lt_add (hclose x) (hidx y)).le.trans_eq (by ring)
  case mer =>
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, Set.mem_univ _, by simp [show 0 ≤ ε / 2 by positivity]⟩

private theorem ghpDistance_sample_prefix_le (X : CompactMeasuredSpace.{u}) (n : ℕ)
  (v : Fin (n + 1) → X) : ghpDistance (X.law : Measure X)
    ((sampleModel.{u} n (distanceMatrix (n + 1) v)).law :
      Measure (sampleModel.{u} n
        (distanceMatrix (n + 1) v))) ≤
    levyProkhorovDist (empiricalLaw n v : Measure X)
      (X.law : Measure X) +
    hausdorffDist Set.univ (Set.range fun i : Fin (n + 1) ↦ v i) := by
  change ghpDistance (X.law : Measure X)
    (modelLaw.{u} n (distanceMatrix (n + 1) v) :
      Measure (modelCarrier n (distanceMatrix (n + 1)
        v))) ≤ _
  have hG := ghpDistance_le_of_isometries (X.law : Measure X)
    (modelLaw.{u} n (distanceMatrix (n + 1) v) :
      Measure (modelCarrier n (distanceMatrix (n + 1)
        v)))
    X id (modelToSample n v)
    isometry_id (modelToSample_isometry n _)
  have hm := modelLaw_map_modelToSample.{u} n v
  have hb : borel X = (inferInstance : MeasurableSpace X) := BorelSpace.measurable_eq.symm
  rw [hb] at hG
  apply hG.trans
  rw [levyProkhorovDist_comm]
  simp only [hm, Set.range_id, range_modelToSample, Measure.map_id]
  exact le_rfl

private theorem dist_sample_prefix_le (X : CompactMeasuredSpace.{u}) (n : ℕ) (v : ℕ → X) :
    dist (toMeasuredGHSpace
      (sampleModel.{u} n (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i))))
      (toMeasuredGHSpace X) ≤
      levyProkhorovDist (empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X)
        (X.law : Measure X) +
      hausdorffDist Set.univ (Set.range fun i : Fin (n + 1) ↦ v i) := by
  have heq : dist (toMeasuredGHSpace
      (sampleModel.{u} n (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i))))
      (toMeasuredGHSpace X) =
      CompactMeasuredSpace.distance X
        (sampleModel.{u} n (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i))) := by
    rw [MeasuredGHSpace.dist_toMeasuredGHSpace]
    exact CompactMeasuredSpace.distance_comm _ _
  rw [heq]
  exact ghpDistance_sample_prefix_le X n (fun i : Fin (n + 1) ↦ v i)

/-- Infinite full-support samples represent the original space in the GHP limit almost surely. -/
private theorem sampleClass_tendsto_of_convergent (X : CompactMeasuredSpace.{u}) (v : ℕ → X)
    (hp : Filter.Tendsto (fun n ↦ levyProkhorovDist
      (empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X) (X.law : Measure X))
      atTop (𝓝 0))
    (hH : Filter.Tendsto (fun n ↦ hausdorffDist Set.univ
      (Set.range fun i : Fin (n + 1) ↦ v i)) atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ toMeasuredGHSpace
      (sampleModel.{u} n (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i)))) atTop
      (𝓝 (toMeasuredGHSpace X)) := by
  refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
  have hlim := hp.add hH
  simp only [add_zero] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero] at hdist
  rw [abs_of_nonneg (add_nonneg (by unfold levyProkhorovDist; positivity)
    hausdorffDist_nonneg)] at hdist
  exact lt_of_le_of_lt (dist_sample_prefix_le X n v) hdist

private theorem sampleClass_tendsto_ae (X : CompactMeasuredSpace.{u})
    [X.law.toMeasure.IsOpenPosMeasure] :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)),
      Filter.Tendsto (fun n ↦ toMeasuredGHSpace
        (sampleModel.{u} n (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i)))) atTop
        (𝓝 (toMeasuredGHSpace X)) := by
  filter_upwards [empirical_converges_ae X.law, dist_empirical_tendsto_ae X.law] with v hv hp
  exact sampleClass_tendsto_of_convergent X v hp (hausdorff_range_prefix_tendsto v hv.2)


private theorem law_sampleClass_prefix (X : CompactMeasuredSpace.{u}) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)).map (fun v ↦ sampleClass.{u} n
        (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i))) =
      (iidDistanceLaw X (n + 1) : Measure _).map (sampleClass n) := by
  have hp : (Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)).map
      (fun (v : ℕ → X) (i : Fin (n + 1)) ↦ v i) =
        Measure.pi (fun _ : Fin (n + 1) ↦ (X.law : Measure X)) :=
    (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  change (Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)).map
    (sampleClass n ∘ distanceMatrix (n + 1) ∘
      (fun (v : ℕ → X) (i : Fin (n + 1)) ↦ v i)) = _
  rw [← Measure.map_map (lipschitz_sampleClass n).continuous.measurable
    ((continuous_distanceMatrix (n + 1)).measurable.comp (by fun_prop))]
  rw [← Measure.map_map (continuous_distanceMatrix (n + 1)).measurable (by fun_prop), hp]
  rfl

/-- Sampling reconstruction on full-support compact measured spaces, as a private auxiliary. -/
theorem measuredIsometry_of_iidDistanceLaw_eq_aux {X Y : CompactMeasuredSpace.{u}}
    [X.law.toMeasure.IsOpenPosMeasure] [Y.law.toMeasure.IsOpenPosMeasure]
    (h : ∀ k : ℕ, iidDistanceLaw X k = iidDistanceLaw Y k) :
    CompactMeasuredSpace.MeasuredIsometry X Y := by
  have hlimX := tendstoInDistribution_of_ae_tendsto
    (μ' := Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)) (l := atTop)
    (Z := fun _ ↦ toMeasuredGHSpace X)
    (fun n ↦ ((lipschitz_sampleClass.{u} n).continuous.measurable.comp
      ((continuous_distanceMatrix (n + 1)).measurable.comp (by fun_prop))).aemeasurable)
    (by fun_prop) (sampleClass_tendsto_ae X)
  have hlimY := tendstoInDistribution_of_ae_tendsto
    (μ' := Measure.infinitePi fun _ : ℕ ↦ (Y.law : Measure Y)) (l := atTop)
    (Z := fun _ ↦ toMeasuredGHSpace Y)
    (fun n ↦ ((lipschitz_sampleClass.{u} n).continuous.measurable.comp
      ((continuous_distanceMatrix (n + 1)).measurable.comp (by fun_prop))).aemeasurable)
    (by fun_prop) (sampleClass_tendsto_ae Y)
  have heq (n : ℕ) :
      (⟨(Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)).map (fun v ↦ sampleClass.{u} n
          (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i))), inferInstance⟩ :
        ProbabilityMeasure MeasuredGHSpace.{u}) =
      (⟨(Measure.infinitePi fun _ : ℕ ↦ (Y.law : Measure Y)).map (fun v ↦ sampleClass.{u} n
          (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i))), inferInstance⟩ :
        ProbabilityMeasure MeasuredGHSpace.{u}) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)).map (fun v ↦ sampleClass.{u} n
      (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i))) =
      (Measure.infinitePi fun _ : ℕ ↦ (Y.law : Measure Y)).map (fun v ↦ sampleClass.{u} n
        (distanceMatrix (n + 1) (fun i : Fin (n + 1) ↦ v i)))
    rw [law_sampleClass_prefix, law_sampleClass_prefix, h]
  have htX := hlimX.tendsto
  have htY := hlimY.tendsto
  have hconstX :
      (⟨(Measure.infinitePi fun _ : ℕ ↦ (X.law : Measure X)).map
        (fun _ ↦ toMeasuredGHSpace X), inferInstance⟩ : ProbabilityMeasure MeasuredGHSpace.{u}) =
        diracProba (toMeasuredGHSpace X) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [diracProba, Measure.map_const]
  have hconstY :
      (⟨(Measure.infinitePi fun _ : ℕ ↦ (Y.law : Measure Y)).map
        (fun _ ↦ toMeasuredGHSpace Y), inferInstance⟩ : ProbabilityMeasure MeasuredGHSpace.{u}) =
        diracProba (toMeasuredGHSpace Y) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [diracProba, Measure.map_const]
  rw [hconstX] at htX
  rw [hconstY] at htY
  have htX' := htX.congr' (Eventually.of_forall fun n ↦ heq n)
  have hq : diracProba (toMeasuredGHSpace X) = diracProba (toMeasuredGHSpace Y) :=
    tendsto_nhds_unique (X := ProbabilityMeasure MeasuredGHSpace.{u}) htX' htY
  apply (MeasuredGHSpace.toMeasuredGHSpace_eq_iff X Y).mp
  exact injective_diracProba hq


end SampledReconstruction
