/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.GluingLimit
public import BGW.ContinuumTrees.GluingSeparation
public import BGW.RandomGrowth.RemyProcess
public import BGW.Looptrees.RemyGluQuotient
public import BGW.StableTrees.FiniteVarianceContour
public import Mathlib.Probability.ProductMeasure
import BGW.ContinuumTrees.BrownianCRTGeometry
import BGW.Looptrees.BrownianLooptreeAuxScaling
import BGW.Looptrees.BrownianLooptreeAuxMeasurable
import BGW.Looptrees.BrownianLooptreeAuxMarked
import BGW.Looptrees.BrownianLooptreeAuxTransport
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# The Brownian looptree

Rémy's glued trees, coupled to a marked Brownian CRT by the Curien--Haas premise, yield the
scaling limit of planted preferential-attachment looptrees.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical


open scoped BGW.RandomGrowth

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite
  BGW.RandomGrowth.graphIsoClassMeasurableSpace

namespace BGW.Looptrees

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure
open BGW.RandomGrowth BGW.StableTrees GromovHausdorff

/-- The positive graph-distance factor at coordinate `n`, whose tree size is `n + 1`.
-/
noncomputable def remyScale (n : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨1 / Real.sqrt (n + 1), one_div_pos.mpr (Real.sqrt_pos.2 (by positivity))⟩

/-- The Curien--Haas source scale `2 * sqrt 2`. -/
noncomputable def brownianCRTScale : Set.Ioi (0 : ℝ) :=
  ⟨2 * Real.sqrt 2, mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))⟩

/-- Scaled GH observation of a finite simplified graph class. Disconnected classes get the default
GH class, which is the singleton; the characterized planted and Rémy inputs never use it. -/
noncomputable def graphIsoClassGH (c : Set.Ioi (0 : ℝ)) (K : GraphIsoClass) : GHSpace :=
  let A := Quotient.out K
  if h : A.graph.Connected then
    letI := h.metricSpace
    letI := h.nonempty
    toGHSpace (BGW.MetricMeasure.ScaledMetric c (Fin A.card))
  else default

private theorem dist_graph_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) (u v : V) :
    H.dist (e u) (e v) = G.dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    rw [← hp]
    simpa using SimpleGraph.dist_le (p.map e.toHom)
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (e u) (e v)
    have h := SimpleGraph.dist_le (p.map e.symm.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at h
    change G.dist (e.symm (e u)) (e.symm (e v)) ≤ H.dist (e u) (e v) at h
    rwa [e.symm_apply_apply, e.symm_apply_apply] at h

/-- On a connected nonempty finite graph, the scaled class observation is the graph-metric GH
class, independently of the representative chosen by `Quotient.out`. -/
theorem graphIsoClassGH_graphIsoClass {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) (c : Set.Ioi (0 : ℝ)) :
    letI := hG.metricSpace
    letI := hG.nonempty
    graphIsoClassGH c (graphIsoClass G) =
      toGHSpace (BGW.MetricMeasure.ScaledMetric c V) := by
  classical
  let _ := hG.metricSpace
  let _ := hG.nonempty
  let A := Quotient.out (graphIsoClass G)
  have hclass : graphIsoClass A.graph = graphIsoClass G := by
    have hcanon : graphIsoClass A.graph =
        (Quotient.mk FinSimpleGraph.isoSetoid A : GraphIsoClass) := by
      unfold graphIsoClass
      apply Quotient.sound
      refine ⟨(SimpleGraph.Iso.map (Finite.equivFin (Fin A.card)) A.graph).symm⟩
    exact hcanon.trans (Quotient.out_eq (graphIsoClass G))
  obtain ⟨e⟩ := (graphIsoClass_eq_iff A.graph G).mp hclass
  have hA : A.graph.Connected := e.connected_iff.mpr hG
  let _ := hA.metricSpace
  let _ := hA.nonempty
  let e' : BGW.MetricMeasure.ScaledMetric c (Fin A.card) ≃ᵢ
      BGW.MetricMeasure.ScaledMetric c V :=
    { toEquiv := e.toEquiv
      isometry_toFun := Isometry.of_dist_eq fun
        (u v : BGW.MetricMeasure.ScaledMetric c (Fin A.card)) => by
        calc
          @dist (BGW.MetricMeasure.ScaledMetric c V) _ (e.toFun u) (e.toFun v) =
              @dist (BGW.MetricMeasure.ScaledMetric c V) _
                (BGW.MetricMeasure.ScaledMetric.toScaled c
                  (e (BGW.MetricMeasure.ScaledMetric.ofScaled c u)))
                (BGW.MetricMeasure.ScaledMetric.toScaled c
                  (e (BGW.MetricMeasure.ScaledMetric.ofScaled c v))) := rfl
          _ = (c : ℝ) * dist (e (BGW.MetricMeasure.ScaledMetric.ofScaled c u))
              (e (BGW.MetricMeasure.ScaledMetric.ofScaled c v)) :=
            BGW.MetricMeasure.ScaledMetric.dist_toScaled c _ _
          _ = (c : ℝ) * dist (BGW.MetricMeasure.ScaledMetric.ofScaled c u)
              (BGW.MetricMeasure.ScaledMetric.ofScaled c v) := by
            change (c : ℝ) * (G.dist (e (BGW.MetricMeasure.ScaledMetric.ofScaled c u))
                (e (BGW.MetricMeasure.ScaledMetric.ofScaled c v)) : ℝ) =
              (c : ℝ) * (A.graph.dist (BGW.MetricMeasure.ScaledMetric.ofScaled c u)
                (BGW.MetricMeasure.ScaledMetric.ofScaled c v) : ℝ)
            rw [dist_graph_iso hA hG e]
          _ = dist u v := (BGW.MetricMeasure.ScaledMetric.dist_toScaled c _ _).symm }
  change graphIsoClassGH c (graphIsoClass G) = _
  unfold graphIsoClassGH
  dsimp only
  rw [dite_eq_left hA]
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e'⟩

/-- The scaled planted-looptree GH observation factors through the Rémy graph-class observation.
-/
noncomputable def plantedLoopGHSequence (ω : ℕ → PlaneTree) (n : ℕ) : GHSpace :=
  graphIsoClassGH (remyScale n) (plantedLoopSequence ω n)

/-- The planted GH observation is the `1 / sqrt (n + 1)`-scaled simplified loop graph. -/
theorem plantedLoopGHSequence_eq (ω : ℕ → PlaneTree) (n : ℕ) :
    plantedLoopGHSequence ω n =
      toGHSpace (BGW.MetricMeasure.ScaledMetric (remyScale n) (LoopPrimePoint (ω n))) := by
  exact graphIsoClassGH_graphIsoClass (loopPrimeGraph (ω n))
    (loopPrimeGraph_connected (ω n)) (remyScale n)

/-- Local Borel structure used for GH-class laws. -/
noncomputable local instance : MeasurableSpace GHSpace := borel GHSpace

/-- Local Borel-space witness for GH-class laws. -/
local instance : BorelSpace GHSpace := ⟨rfl⟩

/-- Fixed-scale graph-class GH observations are measurable. -/
theorem measurable_graphIsoClassGH (c : Set.Ioi (0 : ℝ)) :
    Measurable (graphIsoClassGH c) := by
  exact fun _ _ => trivial

/-- The full scaled planted GH observation is measurable. -/
theorem measurable_plantedLoopGHSequence : Measurable plantedLoopGHSequence := by
  rw [measurable_pi_iff]
  intro n
  exact (measurable_graphIsoClassGH (remyScale n)).comp
    ((measurable_pi_apply n).comp measurable_plantedLoopSequence)

/-- The Brownian excursion together with iid uniform coding times. Conditional on the excursion,
projection of these times gives iid samples from the coded tree's mass measure. -/
noncomputable def brownianSampleLaw :
    Measure (C(unitInterval, ℝ) × (ℕ → unitInterval)) :=
  (ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))

/-- The unscaled infinite gluing of the CRT coded by an excursion along its projected iid marks.
-/
noncomputable def brownianLooptreeGH
    (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) : GHSpace :=
  toGHSpace (Glu (Coding.fourPoint z.1)
    (fun a b => (Coding.isRealTree z.1 a b).1)
    (fun i => Coding.projection z.1 (z.2 i)) ⊤)

/-- The unscaled Brownian-looptree law on GH classes. The codomain uses the file-local Borel
σ-algebra on `GHSpace`. -/
noncomputable def brownianLooptreeLaw : Measure GHSpace :=
  brownianSampleLaw.map brownianLooptreeGH

/-- Measurability of the unscaled Brownian-looptree GH observation. -/
theorem measurable_brownianLooptreeGH : Measurable brownianLooptreeGH := by
  exact measurable_of_tendsto_metrizable
    (fun k => (BrownianLooptreeGluing.continuous_codedGluPrefixGH k).measurable)
    (tendsto_pi_nhds.mpr BrownianLooptreeGluing.tendsto_codedGluPrefixGH)

/-- The positive-scale Brownian-looptree GH observation, scaling the completed unscaled gluing.
-/
noncomputable def scaledBrownianLooptreeGH (c : Set.Ioi (0 : ℝ))
    (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) : GHSpace :=
  toGHSpace (BGW.MetricMeasure.ScaledMetric c
    (Glu (Coding.fourPoint z.1) (fun a b => (Coding.isRealTree z.1 a b).1)
      (fun i => Coding.projection z.1 (z.2 i)) ⊤))

/-- The law of `c` times the unscaled Brownian looptree. In particular, `brownianCRTScale` gives
the target `2 * sqrt 2 • L` of [CurienDuquesneKortchemskiManolescu2015]. The codomain uses the
file-local Borel σ-algebra on `GHSpace`. -/
noncomputable def scaledBrownianLooptreeLaw (c : Set.Ioi (0 : ℝ)) : Measure GHSpace :=
  brownianSampleLaw.map (scaledBrownianLooptreeGH c)

/-- Scale one recovers the unscaled Brownian-looptree GH observation. -/
theorem scaledBrownianLooptreeGH_one
    (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) :
    scaledBrownianLooptreeGH (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) z =
      brownianLooptreeGH z := by
  let A := Glu (Coding.fourPoint z.1) (fun a b => (Coding.isRealTree z.1 a b).1)
    (fun i => Coding.projection z.1 (z.2 i)) ⊤
  let e : BGW.MetricMeasure.ScaledMetric (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) A ≃ᵢ A :=
    { toEquiv := Equiv.refl A
      isometry_toFun := Isometry.of_dist_eq fun
        (a b : BGW.MetricMeasure.ScaledMetric (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) A) => by
        calc
          @dist A _ ((Equiv.refl A).toFun a) ((Equiv.refl A).toFun b) =
              dist (BGW.MetricMeasure.ScaledMetric.ofScaled ⟨1, by norm_num⟩ a)
                (BGW.MetricMeasure.ScaledMetric.ofScaled ⟨1, by norm_num⟩ b) := rfl
          _ = (1 : ℝ) * dist
                (BGW.MetricMeasure.ScaledMetric.ofScaled ⟨1, by norm_num⟩ a)
                (BGW.MetricMeasure.ScaledMetric.ofScaled ⟨1, by norm_num⟩ b) :=
            (one_mul _).symm
          _ = dist a b :=
            (BGW.MetricMeasure.ScaledMetric.dist_toScaled ⟨1, by norm_num⟩ _ _).symm }
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩

/-- Scale one recovers the unscaled Brownian-looptree law. -/
theorem scaledBrownianLooptreeLaw_one :
    scaledBrownianLooptreeLaw (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) =
      brownianLooptreeLaw := by
  unfold scaledBrownianLooptreeLaw brownianLooptreeLaw
  rw [show scaledBrownianLooptreeGH (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) =
    brownianLooptreeGH from funext scaledBrownianLooptreeGH_one]

/-- Measurability of the scaled Brownian-looptree GH observation. -/
theorem measurable_scaledBrownianLooptreeGH (c : Set.Ioi (0 : ℝ)) :
    Measurable (scaledBrownianLooptreeGH c) := by
  have heq : scaledBrownianLooptreeGH c = BrownianLooptreeGluing.scaleGH c ∘ brownianLooptreeGH :=
    funext fun z => (BrownianLooptreeGluing.scaleGH_toGHSpace c _).symm
  rw [heq]
  exact (BrownianLooptreeGluing.continuous_scaleGH c).measurable.comp measurable_brownianLooptreeGH

/-- Every nonempty relatively open subset of `unitInterval` has positive Lebesgue measure. -/
private theorem unitInterval_open_pos {U : Set unitInterval} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure unitInterval) U := by
  rw [unitInterval.volume_apply]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  obtain ⟨t, ht⟩ := hne
  change (t : ℝ) ∈ V at ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV t ht
  let a := max 0 ((t : ℝ) - ε / 2)
  let b := min 1 ((t : ℝ) + ε / 2)
  have hab : a < b := by
    dsimp only [a, b]
    apply max_lt <;> apply lt_min <;> linarith [t.property.1, t.property.2]
  have hsub : Set.Ioo a b ⊆ V ∩ (unitInterval : Set ℝ) := by
    intro r hr
    have ha : a < r := hr.1
    have hb : r < b := hr.2
    have hrb : r < (t : ℝ) + ε / 2 := lt_of_lt_of_le hb (min_le_right _ _)
    have hra : (t : ℝ) - ε / 2 < r := lt_of_le_of_lt (le_max_right _ _) ha
    refine ⟨hball ?_, ⟨le_trans (le_max_left _ _) ha.le, hb.le.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact hpos.trans_le (measure_mono hsub)

/-- Independently distributed mass samples visit every fixed positive-mass measurable set almost
surely. This private helper isolates the second Borel--Cantelli application. -/
private theorem ae_exists_iid_projection_mem (e : C(unitInterval, ℝ))
    (B : Set (Coding.Space e)) (hB : MeasurableSet B)
    (hp : 0 < (Coding.mass e : Measure (Coding.Space e)) B) :
    ∀ᵐ (u : ℕ → unitInterval) ∂(Measure.infinitePi fun _ : ℕ =>
      (volume : Measure unitInterval)), ∃ i, Coding.projection e (u i) ∈ B := by
  let P := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)
  let s := fun i => {u : ℕ → unitInterval | Coding.projection e (u i) ∈ B}
  have hm (i : ℕ) : Measurable (fun u : ℕ → unitInterval => Coding.projection e (u i)) :=
    (Coding.measurable_projection e).comp (measurable_pi_apply i)
  have hs (i : ℕ) : MeasurableSet (s i) := hm i hB
  have hind : iIndepSet s P := by
    rw [iIndepSet_iff_meas_biInter hs]
    intro S
    have hf := (iIndepFun_infinitePi
      (P := fun _ : ℕ => (volume : Measure unitInterval))
      (X := fun _ (t : unitInterval) => t) (by fun_prop)).comp (fun _ => Coding.projection e)
      (fun _ => Coding.measurable_projection e)
    exact hf.measure_inter_preimage_eq_mul S (fun _ _ => hB)
  have hmeasure (i : ℕ) : P (s i) = (Coding.mass e : Measure (Coding.Space e)) B := by
    change P ((fun u : ℕ → unitInterval => Coding.projection e (u i)) ⁻¹' B) = _
    rw [← Measure.map_apply (hm i) hB]
    change (P.map (Coding.projection e ∘ fun u : ℕ → unitInterval => u i)) B = _
    rw [← Measure.map_map (Coding.measurable_projection e) (measurable_pi_apply i),
      Measure.infinitePi_map_eval]
    rfl
  have hsum : (∑' i, P (s i)) = ∞ := by
    simp_rw [hmeasure]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have hone : P (limsup s atTop) = 1 := measure_limsup_eq_one hs hind hsum
  filter_upwards [(mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).2 hone]
    with u hu
  exact (mem_limsup_iff_frequently_mem.mp hu).exists

/-- Almost surely, iid uniform coding times have dense projections in the coded compact real tree.
-/
theorem ae_denseRange_iidMassSamples (e : C(unitInterval, ℝ)) :
    ∀ᵐ (u : ℕ → unitInterval) ∂
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      DenseRange (fun i => Coding.projection e (u i)) := by
  let X := Coding.Space e
  have hball (j q : ℕ) : ∀ᵐ (u : ℕ → unitInterval) ∂
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      ∃ i, Coding.projection e (u i) ∈
        Metric.ball (TopologicalSpace.denseSeq X j) (1 / (q + 1 : ℝ)) := by
    apply ae_exists_iid_projection_mem e _ isOpen_ball.measurableSet
    rw [Coding.mass_apply e isOpen_ball.measurableSet]
    apply unitInterval_open_pos (isOpen_ball.preimage (Coding.continuous_projection e))
    obtain ⟨t, ht⟩ := Coding.projection_surjective e (TopologicalSpace.denseSeq X j)
    exact ⟨t, ht ▸ mem_ball_self (by positivity)⟩
  filter_upwards [ae_all_iff.2 (fun j => ae_all_iff.2 (fun q => hball j q))] with u hu
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (half_pos hε)
  have hqpos : 0 < 1 / (q + 1 : ℝ) := by positivity
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq X) x
    (1 / (q + 1 : ℝ)) hqpos
  obtain ⟨i, hi⟩ := hu j q
  refine ⟨i, (dist_triangle x (TopologicalSpace.denseSeq X j)
    (Coding.projection e (u i))).trans_lt ?_⟩
  have hi' : dist (TopologicalSpace.denseSeq X j) (Coding.projection e (u i)) <
      1 / (q + 1 : ℝ) := Metric.mem_ball'.mp hi
  linarith

/-- Brownian mass samples almost surely satisfy the source-separation premises for gluing. -/
theorem ae_brownianSample_gluSeparated :
    ∀ᵐ z ∂brownianSampleLaw,
      Function.Injective (fun i => Coding.projection z.1 (z.2 i)) ∧
      (∀ i, degree (Coding.projection z.1 (z.2 i)) = 1) ∧
        IsBinary (Coding.Space z.1) := by
  let P := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)
  have hbinary : ∀ᵐ z ∂brownianSampleLaw, IsBinary (Coding.Space z.1) := by
    have hmap : ∀ᵐ e ∂(brownianSampleLaw.map Prod.fst), IsBinary (Coding.Space e) := by
      change ∀ᵐ e ∂(((ContinuumTrees.VervaatBridge.law :
        Measure C(unitInterval, ℝ)).prod P).map Prod.fst), IsBinary (Coding.Space e)
      rw [(measurePreserving_fst
        (μ := (ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)))
        (ν := P)).map_eq]
      exact Coding.ae_isBinary_vervaatBridge
    exact ae_of_ae_map measurable_fst.aemeasurable hmap
  have hcoordLaw (i : ℕ) :
      brownianSampleLaw.map (fun z => (z.1, z.2 i)) =
        (ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
          (volume : Measure unitInterval) := by
    change ((ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)).prod P).map
      (Prod.map id (fun u => u i)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i),
      Measure.map_id, Measure.infinitePi_map_eval]
  have hdegreeFibre (i : ℕ) : ∀ᵐ z ∂brownianSampleLaw,
      degree (Coding.projection z.1 (z.2 i)) = 1 ∧
        ∀ s, Coding.projection z.1 s = Coding.projection z.1 (z.2 i) → s = z.2 i := by
    have hmap : ∀ᵐ z ∂(brownianSampleLaw.map fun z => (z.1, z.2 i)),
        degree (Coding.projection z.1 z.2) = 1 ∧
          ∀ s, Coding.projection z.1 s = Coding.projection z.1 z.2 → s = z.2 := by
      rw [hcoordLaw i]
      exact Coding.ae_degree_one_and_singleton_fibre_vervaatBridge
    exact ae_of_ae_map (by fun_prop) hmap
  have hneProd : ∀ᵐ z ∂((volume : Measure unitInterval).prod volume), z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2 ?_
    exact ae_of_all _ fun t => ((volume : Measure unitInterval).ae_ne t).mono
      fun _ ht => ht.symm
  have hne (i j : ℕ) (hij : i ≠ j) : ∀ᵐ u ∂P, u i ≠ u j := by
    have hmap : ∀ᵐ z ∂(P.map fun u => (u i, u j)), z.1 ≠ z.2 := by
      rw [Measure.infinitePi_map_eval_prod hij]
      exact hneProd
    exact ae_of_ae_map (μ := P) (f := fun u : ℕ → unitInterval => (u i, u j))
      (p := fun z : unitInterval × unitInterval => z.1 ≠ z.2) (by fun_prop) hmap
  have hneAll : ∀ᵐ u ∂P, ∀ i j, i ≠ j → u i ≠ u j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · subst j
      exact ae_of_all _ fun _ h => (h rfl).elim
    · exact (hne i j hij).mono fun _ h _ => h
  have hdistinct : ∀ᵐ z ∂brownianSampleLaw, Function.Injective z.2 := by
    have hmap : ∀ᵐ u ∂(brownianSampleLaw.map Prod.snd), Function.Injective u := by
      change ∀ᵐ u ∂(((ContinuumTrees.VervaatBridge.law :
        Measure C(unitInterval, ℝ)).prod P).map Prod.snd), Function.Injective u
      rw [(measurePreserving_snd
        (μ := (ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)))
        (ν := P)).map_eq]
      filter_upwards [hneAll] with u hu i j h
      by_contra hij
      exact hu i j hij h
    exact ae_of_ae_map measurable_snd.aemeasurable hmap
  filter_upwards [hbinary, hdistinct, ae_all_iff.2 hdegreeFibre] with z hb hu hs
  refine ⟨?_, fun i => (hs i).1, hb⟩
  intro i j h
  exact hu ((hs j).2 (z.2 i) h)

/-- A chosen labelled representative of a Marchal state, used only to expose its finite vertex
carrier in the Curien--Haas graph-metric premise. -/
noncomputable def remyRep {n : ℕ} (s : Marchal.State n) : Marchal.LTree n :=
  Quotient.out s

/-- An `LTree n` has labels `A₀, …, Aₙ`; the zeroth label fills indices beyond the cutoff. -/
def remyLabels {n : ℕ} (T : Marchal.LTree n) (j : ℕ) : Fin T.m :=
  if h : j < n + 1 then T.labels ⟨j, h⟩ else T.labels 0

/-- Conditional `thm:scaling` of [CurienDuquesneKortchemskiManolescu2015], transported to the
planted LPAM trajectory.

The explicit Curien--Haas premise consists of: the whole Rémy trajectory law; the Brownian
excursion and conditionally iid mass-time law; and, on one event for every fixed `k`, joint
`(k + 1)`-marked GH convergence of the `1 / sqrt (n + 1)`-scaled connected vertex graph metric to
the `2 * sqrt 2`-scaled marked CRT. Compact real-tree realizations are constructed in the proof by
`exists_isometric_halfNet_realization`, not assumed as Curien--Haas data.
The conclusion supplies a measurable GH-class limit on LPAM space with law `2 * sqrt 2 • L` and
almost-sure convergence of the scaled planted looptrees. No CRT is independently prescribed on
LPAM space. The binarity, degree-one, and injectivity premises and positive-scale commutation
with gluing are proof obligations, not extra hypotheses. The hypotheses `hBmeas` and `hB` already
imply the probability instance used here. Almost-sure separation is supplied by the companion
theorem
`ae_brownianSample_gluSeparated` and checked at the point of use; this convergence proof uses the
metric quotient directly. -/
@[nolint unusedArguments]
theorem tendsto_remyLoop_brownianLooptree_of_remyPointed
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (B : Ω → (n : ℕ) → Marchal.State (n + 1))
    (e : Ω → C(unitInterval, ℝ)) (u : Ω → ℕ → unitInterval)
    (hBmeas : Measurable B) (heUmeas : Measurable (fun ω => (e ω, u ω)))
    (hB : ν.map B = remyProcessLaw)
    (heU : ν.map (fun ω => (e ω, u ω)) = brownianSampleLaw)
    (hpoint : ∀ k : ℕ, ∀ᵐ ω ∂ν, Tendsto (fun n =>
      letI := (remyRep (B ω n)).tree.connected.metricSpace
      markedGHDist k
        (fun i => BGW.MetricMeasure.ScaledMetric.toScaled (remyScale n)
          (remyLabels (remyRep (B ω n)) i))
        (fun i => BGW.MetricMeasure.ScaledMetric.toScaled brownianCRTScale
          (Coding.projection (e ω) (u ω i)))) atTop (𝓝 0)) :
    ∃ Z : (ℕ → PlaneTree) → GHSpace, Measurable Z ∧
      planeProcessLaw.map Z = scaledBrownianLooptreeLaw brownianCRTScale ∧
      ∀ᵐ ω ∂planeProcessLaw, Tendsto (plantedLoopGHSequence ω) atTop (𝓝 (Z ω)) := by
  classical
  have htScale :
      Tendsto (fun n => (remyScale n : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnat)
    change Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) at h
    simpa only [remyScale, one_div] using h
  have hGraph (n : ℕ) (s : Marchal.State (n + 1)) :
      graphIsoClassGH (remyScale n) (remyGluClass s) =
        toGHSpace (ScaledMetric (remyScale n)
          (DiscreteGlu (remyRep s).tree (remyLabels (remyRep s)) ((↑(n + 1) : ℕ∞) + 1))) := by
    let T := remyRep s
    have hT : (⟦T⟧ : Marchal.State (n + 1)) = s := Quotient.out_eq s
    have _ : Nonempty (RemyGluPoint T) := (remyGluGraph_connected T).nonempty
    have hclass : remyGluClass s = graphIsoClass (remyGluGraph T) :=
      (congrArg remyGluClass hT.symm).trans (remyGluClass_mk T)
    rw [hclass, graphIsoClassGH_graphIsoClass _ (remyGluGraph_connected T)]
    have hx (j : Fin (n + 2)) : remyLabels T j = T.labels j := by
      simp [remyLabels, j.isLt]
    exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
      ⟨(ScaledMetric.isometryEquiv (remyScale n) (remyGluIsometry T _ hx)).symm⟩
  let z : Ω → C(unitInterval, ℝ) × (ℕ → unitInterval) := fun ω => (e ω, u ω)
  let y (ω : Ω) : ℕ → ScaledMetric brownianCRTScale (Coding.Space (e ω)) :=
    fun i => ScaledMetric.toScaled brownianCRTScale (Coding.projection (e ω) (u ω i))
  have hdense : ∀ᵐ ω ∂ν, DenseRange (y ω) := by
    have ht : ∀ᵐ z ∂brownianSampleLaw, DenseRange z.2 := by
      unfold brownianSampleLaw
      exact (Measure.ae_prod_iff_ae_ae
        (measurable_snd BrownianLooptreeGluing.measurableSet_denseCodingTimes)).2
          (Eventually.of_forall fun _ => BrownianLooptreeGluing.ae_denseCodingTimes _ ae_denseRange_iidMassSamples)
    have ht := ae_of_ae_map heUmeas.aemeasurable (heU.symm ▸ ht)
    filter_upwards [ht] with ω hω
    have hp : DenseRange (fun i => Coding.projection (e ω) (u ω i)) :=
      (Coding.projection_surjective (e ω)).denseRange.comp hω
        (Coding.continuous_projection (e ω))
    exact (ScaledMetric.equiv brownianCRTScale (Coding.Space (e ω))).surjective.denseRange.comp
      hp (ScaledMetric.continuous_toScaled _)
  choose X mX cX h4 hs ι hnet using fun ω n =>
    exists_isometric_halfNet_realization (remyRep (B ω n)).G (remyRep (B ω n)).tree
  let _ (ω : Ω) (n : ℕ) : MetricSpace (X ω n) := mX ω n
  let _ (ω : Ω) (n : ℕ) : CompactSpace (X ω n) := cX ω n
  let T (ω : Ω) (n : ℕ) := remyRep (B ω n)
  let _ (ω : Ω) (n : ℕ) : MetricSpace (Fin (T ω n).m) :=
    (T ω n).tree.connected.metricSpace
  let j (ω : Ω) (n : ℕ) : ScaledMetric (remyScale n) (Fin (T ω n).m) →
      ScaledMetric (remyScale n) (X ω n) :=
    ScaledMetric.toScaled (remyScale n) ∘ ι ω n ∘ ScaledMetric.ofScaled (remyScale n)
  have hj (ω : Ω) (n : ℕ) : Isometry (j ω n) := by
    apply Isometry.of_dist_eq
    intro a b
    change ↑(remyScale n) * dist (ι ω n _) (ι ω n _) = _
    rw [(hnet ω n).1.dist_eq]
    rfl
  have hjnet (ω : Ω) (n : ℕ) (a : ScaledMetric (remyScale n) (X ω n)) :
      ∃ v, dist a (j ω n v) ≤ (remyScale n : ℝ) / 2 := by
    obtain ⟨v, hv⟩ := (hnet ω n).2 (ScaledMetric.ofScaled (remyScale n) a)
    refine ⟨ScaledMetric.toScaled _ v, ?_⟩
    change (remyScale n : ℝ) * dist (ScaledMetric.ofScaled _ a) (ι ω n v) ≤ _
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hv (remyScale n).property.le
  let x (ω : Ω) (n : ℕ) : ℕ → ScaledMetric (remyScale n) (X ω n) :=
    fun i => ScaledMetric.toScaled (remyScale n) (ι ω n (remyLabels (T ω n) i))
  let h4E (ω : Ω) (n : ℕ) := BrownianLooptreeGluing.scaled_fourPoint (remyScale n) (h4 ω n)
  let hsE (ω : Ω) (n : ℕ) := BrownianLooptreeGluing.scaled_segments (remyScale n) (hs ω n)
  let h4Y (ω : Ω) := BrownianLooptreeGluing.scaled_fourPoint brownianCRTScale (Coding.fourPoint (e ω))
  let hsY (ω : Ω) := BrownianLooptreeGluing.scaled_segments brownianCRTScale
    (fun a b => (Coding.isRealTree (e ω) a b).1)
  have hscale := htScale.div_const 2
  rw [zero_div] at hscale
  have hx (k : ℕ) : ∀ᵐ ω ∂ν,
      Tendsto (fun n => markedGHDist k (x ω n) (y ω)) atTop (𝓝 0) := by
    filter_upwards [hpoint k] with ω hω
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hω.add hscale) (fun n => markedGHDist_nonneg k _ _)
      (fun n => ?_)
    exact BrownianLooptreeGluing.markedGHDist_le_of_net (j ω n) (hj ω n)
      (div_nonneg (remyScale n).property.le (by norm_num)) (hjnet ω n) k
      (fun i => ScaledMetric.toScaled (remyScale n) (remyLabels (T ω n) i)) (y ω)
  have hcut : ∀ᵐ ω : Ω ∂ν, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (k + 1 : ℕ∞) ≤ (↑(n + 1) : ℕ∞) + 1 :=
    Eventually.of_forall fun _ k => (eventually_ge_atTop k).mono fun n hn => by
      have hkn : (k : ℕ∞) ≤ (↑(n + 1) : ℕ∞) := by
        exact_mod_cast (show k ≤ n + 1 by omega)
      exact add_le_add_left hkn 1
  have hg := tendsto_ghDist_glu_ae_of_pointed_of_dense ν h4E hsE h4Y hsY x y
    (fun _ n => ((↑(n + 1) : ℕ∞) + 1)) hcut hx hdense
  have hconv : ∀ᵐ ω ∂ν, Tendsto
      (fun n => graphIsoClassGH (remyScale n) (remyGluSequence (B ω) n)) atTop
      (𝓝 (scaledBrownianLooptreeGH brownianCRTScale (z ω))) := by
    filter_upwards [hg] with ω hω
    let W := toGHSpace (Glu (h4Y ω) (hsY ω) (y ω) ⊤)
    have hW : scaledBrownianLooptreeGH brownianCRTScale (z ω) = W := by
      obtain ⟨E, _⟩ := BrownianLooptreeGluing.exists_isometryEquiv_scaled_glu brownianCRTScale
        (Coding.fourPoint (e ω)) (fun a b => (Coding.isRealTree (e ω) a b).1)
        (fun i => Coding.projection (e ω) (u ω i)) ⊤
      exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨E⟩
    rw [hW, tendsto_iff_dist_tendsto_zero]
    let A (n : ℕ) := toGHSpace (Glu (h4E ω n) (hsE ω n) (x ω n) ((↑(n + 1) : ℕ∞) + 1))
    have herror (n : ℕ) :
        dist (graphIsoClassGH (remyScale n) (remyGluSequence (B ω) n)) (A n) ≤
          (remyScale n : ℝ) / 2 := by
      let labels := remyLabels (T ω n)
      obtain ⟨E, _⟩ := BrownianLooptreeGluing.exists_isometryEquiv_scaled_glu (remyScale n) (h4 ω n) (hs ω n)
        (ι ω n ∘ labels) ((↑(n + 1) : ℕ∞) + 1)
      have hE : toGHSpace (ScaledMetric (remyScale n)
          (Glu (h4 ω n) (hs ω n) (ι ω n ∘ labels) ((↑(n + 1) : ℕ∞) + 1))) = A n :=
        toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨E⟩
      change dist (graphIsoClassGH (remyScale n) (remyGluClass (B ω n))) (A n) ≤ _
      rw [hGraph, ← hE]
      exact (BrownianLooptreeGluing.ghDist_scaled_le (remyScale n)).trans
        ((mul_le_mul_of_nonneg_left (ghDist_discreteGlu_glu_le_half (T ω n).tree
          (h4 ω n) (hs ω n) (ι ω n) (hnet ω n).1 labels _ (hnet ω n).2)
          (remyScale n).property.le).trans_eq (mul_one_div _ _))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hscale.add hω) (fun _ => dist_nonneg) (fun n => ?_)
    exact (dist_triangle _ (A n) W).trans (add_le_add_left (herror n) _)
  let F (g : ℕ → GraphIsoClass) (n : ℕ) := graphIsoClassGH (remyScale n) (g n)
  have hF (n : ℕ) : Measurable (fun g => F g n) :=
    (measurable_graphIsoClassGH _).comp (measurable_pi_apply n)
  have hG : Measurable (remyGluSequence ∘ B) := measurable_remyGluSequence.comp hBmeas
  have hlaw : planeProcessLaw.map plantedLoopSequence = ν.map (remyGluSequence ∘ B) := by
    rw [loopGlu_processLaw_eq, ← hB, Measure.map_map measurable_remyGluSequence hBmeas]
  obtain ⟨Z, hZ, hZlaw, hZconv⟩ :=
    BrownianLooptreeGluing.exists_measurable_limit_of_map_eq planeProcessLaw ν plantedLoopSequence
      (remyGluSequence ∘ B) F _ measurable_plantedLoopSequence hG hF hlaw hconv
  refine ⟨Z, hZ, ?_, hZconv⟩
  rw [hZlaw]
  change ν.map (scaledBrownianLooptreeGH brownianCRTScale ∘ z) = _
  rw [← Measure.map_map (measurable_scaledBrownianLooptreeGH _) (show Measurable z from heUmeas),
    show ν.map z = brownianSampleLaw from heU]
  rfl

