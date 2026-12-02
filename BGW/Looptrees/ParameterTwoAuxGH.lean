/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionGH
public import BGW.ContinuumTrees.CodingGH
import BGW.Probability.SkorokhodRepresentation
import BGW.StableTrees.StableProcessLimits
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # GH transfer for continuous pseudometrics on the coding interval -/

open MeasureTheory Set Filter Topology GromovHausdorff
open scoped NNReal Topology

namespace BGW.Looptrees.LooptreeBrownianLimit

attribute [local instance] ghMeasurableSpace ghBorelSpace

private abbrev DistanceFunction := C(unitInterval × unitInterval, ℝ)

private def IsCodingDistance (d : DistanceFunction) : Prop :=
  (∀ s, d (s, s) = 0) ∧ (∀ s t, d (s, t) = d (t, s)) ∧
    ∀ s t u, d (s, u) ≤ d (s, t) + d (t, u)

private theorem isClosed_isCodingDistance : IsClosed {d | IsCodingDistance d} := by
  have hc (p : unitInterval × unitInterval) : Continuous (fun d : DistanceFunction => d p) :=
    continuous_eval_const p
  have hdiag := isClosed_iInter fun s => isClosed_eq (hc (s, s))
    (show Continuous (fun _ : DistanceFunction => (0 : ℝ)) from continuous_const)
  have hsymm := isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_eq (hc (s, t)) (hc (t, s))
  have htri := isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun u =>
    isClosed_le (hc (s, u)) ((hc (s, t)).add (hc (t, u)))
  convert hdiag.inter (hsymm.inter htri) using 1
  ext d
  simp only [mem_ofPred_eq, IsCodingDistance, mem_inter_iff, mem_iInter, Pi.add_apply]

private abbrev CodingDistance := {d : DistanceFunction // IsCodingDistance d}

private structure DistancePoint (d : CodingDistance) where
  time : unitInterval

private noncomputable instance (d : CodingDistance) : PseudoMetricSpace (DistancePoint d) where
  dist a b := d.1 (a.time, b.time)
  dist_self a := d.2.1 a.time
  dist_comm a b := d.2.2.1 a.time b.time
  dist_triangle a b c := d.2.2.2 a.time b.time c.time

private abbrev DistanceSpace (d : CodingDistance) := SeparationQuotient (DistancePoint d)

private noncomputable def distanceProjection (d : CodingDistance) (s : unitInterval) :
    DistanceSpace d :=
  SeparationQuotient.mk (⟨s⟩ : DistancePoint d)

private theorem surjective_distanceProjection (d : CodingDistance) :
    Function.Surjective (distanceProjection d) := by
  intro x
  obtain ⟨⟨t⟩, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨t, rfl⟩

private theorem continuous_distanceProjection (d : CodingDistance) :
    Continuous (distanceProjection d) := by
  rw [continuous_iff_continuous_dist]
  exact d.1.continuous

private instance (d : CodingDistance) : Nonempty (DistanceSpace d) :=
  ⟨distanceProjection d 0⟩

private instance (d : CodingDistance) : CompactSpace (DistanceSpace d) :=
  (surjective_distanceProjection d).compactSpace (continuous_distanceProjection d)

private theorem ghDist_le_of_same_times {A B : Type} [MetricSpace A] [MetricSpace B]
    [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    (p : unitInterval → A) (q : unitInterval → B)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ s t, |dist (p s) (p t) - dist (q s) (q t)| ≤ δ) :
    dist (toGHSpace A) (toGHSpace B) ≤ δ / 2 := by
  change ghDist A B ≤ δ / 2
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := δ / 2 + η
  have hε : 0 < ε := by dsimp [ε]; positivity
  let m := Metric.glueMetricApprox p q ε hε (fun s t => (hd s t).trans (by dsimp [ε]; linarith))
  let : MetricSpace (A ⊕ B) := m
  have hl : Isometry (@Sum.inl A B) := Isometry.of_dist_eq fun _ _ => rfl
  have hr : Isometry (@Sum.inr A B) := Isometry.of_dist_eq fun _ _ => rfl
  apply (ghDist_le_hausdorffDist hl hr).trans
  apply Metric.hausdorffDist_le_of_mem_dist hε.le
  · rintro _ ⟨a, rfl⟩
    obtain ⟨s, rfl⟩ := hp a
    exact ⟨Sum.inr (q s), mem_range_self _, (Metric.glueDist_glued_points p q ε s).le⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨s, rfl⟩ := hq b
    exact ⟨Sum.inl (p s), mem_range_self _,
      (dist_comm _ _).le.trans (Metric.glueDist_glued_points p q ε s).le⟩

private noncomputable def ghOfCodingDistance (d : DistanceFunction)
    (hd : IsCodingDistance d) : GHSpace :=
  toGHSpace (DistanceSpace ⟨d, hd⟩)

private theorem ghOfCodingDistance_bound {d e : DistanceFunction}
    (hd : IsCodingDistance d) (he : IsCodingDistance e) :
    dist (ghOfCodingDistance d hd) (ghOfCodingDistance e he) ≤ dist d e / 2 := by
  refine ghDist_le_of_same_times (distanceProjection ⟨d, hd⟩) (distanceProjection ⟨e, he⟩)
    (surjective_distanceProjection _) (surjective_distanceProjection _) dist_nonneg ?_
  intro s t
  change |d (s, t) - e (s, t)| ≤ dist d e
  exact (Real.dist_eq _ _).symm.le.trans (ContinuousMap.dist_apply_le_dist (s, t))

open Classical in
private noncomputable def ghOfDistance (d : DistanceFunction) : GHSpace :=
  if h : IsCodingDistance d then ghOfCodingDistance d h else toGHSpace PUnit.{1}

private theorem ghOfDistance_eq_of_projection {A : Type} [MetricSpace A] [CompactSpace A]
    [Nonempty A] (d : DistanceFunction) (p : unitInterval → A)
    (hp : Function.Surjective p) (hd : ∀ s t, dist (p s) (p t) = d (s, t)) :
    IsCodingDistance d ∧ ghOfDistance d = toGHSpace A := by
  have h : IsCodingDistance d := by
    refine ⟨fun s => ?_, fun s t => ?_, fun s t u => ?_⟩
    · simpa only [← hd] using dist_self (p s)
    · simpa only [← hd] using dist_comm (p s) (p t)
    · simpa only [← hd] using dist_triangle (p s) (p t) (p u)
  refine ⟨h, ?_⟩
  rw [show ghOfDistance d = ghOfCodingDistance d h by simp [ghOfDistance, h],
    ← dist_eq_zero]
  apply le_antisymm _ dist_nonneg
  have hle := ghDist_le_of_same_times (distanceProjection ⟨d, h⟩) p
    (surjective_distanceProjection _) hp (δ := 0) le_rfl (fun s t => by
      change |d (s, t) - dist (p s) (p t)| ≤ 0
      rw [hd, sub_self, abs_zero])
  simpa [ghOfCodingDistance] using hle

private theorem ghOfDistance_bound {d e : DistanceFunction}
    (hd : IsCodingDistance d) (he : IsCodingDistance e) :
    dist (ghOfDistance d) (ghOfDistance e) ≤ dist d e / 2 := by
  simpa [ghOfDistance, hd, he] using ghOfCodingDistance_bound hd he

private theorem measurable_ghOfDistance : Measurable ghOfDistance := by
  classical
  let s : Set DistanceFunction := {d | IsCodingDistance d}
  have hc : ContinuousOn ghOfDistance s := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply LipschitzWith.continuous (K := (1 / 2 : ℝ≥0))
    apply LipschitzWith.of_dist_le_mul
    intro d e
    simpa [Set.domRestrict, Subtype.dist_eq, div_eq_inv_mul] using
      ghOfDistance_bound d.2 e.2
  have he : ghOfDistance = s.piecewise ghOfDistance (fun _ => toGHSpace PUnit.{1}) := by
    funext d
    by_cases hd : d ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hd]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hd]
      simp [ghOfDistance, show ¬ IsCodingDistance d from hd]
  rw [he]
  exact hc.measurable_piecewise continuousOn_const isClosed_isCodingDistance.measurableSet

/-- A compact metric realization of a distance function on pairs of coding times. -/
@[expose] public def RealizesCodingDistance (d : C(unitInterval × unitInterval, ℝ))
    (G : GHSpace) : Prop :=
  ∃ (A : Type) (m : MetricSpace A), letI := m
    ∃ (c : CompactSpace A) (hn : Nonempty A), letI := c
      letI := hn
      toGHSpace A = G ∧ ∃ p : unitInterval → A, Function.Surjective p ∧
        ∀ s t, dist (p s) (p t) = d (s, t)

/-- The same-time correspondence transfers weak convergence of random coding distances to GH. -/
public theorem tendsto_gh_of_coding_distances
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ξ)
    (d : Ω → C(unitInterval × unitInterval, ℝ))
    (e : Ξ → C(unitInterval × unitInterval, ℝ))
    (G : Ω → GHSpace) (H : Ξ → GHSpace)
    (hd : Measurable d) (he : Measurable e)
    (hcode : ∀ᵐ f ∂(Q : Measure Ξ), RealizesCodingDistance (e f) (H f))
    (hcodes : ∀ n, ∀ᵐ f ∂(P n : Measure Ω), RealizesCodingDistance (d f) (G f))
    (hlim : Tendsto (fun n => (P n).map d) atTop (𝓝 (Q.map e))) :
    Tendsto (fun n => (P n).map G) atTop (𝓝 (Q.map H)) := by
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hlim
  have hpc {α : Type} [MeasurableSpace α] (v : α → DistanceFunction)
      (F : α → GHSpace) (R : ProbabilityMeasure α) (hv : Measurable v)
      (h : ∀ᵐ f ∂(R : Measure α), RealizesCodingDistance (v f) (F f)) :
      (∀ᵐ x ∂(R.map v : Measure DistanceFunction), IsCodingDistance x) ∧
        (R.map v).map ghOfDistance = R.map F := by
    have hobs : ∀ᵐ f ∂(R : Measure α),
        IsCodingDistance (v f) ∧ ghOfDistance (v f) = F f := by
      filter_upwards [h] with f ⟨A, m, c, hn, hEq, p, hp, hdist⟩
      let := m
      let := c
      let := hn
      simpa only [hEq] using ghOfDistance_eq_of_projection (v f) p hp hdist
    constructor
    · rw [ProbabilityMeasure.toMeasure_map,
        ae_map_iff hv.aemeasurable isClosed_isCodingDistance.measurableSet]
      exact hobs.mono fun _ hf => hf.1
    · apply Subtype.ext
      change Measure.map ghOfDistance (Measure.map v (R : Measure α)) =
        Measure.map F (R : Measure α)
      rw [Measure.map_map measurable_ghOfDistance hv]
      exact Measure.map_congr (hobs.mono fun _ hf => hf.2)
  have hxn := ae_all_iff.mpr fun n => ae_of_ae_map (hX n).aemeasurable
    (hXlaw n ▸ (hpc d G (P n) hd (hcodes n)).1)
  have hyn := ae_of_ae_map hY.aemeasurable (hYlaw ▸ (hpc e H Q he hcode).1)
  let U : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have hweak := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto U
    (fun n => measurable_ghOfDistance.comp (hX n)) (measurable_ghOfDistance.comp hY) (by
      filter_upwards [hxn, hyn, hXY] with ω hω hx hlim
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hlim (2 * ε) (by positivity)] with n hn
      exact (ghOfDistance_bound (hω n) hx).trans_lt (by linarith))
  have hmaps (n : ℕ) : U.map (ghOfDistance ∘ X n) = (P n).map G := by
    rw [← (hpc d G (P n) hd (hcodes n)).2]
    apply Subtype.ext
    change Measure.map (ghOfDistance ∘ X n) volume =
      Measure.map ghOfDistance (Measure.map d (P n : Measure Ω))
    rw [← Measure.map_map measurable_ghOfDistance (hX n)]
    exact congrArg (Measure.map ghOfDistance) (hXlaw n)
  have hmap : U.map (ghOfDistance ∘ Y) = Q.map H := by
    rw [← (hpc e H Q he hcode).2]
    apply Subtype.ext
    change Measure.map (ghOfDistance ∘ Y) volume =
      Measure.map ghOfDistance (Measure.map e (Q : Measure Ξ))
    rw [← Measure.map_map measurable_ghOfDistance hY]
    exact congrArg (Measure.map ghOfDistance) hYlaw
  simpa only [hmaps, hmap] using hweak

end BGW.Looptrees.LooptreeBrownianLimit
