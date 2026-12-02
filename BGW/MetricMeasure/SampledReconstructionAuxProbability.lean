/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.SampledDistanceLaw
public import BGW.MetricMeasure.ProkhorovBounds
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Infinite sampled sequences and empirical measures

Private probability input for sampled reconstruction: nonempty empirical measures, their strong
law, almost-sure density under full support, and convergence in Lévy--Prokhorov distance.
-/

open Filter Function MeasureTheory ProbabilityTheory Metric Set TopologicalSpace
open scoped Topology BigOperators BoundedContinuousFunction

universe u

namespace SampledReconstruction

open BGW.MetricMeasure

/-- Uniform counting law on `n + 1` labelled sample positions. -/
noncomputable def uniformFin (n : ℕ) : ProbabilityMeasure (Fin (n + 1)) :=
  ⟨uniformOn Set.univ, inferInstance⟩

/-- The empirical probability law of a nonempty finite sample, retaining multiplicities. -/
noncomputable def empiricalLaw {X : Type*} [MeasurableSpace X]
    (n : ℕ) (v : Fin (n + 1) → X) : ProbabilityMeasure X :=
  (uniformFin n).map v

private theorem integral_empiricalLaw {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (v : Fin (n + 1) → X) (f : X →ᵇ ℝ) :
    (∫ x, f x ∂(empiricalLaw n v : Measure X)) =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, f (v i) := by
  rw [empiricalLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (by fun_prop) f.continuous.measurable.aestronglyMeasurable]
  change (∫ i, f (v i) ∂(uniformOn Set.univ : Measure (Fin (n + 1)))) = _
  rw [integral_fintype Integrable.of_finite]
  have hweight (i : Fin (n + 1)) :
      (uniformOn Set.univ : Measure (Fin (n + 1))).real {i} = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [measureReal_def, uniformOn_univ]
    simp
    norm_cast
  simp only [hweight, smul_eq_mul]
  rw [← Finset.mul_sum]

theorem integral_tendsto_iid {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      Filter.Tendsto (fun n ↦ ∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)
  let Y : ℕ → (ℕ → X) → ℝ := fun i v ↦ f (v i)
  have hint : Integrable (Y 0) P := by
    have hm := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (μ : Measure X)) 0
    exact hm.integrable_comp_of_integrable (f.integrable (μ : Measure X))
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := by
    intro i j hij
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ (μ : Measure X))
      (X := fun _ x ↦ f x) (fun _ ↦ f.continuous.measurable)).indepFun hij
  have hident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P := by
    refine ⟨(by fun_prop), (by fun_prop), ?_⟩
    change P.map (f ∘ (fun v ↦ v i)) = P.map (f ∘ (fun v ↦ v 0))
    rw [← Measure.map_map f.continuous.measurable (measurable_pi_apply i),
      ← Measure.map_map f.continuous.measurable (measurable_pi_apply 0)]
    change (P.map (fun v ↦ v i)).map f = (P.map (fun v ↦ v 0)).map f
    rw [show P.map (fun v ↦ v i) = (μ : Measure X) from Measure.infinitePi_map_eval _ _,
      show P.map (fun v ↦ v 0) = (μ : Measure X) from Measure.infinitePi_map_eval _ _]
  have hs := strong_law_ae Y hint hindep hident
  have hint_eq : (∫ v, Y 0 v ∂P) = ∫ x, f x ∂(μ : Measure X) := by
    have hm := integral_map (μ := P) (φ := fun v ↦ v 0)
      (measurable_pi_apply 0).aemeasurable f.continuous.measurable.aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at hm
    exact hm.symm
  filter_upwards [hs] with v hv
  have hsucc := hv.comp (tendsto_add_atTop_nat 1)
  change Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ •
    ∑ i ∈ Finset.range (n + 1), f (v i))) atTop _ at hsucc
  rw [hint_eq] at hsucc
  refine hsucc.congr' (Eventually.of_forall fun n ↦ ?_)
  change (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), f (v i)) =
    ∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X)
  rw [integral_empiricalLaw, ← Fin.sum_univ_eq_sum_range]


private theorem weak_tendsto_empirical_of_dense {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)
    {s : Set (X →ᵇ ℝ)} (hs : Dense s) (v : ℕ → X)
    (hv : ∀ g ∈ s, Filter.Tendsto
      (fun n ↦ ∫ x, g x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
      atTop (𝓝 (∫ x, g x ∂(μ : Measure X)))) :
    Filter.Tendsto (fun n ↦ empiricalLaw n (fun i : Fin (n + 1) ↦ v i)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hgf⟩ := hs.exists_dist_lt f (show 0 < ε / 3 by positivity)
  have hbound (ν : ProbabilityMeasure X) (a b : X →ᵇ ℝ) :
      dist (∫ x, a x ∂(ν : Measure X)) (∫ x, b x ∂(ν : Measure X)) ≤ dist a b := by
    rw [dist_eq_norm, ← integral_sub (a.integrable _) (b.integrable _)]
    simpa only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, dist_eq_norm] using
      (a - b).norm_integral_le_norm (ν : Measure X)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hv g hg) (ε / 3) (by positivity)
  refine ⟨N, fun n hnN ↦ ?_⟩
  have hn := hN n hnN
  have htri := dist_triangle4
    (∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, g x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, g x ∂(μ : Measure X)) (∫ x, f x ∂(μ : Measure X))
  have h₁ := hbound (empiricalLaw n (fun i : Fin (n + 1) ↦ v i)) f g
  have h₂ := hbound μ g f
  change dist (∫ x, f x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, f x ∂(μ : Measure X)) < ε
  have hgf' : dist g f < ε / 3 := by rwa [dist_comm]
  change dist (∫ x, g x ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
    (∫ x, g x ∂(μ : Measure X)) < ε / 3 at hn
  linarith

/-- A nonnegative bump inside the ball of radius `1 / (m + 1)`. -/
private noncomputable def sampleBump {X : Type*} [MetricSpace X] [CompactSpace X]
    (x : X) (m : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y ↦ max 0 (((m + 1 : ℕ) : ℝ)⁻¹ - dist x y), by fun_prop⟩

private theorem sampleBump_nonneg {X : Type*} [MetricSpace X] [CompactSpace X]
    (x : X) (m : ℕ) (y : X) : 0 ≤ sampleBump x m y := le_max_left _ _

private theorem integral_sampleBump_pos {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) [μ.toMeasure.IsOpenPosMeasure]
    (x : X) (m : ℕ) : 0 < ∫ y, sampleBump x m y ∂(μ : Measure X) := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := x) (sampleBump x m).continuous
    ((sampleBump x m).integrable _) (sampleBump_nonneg x m)
  change max 0 (((m + 1 : ℕ) : ℝ)⁻¹ - dist x x) ≠ 0
  rw [dist_self, sub_zero, max_eq_right (by positivity)]
  positivity

private theorem denseRange_of_bump_tendsto {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) [μ.toMeasure.IsOpenPosMeasure]
    {d : Set X} (hd : Dense d) (v : ℕ → X)
    (hv : ∀ z ∈ d, ∀ m, Filter.Tendsto
      (fun n ↦ ∫ y, sampleBump z m y ∂(empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X))
      atTop (𝓝 (∫ y, sampleBump z m y ∂(μ : Measure X)))) : DenseRange v := by
  refine Metric.denseRange_iff.mpr fun x r hr ↦ ?_
  obtain ⟨z, hz, hxz⟩ := hd.exists_dist_lt x (show 0 < r / 2 by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) (show 0 < r / 2 by positivity)
  obtain ⟨n, hn⟩ := ((hv z hz m).eventually (Ioi_mem_nhds (integral_sampleBump_pos μ z m))).exists
  rw [integral_empiricalLaw] at hn
  have hsum : 0 < ∑ i : Fin (n + 1), sampleBump z m (v i) :=
    (smul_pos_iff_of_pos_left (by positivity)).mp hn
  have hex : ∃ i : Fin (n + 1), 0 < sampleBump z m (v i) := by
    by_contra! h
    have hz0 (i : Fin (n + 1)) : sampleBump z m (v i) = 0 :=
      le_antisymm (h i) (sampleBump_nonneg z m _)
    rw [Finset.sum_eq_zero (fun i _ ↦ hz0 i)] at hsum
    exact (lt_irrefl 0 hsum)
  obtain ⟨i, hipos⟩ := hex
  have hvi : dist z (v i) < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    have hpos : 0 < ((m + 1 : ℕ) : ℝ)⁻¹ - dist z (v i) := by
      by_contra! hle
      have hz : max 0 (((m + 1 : ℕ) : ℝ)⁻¹ - dist z (v i)) = 0 := max_eq_left hle
      change 0 < max 0 (((m + 1 : ℕ) : ℝ)⁻¹ - dist z (v i)) at hipos
      rw [hz] at hipos
      exact lt_irrefl 0 hipos
    exact sub_pos.mp hpos
  refine ⟨i, ?_⟩
  calc
    dist x (v i) ≤ dist x z + dist z (v i) := dist_triangle _ _ _
    _ < r := by
      simp only [Nat.cast_add, Nat.cast_one, one_div] at hm hvi
      linarith

/-- Strong-law convergence and density hold simultaneously for an iid sequence from a compact
full-support probability measure. -/
theorem empirical_converges_ae {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) [μ.toMeasure.IsOpenPosMeasure] :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      Filter.Tendsto (fun n ↦ empiricalLaw n (fun i : Fin (n + 1) ↦ v i)) atTop (𝓝 μ) ∧
        DenseRange v := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  let S : Set (X →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact '' s
  have hS : Dense S := by
    intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg, hgf⟩ := hsd.exists_dist_lt f.toContinuousMap hε
    refine ⟨BoundedContinuousFunction.mkOfCompact g, ⟨⟨g, hg, rfl⟩, ?_⟩⟩
    have hf : BoundedContinuousFunction.mkOfCompact f.toContinuousMap = f := by
      ext x
      rfl
    rw [← hf, BoundedContinuousFunction.dist_mkOfCompact]
    exact hgf
  obtain ⟨d, hdc, hdd⟩ := TopologicalSpace.exists_countable_dense X
  let _ : Countable ↥S := (hsc.image _).to_subtype
  let _ : Countable ↥d := hdc.to_subtype
  filter_upwards [ae_all_iff.2 fun g : ↥S ↦ integral_tendsto_iid μ g.1,
    ae_all_iff.2 fun q : ↥d × ℕ ↦ integral_tendsto_iid μ (sampleBump q.1.1 q.2)] with v hv hvb
  refine ⟨weak_tendsto_empirical_of_dense μ hS v (fun g hg ↦ hv ⟨g, hg⟩),
    denseRange_of_bump_tendsto μ hdd v (fun z hz m ↦ hvb ⟨⟨z, hz⟩, m⟩)⟩

/-- Empirical measures converge in Lévy--Prokhorov distance almost surely. -/
theorem dist_empirical_tendsto_ae {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) [μ.toMeasure.IsOpenPosMeasure] :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      Filter.Tendsto
        (fun n ↦ levyProkhorovDist (empiricalLaw n (fun i : Fin (n + 1) ↦ v i) : Measure X)
          (μ : Measure X)) atTop (𝓝 0) := by
  filter_upwards [empirical_converges_ae μ] with v hv
  exact tendsto_levyProkhorovDist_of_tendsto hv.1

end SampledReconstruction
