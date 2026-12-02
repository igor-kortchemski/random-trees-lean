/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
public import BGW.StableTrees.ExactPlaneTreeLaw
import BGW.StableTrees.OffspringMean

/-!
# The library-clock Poisson contour limit at the Cayley distance scale
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw.Annealed

open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.StableTrees.ExactContour
open BGW.ContinuumTrees BGW.MetricMeasure
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

private def poissonOne : PMF ℕ := (poissonMeasure 1).toPMF

@[local simp] private theorem poissonOne_toMeasure :
    poissonOne.toMeasure = poissonMeasure 1 := Measure.toPMF_toMeasure _

private theorem poissonOne_ne_one : poissonOne 1 ≠ 1 := by
  change poissonMeasure 1 {1} ≠ 1
  rw [poissonMeasure_singleton]
  simp

private theorem poissonOne_moments :
    IsCritical poissonOne ∧ MemLp (fun n : ℕ => (n : ℝ)) 2 poissonOne.toMeasure ∧
      ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw poissonOne = 1 := by
  let w (n : ℕ) : ℝ := Real.exp (-1) * (1 : ℝ) ^ n / n.factorial
  have hsum : HasSum w 1 := hasSum_one_poissonMeasure 1
  have hrec (n : ℕ) : w (n + 1) * (n + 1 : ℕ) = w n := by
    simp only [w, Nat.factorial_succ, Nat.cast_mul, one_pow, Nat.cast_succ]
    field_simp
  have hfirst : HasSum (fun n => w n * (n : ℝ)) 1 := by
    have ht : HasSum (fun n : ℕ => w (n + 1) * ((n + 1 : ℕ) : ℝ)) 1 := by
      simpa only [hrec] using hsum
    simpa only [Nat.cast_zero, mul_zero, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ)) ht
  have hfalling : HasSum (fun n => w n * (n : ℝ) * ((n : ℝ) - 1)) 1 := by
    have heq (n : ℕ) :
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) =
          w n * (n : ℝ) := by
      rw [hrec, Nat.cast_succ, add_sub_cancel_right]
    have ht : HasSum (fun n : ℕ =>
        w (n + 1) * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) 1 := by
      simpa only [heq] using hfirst
    simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_add] using
      HasSum.zero_add (f := fun n : ℕ => w n * (n : ℝ) * ((n : ℝ) - 1)) ht
  have hcenter : HasSum (fun n => w n * ((n : ℝ) - 1) ^ 2) 1 := by
    convert (hfalling.sub hfirst).add hsum using 1
    · ext n
      ring
    · ring
  have hsquare : HasSum (fun n => w n * (n : ℝ) ^ 2) (1 + 1) := by
    convert hfalling.add hfirst using 1
    ext n
    ring
  have hsq : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure 1) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), w, NNReal.coe_one]
      using hsquare.summable
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure 1) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hsq
  have hmean : (∫ n : ℕ, (n : ℝ) ∂poissonMeasure 1) = 1 := by
    rw [integral_poissonMeasure]
    simpa only [smul_eq_mul, w, NNReal.coe_one] using hfirst.tsum_eq
  have hc : IsCritical poissonOne := by
    rw [isCritical_iff_offspringMean_eq_one, poissonOne_toMeasure, LocallyFinite.offspringMean]
    simp only [← ENNReal.ofReal_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal (hmem.integrable (by norm_num))
      (Eventually.of_forall fun _ => Nat.cast_nonneg _), hmean, ENNReal.ofReal_one]
  refine ⟨hc, ?_, ?_⟩
  · simpa only [poissonOne_toMeasure] using hmem
  · rw [stepLaw, poissonOne_toMeasure, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, integral_poissonMeasure]
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, smul_eq_mul, w, NNReal.coe_one]
      using hcenter.tsum_eq

private theorem poissonOne_admissible (n : ℕ) : Admissible poissonOne (n + 1) := by
  have hex : ∃ t : PlaneTree, t.size = n + 1 := by
    induction n with
    | zero => exact ⟨PlaneTree.leaf, PlaneTree.size_leaf⟩
    | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨PlaneTree.node [t], by simp [ht, Nat.add_comm]⟩
  obtain ⟨t, ht⟩ := hex
  have hpos : LocallyFinite.bienaymeLaw (poissonMeasure 1) {t.toLocallyFinite} ≠ 0 := by
    rw [LocallyFinite.bienaymeLaw_toLocallyFinite, PlaneTree.weight_ne_zero_iff]
    intro j _
    rw [poissonMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hsub : {t.toLocallyFinite} ⊆ LocallyFinite.sizeEvent (n + 1) :=
    Set.singleton_subset_iff.mpr ((LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t _).2 ht)
  have he : LocallyFinite.bienaymeLaw (poissonMeasure 1) (LocallyFinite.sizeEvent (n + 1)) ≠ 0 :=
    fun h => hpos (measure_mono_null hsub h)
  simpa [Admissible] using he

/-- The probability law of the Poisson(1) plane tree conditioned on (n+1) vertices. -/
@[no_expose]
def poissonPlaneLaw (n : ℕ) : ProbabilityMeasure PlaneTree :=
  BGW.Looptrees.exactPlaneTreeLaw poissonOne (n + 1)

/-- The plane law is the atomic size-conditioned Poisson law. -/
theorem poissonPlaneLaw_toMeasure (n : ℕ) :
    (poissonPlaneLaw n).toMeasure = LocallyFinite.sizeConditionedPlaneTreeLaw (poissonMeasure 1)
      (n + 1) := by
  rw [poissonPlaneLaw, BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map,
    exactTreeLaw_toMeasure _ _ (poissonOne_admissible n)]
  simp only [poissonOne_toMeasure]

/-- The conditioned plane law is supported on trees of the prescribed size. -/
theorem ae_poissonPlaneLaw_size (n : ℕ) :
    ∀ᵐ t ∂(poissonPlaneLaw n).toMeasure, t.size = n + 1 := by
  rw [poissonPlaneLaw, BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff BGW.Looptrees.measurable_finiteTreeOrLeaf.aemeasurable
    (MeasurableSet.of_discrete : MeasurableSet {t : PlaneTree | t.size = n + 1})).2
  exact (BGW.Looptrees.ae_exactTreeLaw_finite_size (poissonOne_admissible n)).mono fun _ h => h.2

/-- The divisor corresponding to unit edges scaled by the reciprocal square root of the size. -/
def cayleyDivisor (n : ℕ) : ℝ := Real.sqrt (n + 1 : ℕ)

/-- The Cayley divisor is positive because the vertex count is positive. -/
theorem cayleyDivisor_pos (n : ℕ) : 0 < cayleyDivisor n := by
  unfold cayleyDivisor
  positivity

/-- The Cayley divisor tends to infinity along the positive sizes. -/
theorem tendsto_cayleyDivisor : Tendsto cayleyDivisor atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- The divisor-to-size ratio tends to zero. -/
theorem tendsto_cayleyDivisor_ratio :
    Tendsto (fun n : ℕ => cayleyDivisor n / (n + 1 : ℕ)) atTop (𝓝 0) := by
  convert tendsto_inv_atTop_zero.comp tendsto_cayleyDivisor using 1
  funext n
  have hp := cayleyDivisor_pos n
  change cayleyDivisor n / (↑(n + 1) : ℝ) = (cayleyDivisor n)⁻¹
  rw [← Real.sq_sqrt (Nat.cast_nonneg (n + 1)), ← cayleyDivisor]
  field_simp

/-- The library-clock contour, at the Cayley scale. -/
def cayleyContour (n : ℕ) (t : PlaneTree) : C(unitInterval, ℝ) :=
  (cayleyDivisor n)⁻¹ • t.contourFunction

/-- The doubled Aldous-normalized contour converges to the Brownian coding function. -/
theorem tendsto_poissonPlaneLaw_contour :
    Tendsto (fun n => (poissonPlaneLaw n).map (cayleyContour n)) atTop
      (𝓝 (VervaatBridge.law.map codedExcursion)) := by
  let B : ℕ → ℝ := fun n => (1 / 2) * Real.sqrt n
  obtain ⟨hc, hmem, hvar⟩ := poissonOne_moments
  have h := tendsto_exactHeightLibContour_finiteVariance hc poissonOne_ne_one hmem
    (tendsto_add_atTop_nat 1) poissonOne_admissible
  simp only [hvar, Real.sqrt_one] at h
  let f (p : C(unitInterval, ℝ) × C(unitInterval, ℝ)) : C(unitInterval, ℝ) := (2 : ℝ) • p.2
  have hf : Continuous f := continuous_const_smul _ |>.comp continuous_snd
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf
  have hlim : ((VervaatBridge.law.map (fun e => (e, e))).map f) =
      VervaatBridge.law.map codedExcursion := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hd : Measurable (fun e : C(unitInterval, ℝ) => (e, e)) := by fun_prop
    rw [Measure.map_map hf.measurable hd]
    rfl
  rw [hlim] at ht
  apply ht.congr'
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  change ((exactTreeLaw poissonOne (n + 1)).toMeasure.map
    (heightLibContourPath B (n + 1))).map f =
      ((exactTreeLaw poissonOne (n + 1)).toMeasure.map BGW.Looptrees.finiteTreeOrLeaf).map
        (cayleyContour n)
  rw [Measure.map_map hf.measurable (measurable_heightLibContourPath _ _),
    Measure.map_map measurable_from_top BGW.Looptrees.measurable_finiteTreeOrLeaf]
  apply Measure.map_congr
  filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size (poissonOne_admissible n)] with τ hτ
  simp only [Function.comp_apply, f, heightLibContourPath, dite_eq_left hτ.1,
    BGW.Looptrees.finiteTreeOrLeaf, cayleyContour, smul_smul]
  congr 1
  have hp : (0 : ℝ) < Real.sqrt (↑(n + 1 : ℕ)) := Real.sqrt_pos.2 (by positivity)
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ ↑(n + 1 : ℕ) by positivity)
  dsimp only [B, cayleyDivisor]
  field_simp
  nlinarith only [he]

end

end BGW.Fragmentation.BrownianCutDistanceLaw.Annealed
