/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LargeJumpAmplitudeProbAux
public import BGW.Probability.PoissonCharacterizationLaw

/-! Scalar Poisson laws for physical large-jump counts. -/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.Probability BGW.Probability.Stable

namespace BGW.StableTrees.LargeJumpAmplitude

private theorem finiteRate_physical {θ u : ℝ} (hu : 0 < u) :
    IsFiniteRate (stableLocalLaw θ : Measure DLoc) physicalJumpMeasure (Ioi u) := by
  refine ⟨measurableSet_Ioi, fun t => ae_of_all _ fun f => ?_⟩
  rw [physicalJumpMeasure_eq_encard f (measurableSet_Ioc.prod measurableSet_Ioi)]
  have hsub : {s | s ∈ physicalJumpSet f ∧
      (s, physicalJumpSize f s) ∈ Ioc 0 t ×ˢ Ioi u} ⊆
      {s | s ≤ t ∧ u < |f.1 s - Function.leftLim f.1 s|} := by
    intro s hs
    exact ⟨hs.2.1.2, lt_of_lt_of_le hs.2.2 (le_abs_self _)⟩
  exact ENat.toENNReal_lt_top.mpr (Set.Finite.encard_lt_top
    ((finite_setOf_jump_gt_cadlag f.2 hu t).subset hsub))

/-- The physical count above a positive cutoff is Poisson on every bounded time window. -/
theorem map_natCount_physical {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) {u : ℝ} (hu : 0 < u) (T : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc).map
        (fun f => natCount (physicalJumpMeasure f) (Ioc 0 T ×ˢ Ioi u)) =
      poissonMeasure (Real.toNNReal ((T : ℝ) * (levyConst θ * u ^ (-θ) / θ))) := by
  let P : Measure DLoc := stableLocalLaw θ
  have hlevy := isTimeSimpleLevy_physical_aux hθ
  have hrate := finiteRate_physical (θ := θ) hu
  let A : Fin 1 → Set ℝ := fun _ => Ioi u
  let s : Fin 1 → ℝ≥0 := fun _ => 0
  let t : Fin 1 → ℝ≥0 := fun _ => T
  have hdisj : Pairwise (Function.onFun Disjoint fun i => Ioc (s i) (t i) ×ˢ A i) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have h := counts_poisson_independent hlevy A (fun _ => hrate) s t (fun _ => bot_le) hdisj
  have hcoord := congrArg (fun μ : Measure (Fin 1 → ℕ) => μ.map (fun x => x 0)) h
  have hvec : Measurable (fun f (i : Fin 1) =>
      natCount (physicalJumpMeasure f) (Ioc (s i) (t i) ×ˢ A i)) :=
    measurable_pi_iff.mpr fun _ => measurable_natCount hlevy.measurable
      (measurableSet_Ioc.prod measurableSet_Ioi)
  rw [Measure.map_map (measurable_pi_apply 0) hvec, Measure.pi_map_eval] at hcoord
  have hmark : markRate P physicalJumpMeasure (Ioi u) =
      ENNReal.ofReal (levyConst θ * u ^ (-θ) / θ) := by
    rw [markRate, lintegral_physicalJumpMeasure_window hθ hu 0 1]
    simp
  rw [hmark] at hcoord
  simp [A, s, t] at hcoord
  change P.map (fun f => natCount (physicalJumpMeasure f) (Ioc 0 T ×ˢ Ioi u)) =
    poissonMeasure (T * (ENNReal.ofReal (levyConst θ * u ^ (-θ) / θ)).toNNReal) at hcoord
  simpa [A, s, t, Function.comp_apply, Real.toNNReal_mul (show 0 ≤ (T : ℝ) by positivity),
    ENNReal.ofReal, ENNReal.toNNReal_coe] using hcoord

/-- The rate at the stable small-jump cutoff. -/
theorem cutoff_rate {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) {ε : ℝ} (hε : 0 < ε) :
    levyConst θ * (ε ^ (1 / θ)) ^ (-θ) / θ = levyConst θ / (θ * ε) := by
  have hθ0 : θ ≠ 0 := by linarith [hθ.1]
  have hpow : (ε ^ (1 / θ)) ^ (-θ) = ε⁻¹ := by
    rw [← Real.rpow_mul hε.le, show 1 / θ * -θ = -1 by field_simp, Real.rpow_neg_one]
  rw [hpow]
  field_simp [hθ0, hε.ne']

/-- The unit-window count has finite mean given by the cutoff intensity. -/
theorem mean_natCount_physical {θ ε : ℝ} (hθ : 1 < θ ∧ θ < 2) (hε : 0 < ε) :
    let N : DLoc → ℝ := fun f =>
      natCount (physicalJumpMeasure f) (Ioc 0 1 ×ˢ Ioi (ε ^ (1 / θ)))
    Integrable N (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, N f ∂(stableLocalLaw θ : Measure DLoc)) = levyConst θ / (θ * ε) := by
  have hu : 0 < ε ^ (1 / θ) := Real.rpow_pos_of_pos hε _
  have hA := finiteRate_physical (θ := θ) hu
  have hξ := isTimeSimpleLevy_physical_aux hθ
  have hm : MeasurableSet (Ioc (0 : ℝ≥0) 1 ×ˢ Ioi (ε ^ (1 / θ))) :=
    measurableSet_Ioc.prod measurableSet_Ioi
  have hfin :
      (∫⁻ f, physicalJumpMeasure f (Ioc 0 1 ×ˢ Ioi (ε ^ (1 / θ)))
        ∂(stableLocalLaw θ : Measure DLoc)) ≠ ⊤ := by
    rw [lintegral_physicalJumpMeasure_window hθ hu 0 1]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hcount := measurable_count measurable_physicalJumpMeasure hm
  refine ⟨(integrable_toReal_of_lintegral_ne_top hcount.aemeasurable hfin).congr ?_, ?_⟩
  · filter_upwards [ae_natCount_cast hξ hm (hA.2 1)] with f hf
    simpa only [ENNReal.toReal_natCast] using congrArg ENNReal.toReal hf.symm
  · rw [integral_natCount_subset hξ hA hm Subset.rfl,
      lintegral_physicalJumpMeasure_window hθ hu 0 1, cutoff_rate hθ hε]
    simp [ENNReal.toReal_ofReal (show 0 ≤ levyConst θ / (θ * ε) by
      have hθ₀ : 0 < θ := zero_lt_one.trans hθ.1
      exact (div_pos (levyConst_pos hθ.1 hθ.2) (mul_pos hθ₀ hε)).le)]

/-- The thresholded jump-set cardinality agrees with the physical-jump count on `(0,T]`. -/
theorem ncard_thresholdedJumps_eq_natCount (f : DLoc) (u : ℝ) (T : ℝ≥0) (hu : 0 ≤ u) :
    {s | s ∈ Set.Ioc 0 T ∧ u < physicalJumpSize f s}.ncard =
      natCount (physicalJumpMeasure f) (Set.Ioc 0 T ×ˢ Set.Ioi u) := by
  unfold natCount
  rw [physicalJumpMeasure_eq_encard f (measurableSet_Ioc.prod measurableSet_Ioi)]
  have hset : {s | s ∈ physicalJumpSet f ∧
        (s, physicalJumpSize f s) ∈ Set.Ioc 0 T ×ˢ Set.Ioi u} =
      {s | s ∈ Set.Ioc 0 T ∧ u < physicalJumpSize f s} := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_physicalJumpSet, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(hu.trans_lt h.2), h⟩
  rw [hset]
  classical
  by_cases hfin : {s | s ∈ Set.Ioc 0 T ∧ u < physicalJumpSize f s}.Finite
  · rw [hfin.encard_eq_coe_toFinset_card]
    simpa using Set.ncard_eq_toFinset_card _ hfin
  · rw [Set.encard_eq_top_iff.mpr hfin]
    simpa using Set.Infinite.ncard hfin

end BGW.StableTrees.LargeJumpAmplitude
