/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.StepApprox
import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Order.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Optional sampling on a bounded horizon by finite-grid ceilings
-/

open Filter Function MeasureTheory Set Topology
open scoped ProbabilityTheory

namespace BGW.Probability.JumpHold

open scoped Classical in
private theorem integrable_finiteSample {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : I → Ω → ℝ} {σ : Ω → I} (S : Finset I)
    (hσ : ∀ ω, σ ω ∈ S) (hm : ∀ i ∈ S, MeasurableSet {ω | σ ω = i})
    (hi : ∀ i ∈ S, Integrable (M i) μ) :
    Integrable (fun ω => M (σ ω) ω) μ := by
  have heq (ω : Ω) :
      (∑ i ∈ S, {ω' | σ ω' = i}.indicator (M i) ω) = M (σ ω) ω := by
    rw [Finset.sum_eq_single (σ ω)]
    · simp
    · intro i _ h
      simp [Ne.symm h]
    · exact fun h => (h (hσ ω)).elim
  have hint := integrable_finsetSum S (fun i hi' => (hi i hi').indicator (hm i hi'))
  exact hint.congr (ae_of_all μ heq)

private theorem integral_finiteSample {Ω I : Type*} [MeasurableSpace Ω]
    [LinearOrder I] {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration I ‹_›}
    {M : I → Ω → ℝ} (hM : Martingale M 𝓕 μ) {σ : Ω → I} (S : Finset I) (b : I)
    (hb : ∀ i ∈ S, i ≤ b) (hσ : ∀ ω, σ ω ∈ S)
    (hm : ∀ i ∈ S, MeasurableSet[𝓕 i] {ω | σ ω = i}) :
    (∫ ω, M (σ ω) ω ∂μ) = ∫ ω, M b ω ∂μ := by
  classical
  let A (i : S) : Set Ω := {ω | σ ω = i.1}
  have hmA (i : S) : MeasurableSet (A i) := 𝓕.le _ _ (hm i.1 i.2)
  have hp : Pairwise (Disjoint on A) := by
    intro i j hij
    apply disjoint_left.mpr
    intro ω hi hj
    exact hij (Subtype.ext (hi.symm.trans hj))
  have hun : ⋃ i, A i = univ := by
    apply eq_univ_of_forall
    intro ω
    exact mem_iUnion.mpr ⟨⟨σ ω, hσ ω⟩, rfl⟩
  have hint : Integrable (fun ω => M (σ ω) ω) μ :=
    integrable_finiteSample S hσ (fun i hi => hmA ⟨i, hi⟩) fun i _ => hM.integrable i
  calc
    _ = ∑ i : S, ∫ ω in A i, M (σ ω) ω ∂μ := by
      rw [← integral_iUnion_fintype hmA hp (fun _ => hint.integrableOn), hun, setIntegral_univ]
    _ = ∑ i : S, ∫ ω in A i, M b ω ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hM.setIntegral_eq (hb i.1 i.2) (hm i.1 i.2)]
      exact setIntegral_congr_fun (hmA i) fun ω hω => by rw [show σ ω = i.1 from hω]
    _ = _ := by
      rw [← integral_iUnion_fintype hmA hp (fun _ => (hM.integrable b).integrableOn),
        hun, setIntegral_univ]

private noncomputable def dyadicGrid {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Finset (Icc (0 : ℝ) T) := by
  classical
  exact insert ⟨T, hT, le_rfl⟩
    ((Finset.range (Nat.ceil ((2 : ℝ) ^ n * T) + 1)).image fun m =>
      ⟨min ((((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) T,
        le_min (by positivity) hT, min_le_right _ _⟩)

private theorem dyadicRightTime_mem_grid {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (t : Icc (0 : ℝ) T) :
    BGW.Skorokhod.dyadicRightTime hT n t ∈ dyadicGrid hT n := by
  classical
  unfold dyadicGrid
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  refine ⟨Nat.ceil ((2 : ℝ) ^ n * (t : ℝ)), Finset.mem_range.mpr ?_, rfl⟩
  exact Nat.lt_succ_of_le (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left t.2.2 (by positivity)))

open scoped Classical in
private noncomputable def gridCeiling {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (t : Icc (0 : ℝ) T) :
    Icc (0 : ℝ) T :=
  ((dyadicGrid hT n).filter (t ≤ ·)).min'
    ⟨⟨T, hT, le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, t.2.2⟩⟩

private theorem gridCeiling_spec {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (t : Icc (0 : ℝ) T) :
    gridCeiling hT n t ∈ dyadicGrid hT n ∧ t ≤ gridCeiling hT n t := by
  classical
  exact Finset.mem_filter.mp (Finset.min'_mem _ _)

private theorem gridCeiling_le_iff {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {s t : Icc (0 : ℝ) T}
    (hs : s ∈ dyadicGrid hT n) : gridCeiling hT n t ≤ s ↔ t ≤ s :=
  ⟨(gridCeiling_spec hT n t).2.trans, fun h =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hs, h⟩)⟩

private theorem tendsto_gridCeiling {T : ℝ} (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    Tendsto (fun n => gridCeiling hT n t) atTop (𝓝[≥] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Filter.Eventually.of_forall fun n => (gridCeiling_spec hT n t).2⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => t) (h := fun n => BGW.Skorokhod.dyadicRightTime hT n t)
    tendsto_const_nhds (BGW.Skorokhod.tendsto_dyadicRightTime hT t)
  · exact fun n => (gridCeiling_spec hT n t).2
  · exact fun n => (gridCeiling_le_iff hT n (dyadicRightTime_mem_grid hT n t)).2
      (BGW.Skorokhod.le_dyadicRightTime hT n t)

private theorem integral_sample_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝓕 : Filtration (Icc (0 : ℝ) T) ‹_›} {M : Icc (0 : ℝ) T → Ω → ℝ}
    (hM : Martingale M 𝓕 μ) {τ : Ω → Icc (0 : ℝ) T}
    (hstop : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop (Icc (0 : ℝ) T))))
    (hright : ∀ᵐ ω ∂μ, IsRightContinuous (fun t => M t ω))
    {bound : Ω → ℝ} (hb : Integrable bound μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ bound ω) :
    Integrable (fun ω => M (τ ω) ω) μ ∧
      (∫ ω, M (τ ω) ω ∂μ) = ∫ ω, M ⟨T, hT, le_rfl⟩ ω ∂μ := by
  classical
  let σ (n : ℕ) (ω : Ω) := gridCeiling hT n (τ ω)
  have hs (n : ℕ) (ω : Ω) : σ n ω ∈ dyadicGrid hT n :=
    (gridCeiling_spec hT n (τ ω)).1
  have he (n : ℕ) (s : Icc (0 : ℝ) T) (hs' : s ∈ dyadicGrid hT n) :
      MeasurableSet[𝓕 s] {ω | σ n ω = s} := by
    let B (t : Icc (0 : ℝ) T) : Set Ω := {ω | τ ω ≤ t}
    have hB (t : Icc (0 : ℝ) T) : MeasurableSet[𝓕 t] (B t) := by
      simpa only [B, WithTop.coe_le_coe] using hstop.measurableSet_le t
    have hEq : {ω | σ n ω = s} =
        B s \ ⋃ t : (dyadicGrid hT n).filter (· < s), B t.1 := by
      ext ω
      change σ n ω = s ↔ τ ω ≤ s ∧ ω ∉ ⋃ t : (dyadicGrid hT n).filter (· < s), B t.1
      constructor
      · intro h
        refine ⟨h ▸ (gridCeiling_spec hT n (τ ω)).2, ?_⟩
        intro hm
        obtain ⟨t, ht⟩ := mem_iUnion.mp hm
        obtain ⟨htg, hts⟩ := Finset.mem_filter.mp t.2
        exact (not_le_of_gt hts) (h ▸ (gridCeiling_le_iff hT n htg).2 ht)
      · rintro ⟨hws, ho⟩
        apply le_antisymm ((gridCeiling_le_iff hT n hs').2 hws)
        by_contra! h
        apply ho
        exact mem_iUnion.mpr
          ⟨⟨σ n ω, Finset.mem_filter.mpr ⟨hs n ω, h⟩⟩,
            (gridCeiling_spec hT n (τ ω)).2⟩
    rw [hEq]
    exact (hB s).diff (MeasurableSet.iUnion fun t =>
      𝓕.mono (Finset.mem_filter.mp t.2).2.le _ (hB t.1))
  have hi (n : ℕ) : Integrable (fun ω => M (σ n ω) ω) μ :=
    integrable_finiteSample _ (hs n) (fun i hi => 𝓕.le i _ (he n i hi))
      fun i _ => hM.integrable i
  have heq (n : ℕ) : (∫ ω, M (σ n ω) ω ∂μ) = ∫ ω, M ⟨T, hT, le_rfl⟩ ω ∂μ :=
    integral_finiteSample hM _ _ (fun i _ => i.2.2) (hs n) (he n)
  have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun n => M (σ n ω) ω) atTop (𝓝 (M (τ ω) ω)) := by
    filter_upwards [hright] with ω hr
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hr (τ ω))).tendsto.comp
      (tendsto_gridCeiling hT (τ ω))
  have hlim := tendsto_integral_of_dominated_convergence (f := fun ω => M (τ ω) ω) bound
    (fun n => (hi n).aestronglyMeasurable) hb (fun n => hdom.mono fun ω h => h (σ n ω)) hpoint
  refine ⟨hb.mono' ?_ (hdom.mono fun ω h => h (τ ω)), ?_⟩
  · exact (aemeasurable_of_tendsto_metrizable_ae _ (fun n => (hi n).aemeasurable) hpoint)
      |>.aestronglyMeasurable
  · simp only [heq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private theorem measurable_sample_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) {τ : Ω → Icc (0 : ℝ) T} (hτ : Measurable τ)
    {X : Icc (0 : ℝ) T → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω, IsRightContinuous (fun t => X t ω)) :
    Measurable (fun ω => X (τ ω) ω) := by
  let σ (n : ℕ) (ω : Ω) := BGW.Skorokhod.dyadicRightTime hT n (τ ω)
  apply measurable_of_tendsto_metrizable (f := fun n ω => X (σ n ω) ω)
  · intro n
    let S := range (BGW.Skorokhod.dyadicRightTime hT n)
    let _ : Countable S := BGW.Skorokhod.countable_range_dyadicRightTime hT n
    have hσ := (BGW.Skorokhod.measurable_dyadicRightTime hT n).comp hτ
    intro U hU
    have he : (fun ω => X (σ n ω) ω) ⁻¹' U =
        ⋃ s : S, {ω | σ n ω = s.1} ∩ X s.1 ⁻¹' U := by
      ext ω
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨⟨σ n ω, ⟨τ ω, rfl⟩⟩, rfl, h⟩
      · intro h
        obtain ⟨s, hs, hX⟩ := mem_iUnion.mp h
        change X (σ n ω) ω ∈ U
        rw [show σ n ω = s.1 from hs]
        exact hX
    rw [he]
    exact MeasurableSet.iUnion fun s => (hσ (measurableSet_singleton s.1)).inter (hm s.1 hU)
  · apply tendsto_pi_nhds.mpr
    intro ω
    apply (continuousWithinAt_Ioi_iff_Ici.mp (hr ω (τ ω))).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨BGW.Skorokhod.tendsto_dyadicRightTime hT _,
      Filter.Eventually.of_forall fun n => BGW.Skorokhod.le_dyadicRightTime hT n _⟩

private theorem measurable_sample_withTop {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) {τ : Ω → Icc (0 : ℝ) T} (hτ : Measurable τ)
    {X : Icc (0 : ℝ) T → Ω → WithTop ℝ} (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω, IsRightContinuous (fun t => X t ω)) :
    Measurable (fun ω => X (τ ω) ω) := by
  apply measurable_of_Ioi
  intro b
  induction b with
  | top => simp
  | coe b =>
    let clip (z : WithTop ℝ) := (min z ((b + 1 : ℝ) : WithTop ℝ)).untopD 0
    have hc : Continuous clip := by
      apply (WithTop.continuousOn_untopD 0).comp_continuous
        (continuous_id.min continuous_const)
      intro z
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right z _)
    have he (z : WithTop ℝ) : (b : WithTop ℝ) < z ↔ b < clip z := by
      induction z with
      | top =>
        simp only [WithTop.coe_lt_top, clip, min_eq_right le_top, WithTop.untopD_coe, true_iff]
        linarith
      | coe x =>
        dsimp only [clip]
        rw [← WithTop.coe_min, WithTop.untopD_coe, lt_min_iff, WithTop.coe_lt_coe]
        exact (and_iff_left (by linarith : b < b + 1)).symm
    have hclip := measurable_sample_of_rightContinuous hT hτ
      (fun t => hc.measurable.comp (hm t))
      (fun ω => (hr ω).continuous_comp hc)
    have hs : (fun ω => X (τ ω) ω) ⁻¹' Ioi (b : WithTop ℝ) =
        (fun ω => clip (X (τ ω) ω)) ⁻¹' Ioi b := by
      ext ω
      exact he (X (τ ω) ω)
    rw [hs]
    exact hclip measurableSet_Ioi

private theorem stronglyMeasurable_integral_sample {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) {X : Icc (0 : ℝ) T → Ω → WithTop ℝ}
    (hm : ∀ t, Measurable (X t)) (hr : ∀ ω, IsRightContinuous (fun t => X t ω))
    {g : WithTop ℝ → ℝ} (hg : Measurable g) :
    StronglyMeasurable (fun ω => ∫ r in Icc 0 T, g (X (projIcc 0 T hT r) ω)) := by
  have hp : Measurable (fun w : ℝ × Ω => X (projIcc 0 T hT w.1) w.2) :=
    measurable_sample_withTop hT (continuous_projIcc.measurable.comp measurable_fst)
      (fun t => (hm t).comp measurable_snd) (fun w => hr w.2)
  exact (hg.comp hp).stronglyMeasurable.integral_prod_left'

end BGW.Probability.JumpHold
