/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.MetricAldousModulus
public import BGW.Skorokhod.AldousCriterionModulus

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Narrow interface and pathwise checks for the metric Aldous modulus theorem. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace BGW.Skorokhod.MetricAldousModulusNarrow

open BGW.Skorokhod

/-- On real paths, the two increment interfaces differ only by `Real.dist_eq`. -/
private theorem real_increment_interface
    {T : ℝ} (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (D T ℝ))
    (τ : ℕ → D T ℝ → Icc (0 : ℝ) T) (h : ℕ → ℝ) (ε : ℝ) :
    Tendsto (fun n => (μ n : Measure (D T ℝ))
        {p | ε ≤ dist (p (projIcc 0 T hT.le ((τ n p : ℝ) + h n))) (p (τ n p))})
      atTop (𝓝 0) ↔
    Tendsto (fun n => (μ n : Measure (D T ℝ))
        {p | ε ≤ |p (projIcc 0 T hT.le ((τ n p : ℝ) + h n)) - p (τ n p)|})
      atTop (𝓝 0) := by
  simp only [Real.dist_eq]

/-- CT10's explicit threshold conclusion is the same eventually-at-top proposition. -/
private theorem real_conclusion_interface
    {T ε δ η : ℝ} (μ : ℕ → ProbabilityMeasure (D T ℝ)) :
    (∀ᶠ n in atTop,
      (μ n : Measure (D T ℝ)) {p | ε < cadlagModulus p δ} ≤ ENNReal.ofReal η) ↔
    ∃ N : ℕ, ∀ n ≥ N,
      (μ n : Measure (D T ℝ)) {p | ε < cadlagModulus p δ} ≤ ENNReal.ofReal η :=
  eventually_atTop


/-- CT10 applies directly to the canonical real process, yielding the metric theorem's real case. -/
private theorem real_ct10_canonical
    {T : ℝ} (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (D T ℝ))
    (𝓕 : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (D T ℝ)))
    (hadapted : ∀ t, Measurable[𝓕 t] (fun p : D T ℝ => p t))
    (hAldous : ∀ τ : ℕ → D T ℝ → Icc (0 : ℝ) T,
      (∀ n, BGW.Skorokhod.IsStopTime 𝓕 (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ ε > 0, Tendsto
        (fun n => (μ n : Measure (D T ℝ))
          {p | ε ≤ dist
            (p (projIcc 0 T hT.le ((τ n p : ℝ) + h n))) (p (τ n p))})
        atTop (𝓝 0)) :
    ∀ ε > 0, ∀ η > 0, ∃ δ > 0, δ < T ∧ ∀ᶠ n in atTop,
      (μ n : Measure (D T ℝ)) {p | ε < cadlagModulus p δ} ≤ ENNReal.ofReal η := by
  intro ε hε η hη
  obtain ⟨δ, hδ, hδT, N, hn⟩ :=
    exists_uniform_aldous_modulus_bound hT (fun n => (μ n : Measure (D T ℝ)))
      (fun _ => 𝓕) (fun _ => id) (fun _ => measurable_id) (fun _ => hadapted)
      (by simpa only [Real.dist_eq, id_eq] using hAldous) hε hη
  exact ⟨δ, hδ, hδT, eventually_atTop.mpr ⟨N, by simpa only [id_eq] using hn⟩⟩

private theorem isCadlag_piecewise {T : ℝ} (c : Icc (0 : ℝ) T)
    {L R : Icc (0 : ℝ) T → ℝ} (hL : Continuous L) (hR : Continuous R) :
    IsCadlag (fun t => if t < c then L t else R t) := by
  constructor
  · intro x
    by_cases hx : x < c
    · change Tendsto _ _ (𝓝 (if x < c then L x else R x))
      rw [ite_eq_left hx]
      apply (tendsto_congr' ?_).2 hL.continuousAt.continuousWithinAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with t ht
      exact ite_eq_left ht
    · change Tendsto _ _ (𝓝 (if x < c then L x else R x))
      rw [ite_eq_right hx]
      apply (tendsto_congr' ?_).2 hR.continuousAt.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ite_eq_right ((le_of_not_gt hx).trans_lt ht).not_gt
  · intro x
    by_cases hx : x ≤ c
    · refine ⟨L x, (tendsto_congr' ?_).2 hL.continuousAt.continuousWithinAt⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ite_eq_left (ht.trans_le hx)
    · refine ⟨R x, (tendsto_congr' ?_).2 hR.continuousAt.continuousWithinAt⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (lt_of_not_ge hx))] with t ht
      exact ite_eq_right ht.not_gt

private noncomputable def constantPath {E : Type*} [TopologicalSpace E]
    {T' : ℝ} (x : E) : D T' E :=
  ⟨fun _ => x, IsCadlag.const⟩

/-- The one-block partition bounds any modulus by a uniform oscillation bound. -/
private theorem cadlagModulus_le_oneBlock {T : ℝ} {E : Type*} [PseudoMetricSpace E]
    (f : D T E) (hT : 0 < T) {δ ε : ℝ} (hδT : δ < T) (hε : 0 ≤ ε)
    (hf : ∀ s u, dist (f s) (f u) ≤ ε) : cadlagModulus f δ ≤ ε := by
  let t : Fin 2 → ℝ := fun i => if i = 0 then 0 else T
  have hmono : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i = 0 := by ext; omega
    subst i
    simpa [t] using hT
  have hstep : ∀ i : Fin 1, δ < t i.succ - t i.castSucc := by
    intro i
    have hi : i = 0 := by ext; omega
    subst i
    simpa [t] using hδT
  apply cadlagModulus_le_of_partition f hε t (by simp [t]) (by simp [t]) hmono hstep
  intro i s u _ _ _ _
  exact hf s u

/-- Constant paths have zero oscillation and zero modulus, also at nonzero jump times. -/
private theorem constant_path_fixture {T : ℝ} (hT : 0 < T) (x : ℝ)
    (τ : D T ℝ → Icc (0 : ℝ) T) (p : D T ℝ) (h : ℝ) (δ : ℝ) (hδT : δ < T) :
    dist ((constantPath (T' := T) x) (projIcc 0 T hT.le ((τ p : ℝ) + h)))
        ((constantPath (T' := T) x) (τ p)) = 0 ∧
      cadlagModulus (constantPath (T' := T) x) δ = 0 := by
  constructor
  · exact dist_self x
  · apply le_antisymm _ (cadlagModulus_nonneg _ _)
    exact cadlagModulus_le_oneBlock _ hT hδT le_rfl (fun _ _ => by simp [constantPath])

private noncomputable def unitStep {T : ℝ} (U : Icc (0 : ℝ) T) : D T ℝ :=
  ⟨fun t => if t < U then 0 else 1,
    isCadlag_piecewise U continuous_const continuous_const⟩

/-- A unit jump before `δ` lies in the first block of every admissible partition. -/
private theorem cadlagModulus_unitStep {T : ℝ} (hT : 0 < T)
    (U : Icc (0 : ℝ) T) (hU : 0 < (U : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hδT : δ < T) (hUδ : (U : ℝ) < δ) : cadlagModulus (unitStep U) δ = 1 := by
  have hone : cadlagModulus (unitStep U) δ ≤ 1 := by
    apply cadlagModulus_le_oneBlock _ hT hδT zero_le_one
    intro s u
    by_cases hs : s < U <;> by_cases hu : u < U <;>
      simp [unitStep, hs, hu, Real.dist_eq]
  apply le_antisymm hone
  by_contra! hmod
  obtain ⟨r, t, ht0, htT, hmono, hstep, hosc⟩ :=
    exists_partition_of_cadlagModulus_lt (unitStep U) hδ hδT hmod
  have hr : 0 < r := by
    by_cases hr : r = 0
    · subst r
      have hzero : (0 : ℝ) = T := ht0.symm.trans (by simpa using htT)
      linarith
    · exact Nat.pos_of_ne_zero hr
  let i : Fin r := ⟨0, hr⟩
  let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hstart : t i.castSucc = 0 := by
    have hi : i.castSucc = 0 := by ext; rfl
    rw [hi]
    exact ht0
  have hnext : δ < t i.succ := by
    have hgap := hstep i
    rw [hstart, sub_zero] at hgap
    exact hgap
  have hz : t i.castSucc ≤ z := by rw [hstart]
  have hz' : (z : ℝ) < t i.succ := hδ.trans hnext
  have hu : t i.castSucc ≤ U := by rw [hstart]; exact U.2.1
  have hu' : (U : ℝ) < t i.succ := hUδ.trans hnext
  have hdist := hosc i z U hz hz' hu hu'
  have hzeroZ : z < U := hU
  simp [unitStep, hzeroZ, Real.dist_eq] at hdist

private noncomputable def uniformIccLaw (T : ℝ) : Measure ℝ :=
  (volume (Icc (0 : ℝ) T))⁻¹ • volume.restrict (Icc (0 : ℝ) T)

private theorem uniformIccLaw_univ {T : ℝ} (hT : 0 < T) : uniformIccLaw T univ = 1 := by
  rw [uniformIccLaw, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top

/-- Under the uniform law on `(0, T)`, the early-jump event has probability `δ / T`. -/
private theorem uniform_early_jump_probability {T δ : ℝ} (hT : 0 < T)
    (hδT : δ < T) :
    uniformIccLaw T (Ioo (0 : ℝ) δ) = ENNReal.ofReal (δ / T) := by
  have hsub : Ioo (0 : ℝ) δ ⊆ Icc (0 : ℝ) T := by
    intro x hx
    exact ⟨hx.1.le, hx.2.le.trans hδT.le⟩
  rw [uniformIccLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr hsub, Real.volume_Ioo, Real.volume_Icc, sub_zero, sub_zero,
    smul_eq_mul]
  calc
    (ENNReal.ofReal T)⁻¹ * ENNReal.ofReal δ = ENNReal.ofReal δ / ENNReal.ofReal T := by
      rw [div_eq_mul_inv, mul_comm]
    _ = ENNReal.ofReal (δ / T) := (ENNReal.ofReal_div_of_pos hT).symm



/-- The early-jump event together with unit modulus has probability `δ / T`. -/
private theorem uniform_early_jump_modulus_probability {T δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hδT : δ < T) :
    uniformIccLaw T {u | u ∈ Ioo (0 : ℝ) δ ∧
      cadlagModulus (unitStep (projIcc 0 T hT.le u)) δ = 1} =
    ENNReal.ofReal (δ / T) := by
  have hevent : {u | u ∈ Ioo (0 : ℝ) δ ∧
      cadlagModulus (unitStep (projIcc 0 T hT.le u)) δ = 1} = Ioo 0 δ := by
    ext u
    constructor
    · exact And.left
    · intro hu
      refine ⟨hu, ?_⟩
      rw [projIcc_of_mem hT.le ⟨hu.1.le, hu.2.le.trans hδT.le⟩]
      exact cadlagModulus_unitStep hT _ hu.1 hδ hδT hu.2
  rw [hevent, uniform_early_jump_probability hT hδT]


/-- The short-time-control formula, repeated locally to avoid importing its module. -/
private def pathLawShortTimeControl {E : Type*} [MetricSpace E]
    {T : ℝ} (μ : ℕ → ProbabilityMeasure (D T E)) : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ δ > 0, δ < T ∧ ∀ᶠ n in atTop,
    (μ n : Measure (D T E)) {p | ε < cadlagModulus p δ} ≤ ENNReal.ofReal η


private noncomputable def rawPathFiltration (T : ℝ) :
    Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (D T ℝ)) where
  seq t := ⨆ s ≤ t, MeasurableSpace.comap (fun p : D T ℝ => p s) inferInstance
  mono' _ _ hst := biSup_mono fun _ hs => hs.trans hst
  le' _ := iSup₂_le fun s _ => (measurable_eval s).comap_le

/-- The repeated Dirac law at a constant path satisfies the full metric criterion. -/
private theorem constant_path_dirac_control {T x : ℝ} (hT : 0 < T) :
    pathLawShortTimeControl
      (fun _ => ⟨Measure.dirac (constantPath (T' := T) x), inferInstance⟩) := by
  refine metric_aldous_modulus hT _ (rawPathFiltration T) ?_ ?_
  · intro t
    exact measurable_iff_comap_le.mpr (le_iSup₂ (f := fun s _ =>
      MeasurableSpace.comap (fun p : D T ℝ => p s) inferInstance) t le_rfl)
  · intro τ _ h _ _ ε hε
    convert (tendsto_const_nhds (x := (0 : ℝ≥0∞))) using 1
    funext n
    change Measure.dirac (constantPath (T' := T) x) _ = 0
    rw [Measure.dirac_apply]
    simp [constantPath, not_le.mpr hε]


/-- The metric theorem's conclusion unfolds to the displayed short-time-control formula without
conversion. -/
private theorem pathLaw_control_definitional
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (D T E))
    (𝓕 : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (D T E)))
    (hadapted : ∀ t, Measurable[𝓕 t] (fun p : D T E => p t))
    (hAldous : ∀ τ : ℕ → D T E → Icc (0 : ℝ) T,
      (∀ n, BGW.Skorokhod.IsStopTime 𝓕 (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ ε > 0, Tendsto
        (fun n => (μ n : Measure (D T E))
          {p | ε ≤ dist
            (p (projIcc 0 T hT.le ((τ n p : ℝ) + h n))) (p (τ n p))})
        atTop (𝓝 0)) :
    pathLawShortTimeControl μ :=
  metric_aldous_modulus hT μ 𝓕 hadapted hAldous

end BGW.Skorokhod.MetricAldousModulusNarrow
