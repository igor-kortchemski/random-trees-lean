/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitStoppedData
import Mathlib.Probability.Martingale.Convergence

/-!
# Finiteness of high vertices in sibling fields

The tilted finite-generation change of measure makes the additive densities martingales.
Crossing under the tilted spine law forces their almost-sure limit under the original law
to be zero. This follows the density argument in the derivative-martingale proof, using
the public spinal-change interface.
-/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

open BGW.LocallyFinite

private def realizationGenerationFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ReproductionField) where
  seq := criticalGenerationMeasurableSpace
  mono' := by
    intro i j hij
    classical
    let cut : (Address → CriticalObservedReproduction) →
        Address → CriticalObservedReproduction :=
      fun observations u => if u.length < i then observations u else Sum.inr ()
    have hcut : Measurable cut := by
      apply Measurable.of_eval
      intro u
      by_cases hu : u.length < i
      · simpa only [cut, hu, ite_true] using
          (measurable_pi_apply u :
            Measurable fun f : Address → CriticalObservedReproduction => f u)
      · simpa only [cut, hu, ite_false] using
          (measurable_const : Measurable fun _ : Address → CriticalObservedReproduction =>
            (Sum.inr () : CriticalObservedReproduction))
    have hcomp : criticalGenerationRestriction i = cut ∘ criticalGenerationRestriction j := by
      ext ω u
      by_cases hu : u.length < i
      · simp [cut, criticalGenerationRestriction, hu, hu.trans_le hij]
      · simp [cut, criticalGenerationRestriction, hu]
    unfold criticalGenerationMeasurableSpace
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hcut.comap_le
  le' := criticalGenerationMeasurableSpace_le

private theorem realization_density_setLIntegral
    (n : ℕ) {s : Set ReproductionField}
    (hs : MeasurableSet[criticalGenerationMeasurableSpace n] s) :
    (∫⁻ ω in s, criticalTiltedGenerationDensity 0 n ω
      ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ((criticalMarkedTiltedFieldLaw 0).map Prod.fst) s := by
  let Q := criticalMarkedTiltedFieldLaw 0
  let E (u : Address) : Set CriticalMarkedField :=
    {m | m.1 ∈ s ∧ criticalSpineAddress m.2 n = u}
  have hsm := criticalGenerationMeasurableSpace_le n _ hs
  have hE (u : Address) : MeasurableSet (E u) :=
    (hsm.preimage measurable_fst).inter
      ((measurableSet_singleton u).preimage (measurable_spineAddress n))
  have hdisj : Pairwise (fun u v => Disjoint (E u) (E v)) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun _ h1 h2 => huv (h1.2.symm.trans h2.2)
  have hcover : ⋃ u, E u = Prod.fst ⁻¹' s := by
    ext m
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨u, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  have hw (u : Address) : Measurable (fun ω => criticalTiltedVertexWeight 0 n ω u) := by
    unfold criticalTiltedVertexWeight
    apply Measurable.ite
    · by_cases h : u.length = n
      · simpa only [h, true_and, Set.preimage, Set.mem_ofPred_eq] using
          (measurableSet_present u).preimage measurable_tree
      · simp [h]
    · exact (Real.measurable_exp.comp
        (((measurable_position 0 u).sub_const 0).const_mul criticalBinaryTilt)).ennreal_ofReal
    · exact measurable_const
  rw [Measure.map_apply measurable_fst hsm, ← hcover,
    measure_iUnion (μ := Q) hdisj hE]
  unfold criticalTiltedGenerationDensity
  rw [lintegral_tsum (fun u => (hw u).aemeasurable)]
  congr 1
  funext u
  exact (criticalMarkedTiltedFieldLaw_generation_spine_selection 0 n u s hs).symm

private theorem realization_density_lintegral (n : ℕ) :
    (∫⁻ ω, criticalTiltedGenerationDensity 0 n ω
      ∂fieldLaw sharedShiftCriticalBinaryLaw) = 1 := by
  let _ := criticalMarkedTiltedFieldLaw_probability 0
  rw [← setLIntegral_univ, realization_density_setLIntegral n MeasurableSet.univ]
  simp [Measure.map_apply measurable_fst]

private theorem realization_density_martingale :
    Martingale (fun n ω => (criticalTiltedGenerationDensity 0 n ω).toReal)
      realizationGenerationFiltration (fieldLaw sharedShiftCriticalBinaryLaw) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let d := criticalTiltedGenerationDensity 0
  have hd := measurable_criticalTiltedGenerationDensity 0
  have hm (n : ℕ) : Measurable (d n) :=
    (hd n).mono (criticalGenerationMeasurableSpace_le n) le_rfl
  have hfinite (n : ℕ) : (∫⁻ ω, d n ω ∂μ) ≠ ⊤ := by
    rw [realization_density_lintegral n]
    exact ENNReal.one_ne_top
  have hset (n : ℕ) {s : Set ReproductionField}
      (hs : MeasurableSet[criticalGenerationMeasurableSpace n] s) :
      (∫ ω in s, (d n ω).toReal ∂μ) =
        (((criticalMarkedTiltedFieldLaw 0).map Prod.fst) s).toReal := by
    rw [integral_toReal (hm n).aemeasurable
      (ae_restrict_of_ae (ae_lt_top (hm n) (hfinite n)))]
    exact congrArg ENNReal.toReal (realization_density_setLIntegral n hs)
  refine martingale_of_setIntegral_eq_succ (fun n => (hd n).ennreal_toReal.stronglyMeasurable)
    (fun n => integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hfinite n)) ?_
  intro i s hs
  rw [hset i hs, hset (i + 1) (realizationGenerationFiltration.mono (Nat.le_succ i) _ hs)]

private theorem realization_ae_tiltedDensity_converges :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∃ c, Tendsto (fun n => (criticalTiltedGenerationDensity 0 n ω).toReal) atTop (𝓝 c) := by
  have hsub := realization_density_martingale.submartingale
  refine hsub.exists_ae_tendsto_of_bdd (R := 1) fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm (hsub.integrable n).1]
  calc
    (∫⁻ ω, ‖(criticalTiltedGenerationDensity 0 n ω).toReal‖ₑ
        ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
        ∫⁻ ω, criticalTiltedGenerationDensity 0 n ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
      apply lintegral_mono
      intro ω
      change ‖(criticalTiltedGenerationDensity 0 n ω).toReal‖ₑ ≤
        criticalTiltedGenerationDensity 0 n ω
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    _ = 1 := realization_density_lintegral n

private theorem realization_tiltedDensity_eq_sum (n : ℕ) (ω : ReproductionField) :
    criticalTiltedGenerationDensity 0 n ω =
      ENNReal.ofReal (∑ u ∈ generation (tree ω) n,
        Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u)) := by
  unfold criticalTiltedGenerationDensity
  rw [tsum_eq_sum (s := generation (tree ω) n), ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hp, hl⟩ := (mem_generation (tree ω) n u).mp hu
    simp [criticalTiltedVertexWeight, criticalBinaryTilt, hp, hl]
  · exact fun u _ => (Real.exp_pos _).le
  · intro u hu
    have h : ¬ (u.length = n ∧ Present (tree ω) u) := by
      intro hh
      exact hu ((mem_generation (tree ω) n u).2 ⟨hh.2, hh.1⟩)
    simp [criticalTiltedVertexWeight, h]

private theorem realization_tiltedDensity_ne_top (n : ℕ) (ω : ReproductionField) :
    criticalTiltedGenerationDensity 0 n ω ≠ ⊤ := by
  rw [realization_tiltedDensity_eq_sum]
  exact ENNReal.ofReal_ne_top

private theorem realization_vertex_exp_le_tiltedDensity {ω : ReproductionField} {u : Address}
    (hu : Present (tree ω) u) :
    ENNReal.ofReal (Real.exp (criticalBinaryTilt * position 0 ω u)) ≤
      criticalTiltedGenerationDensity 0 u.length ω := by
  unfold criticalTiltedGenerationDensity
  simpa [criticalTiltedVertexWeight, hu] using
    ENNReal.le_tsum u (f := fun v => criticalTiltedVertexWeight 0 u.length ω v)

private def realizationDensityCap (B : ℝ) (n : ℕ) : Set ReproductionField :=
  {ω | ∀ k ≤ n, criticalTiltedGenerationDensity 0 k ω ≤ ENNReal.ofReal B}

private theorem realization_measurableSet_densityCap (B : ℝ) (n : ℕ) :
    MeasurableSet[criticalGenerationMeasurableSpace n] (realizationDensityCap B n) := by
  change MeasurableSet[realizationGenerationFiltration n] (realizationDensityCap B n)
  have heq : realizationDensityCap B n = ⋂ k : ℕ, ⋂ _ : k ≤ n,
      {ω | criticalTiltedGenerationDensity 0 k ω ≤ ENNReal.ofReal B} := by
    ext ω
    simp [realizationDensityCap]
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk : k ≤ n =>
    measurableSet_le
      ((measurable_criticalTiltedGenerationDensity 0 k).mono
        (realizationGenerationFiltration.mono hk) le_rfl) measurable_const

private theorem realization_exists_exp_bound (B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ B < Real.exp (criticalBinaryTilt * L) := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  refine ⟨max 0 (Real.log (max 1 B) / criticalBinaryTilt + 1), le_max_left _ _, ?_⟩
  have hpos : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog : Real.log (max 1 B) <
      criticalBinaryTilt * max 0 (Real.log (max 1 B) / criticalBinaryTilt + 1) := by
    calc
      _ < criticalBinaryTilt * (Real.log (max 1 B) / criticalBinaryTilt + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hρ.ne', mul_one]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  exact (le_max_right 1 B).trans_lt ((Real.log_lt_iff_lt_exp hpos).mp hlog)

private theorem realization_tendsto_tilted_cap_measure (B : ℝ) :
    Tendsto (fun n => ((criticalMarkedTiltedFieldLaw 0).map Prod.fst)
      (realizationDensityCap B n)) atTop (𝓝 0) := by
  let Q := criticalMarkedTiltedFieldLaw 0
  let _ := criticalMarkedTiltedFieldLaw_probability 0
  let F := realizationDensityCap B
  have hF (n : ℕ) : MeasurableSet (F n) :=
    criticalGenerationMeasurableSpace_le n _ (realization_measurableSet_densityCap B n)
  have hant : Antitone F := fun i j hij _ hj k hk => hj k (hk.trans hij)
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  obtain ⟨L, hL, hB⟩ := realization_exists_exp_bound B
  have hzero : (Q.map Prod.fst) (⋂ n, F n) = 0 := by
    rw [Measure.map_apply measurable_fst (MeasurableSet.iInter hF)]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_criticalIsMarkedRay_tilted 0,
      ae_criticalMarkedTiltedFieldLaw_crossing hL] with m hray hcross hm
    obtain ⟨n, hn⟩ := hcross
    have hcap : criticalTiltedGenerationDensity 0 n m.1 ≤ ENNReal.ofReal B :=
      (Set.mem_iInter.mp hm n) n le_rfl
    have hv := realization_vertex_exp_le_tiltedDensity (hray n)
    rw [length_criticalSpineAddress] at hv
    have hlt : B < Real.exp
        (criticalBinaryTilt * position 0 m.1 (criticalSpineAddress m.2 n)) :=
      hB.trans (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hn hρ))
    have hbad := hv.trans hcap
    exact (not_lt_of_ge hbad) ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt)
  simpa only [Function.comp_def, hzero] using
    (tendsto_measure_iInter_atTop (μ := Q.map Prod.fst)
      (fun n => (hF n).nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩)

private theorem realization_ae_tiltedDensity_zero :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n => (criticalTiltedGenerationDensity 0 n ω).toReal) atTop (𝓝 0) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let d := criticalTiltedGenerationDensity 0
  let w : ReproductionField → ℝ := fun ω => limUnder atTop (fun n => (d n ω).toReal)
  have hd (n : ℕ) : Measurable (d n) :=
    (measurable_criticalTiltedGenerationDensity 0 n).mono
      (criticalGenerationMeasurableSpace_le n) le_rfl
  have hw : Measurable w :=
    (StronglyMeasurable.limUnder fun n => (hd n).ennreal_toReal.stronglyMeasurable).measurable
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (d n ω).toReal) atTop (𝓝 (w ω)) := by
    filter_upwards [realization_ae_tiltedDensity_converges] with ω ⟨c, hc⟩
    change Tendsto (fun n => (d n ω).toReal) atTop (𝓝 c) at hc
    simpa only [w, hc.limUnder_eq] using hc
  have hzero (B : ℕ) :
      ∀ᵐ ω ∂μ, (∀ n, d n ω ≤ ENNReal.ofReal (B : ℝ)) →
        ENNReal.ofReal (w ω) = 0 := by
    let F := ⋂ n, realizationDensityCap (B : ℝ) n
    have hF : MeasurableSet F := MeasurableSet.iInter fun n =>
      criticalGenerationMeasurableSpace_le n _ (realization_measurableSet_densityCap _ n)
    have hle : (∫⁻ ω in F, ENNReal.ofReal (w ω) ∂μ) ≤ 0 := by
      calc
        _ = ∫⁻ ω in F, liminf (fun n => d n ω) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hlim] with ω hω
          have ht := ENNReal.tendsto_ofReal hω
          have hfun (n : ℕ) : ENNReal.ofReal (d n ω).toReal = d n ω :=
            ENNReal.ofReal_toReal (realization_tiltedDensity_ne_top n ω)
          simpa only [Function.comp_def, hfun] using ht.liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ ω in F, d n ω ∂μ) atTop :=
          lintegral_liminf_le (fun n => hd n)
        _ ≤ liminf (fun n => ((criticalMarkedTiltedFieldLaw 0).map Prod.fst)
          (realizationDensityCap (B : ℝ) n)) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_) ?_ ?_
          · rw [← realization_density_setLIntegral n (realization_measurableSet_densityCap _ n)]
            exact lintegral_mono_set (Set.iInter_subset _ n)
          · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
          · exact isCoboundedUnder_ge_of_le atTop (x := ⊤) fun _ => le_top
        _ = 0 := (realization_tendsto_tilted_cap_measure B).liminf_eq
    have hz := (lintegral_eq_zero_iff (μ := μ.restrict F) hw.ennreal_ofReal).mp
      (le_antisymm hle bot_le)
    filter_upwards [(ae_restrict_iff' hF).mp hz] with ω hω hbound
    exact hω (Set.mem_iInter.mpr fun n k _ => hbound k)
  filter_upwards [hlim, ae_all_iff.mpr hzero] with ω hω hz
  obtain ⟨b, hb⟩ := (Metric.isBounded_range_of_tendsto _ hω).bddAbove
  obtain ⟨B, hB⟩ := exists_nat_ge b
  have hbound (n : ℕ) : d n ω ≤ ENNReal.ofReal (B : ℝ) := by
    calc
      d n ω = ENNReal.ofReal (d n ω).toReal :=
        (ENNReal.ofReal_toReal (realization_tiltedDensity_ne_top n ω)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((hb ⟨n, rfl⟩).trans hB)
  have hnonneg : 0 ≤ w ω := ge_of_tendsto hω
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have heq : w ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (hz B hbound)) hnonneg
  simpa only [heq] using hω

/-- Every fixed spatial level is eventually above all vertices in a generation,
simultaneously for all real levels. -/
private theorem ae_eventually_generation_below :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ a : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ generation (tree ω) n, position 0 ω u < a := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  filter_upwards [realization_ae_tiltedDensity_zero] with ω hω
  intro a
  have hlt := hω.eventually_lt_const (Real.exp_pos (criticalBinaryTilt * a))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
  refine ⟨N, fun n hn u hu => ?_⟩
  obtain ⟨hp, hl⟩ := (mem_generation (tree ω) n u).mp hu
  have hv := ENNReal.toReal_mono (realization_tiltedDensity_ne_top u.length ω)
    (realization_vertex_exp_le_tiltedDensity hp)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, hl] at hv
  exact lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp (hv.trans_lt (hN n hn))) hρ.le

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
