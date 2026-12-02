/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxStoppedData
import Mathlib.Probability.Martingale.Convergence
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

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

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

private def realizationGenerationFiltration (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) :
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

private theorem realization_density_setLIntegral (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    (n : ℕ) {s : Set ReproductionField}
    (hs : MeasurableSet[criticalGenerationMeasurableSpace n] s) :
    (∫⁻ ω in s, tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω
      ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) =
      ((criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0).map Prod.fst) s := by
  let Q := criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0
  let E (u : Address) : Set CriticalMarkedField :=
    {m | m.1 ∈ s ∧ criticalSpineAddress m.2 n = u}
  have hsm := criticalGenerationMeasurableSpace_le n _ hs
  have hE (u : Address) : MeasurableSet (E u) :=
    (hsm.preimage measurable_fst).inter
      ((measurableSet_singleton u).preimage (measurable_spineAddress _d₀ _hd₀ n))
  have hdisj : Pairwise (fun u v => Disjoint (E u) (E v)) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun _ h1 h2 => huv (h1.2.symm.trans h2.2)
  have hcover : ⋃ u, E u = Prod.fst ⁻¹' s := by
    ext m
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨u, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  have hw (u : Address) : Measurable (fun ω => tiltedVertexWeight (sharedShiftCriticalTilt _d₀) 0 n
    ω u) := by
    unfold tiltedVertexWeight
    apply Measurable.ite
    · by_cases h : u.length = n
      · simpa only [h, true_and, Set.preimage, Set.mem_ofPred_eq] using
          (measurableSet_present u).preimage measurable_tree
      · simp [h]
    · exact (Real.measurable_exp.comp
        (((measurable_position 0 u).sub_const 0).const_mul (sharedShiftCriticalTilt
          _d₀))).ennreal_ofReal
    · exact measurable_const
  rw [Measure.map_apply measurable_fst hsm, ← hcover,
    measure_iUnion (μ := Q) hdisj hE]
  unfold tiltedGenerationDensity
  rw [lintegral_tsum (fun u => (hw u).aemeasurable)]
  congr 1
  funext u
  change _ = (criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0) (E u)
  rw [criticalDaryMarkedTiltedFieldLaw_eq]
  exact (tiltedMarkedFieldLaw_generation_spine_selection
    (sharedShiftCriticalDaryLaw _d₀ _hd₀) (sharedShiftCriticalTilt _d₀)
    (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq 0 n u s hs).symm

private theorem realization_density_lintegral (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (n : ℕ) :
    (∫⁻ ω, tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω
      ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) = 1 := by
  let _ := criticalDaryMarkedTiltedFieldLaw_probability _d₀ _hd₀ 0
  rw [← setLIntegral_univ, realization_density_setLIntegral _d₀ _hd₀ n MeasurableSet.univ]
  simp [Measure.map_apply measurable_fst]

private theorem realization_density_martingale (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) :
    Martingale (fun n ω => (tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω).toReal)
      (realizationGenerationFiltration _d₀ _hd₀) (fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) :=
        by
  let μ := fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)
  let d := tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0
  have hd := measurable_tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0
  have hm (n : ℕ) : Measurable (d n) :=
    (hd n).mono (criticalGenerationMeasurableSpace_le n) le_rfl
  have hfinite (n : ℕ) : (∫⁻ ω, d n ω ∂μ) ≠ ⊤ := by
    rw [realization_density_lintegral _d₀ _hd₀ n]
    exact ENNReal.one_ne_top
  have hset (n : ℕ) {s : Set ReproductionField}
      (hs : MeasurableSet[criticalGenerationMeasurableSpace n] s) :
      (∫ ω in s, (d n ω).toReal ∂μ) =
        (((criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0).map Prod.fst) s).toReal := by
    rw [integral_toReal (hm n).aemeasurable
      (ae_restrict_of_ae (ae_lt_top (hm n) (hfinite n)))]
    exact congrArg ENNReal.toReal (realization_density_setLIntegral _d₀ _hd₀ n hs)
  refine martingale_of_setIntegral_eq_succ (fun n => (hd n).ennreal_toReal.stronglyMeasurable)
    (fun n => integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hfinite n)) ?_
  intro i s hs
  rw [hset i hs, hset (i + 1) ((realizationGenerationFiltration _d₀ _hd₀).mono (Nat.le_succ i) _
    hs)]

private theorem realization_ae_tiltedDensity_converges (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀),
      ∃ c, Tendsto (fun n => (tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω).toReal)
        atTop (𝓝 c) := by
  have hsub := (realization_density_martingale _d₀ _hd₀).submartingale
  refine hsub.exists_ae_tendsto_of_bdd (R := 1) fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm (hsub.integrable n).1]
  calc
    (∫⁻ ω, ‖(tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω).toReal‖ₑ
        ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) ≤
        ∫⁻ ω, tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω ∂fieldLaw
          (sharedShiftCriticalDaryLaw _d₀ _hd₀) := by
      apply lintegral_mono
      intro ω
      change ‖(tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω).toReal‖ₑ ≤
        tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    _ = 1 := realization_density_lintegral _d₀ _hd₀ n

private theorem realization_tiltedDensity_eq_sum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (n : ℕ) (ω :
  ReproductionField) :
    tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω =
      ENNReal.ofReal (∑ u ∈ generation (tree ω) n,
        Real.exp (sharedShiftCriticalTilt _d₀ * position 0 ω u)) := by
  unfold tiltedGenerationDensity
  rw [tsum_eq_sum (s := generation (tree ω) n), ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hp, hl⟩ := (mem_generation (tree ω) n u).mp hu
    simp [tiltedVertexWeight, hp, hl]
  · exact fun u _ => (Real.exp_pos _).le
  · intro u hu
    have h : ¬ (u.length = n ∧ Present (tree ω) u) := by
      intro hh
      exact hu ((mem_generation (tree ω) n u).2 ⟨hh.2, hh.1⟩)
    simp [tiltedVertexWeight, h]

private theorem realization_tiltedDensity_ne_top (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (n : ℕ) (ω :
  ReproductionField) :
    tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω ≠ ⊤ := by
  rw [realization_tiltedDensity_eq_sum _d₀ _hd₀]
  exact ENNReal.ofReal_ne_top

private theorem realization_vertex_exp_le_tiltedDensity (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {ω :
  ReproductionField} {u : Address}
    (hu : Present (tree ω) u) :
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * position 0 ω u)) ≤
      tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 u.length ω := by
  unfold tiltedGenerationDensity
  simpa [tiltedVertexWeight, hu] using
    ENNReal.le_tsum u (f := fun v => tiltedVertexWeight (sharedShiftCriticalTilt _d₀) 0 u.length ω
      v)

private def realizationDensityCap (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (B : ℝ) (n : ℕ) : Set
  ReproductionField :=
  {ω | ∀ k ≤ n, tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 k ω ≤ ENNReal.ofReal B}

private theorem realization_measurableSet_densityCap (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (B : ℝ) (n : ℕ) :
    MeasurableSet[criticalGenerationMeasurableSpace n] (realizationDensityCap _d₀ _hd₀ B n) := by
  change MeasurableSet[realizationGenerationFiltration _d₀ _hd₀ n] (realizationDensityCap _d₀ _hd₀
    B n)
  have heq : realizationDensityCap _d₀ _hd₀ B n = ⋂ k : ℕ, ⋂ _ : k ≤ n,
      {ω | tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 k ω ≤ ENNReal.ofReal B} := by
    ext ω
    simp [realizationDensityCap]
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk : k ≤ n =>
    measurableSet_le
      ((measurable_tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 k).mono
        ((realizationGenerationFiltration _d₀ _hd₀).mono hk) le_rfl) measurable_const

private theorem realization_exists_exp_bound (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ B < Real.exp (sharedShiftCriticalTilt _d₀ * L) := by
  have hρ : 0 < sharedShiftCriticalTilt _d₀ := tilt_pos _d₀ _hd₀
  refine ⟨max 0 (Real.log (max 1 B) / (sharedShiftCriticalTilt _d₀) + 1), le_max_left _ _, ?_⟩
  have hpos : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog : Real.log (max 1 B) <
      sharedShiftCriticalTilt _d₀ * max 0 (Real.log (max 1 B) / (sharedShiftCriticalTilt _d₀) + 1)
        :=
        by
    calc
      _ < sharedShiftCriticalTilt _d₀ * (Real.log (max 1 B) / (sharedShiftCriticalTilt _d₀) + 1) :=
        by
        rw [mul_add, mul_div_cancel₀ _ hρ.ne', mul_one]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  exact (le_max_right 1 B).trans_lt ((Real.log_lt_iff_lt_exp hpos).mp hlog)

private theorem realization_tendsto_tilted_cap_measure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (B : ℝ) :
    Tendsto (fun n => ((criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0).map Prod.fst)
      (realizationDensityCap _d₀ _hd₀ B n)) atTop (𝓝 0) := by
  let Q := criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0
  let _ := criticalDaryMarkedTiltedFieldLaw_probability _d₀ _hd₀ 0
  let F := realizationDensityCap _d₀ _hd₀ B
  have hF (n : ℕ) : MeasurableSet (F n) :=
    criticalGenerationMeasurableSpace_le n _ (realization_measurableSet_densityCap _d₀ _hd₀ B n)
  have hant : Antitone F := fun i j hij _ hj k hk => hj k (hk.trans hij)
  have hρ : 0 < sharedShiftCriticalTilt _d₀ := tilt_pos _d₀ _hd₀
  obtain ⟨L, hL, hB⟩ := realization_exists_exp_bound _d₀ _hd₀ B
  have hzero : (Q.map Prod.fst) (⋂ n, F n) = 0 := by
    rw [Measure.map_apply measurable_fst (MeasurableSet.iInter hF)]
    rw [measure_eq_zero_iff_ae_notMem]
    have hray : ∀ᵐ m ∂Q, criticalIsMarkedRay m := by
      dsimp only [Q]
      rw [criticalDaryMarkedTiltedFieldLaw_eq]
      exact ae_tiltedMarkedRay (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq 0
    have hcross : ∀ᵐ m ∂Q, ∃ n, L < criticalMarkedPosition 0 m n := by
      dsimp only [Q]
      rw [criticalDaryMarkedTiltedFieldLaw_eq]
      exact ae_tiltedMarkedFieldLaw_crossing (sharedShiftCriticalDaryLaw _d₀ _hd₀)
        (sharedShiftCriticalTilt _d₀) (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
        (criticalDary_tiltedWalkCrossing _d₀ _hd₀) hL
    filter_upwards [hray, hcross] with m hray hcross hm
    obtain ⟨n, hn⟩ := hcross
    have hcap : tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n m.1 ≤ ENNReal.ofReal B :=
      (Set.mem_iInter.mp hm n) n le_rfl
    have hv := realization_vertex_exp_le_tiltedDensity _d₀ _hd₀ (hray n)
    rw [length_criticalSpineAddress] at hv
    have hlt : B < Real.exp
        (sharedShiftCriticalTilt _d₀ * position 0 m.1 (criticalSpineAddress m.2 n)) :=
      hB.trans (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hn hρ))
    have hbad := hv.trans hcap
    exact (not_lt_of_ge hbad) ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt)
  simpa only [Function.comp_def, hzero] using
    (tendsto_measure_iInter_atTop (μ := Q.map Prod.fst)
      (fun n => (hF n).nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩)

private theorem realization_ae_tiltedDensity_zero (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀),
      Tendsto (fun n => (tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n ω).toReal) atTop
        (𝓝 0) := by
  let μ := fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)
  let d := tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0
  let w : ReproductionField → ℝ := fun ω => limUnder atTop (fun n => (d n ω).toReal)
  have hd (n : ℕ) : Measurable (d n) :=
    (measurable_tiltedGenerationDensity (sharedShiftCriticalTilt _d₀) 0 n).mono
      (criticalGenerationMeasurableSpace_le n) le_rfl
  have hw : Measurable w :=
    (StronglyMeasurable.limUnder fun n => (hd n).ennreal_toReal.stronglyMeasurable).measurable
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (d n ω).toReal) atTop (𝓝 (w ω)) := by
    filter_upwards [realization_ae_tiltedDensity_converges _d₀ _hd₀] with ω ⟨c, hc⟩
    change Tendsto (fun n => (d n ω).toReal) atTop (𝓝 c) at hc
    simpa only [w, hc.limUnder_eq] using hc
  have hzero (B : ℕ) :
      ∀ᵐ ω ∂μ, (∀ n, d n ω ≤ ENNReal.ofReal (B : ℝ)) →
        ENNReal.ofReal (w ω) = 0 := by
    let F := ⋂ n, realizationDensityCap _d₀ _hd₀ (B : ℝ) n
    have hF : MeasurableSet F := MeasurableSet.iInter fun n =>
      criticalGenerationMeasurableSpace_le n _ (realization_measurableSet_densityCap _d₀ _hd₀ _ n)
    have hle : (∫⁻ ω in F, ENNReal.ofReal (w ω) ∂μ) ≤ 0 := by
      calc
        _ = ∫⁻ ω in F, liminf (fun n => d n ω) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hlim] with ω hω
          have ht := ENNReal.tendsto_ofReal hω
          have hfun (n : ℕ) : ENNReal.ofReal (d n ω).toReal = d n ω :=
            ENNReal.ofReal_toReal (realization_tiltedDensity_ne_top _d₀ _hd₀ n ω)
          simpa only [Function.comp_def, hfun] using ht.liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ ω in F, d n ω ∂μ) atTop :=
          lintegral_liminf_le (fun n => hd n)
        _ ≤ liminf (fun n => ((criticalDaryMarkedTiltedFieldLaw _d₀ _hd₀ 0).map Prod.fst)
          (realizationDensityCap _d₀ _hd₀ (B : ℝ) n)) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_) ?_ ?_
          · rw [← realization_density_setLIntegral _d₀ _hd₀ n (realization_measurableSet_densityCap
            _d₀ _hd₀ _ n)]
            exact lintegral_mono_set (Set.iInter_subset _ n)
          · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
          · exact isCoboundedUnder_ge_of_le atTop (x := ⊤) fun _ => le_top
        _ = 0 := (realization_tendsto_tilted_cap_measure _d₀ _hd₀ B).liminf_eq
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
        (ENNReal.ofReal_toReal (realization_tiltedDensity_ne_top _d₀ _hd₀ n ω)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((hb ⟨n, rfl⟩).trans hB)
  have hnonneg : 0 ≤ w ω := ge_of_tendsto hω
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have heq : w ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (hz B hbound)) hnonneg
  simpa only [heq] using hω

/-- Every fixed spatial level is eventually above all vertices in a generation,
simultaneously for all real levels. -/
private theorem ae_eventually_generation_below (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀),
      ∀ a : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ generation (tree ω) n, position 0 ω u < a := by
  have hρ : 0 < sharedShiftCriticalTilt _d₀ := tilt_pos _d₀ _hd₀
  filter_upwards [realization_ae_tiltedDensity_zero _d₀ _hd₀] with ω hω
  intro a
  have hlt := hω.eventually_lt_const (Real.exp_pos (sharedShiftCriticalTilt _d₀ * a))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
  refine ⟨N, fun n hn u hu => ?_⟩
  obtain ⟨hp, hl⟩ := (mem_generation (tree ω) n u).mp hu
  have hv := ENNReal.toReal_mono (realization_tiltedDensity_ne_top _d₀ _hd₀ u.length ω)
    (realization_vertex_exp_le_tiltedDensity _d₀ _hd₀ hp)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, hl] at hv
  exact lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp (hv.trans_lt (hN n hn))) hρ.le

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
