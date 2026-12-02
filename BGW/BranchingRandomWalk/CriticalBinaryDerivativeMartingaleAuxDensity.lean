/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxBK
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Probability.Martingale.Convergence

/-!
# Generation densities for the critical binary derivative martingale

The finite-generation change of measure gives nonnegative martingales under the original
field law. This applies both to the additive weights and to the renewal weights with killing.
-/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private def criticalBinaryDerivativeGenerationFiltration :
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

private theorem criticalBinaryDerivative_density_setLIntegral
    {Q : Measure CriticalMarkedField} {d : ℕ → ReproductionField → ℝ≥0∞}
    (hd : ∀ n, Measurable[criticalGenerationMeasurableSpace n] (d n))
    (hQ : ∀ n, criticalMarkedGenerationMeasure Q n =
      (criticalOriginalGenerationMeasure n).withDensity (d n))
    (n : ℕ) {s : Set ReproductionField}
    (hs : MeasurableSet[criticalGenerationMeasurableSpace n] s) :
    (∫⁻ ω in s, d n ω ∂fieldLaw sharedShiftCriticalBinaryLaw) = (Q.map Prod.fst) s := by
  rw [← setLIntegral_trim (criticalGenerationMeasurableSpace_le n) (hd n) hs]
  change (∫⁻ ω in s, d n ω ∂criticalOriginalGenerationMeasure n) = (Q.map Prod.fst) s
  rw [← withDensity_apply _ hs, ← hQ n]
  exact trim_measurableSet_eq (criticalGenerationMeasurableSpace_le n) hs

private theorem criticalBinaryDerivative_density_lintegral
    {Q : Measure CriticalMarkedField} [IsProbabilityMeasure Q]
    {d : ℕ → ReproductionField → ℝ≥0∞}
    (hd : ∀ n, Measurable[criticalGenerationMeasurableSpace n] (d n))
    (hQ : ∀ n, criticalMarkedGenerationMeasure Q n =
      (criticalOriginalGenerationMeasure n).withDensity (d n))
    (n : ℕ) : (∫⁻ ω, d n ω ∂fieldLaw sharedShiftCriticalBinaryLaw) = 1 := by
  rw [← setLIntegral_univ, criticalBinaryDerivative_density_setLIntegral hd hQ n MeasurableSet.univ]
  simp [Measure.map_apply measurable_fst]

private theorem criticalBinaryDerivative_density_martingale
    {Q : Measure CriticalMarkedField} [IsProbabilityMeasure Q]
    {d : ℕ → ReproductionField → ℝ≥0∞}
    (hd : ∀ n, Measurable[criticalGenerationMeasurableSpace n] (d n))
    (hQ : ∀ n, criticalMarkedGenerationMeasure Q n =
      (criticalOriginalGenerationMeasure n).withDensity (d n)) :
    Martingale (fun n ω => (d n ω).toReal) criticalBinaryDerivativeGenerationFiltration
      (fieldLaw sharedShiftCriticalBinaryLaw) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  have hm (n : ℕ) : Measurable (d n) :=
    (hd n).mono (criticalGenerationMeasurableSpace_le n) le_rfl
  have hfinite (n : ℕ) : (∫⁻ ω, d n ω ∂μ) ≠ ⊤ := by
    rw [criticalBinaryDerivative_density_lintegral hd hQ n]
    exact ENNReal.one_ne_top
  have hset (n : ℕ) {s : Set ReproductionField}
      (hs : MeasurableSet[criticalGenerationMeasurableSpace n] s) :
      (∫ ω in s, (d n ω).toReal ∂μ) = ((Q.map Prod.fst) s).toReal := by
    rw [integral_toReal (hm n).aemeasurable
      (ae_restrict_of_ae (ae_lt_top (hm n) (hfinite n)))]
    exact congrArg ENNReal.toReal (criticalBinaryDerivative_density_setLIntegral hd hQ n hs)
  refine martingale_of_setIntegral_eq_succ (fun n => (hd n).ennreal_toReal.stronglyMeasurable)
    (fun n => integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hfinite n)) ?_
  intro i s hs
  rw [hset i hs, hset (i + 1) (criticalBinaryDerivativeGenerationFiltration.mono (Nat.le_succ i) _ hs)]

private theorem criticalBinaryDerivative_density_converges
    {Q : Measure CriticalMarkedField} [IsProbabilityMeasure Q]
    {d : ℕ → ReproductionField → ℝ≥0∞}
    (hd : ∀ n, Measurable[criticalGenerationMeasurableSpace n] (d n))
    (hQ : ∀ n, criticalMarkedGenerationMeasure Q n =
      (criticalOriginalGenerationMeasure n).withDensity (d n)) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∃ c, Tendsto (fun n => (d n ω).toReal) atTop (𝓝 c) := by
  have hsub := (criticalBinaryDerivative_density_martingale hd hQ).submartingale
  refine hsub.exists_ae_tendsto_of_bdd (R := 1) fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm (hsub.integrable n).1]
  calc
    (∫⁻ ω, ‖(d n ω).toReal‖ₑ ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
        ∫⁻ ω, d n ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
      apply lintegral_mono
      intro ω
      change ‖(d n ω).toReal‖ₑ ≤ d n ω
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    _ = 1 := criticalBinaryDerivative_density_lintegral hd hQ n

private theorem criticalBinaryDerivative_ae_tiltedDensity_converges :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∃ c, Tendsto (fun n => (criticalTiltedGenerationDensity 0 n ω).toReal) atTop (𝓝 c) := by
  let _ := criticalMarkedTiltedFieldLaw_probability 0
  exact criticalBinaryDerivative_density_converges (measurable_criticalTiltedGenerationDensity 0)
    (criticalMarkedTiltedFieldLaw_generation_withDensity 0)

private theorem criticalBinaryDerivative_tiltedDensity_eq_sum (n : ℕ) (ω : ReproductionField) :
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

private theorem criticalBinaryDerivative_tiltedDensity_ne_top (n : ℕ) (ω : ReproductionField) :
    criticalTiltedGenerationDensity 0 n ω ≠ ⊤ := by
  rw [criticalBinaryDerivative_tiltedDensity_eq_sum]
  exact ENNReal.ofReal_ne_top

private theorem criticalBinaryDerivative_vertex_exp_le_tiltedDensity {ω : ReproductionField} {u : Address}
    (hu : Present (tree ω) u) :
    ENNReal.ofReal (Real.exp (criticalBinaryTilt * position 0 ω u)) ≤
      criticalTiltedGenerationDensity 0 u.length ω := by
  unfold criticalTiltedGenerationDensity
  simpa [criticalTiltedVertexWeight, hu] using
    ENNReal.le_tsum u (f := fun v => criticalTiltedVertexWeight 0 u.length ω v)

private def criticalBinaryDerivativeDensityCap (B : ℝ) (n : ℕ) : Set ReproductionField :=
  {ω | ∀ k ≤ n, criticalTiltedGenerationDensity 0 k ω ≤ ENNReal.ofReal B}

private theorem criticalBinaryDerivative_measurableSet_densityCap (B : ℝ) (n : ℕ) :
    MeasurableSet[criticalGenerationMeasurableSpace n] (criticalBinaryDerivativeDensityCap B n) := by
  change MeasurableSet[criticalBinaryDerivativeGenerationFiltration n] (criticalBinaryDerivativeDensityCap B n)
  have heq : criticalBinaryDerivativeDensityCap B n = ⋂ k : ℕ, ⋂ _ : k ≤ n,
      {ω | criticalTiltedGenerationDensity 0 k ω ≤ ENNReal.ofReal B} := by
    ext ω
    simp [criticalBinaryDerivativeDensityCap]
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk : k ≤ n =>
    measurableSet_le
      ((measurable_criticalTiltedGenerationDensity 0 k).mono
        (criticalBinaryDerivativeGenerationFiltration.mono hk) le_rfl) measurable_const

private theorem criticalBinaryDerivative_exists_exp_bound (B : ℝ) :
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

private theorem criticalBinaryDerivative_tendsto_tilted_cap_measure (B : ℝ) :
    Tendsto (fun n => ((criticalMarkedTiltedFieldLaw 0).map Prod.fst)
      (criticalBinaryDerivativeDensityCap B n)) atTop (𝓝 0) := by
  let Q := criticalMarkedTiltedFieldLaw 0
  let _ := criticalMarkedTiltedFieldLaw_probability 0
  let F := criticalBinaryDerivativeDensityCap B
  have hF (n : ℕ) : MeasurableSet (F n) :=
    criticalGenerationMeasurableSpace_le n _ (criticalBinaryDerivative_measurableSet_densityCap B n)
  have hant : Antitone F := fun i j hij _ hj k hk => hj k (hk.trans hij)
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  obtain ⟨L, hL, hB⟩ := criticalBinaryDerivative_exists_exp_bound B
  have hzero : (Q.map Prod.fst) (⋂ n, F n) = 0 := by
    rw [Measure.map_apply measurable_fst (MeasurableSet.iInter hF)]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_criticalIsMarkedRay_tilted 0,
      ae_criticalMarkedTiltedFieldLaw_crossing hL] with m hray hcross hm
    obtain ⟨n, hn⟩ := hcross
    have hcap : criticalTiltedGenerationDensity 0 n m.1 ≤ ENNReal.ofReal B :=
      (Set.mem_iInter.mp hm n) n le_rfl
    have hv := criticalBinaryDerivative_vertex_exp_le_tiltedDensity (hray n)
    rw [length_criticalSpineAddress] at hv
    have hlt : B < Real.exp
        (criticalBinaryTilt * position 0 m.1 (criticalSpineAddress m.2 n)) :=
      hB.trans (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hn hρ))
    have hbad := hv.trans hcap
    exact (not_lt_of_ge hbad) ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt)
  simpa only [Function.comp_def, hzero] using
    (tendsto_measure_iInter_atTop (μ := Q.map Prod.fst)
      (fun n => (hF n).nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩)

private theorem criticalBinaryDerivative_ae_tiltedDensity_zero :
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
    filter_upwards [criticalBinaryDerivative_ae_tiltedDensity_converges] with ω ⟨c, hc⟩
    change Tendsto (fun n => (d n ω).toReal) atTop (𝓝 c) at hc
    simpa only [w, hc.limUnder_eq] using hc
  have hzero (B : ℕ) :
      ∀ᵐ ω ∂μ, (∀ n, d n ω ≤ ENNReal.ofReal (B : ℝ)) →
        ENNReal.ofReal (w ω) = 0 := by
    let F := ⋂ n, criticalBinaryDerivativeDensityCap (B : ℝ) n
    have hF : MeasurableSet F := MeasurableSet.iInter fun n =>
      criticalGenerationMeasurableSpace_le n _ (criticalBinaryDerivative_measurableSet_densityCap _ n)
    have hle : (∫⁻ ω in F, ENNReal.ofReal (w ω) ∂μ) ≤ 0 := by
      calc
        _ = ∫⁻ ω in F, liminf (fun n => d n ω) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hlim] with ω hω
          have ht := ENNReal.tendsto_ofReal hω
          have hfun (n : ℕ) : ENNReal.ofReal (d n ω).toReal = d n ω :=
            ENNReal.ofReal_toReal (criticalBinaryDerivative_tiltedDensity_ne_top n ω)
          simpa only [Function.comp_def, hfun] using ht.liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ ω in F, d n ω ∂μ) atTop :=
          lintegral_liminf_le (fun n => hd n)
        _ ≤ liminf (fun n => ((criticalMarkedTiltedFieldLaw 0).map Prod.fst)
          (criticalBinaryDerivativeDensityCap (B : ℝ) n)) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_) ?_ ?_
          · rw [← criticalBinaryDerivative_density_setLIntegral (measurable_criticalTiltedGenerationDensity 0)
              (criticalMarkedTiltedFieldLaw_generation_withDensity 0) n
              (criticalBinaryDerivative_measurableSet_densityCap _ n)]
            exact lintegral_mono_set (Set.iInter_subset _ n)
          · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
          · exact isCoboundedUnder_ge_of_le atTop (x := ⊤) fun _ => le_top
        _ = 0 := (criticalBinaryDerivative_tendsto_tilted_cap_measure B).liminf_eq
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
        (ENNReal.ofReal_toReal (criticalBinaryDerivative_tiltedDensity_ne_top n ω)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((hb ⟨n, rfl⟩).trans hB)
  have hnonneg : 0 ≤ w ω := ge_of_tendsto hω
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have heq : w ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (hz B hbound)) hnonneg
  simpa only [heq] using hω

/-- The renewal factor in the original spatial units. -/
private def criticalBinaryDerivativeBarrierRenewal (x : ℝ) : ℝ :=
  1 + (1 + sharedShiftCriticalRate 2) / 2 * x

private theorem criticalBinaryDerivative_positiveWalkWeight_eq {x : ℝ} (hx : 0 ≤ x) :
    criticalPositiveWalkWeight x = criticalBinaryDerivativeBarrierRenewal x := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have h := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac (2 : ℕ))
    criticalBinaryDerivative_offspringMean_gt hx
  have h' : stoppedRenewal criticalBinaryStepLaw x =
      ENNReal.ofReal (1 + (1 + sharedShiftCriticalRate 2) * x / 2) := by
    simpa only [criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw,
      criticalBinaryDerivative_offspringMean] using h
  unfold criticalPositiveWalkWeight
  rw [h', ENNReal.toReal_ofReal]
  · unfold criticalBinaryDerivativeBarrierRenewal
    ring
  · have hrate := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
    positivity

private def criticalBinaryDerivativeStrictUpperRatio (x z : ℝ) : ℝ≥0∞ :=
  if 0 < x - z then
    ENNReal.ofReal (criticalBinaryDerivativeBarrierRenewal (x - z) / criticalBinaryDerivativeBarrierRenewal x) else 0

private theorem criticalBinaryDerivative_measurable_strictUpperRatio (x : ℝ) :
    Measurable (criticalBinaryDerivativeStrictUpperRatio x) := by
  unfold criticalBinaryDerivativeStrictUpperRatio criticalBinaryDerivativeBarrierRenewal
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

/-- Reflection of the tilted step and exclusion of the zero-gap atom turn I1's walk
kernel normalization into the strict upper-barrier harmonicity identity. -/
private theorem criticalBinaryDerivative_strict_upper_renewal_ratio_integral {x : ℝ} (hx : 0 < x) :
    (∫⁻ z, criticalBinaryDerivativeStrictUpperRatio x z ∂criticalBinaryStepLaw) = 1 := by
  let ν := criticalBinaryStepLaw
  have hν : ν = volume.withDensity (fun z : ℝ => ENNReal.ofReal
      (sharedShiftCriticalRate 2 * 2 / (1 + sharedShiftCriticalRate 2) *
        Real.exp (-((1 + sharedShiftCriticalRate 2) / 2) * |z|))) :=
    criticalBinaryDerivative_stepDensity
  have hsym : ν.map Neg.neg = ν := by
    rw [hν]
    exact criticalBinaryDerivative_doubleExp_map_neg _ _
  let _ : NullSingletonClass ν := by rw [hν]; infer_instance
  change (∫⁻ z, criticalBinaryDerivativeStrictUpperRatio x z ∂ν) = 1
  rw [← hsym, lintegral_map (criticalBinaryDerivative_measurable_strictUpperRatio x) measurable_neg]
  have hnorm : criticalPositiveWalkKernel x Set.univ = 1 :=
    (criticalPositiveWalkKernel_probability hx.le).measure_univ
  rw [criticalPositiveWalkKernel, ite_eq_left hx.le, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hnorm
  refine (lintegral_congr_ae ?_).trans hnorm
  filter_upwards [ν.ae_ne (-x)] with z hz
  have hne : x + z ≠ 0 := by
    intro h
    apply hz
    linarith
  change criticalBinaryDerivativeStrictUpperRatio x (-z) = ENNReal.ofReal
    (if 0 ≤ x + z then criticalPositiveWalkWeight (x + z) / criticalPositiveWalkWeight x else 0)
  simp only [criticalBinaryDerivativeStrictUpperRatio, sub_neg_eq_add]
  by_cases hp : 0 < x + z
  · simp [hp, hp.le, criticalBinaryDerivative_positiveWalkWeight_eq hx.le,
      criticalBinaryDerivative_positiveWalkWeight_eq hp.le]
  · have hneg : ¬0 ≤ x + z := fun hn => hp (lt_of_le_of_ne hn hne.symm)
    simp [hp, hneg]

/-- At a strictly surviving parent, the mean of the sum of the children's weights relative
to the parent weight is one under the original joint reproduction law. -/
private theorem criticalBinaryDerivative_strict_upper_litter_mean {x : ℝ} (hx : 0 < x) :
    (∫⁻ r, ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * r.2 i)) *
        criticalBinaryDerivativeStrictUpperRatio x (r.2 i) ∂sharedShiftCriticalBinaryLaw) = 1 := by
  have h := lintegral_tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)
    (criticalBinaryDerivative_measurable_strictUpperRatio x)
  rw [criticalBinaryDerivative_tiltIntensity, inv_one, one_mul] at h
  exact h.symm.trans (criticalBinaryDerivative_strict_upper_renewal_ratio_integral hx)

/-- The unkilled additive sums vanish and the present positions are bounded above almost
surely, as in [BigginsKyprianou2004], Lemma 11.1. This proof uses the tilted generation density
and almost-sure crossing under the tilted spine law. -/
private theorem CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u)) atTop (𝓝 0) ∧
      ∃ a : ℕ, ∀ u, Present (tree ω) u → position 0 ω u ≤ a := by
  classical
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  filter_upwards [criticalBinaryDerivative_ae_tiltedDensity_zero] with ω hω
  constructor
  · simp_rw [criticalBinaryDerivative_tiltedDensity_eq_sum,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)] at hω
    exact hω
  · obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hω).bddAbove
    obtain ⟨L, _, hL⟩ := criticalBinaryDerivative_exists_exp_bound B
    obtain ⟨a, ha⟩ := exists_nat_ge L
    refine ⟨a, fun u hu => ?_⟩
    have hv := ENNReal.toReal_mono (criticalBinaryDerivative_tiltedDensity_ne_top u.length ω)
      (criticalBinaryDerivative_vertex_exp_le_tiltedDensity hu)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hv
    have hlt := (hv.trans (hB ⟨u.length, rfl⟩)).trans_lt hL
    have hpos := (lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp hlt) hρ.le).le
    exact hpos.trans ha

private def criticalBinaryDerivativeObservedField (n : ℕ) (ω : ReproductionField) : ReproductionField :=
  fun u => (criticalGenerationRestriction n ω u).elim id (fun _ => (0, fun _ => 0))

private theorem criticalBinaryDerivative_measurable_observedField (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n] (criticalBinaryDerivativeObservedField n) := by
  have hm : Measurable (fun obs : Address → CriticalObservedReproduction =>
      (fun u => (obs u).elim id (fun _ => (0, fun _ => 0)) : ReproductionField)) :=
    Measurable.of_eval fun u =>
      (Measurable.sumElim measurable_id measurable_const).comp (measurable_pi_apply u)
  exact hm.comp (comap_measurable _)

private theorem criticalBinaryDerivative_observedField_root (n : ℕ) (ω : ReproductionField) :
    criticalBinaryDerivativeObservedField (n + 1) ω [] = restrictActive (ω []) := by
  simp [criticalBinaryDerivativeObservedField, criticalGenerationRestriction]

private theorem criticalBinaryDerivative_observedField_subfield (n j : ℕ) (ω : ReproductionField)
    (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    subfield (criticalBinaryDerivativeObservedField (n + 1) ω) j =
      criticalBinaryDerivativeObservedField n (subfield ω j) := by
  funext u
  have hp : Present (tree ω) (j :: u) ↔ Present (tree (subfield ω j)) u := by
    rw [present_cons, child_tree_eq ω hj]
    simp [hj, degree_tree]
  have hguard : (Present (tree ω) (j :: u) ∧ (j :: u).length < n + 1) ↔
      (Present (tree (subfield ω j)) u ∧ u.length < n) :=
    and_congr hp (by simp)
  simp only [criticalBinaryDerivativeObservedField, subfield, criticalGenerationRestriction]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (hguard.mp h₁)).elim
  · exact (h₁ (hguard.mpr h₂)).elim
  · rfl

private theorem criticalBinaryDerivative_observedField_present (n : ℕ) (ω : ReproductionField)
    (u : Address) (hu : u.length ≤ n) :
    Present (tree (criticalBinaryDerivativeObservedField n ω)) u ↔ Present (tree ω) u := by
  induction u generalizing n ω with
  | nil => simp
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          have hroot : (criticalBinaryDerivativeObservedField (n + 1) ω []).1 = (ω []).1 := by
            rw [criticalBinaryDerivative_observedField_root, restrictActive_count]
          by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
          · have hj' : 1 ≤ j ∧ j ≤ (criticalBinaryDerivativeObservedField (n + 1) ω []).1 := by
              rwa [hroot]
            rw [present_cons, present_cons, child_tree_eq _ hj', child_tree_eq _ hj,
              criticalBinaryDerivative_observedField_subfield n j ω hj, ih n _ (by simpa using hu)]
            simp [degree_tree, hroot]
          · simp only [present_cons, degree_tree, hroot]
            tauto

private theorem criticalBinaryDerivative_observedField_position (n : ℕ) (ω : ReproductionField)
    (u : Address) (hu : u.length ≤ n) (hp : Present (tree ω) u) (x : ℝ) :
    position x (criticalBinaryDerivativeObservedField n ω) u = position x ω u := by
  induction u generalizing x n ω with
  | nil => rfl
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          rw [present_cons, degree_tree] at hp
          have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨hp.1, hp.2.1⟩
          rw [child_tree_eq _ hj] at hp
          have hd : (criticalBinaryDerivativeObservedField (n + 1) ω []).2 (j - 1) = (ω []).2 (j - 1) := by
            rw [criticalBinaryDerivative_observedField_root, restrictActive_displacement, ite_eq_left (by omega)]
          rw [position_cons, position_cons, hd, criticalBinaryDerivative_observedField_subfield n j ω hj,
            ih n _ (by simpa using hu) hp.2.2]

private def criticalBinaryDerivativeUpperVertex (a : ℝ) (n : ℕ) (ω : ReproductionField)
    (u : Address) : ℝ≥0∞ :=
  criticalTiltedVertexWeight 0 n ω u *
    (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
      ENNReal.ofReal (criticalBinaryDerivativeBarrierRenewal (a - position 0 ω u) / criticalBinaryDerivativeBarrierRenewal a)
    else 0)

private def criticalBinaryDerivativeUpperDensity (a : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, criticalBinaryDerivativeUpperVertex a n ω u

private theorem criticalBinaryDerivative_measurableSet_below (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      ∀ k ≤ u.length, position 0 p.2 (u.take k) < p.1} := by
  rw [show {p : ℝ × ReproductionField | ∀ k ≤ u.length, position 0 p.2 (u.take k) < p.1} =
    ⋂ k : ℕ, ⋂ _ : k ≤ u.length, {p | position 0 p.2 (u.take k) < p.1} by
      ext p
      simp]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_position 0 (u.take k)).comp measurable_snd) measurable_fst

private theorem criticalBinaryDerivative_measurable_upperVertex (a : ℝ) (n : ℕ) (u : Address) :
    Measurable[criticalGenerationMeasurableSpace n] (fun ω => criticalBinaryDerivativeUpperVertex a n ω u) := by
  by_cases hlen : u.length = n
  · have hfun : (fun ω => criticalBinaryDerivativeUpperVertex a n ω u) =
        (fun ω => criticalBinaryDerivativeUpperVertex a n ω u) ∘ criticalBinaryDerivativeObservedField n := by
      funext ω
      have hp := criticalBinaryDerivative_observedField_present n ω u hlen.le
      by_cases hu : Present (tree ω) u
      · have hpos (k : ℕ) : position 0 (criticalBinaryDerivativeObservedField n ω) (u.take k) =
            position 0 ω (u.take k) :=
          criticalBinaryDerivative_observedField_position n ω _ (by simp [List.length_take, hlen])
            (criticalBinaryDerivative_present_take hu k) 0
        have hu' := criticalBinaryDerivative_observedField_position n ω u hlen.le hu 0
        simp [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, hlen,
          hp.mpr hu, hu, hpos, hu']
      · simp [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, hlen, hp, hu]
    rw [hfun]
    refine Measurable.comp ?_ (criticalBinaryDerivative_measurable_observedField n)
    unfold criticalBinaryDerivativeUpperVertex criticalTiltedVertexWeight
    have hposition := measurable_position 0 u
    refine (Measurable.ite ?_ ?_ measurable_const).mul
      (Measurable.ite ?_ ?_ measurable_const)
    · rw [show {ω : ReproductionField | u.length = n ∧ Present (tree ω) u} =
          tree ⁻¹' {T | Present T u} by ext ω; simp [hlen]]
      exact (measurableSet_present u).preimage measurable_tree
    · exact (Real.measurable_exp.comp
        (measurable_const.mul (hposition.sub measurable_const))).ennreal_ofReal
    · exact (criticalBinaryDerivative_measurableSet_below u).preimage (measurable_const.prodMk measurable_id)
    · unfold criticalBinaryDerivativeBarrierRenewal
      exact ((measurable_const.add
        (measurable_const.mul (measurable_const.sub hposition))).div_const _).ennreal_ofReal
  · convert (measurable_const : Measurable[criticalGenerationMeasurableSpace n]
      (fun _ : ReproductionField => (0 : ℝ≥0∞))) using 1
    funext ω
    simp [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, hlen]

private theorem criticalBinaryDerivative_measurable_upperDensity (a : ℝ) (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n] (criticalBinaryDerivativeUpperDensity a n) := by
  let _ : MeasurableSpace ReproductionField := criticalGenerationMeasurableSpace n
  exact Measurable.tsum (criticalBinaryDerivative_measurable_upperVertex a n)

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem criticalBinaryDerivative_measurable_spineAddress (n : ℕ) :
    Measurable (fun s => criticalSpineAddress s n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      exact happ.comp (ih.prodMk (measurable_pi_apply n))

private theorem criticalBinaryDerivative_upperDensity_law {a : ℝ} (ha : 0 < a) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      ∀ n, criticalMarkedGenerationMeasure Q n =
        (criticalOriginalGenerationMeasure n).withDensity (criticalBinaryDerivativeUpperDensity a n) := by
  obtain ⟨Q, hprob, hsel⟩ := exists_criticalStrictUpperMarkedFieldLaw a ha
  refine ⟨Q, hprob, fun n => ?_⟩
  refine @Measure.ext _ (criticalGenerationMeasurableSpace n) _ _ ?_
  intro A hA
  have hAm := criticalGenerationMeasurableSpace_le n _ hA
  change (Q.map Prod.fst).trim (criticalGenerationMeasurableSpace_le n) A =
    (criticalOriginalGenerationMeasure n).withDensity (criticalBinaryDerivativeUpperDensity a n) A
  rw [trim_measurableSet_eq (criticalGenerationMeasurableSpace_le n) hA,
    Measure.map_apply measurable_fst hAm, withDensity_apply _ hA,
    criticalOriginalGenerationMeasure, setLIntegral_trim (criticalGenerationMeasurableSpace_le n)
      (criticalBinaryDerivative_measurable_upperDensity a n) hA]
  let F (u : Address) : Set CriticalMarkedField :=
    {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u}
  have hF (u : Address) : MeasurableSet (F u) :=
    (hAm.preimage measurable_fst).inter
      ((measurableSet_singleton u).preimage
        ((criticalBinaryDerivative_measurable_spineAddress n).comp measurable_snd))
  have hd : Pairwise (Disjoint on F) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun m hm hn => huv (hm.2.symm.trans hn.2)
  rw [show Prod.fst ⁻¹' A = ⋃ u, F u by ext m; simp [F, Set.mem_iUnion],
    measure_iUnion hd hF]
  unfold criticalBinaryDerivativeUpperDensity
  rw [lintegral_tsum]
  · exact tsum_congr fun u => hsel n u A hA
  · intro u
    exact ((criticalBinaryDerivative_measurable_upperVertex a n u).mono
      (criticalGenerationMeasurableSpace_le n) le_rfl).aemeasurable

private theorem criticalBinaryDerivative_barrierRenewal_pos {a : ℝ} (ha : 0 ≤ a) :
    0 < criticalBinaryDerivativeBarrierRenewal a := by
  have hrate := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  unfold criticalBinaryDerivativeBarrierRenewal
  positivity

private theorem criticalBinaryDerivative_upperDensity_eq {a : ℝ} (ha : 0 < a) (n : ℕ) (ω : ReproductionField) :
    criticalBinaryDerivativeUpperDensity a n ω =
      ENNReal.ofReal (criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
        ((1 + sharedShiftCriticalRate 2) / 2) a n ω / criticalBinaryDerivativeBarrierRenewal a) := by
  classical
  unfold criticalBinaryDerivativeUpperDensity criticalBinaryDerivativeUpperTruncated
  rw [tsum_eq_sum (s := generation (tree ω) n), Finset.sum_div,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hp, hl⟩ := (mem_generation (tree ω) n u).mp hu
    simp only [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, hp, hl, and_self, ite_true, sub_zero]
    split
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold criticalBinaryDerivativeBarrierRenewal
      ring
    · simp
  · intro u _
    split
    · rename_i h
      have hgap : 0 < a - position 0 ω u := by
        simpa using sub_pos.mpr (h u.length le_rfl)
      exact div_nonneg (mul_nonneg (criticalBinaryDerivative_barrierRenewal_pos hgap.le).le
        (Real.exp_pos _).le) (criticalBinaryDerivative_barrierRenewal_pos ha.le).le
    · simp
  · intro u hu
    have h : ¬ (u.length = n ∧ Present (tree ω) u) := fun hh =>
      hu ((mem_generation (tree ω) n u).mpr ⟨hh.2, hh.1⟩)
    simp [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, h]

private theorem criticalBinaryDerivative_upperTruncated_nonneg (a : ℝ) (n : ℕ) (ω : ReproductionField) :
    0 ≤ criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
      ((1 + sharedShiftCriticalRate 2) / 2) a n ω := by
  apply Finset.sum_nonneg
  intro u _
  split
  · rename_i h
    have hgap : 0 < a - position 0 ω u := by
      simpa using sub_pos.mpr (h u.length le_rfl)
    exact mul_nonneg (criticalBinaryDerivative_barrierRenewal_pos hgap.le).le (Real.exp_pos _).le
  · rfl

private theorem criticalBinaryDerivative_ae_upperTruncated_converges {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∃ l, Tendsto (fun n => criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
        ((1 + sharedShiftCriticalRate 2) / 2) a n ω) atTop (𝓝 l) := by
  obtain ⟨Q, hQ, hden⟩ := criticalBinaryDerivative_upperDensity_law ha
  let _ := hQ
  have hpos := criticalBinaryDerivative_barrierRenewal_pos ha.le
  filter_upwards [criticalBinaryDerivative_density_converges (criticalBinaryDerivative_measurable_upperDensity a) hden]
    with ω ⟨l, hl⟩
  refine ⟨l * criticalBinaryDerivativeBarrierRenewal a, ?_⟩
  have ht := hl.mul_const (criticalBinaryDerivativeBarrierRenewal a)
  simpa only [criticalBinaryDerivative_upperDensity_eq ha, ENNReal.toReal_ofReal
    (div_nonneg (criticalBinaryDerivative_upperTruncated_nonneg a _ _) hpos.le),
    div_mul_cancel₀ _ hpos.ne'] using ht

end BGW.BranchingRandomWalk
