/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLT
public import BGW.StableTrees.StableProcessBrownian

import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity

/-!
# Private path transport for critical drift

Spatial scaling, restriction, with-density maps, and Gaussian density identities on path spaces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.ContinuumTrees.BrownianD

private noncomputable def scalePath {T : ℝ} (c : ℝ) (f : D T ℝ) : D T ℝ :=
  ⟨fun t => c * f t, (isCadlag f).continuous_comp (continuous_const_mul c)⟩

private theorem scalePath_apply {T : ℝ} (c : ℝ) (f : D T ℝ) (t : Set.Icc (0 : ℝ) T) :
    scalePath c f t = c * f t := rfl

private theorem measurable_scalePath {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    Measurable (scalePath (T := T) c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (scalePath c) (inferInstance : MeasurableSpace (D T ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := T) (E := ℝ) (S := Set.univ)
      dense_univ hT (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact ((measurable_eval t).const_mul c).comap_le

private theorem scalePath_scalePath {T : ℝ} (c d : ℝ) (f : D T ℝ) :
    scalePath c (scalePath d f) = scalePath (c * d) f := by
  ext t
  simp [scalePath_apply, mul_assoc]

private theorem scalePath_one {T : ℝ} (f : D T ℝ) : scalePath 1 f = f := by
  ext t
  simp [scalePath_apply]

private noncomputable def driftPathOn {T : ℝ} (c : ℝ) (f : D T ℝ) : D T ℝ :=
  ⟨fun t => f t - c * (t : ℝ), (isCadlag f).sub
    (isCadlag (ofContinuous ⟨fun t : Set.Icc (0 : ℝ) T => c * (t : ℝ), by fun_prop⟩))⟩

private theorem driftPathOn_apply {T : ℝ} (c : ℝ) (f : D T ℝ) (t : Set.Icc (0 : ℝ) T) :
    driftPathOn c f t = f t - c * (t : ℝ) := rfl

private theorem measurable_driftPathOn {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    Measurable (driftPathOn (T := T) c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (driftPathOn c) (inferInstance : MeasurableSpace (D T ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := T) (E := ℝ) (S := Set.univ)
      dense_univ hT (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (((measurable_eval t).sub measurable_const)).comap_le

private theorem scalePath_driftPathOn {T : ℝ} (c d : ℝ) (f : D T ℝ) :
    scalePath c (driftPathOn d f) = driftPathOn (c * d) (scalePath c f) := by
  ext t
  simp [scalePath_apply, driftPathOn_apply, mul_sub, mul_assoc]

private theorem driftPathOn_unit {c : ℝ} (f : D 1 ℝ) : driftPathOn c f = driftPath c f := by
  ext t
  rfl

private theorem restrict_scalePath {T A : ℝ} (hAT : A ≤ T) (c : ℝ) (f : D T ℝ) :
    restrict hAT (scalePath c f) = scalePath c (restrict hAT f) := by
  ext t
  rfl

private theorem restrict_driftPathOn {T A : ℝ} (hAT : A ≤ T) (c : ℝ) (f : D T ℝ) :
    restrict hAT (driftPathOn c f) = driftPathOn c (restrict hAT f) := by
  ext t
  rfl

private theorem endValue_scalePath (c : ℝ) (a : ℝ≥0) (x : D (a : ℝ) ℝ) :
    endValue a (scalePath c x) = c * endValue a x := rfl

private theorem withDensity_map_eq_private {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) {g : α → β} (hg : Measurable g)
    (f : β → ℝ≥0∞) (hf : Measurable f) :
    (μ.map g).withDensity f = (μ.withDensity (fun x => f (g x))).map g := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hg hs),
    setLIntegral_map hs hf hg]

private theorem gaussianPrefixDensity_scalePath {c : ℝ} (hc : 0 < c) (σ lam : ℝ)
    (a : ℝ≥0) (x : D (a : ℝ) ℝ) :
    gaussianPrefixDensity (c * σ) (c * lam) a (scalePath c x) =
      gaussianPrefixDensity σ lam a x := by
  simp only [gaussianPrefixDensity, endValue_scalePath]
  rw [show (c * σ) ^ 2 * (1 - (a : ℝ)) = c ^ 2 * (σ ^ 2 * (1 - (a : ℝ))) by ring,
    show c * lam * (1 - (a : ℝ)) - c * endValue a x =
      c * (lam * (1 - (a : ℝ)) - endValue a x) by ring,
    show (c * σ) ^ 2 = c ^ 2 * σ ^ 2 by ring, show c * lam = c * lam by rfl,
    normalDensity_mul_sq hc _ _, normalDensity_mul_sq hc _ _, div_div_div_cancel_right₀ hc.ne']

private theorem measurable_scaledBrownianPathCD (c : ℝ≥0) (T : ℝ) :
    Measurable (fun ω => (c : ℝ) • brownianPath T ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hτ : Measurable (fun ω : ℝ≥0 → ℝ =>
      brownian ⟨(t : ℝ), t.property.1⟩ ω - brownian 0 ω) := by fun_prop
  change Measurable (fun ω => (c : ℝ) * brownianPath T ω t)
  simpa [brownianPath] using hτ.const_mul (c : ℝ)

private theorem measurable_scaledBridgePathCD (c : ℝ≥0) :
    Measurable (fun g : C(unitInterval, ℝ) => (c : ℝ) • g) := by
  fun_prop

private theorem scalePath_wienerD {T : ℝ} (hT : 0 ≤ T) (c : ℝ≥0) :
    (wienerD 1 T).map (scalePath (c : ℝ)) = wienerD c T := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_wienerD, coe_wienerD]
  change Measure.map (scalePath (c : ℝ)) (Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath T ω) gaussianLimit)) =
    Measure.map ofContinuous
      (Measure.map (fun ω => (c : ℝ) • brownianPath T ω) gaussianLimit)
  rw [Measure.map_map (g := scalePath (c : ℝ)) (f := ofContinuous)
      (measurable_scalePath hT (c : ℝ)) BGW.Skorokhod.measurable_ofContinuous,
    Measure.map_map (g := scalePath (c : ℝ) ∘ ofContinuous)
      (f := fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath T ω)
      ((measurable_scalePath hT (c : ℝ)).comp BGW.Skorokhod.measurable_ofContinuous)
      (measurable_scaledBrownianPathCD 1 T),
    Measure.map_map (g := ofContinuous)
      (f := fun ω => (c : ℝ) • brownianPath T ω)
      BGW.Skorokhod.measurable_ofContinuous (measurable_scaledBrownianPathCD c T)]
  congr 1
  funext ω
  ext t
  simp only [Function.comp_apply, scalePath_apply, NNReal.coe_one, one_smul]
  change (c : ℝ) * brownianPath T ω t = (c : ℝ) • (brownianPath T ω t)
  rfl

private theorem scalePath_bridgeD (c : ℝ≥0) :
    (bridgeD 1).map (scalePath (c : ℝ)) = bridgeD c := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (scalePath (c : ℝ)) (Measure.map (fun g : C(unitInterval, ℝ) =>
      ofContinuous (T := 1) (((1 : ℝ≥0) : ℝ) • g)) BGW.ContinuumTrees.BrownianBridge.law) =
    Measure.map (fun g : C(unitInterval, ℝ) =>
      ofContinuous (T := 1) ((c : ℝ) • g)) BGW.ContinuumTrees.BrownianBridge.law
  rw [Measure.map_map (g := scalePath (c : ℝ))
    (f := fun g : C(unitInterval, ℝ) =>
      ofContinuous (((1 : ℝ≥0) : ℝ) • g)) (measurable_scalePath zero_le_one (c : ℝ))
      (BGW.Skorokhod.measurable_ofContinuous.comp (measurable_scaledBridgePathCD 1))]
  congr 1
  funext g
  ext t
  simp only [Function.comp_apply, scalePath_apply, NNReal.coe_one, one_smul]
  change (c : ℝ) * g t = (c : ℝ) • (g t)
  rfl

private theorem map_scalePath_roundtrip {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : c ≠ 0)
    (μ : Measure (D T ℝ)) :
    (μ.map (scalePath c⁻¹)).map (scalePath c) = μ := by
  rw [Measure.map_map (measurable_scalePath hT c) (measurable_scalePath hT c⁻¹)]
  have hfun : scalePath c ∘ scalePath c⁻¹ = (id : D T ℝ → D T ℝ) := by
    funext f
    rw [Function.comp_apply, scalePath_scalePath, mul_inv_cancel₀ hc]
    exact scalePath_one f
  rw [hfun, Measure.map_id]

private theorem map_scalePath_inverse_roundtrip {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : c ≠ 0)
    (μ : Measure (D T ℝ)) :
    (μ.map (scalePath c)).map (scalePath c⁻¹) = μ := by
  rw [Measure.map_map (measurable_scalePath hT c⁻¹) (measurable_scalePath hT c)]
  have hfun : scalePath c⁻¹ ∘ scalePath c = (id : D T ℝ → D T ℝ) := by
    funext f
    rw [Function.comp_apply, scalePath_scalePath, inv_mul_cancel₀ hc]
    exact scalePath_one f
  rw [hfun, Measure.map_id]

private theorem map_scalePath_injective {T : ℝ} (hT : 0 ≤ T) {c : ℝ} (hc : c ≠ 0)
    {μ ν : Measure (D T ℝ)}
    (h : μ.map (scalePath c⁻¹) = ν.map (scalePath c⁻¹)) : μ = ν := by
  calc
    μ = (μ.map (scalePath c⁻¹)).map (scalePath c) := (map_scalePath_roundtrip hT hc μ).symm
    _ = (ν.map (scalePath c⁻¹)).map (scalePath c) := congrArg (Measure.map (scalePath c)) h
    _ = ν := map_scalePath_roundtrip hT hc ν

private theorem map_prefixLaw_scalePath {c : ℝ} (a : ℝ≥0) (ha : a ≤ 1)
    (P : ProbabilityMeasure (D 1 ℝ)) :
    ((prefixLaw P a ha : ProbabilityMeasure (D (a : ℝ) ℝ)) :
        Measure (D (a : ℝ) ℝ)).map (scalePath c) =
      ((prefixLaw (P.map (scalePath c)) a ha : ProbabilityMeasure (D (a : ℝ) ℝ)) :
        Measure (D (a : ℝ) ℝ)) := by
  have hle : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  simp only [prefixLaw, ProbabilityMeasure.toMeasure_map]
  calc
    Measure.map (scalePath c) (Measure.map (BGW.Skorokhod.restrict hle) (P : Measure (D 1 ℝ))) =
        Measure.map (scalePath c ∘ BGW.Skorokhod.restrict hle) (P : Measure (D 1 ℝ)) :=
      Measure.map_map (measurable_scalePath a.coe_nonneg c)
        (BGW.Skorokhod.measurable_restrict hle)
    _ = Measure.map (BGW.Skorokhod.restrict hle ∘ scalePath c) (P : Measure (D 1 ℝ)) := by
      congr 1
    _ = Measure.map (BGW.Skorokhod.restrict hle)
        (Measure.map (scalePath c) (P : Measure (D 1 ℝ))) :=
      (Measure.map_map (BGW.Skorokhod.measurable_restrict hle)
        (measurable_scalePath zero_le_one c)).symm

private theorem scalePath_wienerD_inv {T : ℝ} (hT : 0 ≤ T) {c : ℝ≥0} (hc : c ≠ 0) :
    (wienerD c T).map (scalePath (c : ℝ)⁻¹) = wienerD 1 T := by
  calc
    (wienerD c T).map (scalePath (c : ℝ)⁻¹) =
        ((wienerD 1 T).map (scalePath (c : ℝ))).map (scalePath (c : ℝ)⁻¹) :=
      congrArg (fun Q : ProbabilityMeasure (D T ℝ) => Q.map (scalePath (c : ℝ)⁻¹))
        (scalePath_wienerD hT c).symm
    _ = wienerD 1 T := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      exact map_scalePath_inverse_roundtrip hT (NNReal.coe_ne_zero.mpr hc) _

private theorem scalePath_bridgeD_inv {c : ℝ≥0} (hc : c ≠ 0) :
    (bridgeD c).map (scalePath (c : ℝ)⁻¹) = bridgeD 1 := by
  calc
    (bridgeD c).map (scalePath (c : ℝ)⁻¹) =
        ((bridgeD 1).map (scalePath (c : ℝ))).map (scalePath (c : ℝ)⁻¹) :=
      congrArg (fun Q : ProbabilityMeasure (D 1 ℝ) => Q.map (scalePath (c : ℝ)⁻¹))
        (scalePath_bridgeD c).symm
    _ = bridgeD 1 := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      exact map_scalePath_inverse_roundtrip zero_le_one (NNReal.coe_ne_zero.mpr hc) _

private theorem scalePath_driftPath {c d : ℝ} (f : D 1 ℝ) :
    scalePath c (driftPath d f) = driftPathOn (c * d) (scalePath c f) := by
  rw [← driftPathOn_unit, scalePath_driftPathOn]

private theorem driftPathOn_eq_driftPath {c : ℝ} (f : D 1 ℝ) :
    driftPathOn c f = driftPath c f := driftPathOn_unit f

private theorem prefixLaw_bridgeD_sqrt_two_eq_withDensity_drift (lam : ℝ)
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ((prefixLaw (bridgeD (NNReal.sqrt 2)) a ha.2.le :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) =
      ((prefixLaw ((wienerD (NNReal.sqrt 2) 1).map (driftPath lam)) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).withDensity
        (fun x => ENNReal.ofReal (gaussianPrefixDensity (Real.sqrt 2) lam a x)) := by
  let s : ℝ := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hsNN : NNReal.sqrt 2 ≠ 0 := by positivity
  have hcancel : s * (lam / s) = lam := by field_simp
  have hpath (x : D (a : ℝ) ℝ) : scalePath s (scalePath s⁻¹ x) = x := by
    rw [scalePath_scalePath, mul_inv_cancel₀ hs.ne', scalePath_one]
  have hdens (x : D (a : ℝ) ℝ) :
      gaussianPrefixDensity 1 (lam / s) a (scalePath s⁻¹ x) =
        gaussianPrefixDensity s lam a x := by
    have h := gaussianPrefixDensity_scalePath hs 1 (lam / s) a (scalePath s⁻¹ x)
    rw [mul_one, hcancel, hpath] at h
    exact h.symm
  have hsqrt : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) = Real.sqrt (2 : ℝ) := by
    rw [Real.coe_sqrt]
    norm_num
  have hwi : Measure.map (scalePath (Real.sqrt 2)⁻¹)
      (wienerD (NNReal.sqrt 2) 1 : Measure (D 1 ℝ)) =
      (wienerD 1 1 : Measure (D 1 ℝ)) := by
    rw [← hsqrt]
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure
      (scalePath_wienerD_inv zero_le_one hsNN)
  have hbr : (bridgeD (NNReal.sqrt 2)).map (scalePath (Real.sqrt 2)⁻¹) =
      bridgeD 1 := by rw [← hsqrt]; exact scalePath_bridgeD_inv hsNN
  have hdrift : ((wienerD (NNReal.sqrt 2) 1).map (driftPath lam)).map (scalePath s⁻¹) =
      (wienerD 1 1).map (driftPath (lam / s)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_scalePath zero_le_one s⁻¹) (measurable_driftPath lam)]
    have hfun : scalePath s⁻¹ ∘ driftPath lam =
        driftPath (lam / s) ∘ scalePath s⁻¹ := by
      funext f
      rw [Function.comp_apply, scalePath_driftPath, driftPathOn_eq_driftPath,
        Function.comp_apply]
      congr 1
      field_simp
    rw [hfun, ← Measure.map_map (measurable_driftPath (lam / s))
      (measurable_scalePath zero_le_one s⁻¹)]
    simpa only [s] using congrArg (Measure.map (driftPath (lam / s))) hwi
  apply map_scalePath_injective a.coe_nonneg (μ := (_ : Measure (D (a : ℝ) ℝ))) hs.ne'
  simp only [s]
  rw [map_prefixLaw_scalePath, hbr]
  rw [← show (fun x => ENNReal.ofReal
      (gaussianPrefixDensity 1 (lam / s) a (scalePath s⁻¹ x))) =
      (fun x => ENNReal.ofReal (gaussianPrefixDensity (Real.sqrt 2) lam a x)) by
    funext x
    rw [hdens x]]
  rw [← withDensity_map_eq_private
    (((prefixLaw ((wienerD (NNReal.sqrt 2) 1).map (driftPath lam)) a ha.2.le :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)))
    (measurable_scalePath a.coe_nonneg s⁻¹)
    (fun x => ENNReal.ofReal (gaussianPrefixDensity 1 (lam / s) a x))
    ((measurable_gaussianPrefixDensity 1 (lam / s) a).ennreal_ofReal)]
  rw [map_prefixLaw_scalePath, hdrift]
  exact prefixLaw_bridgeD_eq_withDensity_drift (lam / s) ha

end BGW.Probability.BridgeConvergence
