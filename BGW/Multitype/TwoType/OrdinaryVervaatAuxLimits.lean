/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.JointBridgeLimit
import BGW.Skorokhod.VervaatContinuity
import BGW.Skorokhod.VervaatComparison
import BGW.StableTrees.BrownianExcursion
import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-! Private continuity and weak convergence helpers for ordinary Vervaat transfer. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace BGW.Multitype.TwoType

open BGW.Skorokhod BGW.ContinuumTrees.BrownianD BGW.Probability.BridgeConvergence

private def ordinaryVervaatTranslateDown (t : Icc (0 : ℝ) 2) (h : 1 ≤ (t : ℝ)) : Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) - 1, sub_nonneg.mpr h, by linarith [t.2.2]⟩

private def ordinaryVervaatTranslateUp (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 2 :=
  ⟨(t : ℝ) + 1, by linarith [t.2.1], by linarith [t.2.2]⟩

private theorem ordinaryVervaatTranslateUp_ge (t : Icc (0 : ℝ) 1) :
    1 ≤ (ordinaryVervaatTranslateUp t : ℝ) := by
  change 1 ≤ (t : ℝ) + 1
  linarith [t.2.1]

private noncomputable def ordinaryVervaatPadTime (σ : TimeChange 1)
    (t : Icc (0 : ℝ) 2) : Icc (0 : ℝ) 2 :=
  if h : 1 ≤ (t : ℝ) then ordinaryVervaatTranslateUp (σ (ordinaryVervaatTranslateDown t h)) else t

private theorem ordinaryVervaatPadTime_inverse (σ : TimeChange 1) (t : Icc (0 : ℝ) 2) :
    ordinaryVervaatPadTime σ (ordinaryVervaatPadTime σ.symm t) = t := by
  by_cases h : 1 ≤ (t : ℝ)
  · have hh : ordinaryVervaatPadTime σ.symm t = ordinaryVervaatTranslateUp (σ.symm (ordinaryVervaatTranslateDown t h)) :=
      dite_eq_left h
    rw [hh, ordinaryVervaatPadTime, dite_eq_left (ordinaryVervaatTranslateUp_ge _)]
    have he (s : Icc (0 : ℝ) 1) :
        ordinaryVervaatTranslateDown (ordinaryVervaatTranslateUp s) (ordinaryVervaatTranslateUp_ge s) = s := by
      apply Subtype.ext
      change (s : ℝ) + 1 - 1 = s
      ring
    rw [he, σ.apply_symm_apply]
    apply Subtype.ext
    change (t : ℝ) - 1 + 1 = t
    ring
  · simp [ordinaryVervaatPadTime, h]

private noncomputable def ordinaryVervaatPadChange (σ : TimeChange 1) : TimeChange 2 :=
  StrictMono.orderIsoOfSurjective (ordinaryVervaatPadTime σ) (by
    intro a b hab
    change (a : ℝ) < (b : ℝ) at hab
    by_cases ha : 1 ≤ (a : ℝ)
    · have hb := ha.trans hab.le
      simp only [ordinaryVervaatPadTime, dite_eq_left ha, dite_eq_left hb]
      have hh : (σ (ordinaryVervaatTranslateDown a ha) : ℝ) < (σ (ordinaryVervaatTranslateDown b hb) : ℝ) :=
        σ.strictMono (show (a : ℝ) - 1 < (b : ℝ) - 1 by linarith)
      change (σ (ordinaryVervaatTranslateDown a ha) : ℝ) + 1 < (σ (ordinaryVervaatTranslateDown b hb) : ℝ) + 1
      linarith
    · by_cases hb : 1 ≤ (b : ℝ)
      · simp only [ordinaryVervaatPadTime, dite_eq_right ha, dite_eq_left hb]
        exact (lt_of_not_ge ha).trans_le (ordinaryVervaatTranslateUp_ge _)
      · simp only [ordinaryVervaatPadTime, dite_eq_right ha, dite_eq_right hb]
        exact hab)
    (fun t => ⟨ordinaryVervaatPadTime σ.symm t, ordinaryVervaatPadTime_inverse σ t⟩)

private theorem ordinaryVervaatPadChange_of_lt (σ : TimeChange 1) {t : Icc (0 : ℝ) 2}
    (h : (t : ℝ) < 1) : ordinaryVervaatPadChange σ t = t :=
  dite_eq_right h.not_ge

private theorem ordinaryVervaatPadChange_of_ge (σ : TimeChange 1) {t : Icc (0 : ℝ) 2}
    (h : 1 ≤ (t : ℝ)) : ordinaryVervaatPadChange σ t =
      ordinaryVervaatTranslateUp (σ (ordinaryVervaatTranslateDown t h)) :=
  dite_eq_left h

private theorem ordinaryVervaatTranslateDown_proj {t : Icc (0 : ℝ) 2} (h : 1 ≤ (t : ℝ)) :
    projIcc 0 1 zero_le_one ((t : ℝ) - 1) = ordinaryVervaatTranslateDown t h :=
  projIcc_of_mem zero_le_one (ordinaryVervaatTranslateDown t h).property

private theorem ordinaryVervaatTranslateUp_proj (t : Icc (0 : ℝ) 1) :
    projIcc 0 1 zero_le_one ((ordinaryVervaatTranslateUp t : ℝ) - 1) = t := by
  change projIcc 0 1 zero_le_one ((t : ℝ) + 1 - 1) = t
  rw [add_sub_cancel_right]
  exact projIcc_of_mem zero_le_one t.property

private theorem ordinaryVervaat_levy_le_tv {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (P Q : Measure S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : levyProkhorovDist P Q ≤ tvDist P Q := by
  apply levyProkhorovDist_le_of_forall_le P Q tvDist_nonneg
  intro ε s hε hs
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real s - Q.real s| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation univ
    rw [← Measure.toSignedMeasure_sub_apply hs, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation s).trans (measure_mono (subset_univ s))
  have hd := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hd
  have hr : P.real s ≤ Q.real s + ε := by
    linarith [(le_abs_self (P.real s - Q.real s)).trans hd]
  have hε' : 0 < ε := tvDist_nonneg.trans_lt hε
  have hm := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add measureReal_nonneg hε'.le, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P s),
    ENNReal.ofReal_toReal (measure_ne_top Q s)] at hm
  exact hm.trans (add_le_add (measure_mono (Metric.self_subset_thickening hε' s)) le_rfl)

private theorem ordinaryVervaat_tendsto_of_tv {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {P Q : ℕ → ProbabilityMeasure S}
    {L : ProbabilityMeasure S} (h : Tendsto P atTop (𝓝 L))
    (htv : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 L) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)
  have hP : Tendsto (fun n => e (P n)) atTop (𝓝 (e L)) :=
    e.continuous.continuousAt.tendsto.comp h
  have hd : Tendsto (fun n => dist (e (P n)) (e (Q n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) ?_ htv
    intro n
    change levyProkhorovDist (P n).toMeasure (Q n).toMeasure ≤ _
    exact ordinaryVervaat_levy_le_tv _ _
  have he : Tendsto (fun n => e (Q n)) atTop (𝓝 (e L)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle (e (Q n)) (e (P n)) (e L)).trans_eq (by rw [dist_comm
        (e (Q n)) (e (P n))]))
      (by simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp hP))
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    e.symm.continuous.continuousAt.tendsto.comp he

private theorem ordinaryVervaat_scaledBridge_ae_continuousAt (c : ℝ≥0) (hc : 0 < c) :
    ∀ᵐ f ∂(bridgeD c : Measure (D 1 ℝ)), ContinuousAt vervaatD f := by
  rw [coe_bridgeD]
  have hm : Measurable (fun g : C(unitInterval, ℝ) => ofContinuous (T := 1) ((c : ℝ) • g)) :=
    BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp (by fun_prop)
  apply (ae_map_iff hm.aemeasurable (measurableSet_of_continuousAt vervaatD)).mpr
  filter_upwards [BGW.ContinuumTrees.BrownianBridge.ae_existsUnique_isMin,
    BGW.ContinuumTrees.BrownianBridge.ae_endpoints] with g hg he
  let u := (c : ℝ) • g
  let f := ofContinuous (T := 1) u
  have hf : Continuous f := u.continuous
  have h0 : f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    change u 0 = 0
    simp [u, he.1]
  have h1 : f ⟨1, zero_le_one, le_rfl⟩ = 0 := by
    change u 1 = 0
    simp [u, he.2]
  obtain ⟨m, _, huniq⟩ := hg
  have hmin (t : unitInterval) (ht : min (Function.leftLim f t) (f t) = ⨅ s, f s) :
      ∀ s, g t ≤ g s := by
    have hl : Function.leftLim f t = f t :=
      hf.continuousAt.continuousWithinAt.leftLim_eq
    rw [hl, min_self] at ht
    intro s
    have hh := ht.le.trans (ciInf_le (isBounded_range f).bddBelow s)
    change (c : ℝ) * g t ≤ (c : ℝ) * g s at hh
    exact (mul_le_mul_iff_right₀ (show 0 < (c : ℝ) from hc)).mp hh
  have hu (t : unitInterval) (ht : min (Function.leftLim f t) (f t) = ⨅ s, f s) :
      t = vervaatTime f :=
    (huniq t (hmin t ht)).trans
      (huniq _ (hmin _ (min_leftLim_vervaatTime f))).symm
  have hone : (1 : unitInterval) ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val h
    norm_num at hh
  have hne0 : vervaatTime f ≠ (0 : unitInterval) := by
    intro hz
    have hm0 := hmin _ (min_leftLim_vervaatTime f)
    rw [hz] at hm0
    have hm1 : ∀ s, g 1 ≤ g s := fun s => by rw [he.2, ← he.1]; exact hm0 s
    exact hone ((huniq _ hm1).trans (huniq _ hm0).symm)
  have hne1 : vervaatTime f ≠ (1 : unitInterval) := by
    intro hz
    have hm1 := hmin _ (min_leftLim_vervaatTime f)
    rw [hz] at hm1
    have hm0 : ∀ s, g 0 ≤ g s := fun s => by rw [he.1, ← he.2]; exact hm1 s
    exact hone ((huniq _ hm1).trans (huniq _ hm0).symm)
  have hi : 0 < (vervaatTime f : ℝ) ∧ (vervaatTime f : ℝ) < 1 := by
    constructor
    · exact lt_of_le_of_ne (vervaatTime f).2.1 (fun h => hne0 (Subtype.ext h.symm))
    · exact lt_of_le_of_ne (vervaatTime f).2.2 (fun h => hne1 (Subtype.ext h))
  exact (continuousAt_vervaatD h0 hf.continuousAt hu hi hf.continuousAt).1

private theorem ordinaryVervaat_scaledBridge_vervaat (c : ℝ≥0) (hc : 0 < c) :
    (bridgeD c).map vervaatD = ((bridgeD 1).map vervaatD).map (mulPath (c : ℝ)) := by
  have hm (d : ℝ) :
      Measurable (fun g : C(unitInterval, ℝ) => ofContinuous (T := 1) (d • g)) :=
    BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp (by fun_prop)
  have hcmap : Measurable (mulPath (T := 1) (c : ℝ)) :=
    (D.continuous_postcomp
      ⟨fun x => (c : ℝ) * x, continuous_const.mul continuous_id⟩).measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, coe_bridgeD, NNReal.coe_one]
  rw [Measure.map_map measurable_vervaatD (hm c), Measure.map_map measurable_vervaatD (hm 1),
    Measure.map_map hcmap (measurable_vervaatD.comp (hm 1))]
  apply Measure.map_congr
  filter_upwards [BGW.ContinuumTrees.BrownianBridge.ae_endpoints] with g hg
  have hg01 : g 0 = g 1 := hg.1.trans hg.2.symm
  have hcg : ((c : ℝ) • g) 0 = ((c : ℝ) • g) 1 := by
    simp only [ContinuousMap.smul_apply, hg01]
  simp only [Function.comp_apply, one_smul, vervaatD_ofContinuous _ hcg,
    vervaatD_ofContinuous _ hg01]
  have hv := BGW.StableTrees.BrownianIdentification.vervaat_smul
    (show 0 < (c : ℝ) from hc) ⟨g, hg01⟩
  rw [show BGW.ContinuumTrees.Vervaat.vervaat ⟨(c : ℝ) • g, hcg⟩ =
      (c : ℝ) • BGW.ContinuumTrees.Vervaat.vervaat ⟨g, hg01⟩ from hv]
  apply Skorokhod.ext
  intro t
  rfl

end BGW.Multitype.TwoType
