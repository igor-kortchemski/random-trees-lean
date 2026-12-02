/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularity
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Tactic.Ring

/-!
# Private stochastic helpers for Brownian CRT geometry

Time reversal of the Brownian bridge and measurable two-sided oscillation events. All declarations
are private to the geometry supplier.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BGW.ContinuumTrees.Coding

/-- Reverse a continuous path on the unit interval. -/
private noncomputable def reversePath (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := f (unitInterval.symm t)
  continuous_toFun := f.continuous.comp unitInterval.continuous_symm

private theorem measurable_reversePath : Measurable reversePath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval (unitInterval.symm t)

private theorem covariance_reverse (s t : unitInterval) :
    cov[fun f : C(unitInterval, ℝ) => f (unitInterval.symm s),
      fun f : C(unitInterval, ℝ) => f (unitInterval.symm t);
        (BrownianBridge.law : Measure C(unitInterval, ℝ))] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  rw [BrownianBridge.covariance_eval]
  simp only [unitInterval.coe_symm_eq]
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [min_eq_right (sub_le_sub_left h 1), min_eq_left h]
    ring
  · rw [min_eq_left (sub_le_sub_left h 1), min_eq_right h]
    ring

private theorem identDistrib_reverse_eval (I : Finset unitInterval) :
    IdentDistrib (fun (f : C(unitInterval, ℝ)) (i : I) => f (unitInterval.symm i))
      (fun (f : C(unitInterval, ℝ)) (i : I) => f i)
      (BrownianBridge.law : Measure C(unitInterval, ℝ))
      (BrownianBridge.law : Measure C(unitInterval, ℝ)) := by
  classical
  let X := fun (f : C(unitInterval, ℝ)) (i : I) => f (unitInterval.symm i)
  let Y := fun (f : C(unitInterval, ℝ)) (i : I) => f i
  let J := I.image unitInterval.symm
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun x i := x ⟨unitInterval.symm i, Finset.mem_image.mpr ⟨i, i.2, rfl⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hX : HasGaussianLaw X (BrownianBridge.law : Measure C(unitInterval, ℝ)) :=
    (BrownianBridge.isGaussianProcess_eval.hasGaussianLaw J).map L
  have hY : HasGaussianLaw Y (BrownianBridge.law : Measure C(unitInterval, ℝ)) :=
    BrownianBridge.isGaussianProcess_eval.hasGaussianLaw I
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm,
        ContinuousLinearEquiv.integral_comp_comm]
      congr 1
      ext i
      rw [eval_integral, eval_integral]
      · exact (BrownianBridge.integral_eval _).trans
          (BrownianBridge.integral_eval _).symm
      · exact fun i => (BrownianBridge.isGaussianProcess_eval.hasGaussianLaw_eval i).integrable
      · exact fun i => (BrownianBridge.isGaussianProcess_eval.hasGaussianLaw_eval
          (unitInterval.symm i)).integrable
    any_goals fun_prop
    any_goals first | exact hX.aemeasurable | exact hY.aemeasurable
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi,
      covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
          (measurable_pi_apply j).aestronglyMeasurable hX.aemeasurable,
        covariance_map (measurable_pi_apply i).aestronglyMeasurable
          (measurable_pi_apply j).aestronglyMeasurable hY.aemeasurable]
      change cov[fun f : C(unitInterval, ℝ) => f (unitInterval.symm i),
        fun f : C(unitInterval, ℝ) => f (unitInterval.symm j);
          (BrownianBridge.law : Measure C(unitInterval, ℝ))] =
        cov[fun f : C(unitInterval, ℝ) => f i, fun f : C(unitInterval, ℝ) => f j;
          (BrownianBridge.law : Measure C(unitInterval, ℝ))]
      exact (covariance_reverse i j).trans (BrownianBridge.covariance_eval i j).symm
    · intro i
      exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
        hY.aemeasurable).mpr
        (BrownianBridge.isGaussianProcess_eval.hasGaussianLaw_eval i).memLp_two
    · intro i
      exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
        hX.aemeasurable).mpr
        (BrownianBridge.isGaussianProcess_eval.hasGaussianLaw_eval
          (unitInterval.symm i)).memLp_two

/-- Time reversal preserves the continuous Brownian-bridge law. -/
private theorem map_reversePath_bridge :
    (BrownianBridge.law : Measure C(unitInterval, ℝ)).map reversePath =
      (BrownianBridge.law : Measure C(unitInterval, ℝ)) := by
  let values : C(unitInterval, ℝ) → (unitInterval → ℝ) := fun f => f
  let cylinders := {s : Set C(unitInterval, ℝ) |
    ∃ t ∈ measurableCylinders (fun _ : unitInterval => ℝ), values ⁻¹' t = s}
  have hgen : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      MeasurableSpace.generateFrom cylinders := by
    rw [show (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      MeasurableSpace.comap values MeasurableSpace.pi by
        rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
        simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
          MeasurableSpace.comap_comp]
        rfl]
    rw [generateFrom_measurableCylinders.symm, MeasurableSpace.comap_generateFrom]
    rfl
  apply ext_of_generate_finite cylinders hgen
    (IsPiSystem.comap isPiSystem_measurableCylinders values)
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    have heval : Measurable (fun (f : C(unitInterval, ℝ)) (i : I) => f i) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : unitInterval)
    have hmaps := (identDistrib_reverse_eval I).map_eq
    calc
      ((BrownianBridge.law : Measure C(unitInterval, ℝ)).map reversePath)
          (values ⁻¹' cylinder I S) =
          (((BrownianBridge.law : Measure C(unitInterval, ℝ)).map reversePath).map
            (fun f (i : I) => f i)) S := by
              rw [Measure.map_apply heval hS]
              rfl
      _ = ((BrownianBridge.law : Measure C(unitInterval, ℝ)).map
          (fun f (i : I) => f (unitInterval.symm i))) S := by
            rw [Measure.map_map heval measurable_reversePath]
            change (Measure.map (fun f (i : I) => f (unitInterval.symm i))
              (BrownianBridge.law : Measure C(unitInterval, ℝ))) S = _
            rfl
      _ = ((BrownianBridge.law : Measure C(unitInterval, ℝ)).map
          (fun f (i : I) => f i)) S := by rw [hmaps]
      _ = (BrownianBridge.law : Measure C(unitInterval, ℝ))
          (values ⁻¹' cylinder I S) := by
            rw [Measure.map_apply heval hS]
            rfl
  · simp

/-- A rational time strictly below a fixed value at a nearby real time. -/
private theorem exists_ratTime_of_lt_between (f : C(unitInterval, ℝ)) {a b s : unitInterval}
    {c : ℝ} (ha : a < s) (hs : s < b) (hfs : f s < c) :
    ∃ q : Set.Icc (0 : ℚ) 1,
      a < BrownianAux.ratTime q ∧ BrownianAux.ratTime q < b ∧
        f (BrownianAux.ratTime q) < c := by
  have hgap : 0 < c - f s := sub_pos.mpr hfs
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (f.continuous.continuousAt (x := s)) (c - f s) hgap
  let l : ℝ := max (a : ℝ) ((s : ℝ) - δ)
  have hls : l < s := max_lt ha (sub_lt_self _ hδ)
  obtain ⟨q, hlq, hqs⟩ := exists_rat_btwn hls
  have hq0 : (0 : ℚ) ≤ q := by
    exact_mod_cast (unitInterval.nonneg a).trans ((le_max_left _ _).trans hlq.le)
  have hq1 : q ≤ 1 := by
    exact_mod_cast hqs.le.trans (unitInterval.le_one s)
  let q' : Set.Icc (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
  have hqdist : dist (BrownianAux.ratTime q') s < δ := by
    rw [Subtype.dist_eq]
    change |(q : ℝ) - (s : ℝ)| < δ
    rw [abs_of_neg (sub_neg.mpr hqs)]
    have hlq' := (le_max_right (a : ℝ) ((s : ℝ) - δ)).trans_lt hlq
    linarith
  have hvalue := hcont hqdist
  rw [Real.dist_eq] at hvalue
  have hupper := (abs_lt.mp hvalue).2
  have hqa : a < BrownianAux.ratTime q' :=
    show (a : ℝ) < q from (le_max_left _ _).trans_lt hlq
  have hqb : BrownianAux.ratTime q' < b := hqs.trans hs
  refine ⟨q', hqa, hqb, ?_⟩
  linarith

private noncomputable def midpointUnit (a b : unitInterval) : unitInterval :=
  ⟨((a : ℝ) + b) / 2,
    div_nonneg (add_nonneg (unitInterval.nonneg a) (unitInterval.nonneg b)) (by norm_num),
    (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr (by
      linarith [unitInterval.le_one a, unitInterval.le_one b])⟩

private theorem ae_bridge_rightBelow (a : unitInterval) (ha : (a : ℝ) < 1) :
    ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)),
      ∀ b : unitInterval, a < b → ∃ s ∈ Ioo a b, f s < f a := by
  filter_upwards [BrownianAux.ae_bridge_intervalMin_ne_left a ha] with f hf b hb
  let c := midpointUnit a b
  have hb' : (a : ℝ) < b := hb
  have hac : a < c := by
    change (a : ℝ) < ((a : ℝ) + b) / 2
    linarith
  have hcb : c < b := by
    change ((a : ℝ) + b) / 2 < (b : ℝ)
    linarith
  have hle : Coding.intervalMin f a c ≤ f a := by
    apply Coding.intervalMin_le
    rw [uIcc_of_le hac.le, mem_Icc]
    exact ⟨le_rfl, hac.le⟩
  have hlt : Coding.intervalMin f a c < f a := lt_of_le_of_ne hle (hf c hac)
  obtain ⟨s, hs, hvalue⟩ := Coding.exists_intervalMin f a c
  rw [uIcc_of_le hac.le, mem_Icc] at hs
  have hfs : f s < f a := by rw [← hvalue]; exact hlt
  have hsa : a < s := by
    apply lt_of_le_of_ne hs.1
    intro h
    subst s
    exact (lt_irrefl _ hfs)
  exact ⟨s, ⟨hsa, hs.2.trans_lt hcb⟩, hfs⟩

private theorem ae_bridge_leftBelow (a : unitInterval) (ha : 0 < (a : ℝ)) :
    ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)),
      ∀ b : unitInterval, b < a → ∃ s ∈ Ioo b a, f s < f a := by
  have hreverse : (unitInterval.symm a : ℝ) < 1 := by
    simp only [unitInterval.coe_symm_eq]
    linarith
  have hbelow := ae_bridge_rightBelow (unitInterval.symm a) hreverse
  rw [← map_reversePath_bridge] at hbelow
  filter_upwards [ae_of_ae_map measurable_reversePath.aemeasurable hbelow] with f hf b hb
  let c := midpointUnit b a
  have hb' : (b : ℝ) < a := hb
  have hbc : b < c := by
    change (b : ℝ) < ((b : ℝ) + a) / 2
    linarith
  have hca : c < a := by
    change ((b : ℝ) + a) / 2 < (a : ℝ)
    linarith
  obtain ⟨u, hu, hvalue⟩ := hf (unitInterval.symm c) (unitInterval.strictAnti_symm hca)
  refine ⟨unitInterval.symm u, ⟨?_, ?_⟩, ?_⟩
  · apply hbc.trans
    have := unitInterval.strictAnti_symm hu.2
    simpa only [unitInterval.symm_symm] using this
  · have := unitInterval.strictAnti_symm hu.1
    simpa only [unitInterval.symm_symm] using this
  · change f (unitInterval.symm u) < f (unitInterval.symm (unitInterval.symm a)) at hvalue
    simpa only [unitInterval.symm_symm] using hvalue

/-- Immediate rightward oscillation with countable rational endpoints and witnesses. -/
private def RightGood (f : C(unitInterval, ℝ)) (t : unitInterval) : Prop :=
  ∀ q : Set.Icc (0 : ℚ) 1, t < BrownianAux.ratTime q →
    ∃ r : Set.Icc (0 : ℚ) 1, t < BrownianAux.ratTime r ∧
      BrownianAux.ratTime r < BrownianAux.ratTime q ∧ f (BrownianAux.ratTime r) < f t

/-- Immediate leftward oscillation with countable rational endpoints and witnesses. -/
private def LeftGood (f : C(unitInterval, ℝ)) (t : unitInterval) : Prop :=
  ∀ q : Set.Icc (0 : ℚ) 1, BrownianAux.ratTime q < t →
    ∃ r : Set.Icc (0 : ℚ) 1, BrownianAux.ratTime q < BrownianAux.ratTime r ∧
      BrownianAux.ratTime r < t ∧ f (BrownianAux.ratTime r) < f t

private theorem ae_bridge_rightGood (a : unitInterval) (ha : (a : ℝ) < 1) :
    ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)), RightGood f a := by
  filter_upwards [ae_bridge_rightBelow a ha] with f hf q hq
  obtain ⟨s, hs, hfs⟩ := hf (BrownianAux.ratTime q) hq
  exact exists_ratTime_of_lt_between f hs.1 hs.2 hfs

private theorem ae_bridge_leftGood (a : unitInterval) (ha : 0 < (a : ℝ)) :
    ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)), LeftGood f a := by
  filter_upwards [ae_bridge_leftBelow a ha] with f hf q hq
  obtain ⟨s, hs, hfs⟩ := hf (BrownianAux.ratTime q) hq
  obtain ⟨r, hqr, hrs, hfr⟩ := exists_ratTime_of_lt_between f hs.1 hs.2 hfs
  exact ⟨r, hqr, hrs, hfr⟩

private noncomputable def betweenRat (a b : unitInterval) (h : a < b) : Set.Icc (0 : ℚ) 1 :=
  let q := (exists_rat_btwn (show (a : ℝ) < b from h)).choose
  have hq := (exists_rat_btwn (show (a : ℝ) < b from h)).choose_spec
  ⟨q, by exact_mod_cast (unitInterval.nonneg a).trans hq.1.le,
    by exact_mod_cast hq.2.le.trans (unitInterval.le_one b)⟩

private theorem betweenRat_left (a b : unitInterval) (h : a < b) :
    a < BrownianAux.ratTime (betweenRat a b h) :=
  (exists_rat_btwn (show (a : ℝ) < b from h)).choose_spec.1

private theorem betweenRat_right (a b : unitInterval) (h : a < b) :
    BrownianAux.ratTime (betweenRat a b h) < b :=
  (exists_rat_btwn (show (a : ℝ) < b from h)).choose_spec.2

private theorem rightBelow_of_rightGood {f : C(unitInterval, ℝ)} {t : unitInterval}
    (h : RightGood f t) (b : unitInterval) (hb : t < b) :
    ∃ s ∈ Ioo t b, f s < f t := by
  obtain ⟨r, htr, hrq, hfr⟩ := h (betweenRat t b hb) (betweenRat_left t b hb)
  exact ⟨BrownianAux.ratTime r, ⟨htr, hrq.trans (betweenRat_right t b hb)⟩, hfr⟩

private theorem leftBelow_of_leftGood {f : C(unitInterval, ℝ)} {t : unitInterval}
    (h : LeftGood f t) (a : unitInterval) (ha : a < t) :
    ∃ s ∈ Ioo a t, f s < f t := by
  obtain ⟨r, hqr, hrt, hfr⟩ := h (betweenRat a t ha) (betweenRat_right a t ha)
  exact ⟨BrownianAux.ratTime r, ⟨(betweenRat_left a t ha).trans hqr, hrt⟩, hfr⟩

private theorem rightBelow_circularShift (f : C(unitInterval, ℝ)) {r t : unitInterval}
    (ht : t ∈ Ioo 0 1) (hu : Coding.circularShift r t ∈ Ioo 0 1)
    (hbelow : ∀ ⦃a b : unitInterval⦄, a < Coding.circularShift r t →
      Coding.circularShift r t < b →
        (∃ s ∈ Ioo a (Coding.circularShift r t), f s < f (Coding.circularShift r t)) ∧
        (∃ u ∈ Ioo (Coding.circularShift r t) b, f u < f (Coding.circularShift r t)))
    (b : unitInterval) (hb : t < b) :
    ∃ s ∈ Ioo t b, f (Coding.circularShift r s) < f (Coding.circularShift r t) := by
  have ht0 : (0 : ℝ) < t := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hb' : (t : ℝ) < b := hb
  by_cases hrt : (r : ℝ) + t < 1
  · let u : unitInterval := ⟨(r : ℝ) + t, by linarith [unitInterval.nonneg r, ht0], hrt.le⟩
    have htu : Coding.circularShift r t = u := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + t) = (r : ℝ) + t
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [unitInterval.nonneg r, ht0], hrt, 0, by push_cast; ring⟩
    rw [htu] at hu hbelow
    let b' : ℝ := min (b : ℝ) (1 - r)
    have htb' : (t : ℝ) < b' := lt_min hb' (by linarith)
    have hb0 : 0 ≤ b' := le_min (unitInterval.nonneg b) (by linarith [unitInterval.le_one r])
    have hb'b : b' ≤ b := min_le_left _ _
    have hb'r : b' ≤ 1 - r := min_le_right _ _
    let vbound : unitInterval := ⟨(r : ℝ) + b', by
      constructor <;>
        linarith [hb0, hb'r, unitInterval.nonneg r]⟩
    have hub : u < vbound := show (r : ℝ) + t < (r : ℝ) + b' by linarith
    obtain ⟨v, hv, hvalue⟩ := (hbelow (a := 0) (b := vbound) hu.1
      hub).2
    have hvR1 : (r : ℝ) + t < v := by
      have h := hv.1
      dsimp [u, vbound] at h
      exact_mod_cast h
    have hvR2 : (v : ℝ) < (r : ℝ) + b' := by
      have h := hv.2
      dsimp [u, vbound] at h
      exact_mod_cast h
    let s : unitInterval := ⟨(v : ℝ) - r, by
      constructor <;>
        linarith [hvR1, hvR2, hb'b, hb'r, unitInterval.nonneg r]⟩
    have hsv : Coding.circularShift r s = v := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + ((v : ℝ) - r)) = v
      rw [Int.fract_eq_iff]
      refine ⟨unitInterval.nonneg v, ?_, 0, by push_cast; ring⟩
      exact hvR2.trans_le (by linarith [hb'r])
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · change (t : ℝ) < (v : ℝ) - r
      linarith [hvR1]
    · change (v : ℝ) - r < b
      linarith [hvR2, hb'b]
    · rw [hsv, htu]
      exact hvalue
  · have hrt' : 1 < (r : ℝ) + t := by
      have hle := le_of_not_gt hrt
      apply lt_of_le_of_ne hle
      intro heq
      have hz : Coding.circularShift r t = 0 := by
        apply Subtype.ext
        change Int.fract ((r : ℝ) + t) = 0
        rw [← heq]
        exact Int.fract_one
      rw [hz] at hu
      exact (lt_irrefl 0 hu.1)
    let u : unitInterval := ⟨(r : ℝ) + t - 1, by linarith, by
      linarith [unitInterval.le_one r, ht1]⟩
    have htu : Coding.circularShift r t = u := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + t) = (r : ℝ) + t - 1
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith [unitInterval.le_one r, ht1], 1, by push_cast; ring⟩
    rw [htu] at hu hbelow
    let b' : ℝ := min (b : ℝ) (2 - r)
    have htb' : (t : ℝ) < b' := lt_min hb' (by linarith [unitInterval.le_one r, ht1])
    have hb'b : b' ≤ b := min_le_left _ _
    have hb'r : b' ≤ 2 - r := min_le_right _ _
    let vbound : unitInterval := ⟨(r : ℝ) + b' - 1, by
      constructor <;>
        linarith [hb'r, htb', hrt']⟩
    have hub : u < vbound := show (r : ℝ) + t - 1 < (r : ℝ) + b' - 1 by linarith
    obtain ⟨v, hv, hvalue⟩ := (hbelow (a := 0) (b := vbound) hu.1
      hub).2
    have hvR1 : (r : ℝ) + t - 1 < v := by
      have h := hv.1
      dsimp [u, vbound] at h
      exact_mod_cast h
    have hvR2 : (v : ℝ) < (r : ℝ) + b' - 1 := by
      have h := hv.2
      dsimp [u, vbound] at h
      exact_mod_cast h
    let s : unitInterval := ⟨(v : ℝ) + 1 - r, by
      constructor <;>
        linarith [hvR1, hvR2, hb'b, hb'r, unitInterval.le_one b,
          unitInterval.le_one r, ht1]⟩
    have hsv : Coding.circularShift r s = v := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + ((v : ℝ) + 1 - r)) = v
      rw [Int.fract_eq_iff]
      exact ⟨unitInterval.nonneg v, by linarith [hvR2, hb'r], 1, by push_cast; ring⟩
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · change (t : ℝ) < (v : ℝ) + 1 - r
      linarith [hvR1]
    · change (v : ℝ) + 1 - r < b
      linarith [hvR2, hb'b]
    · rw [hsv, htu]
      exact hvalue

private theorem leftBelow_circularShift (f : C(unitInterval, ℝ)) {r t : unitInterval}
    (ht : t ∈ Ioo 0 1) (hu : Coding.circularShift r t ∈ Ioo 0 1)
    (hbelow : ∀ ⦃a b : unitInterval⦄, a < Coding.circularShift r t →
      Coding.circularShift r t < b →
        (∃ s ∈ Ioo a (Coding.circularShift r t), f s < f (Coding.circularShift r t)) ∧
        (∃ u ∈ Ioo (Coding.circularShift r t) b, f u < f (Coding.circularShift r t)))
    (a : unitInterval) (ha : a < t) :
    ∃ s ∈ Ioo a t, f (Coding.circularShift r s) < f (Coding.circularShift r t) := by
  have ht0 : (0 : ℝ) < t := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have haR : (a : ℝ) < t := ha
  by_cases hrt : (r : ℝ) + t < 1
  · let u : unitInterval := ⟨(r : ℝ) + t, by linarith [unitInterval.nonneg r, ht0], hrt.le⟩
    have htu : Coding.circularShift r t = u := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + t) = (r : ℝ) + t
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [unitInterval.nonneg r, ht0], hrt, 0, by push_cast; ring⟩
    rw [htu] at hu hbelow
    let vbound : unitInterval := ⟨(r : ℝ) + a, by
      constructor <;> linarith [unitInterval.nonneg r, unitInterval.nonneg a,
        unitInterval.le_one r, unitInterval.le_one a]⟩
    have hva : vbound < u := show (r : ℝ) + a < (r : ℝ) + t by linarith
    obtain ⟨v, hv, hvalue⟩ := (hbelow (a := vbound) (b := 1) hva
      hu.2).1
    have hvR1 : (r : ℝ) + a < v := by
      have h := hv.1
      dsimp [u, vbound] at h
      exact_mod_cast h
    have hvR2 : (v : ℝ) < (r : ℝ) + t := by
      have h := hv.2
      dsimp [u, vbound] at h
      exact_mod_cast h
    let s : unitInterval := ⟨(v : ℝ) - r, by
      constructor <;> linarith [hvR1, hvR2, unitInterval.nonneg a]⟩
    have hsv : Coding.circularShift r s = v := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + ((v : ℝ) - r)) = v
      rw [Int.fract_eq_iff]
      refine ⟨unitInterval.nonneg v, ?_, 0, by push_cast; ring⟩
      exact hvR2.trans hrt
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · change (a : ℝ) < (v : ℝ) - r
      linarith [hvR1]
    · change (v : ℝ) - r < t
      linarith [hvR2, ht1, unitInterval.le_one r]
    · rw [hsv, htu]
      exact hvalue
  · have hrt' : 1 < (r : ℝ) + t := by
      have hle := le_of_not_gt hrt
      apply lt_of_le_of_ne hle
      intro heq
      have hz : Coding.circularShift r t = 0 := by
        apply Subtype.ext
        change Int.fract ((r : ℝ) + t) = 0
        rw [← heq]
        exact Int.fract_one
      rw [hz] at hu
      exact (lt_irrefl 0 hu.1)
    let u : unitInterval := ⟨(r : ℝ) + t - 1, by linarith, by
      linarith [unitInterval.le_one r, ht1]⟩
    have htu : Coding.circularShift r t = u := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + t) = (r : ℝ) + t - 1
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith [unitInterval.le_one r, ht1], 1, by push_cast; ring⟩
    rw [htu] at hu hbelow
    let a' : ℝ := max (a : ℝ) (1 - r)
    have ha't : a' < t := max_lt haR (by linarith)
    have haa' : (a : ℝ) ≤ a' := le_max_left _ _
    have hra' : 1 - r ≤ a' := le_max_right _ _
    let vbound : unitInterval := ⟨(r : ℝ) + a' - 1, by
      constructor <;>
        linarith [hra', ha't, ht1, unitInterval.le_one r]⟩
    have hva : vbound < u := show (r : ℝ) + a' - 1 < (r : ℝ) + t - 1 by linarith
    obtain ⟨v, hv, hvalue⟩ := (hbelow (a := vbound) (b := 1) hva
      hu.2).1
    have hvR1 : (r : ℝ) + a' - 1 < v := by
      have h := hv.1
      dsimp [u, vbound] at h
      exact_mod_cast h
    have hvR2 : (v : ℝ) < (r : ℝ) + t - 1 := by
      have h := hv.2
      dsimp [u, vbound] at h
      exact_mod_cast h
    let s : unitInterval := ⟨(v : ℝ) + 1 - r, by
      constructor <;>
        linarith [hvR1, hvR2, hra', ha't, ht1, unitInterval.le_one r]⟩
    have hsv : Coding.circularShift r s = v := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + ((v : ℝ) + 1 - r)) = v
      rw [Int.fract_eq_iff]
      exact ⟨unitInterval.nonneg v, by linarith [hvR2, ht1, unitInterval.le_one r], 1,
        by push_cast; ring⟩
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · change (a : ℝ) < (v : ℝ) + 1 - r
      linarith [hvR1, haa']
    · change (v : ℝ) + 1 - r < t
      linarith [hvR2]
    · rw [hsv, htu]
      exact hvalue

private def GoodPair (f : C(unitInterval, ℝ)) (t : unitInterval) : Prop :=
  t ∈ Ioo 0 1 ∧ LeftGood f t ∧ RightGood f t

private theorem measurableSet_goodPair :
    MeasurableSet {z : C(unitInterval, ℝ) × unitInterval | GoodPair z.1 z.2} := by
  classical
  have mc (q : Set.Icc (0 : ℚ) 1) : Measurable
      (fun _ : C(unitInterval, ℝ) × unitInterval => BrownianAux.ratTime q) := measurable_const
  have hmConst (r : Set.Icc (0 : ℚ) 1) : Measurable
      (fun z : C(unitInterval, ℝ) × unitInterval => z.1 (BrownianAux.ratTime r)) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst
  have hmEval : Measurable (fun z : C(unitInterval, ℝ) × unitInterval => z.1 z.2) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk measurable_snd)
  have hleft : MeasurableSet {z : C(unitInterval, ℝ) × unitInterval | LeftGood z.1 z.2} := by
    rw [show {z : C(unitInterval, ℝ) × unitInterval | LeftGood z.1 z.2} =
      ⋂ q : Set.Icc (0 : ℚ) 1, {z | ¬ BrownianAux.ratTime q < z.2} ∪
        ⋃ r : Set.Icc (0 : ℚ) 1, {z |
          BrownianAux.ratTime q < BrownianAux.ratTime r ∧
            BrownianAux.ratTime r < z.2 ∧ z.1 (BrownianAux.ratTime r) < z.1 z.2} by
      ext z
      simp only [LeftGood, mem_ofPred_eq, mem_iInter, mem_union, mem_iUnion,
        not_lt, imp_iff_not_or]]
    refine MeasurableSet.iInter fun q =>
      (measurableSet_lt (mc q) measurable_snd).compl.union
        (MeasurableSet.iUnion fun r => ?_)
    simpa only [ofPred_and] using (measurableSet_lt (mc q) (mc r)).inter
      ((measurableSet_lt (mc r) measurable_snd).inter (measurableSet_lt (hmConst r) hmEval))
  have hright : MeasurableSet {z : C(unitInterval, ℝ) × unitInterval | RightGood z.1 z.2} := by
    rw [show {z : C(unitInterval, ℝ) × unitInterval | RightGood z.1 z.2} =
      ⋂ q : Set.Icc (0 : ℚ) 1, {z | ¬ z.2 < BrownianAux.ratTime q} ∪
        ⋃ r : Set.Icc (0 : ℚ) 1, {z |
          z.2 < BrownianAux.ratTime r ∧
            BrownianAux.ratTime r < BrownianAux.ratTime q ∧
              z.1 (BrownianAux.ratTime r) < z.1 z.2} by
      ext z
      simp only [RightGood, mem_ofPred_eq, mem_iInter, mem_union, mem_iUnion,
        not_lt, imp_iff_not_or]]
    refine MeasurableSet.iInter fun q =>
      (measurableSet_lt measurable_snd (mc q)).compl.union
        (MeasurableSet.iUnion fun r => ?_)
    simpa only [ofPred_and] using (measurableSet_lt measurable_snd (mc r)).inter
      ((measurableSet_lt (mc r) (mc q)).inter (measurableSet_lt (hmConst r) hmEval))
  exact (measurableSet_Ioo.preimage measurable_snd).inter (hleft.inter hright)

private theorem interior_ae :
    ∀ᵐ t ∂(volume : Measure unitInterval), t ∈ Ioo 0 1 := by
  filter_upwards [(volume : Measure unitInterval).ae_ne 0,
    (volume : Measure unitInterval).ae_ne 1] with t ht0 ht1
  exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩

private theorem ae_bridgeProd_goodPair :
    ∀ᵐ z ∂((BrownianBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)), GoodPair z.1 z.2 := by
  apply (Measure.ae_prod_iff_ae_ae measurableSet_goodPair).mpr
  apply (Measure.ae_ae_comm measurableSet_goodPair).mpr
  filter_upwards [interior_ae] with t ht
  filter_upwards [ae_bridge_leftGood t ht.1, ae_bridge_rightGood t ht.2] with f hleft hright
  exact ⟨ht, hleft, hright⟩

private def ShiftedGoodPair (f : C(unitInterval, ℝ)) (t : unitInterval) : Prop :=
  t ∈ Ioo 0 1 ∧ GoodPair f (Coding.circularShift (Vervaat.firstMinimum f) t)

private theorem measurableSet_shiftedGoodPair :
    MeasurableSet {z : C(unitInterval, ℝ) × unitInterval | ShiftedGoodPair z.1 z.2} := by
  have hmMin : Measurable (fun z : C(unitInterval, ℝ) × unitInterval =>
      Vervaat.firstMinimum z.1) := Vervaat.measurable_firstMinimum.comp measurable_fst
  have hmShift : Measurable (fun z : C(unitInterval, ℝ) × unitInterval =>
      Coding.circularShift (Vervaat.firstMinimum z.1) z.2) := by
    exact ((hmMin.subtype_coe.add measurable_snd.subtype_coe).fract).subtype_mk
  exact (measurableSet_Ioo.preimage measurable_snd).inter
    (measurableSet_goodPair.preimage (measurable_fst.prodMk hmShift))

private theorem ae_vervaatSource_twoSided :
    ∀ᵐ z ∂((BrownianBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)),
    z.2 ∈ Ioo 0 1 ∧
      ∀ ⦃a b : unitInterval⦄, a < z.2 → z.2 < b →
        (∃ s ∈ Ioo a z.2, BrownianAux.vervaatTotal z.1 s <
          BrownianAux.vervaatTotal z.1 z.2) ∧
        (∃ u ∈ Ioo z.2 b, BrownianAux.vervaatTotal z.1 u <
          BrownianAux.vervaatTotal z.1 z.2) := by
  have hsections := Measure.ae_ae_of_ae_prod ae_bridgeProd_goodPair
  have hshiftSections : ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)),
      ∀ᵐ t ∂(volume : Measure unitInterval), ShiftedGoodPair f t := by
    filter_upwards [hsections] with f hf
    have hshift : ∀ᵐ t ∂(volume : Measure unitInterval),
        GoodPair f (Coding.circularShift (Vervaat.firstMinimum f) t) := by
      apply ae_of_ae_map
        (Coding.measurePreserving_circularShift (Vervaat.firstMinimum f)).measurable.aemeasurable
      rwa [(Coding.measurePreserving_circularShift (Vervaat.firstMinimum f)).map_eq]
    filter_upwards [hshift, interior_ae] with t hshift ht
    exact ⟨ht, hshift⟩
  have hgood := (Measure.ae_prod_iff_ae_ae measurableSet_shiftedGoodPair).mpr hshiftSections
  have hend : ∀ᵐ z ∂((BrownianBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)), z.1 0 = 0 ∧ z.1 1 = 0 := by
    have hmap := (measurePreserving_fst
      (μ := (BrownianBridge.law : Measure C(unitInterval, ℝ)))
      (ν := (volume : Measure unitInterval))).map_eq
    have hendMap : ∀ᵐ f ∂(((BrownianBridge.law : Measure C(unitInterval, ℝ)).prod
        (volume : Measure unitInterval)).map Prod.fst), f 0 = 0 ∧ f 1 = 0 := by
      rw [hmap]
      exact BrownianBridge.ae_endpoints
    exact ae_of_ae_map measurable_fst.aemeasurable hendMap
  filter_upwards [hend, hgood] with z hend hgood
  rcases z with ⟨f, t⟩
  have hloop : f 0 = f 1 := hend.1.trans hend.2.symm
  have ht : t ∈ Ioo 0 1 := hgood.1
  have hshift := hgood.2
  refine ⟨ht, ?_⟩
  have horig : ∀ ⦃a b : unitInterval⦄,
      a < Coding.circularShift (Vervaat.firstMinimum f) t →
      Coding.circularShift (Vervaat.firstMinimum f) t < b →
        (∃ s ∈ Ioo a (Coding.circularShift (Vervaat.firstMinimum f) t),
          f s < f (Coding.circularShift (Vervaat.firstMinimum f) t)) ∧
        (∃ u ∈ Ioo (Coding.circularShift (Vervaat.firstMinimum f) t) b,
          f u < f (Coding.circularShift (Vervaat.firstMinimum f) t)) := by
    intro a b ha hb
    exact ⟨leftBelow_of_leftGood hshift.2.1 a ha,
      rightBelow_of_rightGood hshift.2.2 b hb⟩
  intro a b ha hb
  have hl := leftBelow_circularShift f ht hshift.1 horig a ha
  have hr := rightBelow_circularShift f ht hshift.1 horig b hb
  obtain ⟨sl, hsl, hvleft⟩ := hl
  obtain ⟨sr, hsr, hvright⟩ := hr
  refine ⟨⟨sl, hsl, ?_⟩, ⟨sr, hsr, ?_⟩⟩
  · rw [BrownianAux.vervaatTotal_apply hloop, BrownianAux.vervaatTotal_apply hloop]
    exact sub_lt_sub_right hvleft _
  · rw [BrownianAux.vervaatTotal_apply hloop, BrownianAux.vervaatTotal_apply hloop]
    exact sub_lt_sub_right hvright _

private theorem goodPair_iff_twoSided (f : C(unitInterval, ℝ)) (t : unitInterval) :
    GoodPair f t ↔ t ∈ Ioo 0 1 ∧
      ∀ ⦃a b : unitInterval⦄, a < t → t < b →
        (∃ s ∈ Ioo a t, f s < f t) ∧ (∃ u ∈ Ioo t b, f u < f t) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro a b ha hb
    exact ⟨leftBelow_of_leftGood h.2.1 a ha, rightBelow_of_rightGood h.2.2 b hb⟩
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_, ?_⟩
    · intro q hq
      obtain ⟨s, hs, hfs⟩ := (h (a := BrownianAux.ratTime q) (b := 1) hq ht.2).1
      exact exists_ratTime_of_lt_between f hs.1 hs.2 hfs
    · intro q hq
      obtain ⟨s, hs, hfs⟩ := (h (a := 0) (b := BrownianAux.ratTime q) ht.1 hq).2
      exact exists_ratTime_of_lt_between f hs.1 hs.2 hfs

private theorem measurableSet_twoSided :
    MeasurableSet {z : C(unitInterval, ℝ) × unitInterval | z.2 ∈ Ioo 0 1 ∧
      ∀ ⦃a b : unitInterval⦄, a < z.2 → z.2 < b →
        (∃ s ∈ Ioo a z.2, z.1 s < z.1 z.2) ∧
          (∃ u ∈ Ioo z.2 b, z.1 u < z.1 z.2)} := by
  rw [show {z : C(unitInterval, ℝ) × unitInterval | z.2 ∈ Ioo 0 1 ∧
      ∀ ⦃a b : unitInterval⦄, a < z.2 → z.2 < b →
        (∃ s ∈ Ioo a z.2, z.1 s < z.1 z.2) ∧
          (∃ u ∈ Ioo z.2 b, z.1 u < z.1 z.2)} =
      {z | GoodPair z.1 z.2} by
    ext z
    exact (goodPair_iff_twoSided z.1 z.2).symm]
  exact measurableSet_goodPair

/-- The Vervaat law at an independent uniform time has the two-sided-below property. -/
private theorem ae_twoSided_vervaatBridge_aux :
    ∀ᵐ z ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)),
    z.2 ∈ Ioo 0 1 ∧
      ∀ ⦃a b : unitInterval⦄, a < z.2 → z.2 < b →
        (∃ s ∈ Ioo a z.2, z.1 s < z.1 z.2) ∧
          (∃ u ∈ Ioo z.2 b, z.1 u < z.1 z.2) := by
  let F : C(unitInterval, ℝ) × unitInterval → C(unitInterval, ℝ) × unitInterval :=
    Prod.map BrownianAux.vervaatTotal id
  have hmap : ((BrownianBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)).map F =
      (VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
        (volume : Measure unitInterval) := by
    dsimp [F]
    calc
      _ = ((BrownianBridge.law : Measure C(unitInterval, ℝ)).map
          BrownianAux.vervaatTotal).prod ((volume : Measure unitInterval).map id) :=
        (Measure.map_prod_map _ _ BrownianAux.measurable_vervaatTotal measurable_id).symm
      _ = ((BrownianBridge.law : Measure C(unitInterval, ℝ)).map
          BrownianAux.vervaatTotal).prod (volume : Measure unitInterval) := by rw [Measure.map_id]
      _ = _ := congrArg (fun μ => μ.prod (volume : Measure unitInterval))
        BrownianAux.vervaatBridge_law_eq_map.symm
  have hmF : Measurable F := by
    dsimp [F]
    exact BrownianAux.measurable_vervaatTotal.prodMap measurable_id
  rw [← hmap, ae_map_iff hmF.aemeasurable measurableSet_twoSided]
  simpa only [F, Prod.map, id_eq] using ae_vervaatSource_twoSided

end BGW.ContinuumTrees.Coding
