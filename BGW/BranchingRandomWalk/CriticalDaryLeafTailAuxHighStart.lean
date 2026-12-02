/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxHighStart
import BGW.BranchingRandomWalk.CriticalDaryStoppedLine
import BGW.BranchingRandomWalk.CriticalDaryNermanRatios
import all BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleLeaf
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxExitBase

/-!
# Almost-sure high-start limits on every descendant field

The almost-sure form of Lemma 15 of [AidekonHuZindy2013] for the critical `d`-ary walk, and its
transfer to the descendant field of every address. The descendant fields have the field law, so
countably many null sets suffice. This is step K1 of the exit-subtree route of the fixed-start
assembly.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Lemma 15 in almost-sure form for the critical `d`-ary high-start statistic. -/
private theorem ae_tendsto_criticalDaryHighStartLeaf (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun t : ℝ => criticalDaryHighStartLeaf d hd t ω) atTop
        (𝓝 (criticalDaryHighStartConstant d hd *
          criticalDaryDerivativeMartingaleLimit d hd ω)) := by
  have hrho : 0 < sharedShiftCriticalTilt d :=
    sharedShiftCriticalTilt_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  filter_upwards [ae_tendsto_criticalDaryStoppedDerivativeMartingale d hd,
    ae_tendsto_criticalDaryTiltOneStoppedLineExponentialAverage d hd,
    ae_tendsto_criticalDaryTiltOneStoppedLineRemainderAverage d hd,
    ae_criticalDaryStoppedLine_finite d hd,
    ae_criticalDaryTiltOneStoppedLineCount_finite_and_pos d hd]
      with ω hD hE hR hfin hjoint
  have htime : Tendsto (fun t : ℝ => sharedShiftCriticalTilt d * t) atTop atTop :=
    tendsto_id.const_mul_atTop hrho
  have hEt : Tendsto (fun t : ℝ =>
      criticalDaryTiltOneStoppedLineExponentialAverage d (sharedShiftCriticalTilt d * t) ω)
      atTop (𝓝 (criticalDaryNermanRatioLimit d hd)) := hE.comp htime
  have hRs : Tendsto (fun s : ℝ =>
      criticalDaryTiltOneStoppedLineRemainderAverage d s ω / s) atTop (𝓝 0) :=
    hR.div_atTop tendsto_id
  have hRt : Tendsto (fun t : ℝ =>
      criticalDaryTiltOneStoppedLineRemainderAverage d (sharedShiftCriticalTilt d * t) ω /
        (sharedShiftCriticalTilt d * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hRs.comp htime
  have hden := hEt.add hRt
  have hlimpos : 0 < criticalDaryNermanRatioLimit d hd + 0 := by
    rw [criticalDaryNermanRatioLimit_eq]
    positivity
  have hden_event : ∀ᶠ x in 𝓝 (criticalDaryNermanRatioLimit d hd + 0), 0 < x :=
    eventually_gt_nhds hlimpos
  have hquot : Tendsto (fun t : ℝ =>
      sharedShiftCriticalTilt d * criticalDaryStoppedDerivativeMartingale d hd t ω /
        (criticalDaryTiltOneStoppedLineExponentialAverage d
          (sharedShiftCriticalTilt d * t) ω +
        criticalDaryTiltOneStoppedLineRemainderAverage d (sharedShiftCriticalTilt d * t) ω /
          (sharedShiftCriticalTilt d * t))) atTop
      (𝓝 (sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
        (criticalDaryNermanRatioLimit d hd + 0))) := by
    apply (hD.const_mul (sharedShiftCriticalTilt d)).div hden
    exact ne_of_gt hlimpos
  have hmain : Tendsto (fun t : ℝ => criticalDaryHighStartLeaf d hd t ω) atTop
      (𝓝 (sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
        (criticalDaryNermanRatioLimit d hd + 0))) := by
    apply hquot.congr'
    filter_upwards [eventually_gt_atTop 0, hden.eventually hden_event] with t ht hdenom
    have hc : 0 < criticalStoppedLineCount t ω := by
      have hc' := hjoint.2 (sharedShiftCriticalTilt d * t) (mul_nonneg hrho.le ht.le)
      simpa only [criticalDaryTiltOneStoppedLineCount,
        mul_div_cancel_left₀ _ hrho.ne'] using hc'
    exact (daryDerivativeLeaf_highStartLeaf_eq_components d hd t ω ht (hfin t)
      (ENNReal.toReal_pos hc.ne' (daryDerivativeLeaf_count_ne_top_of_finite t ω (hfin t)))
      hdenom.ne').symm
  have hconst : sharedShiftCriticalTilt d * (1 - sharedShiftCriticalTilt d) /
      sharedShiftCriticalRate d = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [show sharedShiftCriticalRate d =
      (1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d by
        rw [sharedShiftCriticalTilt_eq]; ring]
    exact criticalDary_criticalConstant_eq_sqrt d
  have hvalue : sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
      (criticalDaryNermanRatioLimit d hd + 0) =
        Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) *
          criticalDaryDerivativeMartingaleLimit d hd ω := by
    rw [criticalDaryNermanRatioLimit_eq]
    calc
      sharedShiftCriticalTilt d * criticalDaryDerivativeMartingaleLimit d hd ω /
          (sharedShiftCriticalRate d / (1 - sharedShiftCriticalTilt d) + 0) =
        (sharedShiftCriticalTilt d * (1 - sharedShiftCriticalTilt d) /
          sharedShiftCriticalRate d) * criticalDaryDerivativeMartingaleLimit d hd ω := by
            field_simp [ha.ne', hrate.ne']
            ring
      _ = _ := by rw [hconst]
  simpa only [criticalDaryHighStartConstant_eq_sqrt, hvalue] using hmain

/-- Step K1 of the exit-subtree route: almost surely, simultaneously for every address `u`, the
high-start statistic of the descendant field below `u` converges to `c*` times its positive
derivative-martingale limit. -/
private theorem ae_forall_tendsto_criticalDaryHighStartLeaf_descendant (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ u : Address,
      Tendsto (fun t : ℝ => criticalDaryHighStartLeaf d hd t (criticalDescendantField ω u)) atTop
        (𝓝 (criticalDaryHighStartConstant d hd *
          criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u))) ∧
      0 < criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u) := by
  rw [ae_all_iff]
  intro u
  have h := (ae_tendsto_criticalDaryHighStartLeaf d hd).and
    (ae_criticalDaryDerivativeMartingaleLimit_pos d hd)
  rw [← fieldLaw_map_criticalDescendantField (sharedShiftCriticalDaryLaw d hd) u] at h
  exact ae_of_ae_map (measurable_criticalDescendantField u).aemeasurable h

/-- The high-start statistic of [AidekonHuZindy2013], Lemma 15, converges in probability: for
every `θ > 0`, `P(|ρ t e^{-ρ t} #𝓛[0] - c* D| > θ) → 0` as the start `t → ∞`. -/
private theorem tendsto_measure_criticalDaryHighStartLeaf_far (d : ℕ) (hd : 2 ≤ d) {θ : ℝ} (hθ
  : 0 < θ) :
    Tendsto (fun t : ℝ => fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | θ <
      |criticalDaryHighStartLeaf d hd t ω - criticalDaryHighStartConstant d hd *
        criticalDaryDerivativeMartingaleLimit d hd ω|}) atTop (𝓝 0) := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  let A : ℝ → Set ReproductionField := fun t => {ω | θ <
    |criticalDaryHighStartLeaf d hd t ω - criticalDaryHighStartConstant d hd *
      criticalDaryDerivativeMartingaleLimit d hd ω|}
  have hA (t : ℝ) : MeasurableSet (A t) := by
    have hm : Measurable (fun ω : ReproductionField => criticalDaryHighStartLeaf d hd t ω) :=
      (measurable_criticalDaryHighStartLeaf d hd).comp (measurable_const.prodMk measurable_id)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (hm.sub (measurable_const.mul (measurable_criticalDaryDerivativeMartingaleLimit d hd))))
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun t => (A t).indicator (1 : ReproductionField → ℝ≥0∞)) (f := 0) 1
    (Eventually.of_forall fun t => measurable_one.indicator (hA t))
    (Eventually.of_forall fun t => Eventually.of_forall fun ω =>
      Set.indicator_le_self (A t) (1 : ReproductionField → ℝ≥0∞) ω)
    (by simp)
    (by
      filter_upwards [(ae_tendsto_criticalDaryHighStartLeaf d hd)] with ω hω
      have hev : ∀ᶠ t in atTop, ω ∉ A t := by
        have h := (tendsto_iff_norm_sub_tendsto_zero.mp hω).eventually
          (gt_mem_nhds hθ)
        filter_upwards [h] with t ht
        simp only [A, Set.mem_ofPred_eq, not_lt]
        exact ht.le
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hev] with t ht
        simp [Set.indicator_of_notMem ht]))
  simp only [lintegral_zero, Pi.zero_apply] at hlim
  refine hlim.congr fun t => ?_
  exact lintegral_indicator_one (hA t)

/-- Almost surely, simultaneously for every address `u` and every start `t`, the descendant field
below `u` has finitely many first strict lower exits from `t`. -/
private theorem ae_forall_criticalDaryFirstNegativeProgeny_descendant_ne_top (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ u : Address, ∀ t : ℝ,
      firstNegativeProgeny t (criticalDescendantField ω u) ≠ ⊤ := by
  have h : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ t : ℝ,
      firstNegativeProgeny t ω ≠ ⊤ := by
    filter_upwards [(ae_criticalDaryStoppedLine_finite d hd)] with ω hfin t
    rw [← criticalStoppedLineCount_eq_firstNegativeProgeny]
    exact daryDerivativeLeaf_count_ne_top_of_finite t ω (hfin t)
  rw [ae_all_iff]
  intro u
  have h' := h
  rw [← fieldLaw_map_criticalDescendantField (sharedShiftCriticalDaryLaw d hd) u] at h'
  exact ae_of_ae_map (measurable_criticalDescendantField u).aemeasurable h'

/-- At a positive start, the real first-lower-exit count is the high-start statistic times
`e^{ρ t} / (ρ t)`. -/
private theorem criticalDaryFirstNegativeProgeny_toReal_eq_highStartLeaf (d : ℕ) (hd : 2 ≤ d)
  {t : ℝ} (ht : 0 < t)
    (ω : ReproductionField) :
    (firstNegativeProgeny t ω).toReal = criticalDaryHighStartLeaf d hd t ω *
      Real.exp (sharedShiftCriticalTilt d * t) / (sharedShiftCriticalTilt d * t) := by
  have hρ : 0 < sharedShiftCriticalTilt d := sharedShiftCriticalTilt_pos (by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega))
  have hs : 0 < sharedShiftCriticalTilt d * t := mul_pos hρ ht
  rw [criticalDaryHighStartLeaf, eq_div_iff hs.ne']
  have hexp : Real.exp (-sharedShiftCriticalTilt d * t) * Real.exp (sharedShiftCriticalTilt d *
    t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc (firstNegativeProgeny t ω).toReal * (sharedShiftCriticalTilt d * t)
      = sharedShiftCriticalTilt d * t * (firstNegativeProgeny t ω).toReal *
          (Real.exp (-sharedShiftCriticalTilt d * t) * Real.exp (sharedShiftCriticalTilt d *
            t)) := by
        rw [hexp]
        ring
    _ = _ := by ring

/-- On the event `|stat_t - c* D| ≤ θ`, the real count from a positive start `t` lies within
`θ e^{ρ t} / (ρ t)` of `c* D e^{ρ t} / (ρ t)`. -/
private theorem abs_criticalDaryFirstNegativeProgeny_toReal_sub_le (d : ℕ) (hd : 2 ≤ d) {t θ :
  ℝ} (ht : 0 < t) {ω : ReproductionField}
    (h : |criticalDaryHighStartLeaf d hd t ω - criticalDaryHighStartConstant d hd *
      criticalDaryDerivativeMartingaleLimit d hd ω| ≤ θ) :
    |(firstNegativeProgeny t ω).toReal - criticalDaryHighStartConstant d hd *
        criticalDaryDerivativeMartingaleLimit d hd ω * Real.exp (sharedShiftCriticalTilt d * t) /
          (sharedShiftCriticalTilt d * t)| ≤
      θ * Real.exp (sharedShiftCriticalTilt d * t) / (sharedShiftCriticalTilt d * t) := by
  have hρ : 0 < sharedShiftCriticalTilt d := sharedShiftCriticalTilt_pos (by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega))
  have hs : 0 < sharedShiftCriticalTilt d * t := mul_pos hρ ht
  have hk : 0 < Real.exp (sharedShiftCriticalTilt d * t) / (sharedShiftCriticalTilt d * t) :=
    by positivity
  rw [criticalDaryFirstNegativeProgeny_toReal_eq_highStartLeaf d hd ht]
  calc |criticalDaryHighStartLeaf d hd t ω * Real.exp (sharedShiftCriticalTilt d * t) /
          (sharedShiftCriticalTilt d * t) - criticalDaryHighStartConstant d hd *
          criticalDaryDerivativeMartingaleLimit d hd ω * Real.exp (sharedShiftCriticalTilt d * t) /
          (sharedShiftCriticalTilt d * t)|
      = |criticalDaryHighStartLeaf d hd t ω - criticalDaryHighStartConstant d hd *
          criticalDaryDerivativeMartingaleLimit d hd ω| *
          (Real.exp (sharedShiftCriticalTilt d * t) / (sharedShiftCriticalTilt d * t)) := by
        rw [← abs_of_pos hk, ← abs_mul]
        congr 1
        ring
    _ ≤ θ * (Real.exp (sharedShiftCriticalTilt d * t) / (sharedShiftCriticalTilt d * t)) :=
        mul_le_mul_of_nonneg_right h hk.le
    _ = _ := by ring

end BGW.BranchingRandomWalk
