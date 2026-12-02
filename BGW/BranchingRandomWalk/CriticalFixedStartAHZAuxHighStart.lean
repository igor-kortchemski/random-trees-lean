/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxExitBase
public import BGW.BranchingRandomWalk.DerivativeMartingaleLeaf
import BGW.BranchingRandomWalk.AddressedNermanRatio
import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
import all BGW.BranchingRandomWalk.DerivativeMartingaleLeaf

/-!
# Almost-sure high-start limits on every descendant field

The almost-sure form of Lemma 15 of [AidekonHuZindy2013] for the critical binary walk, and its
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

/-- Lemma 15 of [AidekonHuZindy2013] in almost-sure form: for almost every critical binary field,
`ρ t e^{-ρ t} #𝓛[0]` from start `t` tends to `c* D` as `t → ∞`. The proof is that of
`tendstoInDistribution_criticalHighStartLeaf`, which derives convergence in distribution from
this almost-sure limit. -/
theorem ae_tendsto_criticalHighStartLeaf :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun t : ℝ => criticalHighStartLeaf t ω) atTop
        (𝓝 (criticalHighStartConstant * criticalDerivativeMartingaleLimit ω)) := by
  have hrho : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  filter_upwards [ae_tendsto_criticalStoppedDerivativeMartingale,
    AddressedNermanRatio.ae_addressedCritical_exponential_ratio_bridge,
    AddressedNermanRatio.ae_addressedCritical_remainder_ratio_bridge,
    ae_criticalStoppedLine_finite,
    AddressedNermanRatio.ae_addressedCritical_joint_acceptance_bridge]
      with ω hD hE hR hfin hjoint
  have htime : Tendsto (fun t : ℝ => criticalBinaryTilt * t) atTop atTop :=
    tendsto_id.const_mul_atTop hrho
  have hEt : Tendsto (fun t : ℝ =>
      (∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
        Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
        (criticalStoppedLineCount t ω).toReal) atTop
      (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2)) := by
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ hrho.ne'] using hE.comp htime
  have hRs : Tendsto (fun s : ℝ =>
      ((∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
        -(criticalBinaryTilt * position 0 ω u + s) *
          Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
        (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) / s) atTop
      (𝓝 0) := hR.div_atTop tendsto_id
  have hRt : Tendsto (fun t : ℝ =>
      ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
        -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
          Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
        (criticalStoppedLineCount t ω).toReal) / (criticalBinaryTilt * t)) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ hrho.ne'] using hRs.comp htime
  have hden := hEt.add hRt
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hlimpos : 0 < (Real.sqrt 2 - 1) / Real.sqrt 2 + 0 := by
    have := Real.one_lt_sqrt_two
    positivity
  have hden_event : ∀ᶠ x in 𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0), 0 < x :=
    eventually_gt_nhds hlimpos
  have hquot : Tendsto (fun t : ℝ =>
      criticalBinaryTilt * criticalStoppedDerivativeMartingale t ω /
        ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
          (criticalStoppedLineCount t ω).toReal +
        ((∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t) *
            Real.exp (criticalBinaryTilt * position 0 ω u + criticalBinaryTilt * t)) u) /
          (criticalStoppedLineCount t ω).toReal) / (criticalBinaryTilt * t))) atTop
      (𝓝 (criticalBinaryTilt * criticalDerivativeMartingaleLimit ω /
        ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0))) := by
    apply (hD.const_mul criticalBinaryTilt).div hden
    exact ne_of_gt hlimpos
  have hmain : Tendsto (fun t : ℝ => criticalHighStartLeaf t ω) atTop
      (𝓝 (criticalBinaryTilt * criticalDerivativeMartingaleLimit ω /
        ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0))) := by
    apply hquot.congr'
    filter_upwards [eventually_gt_atTop 0,
      hden.eventually hden_event] with t ht hd
    have hc : 0 < criticalStoppedLineCount t ω := by
      have hc' := hjoint.2.2.2.1 (criticalBinaryTilt * t) (mul_nonneg hrho.le ht.le)
      simpa only [mul_div_cancel_left₀ _ hrho.ne'] using hc'.2
    exact (criticalBinary_highStartLeaf_eq_components t ω ht (hfin t)
      (ENNReal.toReal_pos hc.ne' (criticalBinary_count_ne_top_of_finite t ω (hfin t))) hd.ne').symm
  have hvalue : criticalBinaryTilt * criticalDerivativeMartingaleLimit ω /
      ((Real.sqrt 2 - 1) / Real.sqrt 2 + 0) =
        Real.sqrt 2 * criticalDerivativeMartingaleLimit ω := by
    rw [criticalBinaryTilt_eq]
    have hsub : Real.sqrt 2 - 1 ≠ 0 := by
      rw [← criticalBinaryTilt_eq]
      exact hrho.ne'
    field_simp [hsub, hsqrt.ne']
    ring
  simpa only [criticalHighStartConstant_eq_sqrt_two, hvalue] using hmain

/-- The descendant field below a fixed address is a measurable function of the field. -/
theorem measurable_criticalDescendantField (u : Address) :
    Measurable (fun ω : ReproductionField => criticalDescendantField ω u) := by
  have h : (fun ω : ReproductionField => criticalDescendantField ω u) =
      fun ω v => ω (u ++ v) := funext fun ω => funext fun v => criticalDescendantField_apply ω u v
  rw [h]
  exact Measurable.of_eval fun v => measurable_pi_apply (u ++ v)

/-- The descendant field below a fixed address has the field law: the map `v ↦ u ++ v` is
injective. -/
theorem fieldLaw_map_criticalDescendantField (L : Measure Reproduction) [IsProbabilityMeasure L]
    (u : Address) :
    (fieldLaw L).map (fun ω => criticalDescendantField ω u) = fieldLaw L := by
  have h : (fun ω : ReproductionField => criticalDescendantField ω u) =
      fun ω v => ω (u ++ v) := funext fun ω => funext fun v => criticalDescendantField_apply ω u v
  rw [h]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Address => L) (f := fun v : Address => u ++ v) (List.append_right_injective u)

/-- Step K1 of the exit-subtree route: almost surely, simultaneously for every address `u`, the
high-start statistic of the descendant field below `u` converges to `c*` times its positive
derivative-martingale limit. -/
theorem ae_forall_tendsto_criticalHighStartLeaf_descendant :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u : Address,
      Tendsto (fun t : ℝ => criticalHighStartLeaf t (criticalDescendantField ω u)) atTop
        (𝓝 (criticalHighStartConstant *
          criticalDerivativeMartingaleLimit (criticalDescendantField ω u))) ∧
      0 < criticalDerivativeMartingaleLimit (criticalDescendantField ω u) := by
  rw [ae_all_iff]
  intro u
  have h := ae_tendsto_criticalHighStartLeaf.and ae_criticalDerivativeMartingaleLimit_pos
  rw [← fieldLaw_map_criticalDescendantField sharedShiftCriticalBinaryLaw u] at h
  exact ae_of_ae_map (measurable_criticalDescendantField u).aemeasurable h

/-- The high-start statistic of [AidekonHuZindy2013], Lemma 15, converges in probability: for
every `θ > 0`, `P(|ρ t e^{-ρ t} #𝓛[0] - c* D| > θ) → 0` as the start `t → ∞`. -/
theorem tendsto_measure_criticalHighStartLeaf_far {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t : ℝ => fieldLaw sharedShiftCriticalBinaryLaw {ω | θ <
      |criticalHighStartLeaf t ω - criticalHighStartConstant *
        criticalDerivativeMartingaleLimit ω|}) atTop (𝓝 0) := by
  set P := fieldLaw sharedShiftCriticalBinaryLaw
  let A : ℝ → Set ReproductionField := fun t => {ω | θ <
    |criticalHighStartLeaf t ω - criticalHighStartConstant * criticalDerivativeMartingaleLimit ω|}
  have hA (t : ℝ) : MeasurableSet (A t) := by
    have hm : Measurable (fun ω : ReproductionField => criticalHighStartLeaf t ω) :=
      measurable_criticalHighStartLeaf.comp (measurable_const.prodMk measurable_id)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (hm.sub (measurable_const.mul measurable_criticalDerivativeMartingaleLimit)))
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun t => (A t).indicator (1 : ReproductionField → ℝ≥0∞)) (f := 0) 1
    (Eventually.of_forall fun t => measurable_one.indicator (hA t))
    (Eventually.of_forall fun t => Eventually.of_forall fun ω =>
      Set.indicator_le_self (A t) (1 : ReproductionField → ℝ≥0∞) ω)
    (by simp)
    (by
      filter_upwards [ae_tendsto_criticalHighStartLeaf] with ω hω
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
theorem ae_forall_firstNegativeProgeny_descendant_ne_top :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u : Address, ∀ t : ℝ,
      firstNegativeProgeny t (criticalDescendantField ω u) ≠ ⊤ := by
  have h : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ t : ℝ,
      firstNegativeProgeny t ω ≠ ⊤ := by
    filter_upwards [ae_criticalStoppedLine_finite] with ω hfin t
    rw [← criticalStoppedLineCount_eq_firstNegativeProgeny]
    exact criticalBinary_count_ne_top_of_finite t ω (hfin t)
  rw [ae_all_iff]
  intro u
  have h' := h
  rw [← fieldLaw_map_criticalDescendantField sharedShiftCriticalBinaryLaw u] at h'
  exact ae_of_ae_map (measurable_criticalDescendantField u).aemeasurable h'

/-- At a positive start, the real first-lower-exit count is the high-start statistic times
`e^{ρ t} / (ρ t)`. -/
theorem firstNegativeProgeny_toReal_eq_criticalHighStartLeaf {t : ℝ} (ht : 0 < t)
    (ω : ReproductionField) :
    (firstNegativeProgeny t ω).toReal = criticalHighStartLeaf t ω *
      Real.exp (criticalBinaryTilt * t) / (criticalBinaryTilt * t) := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hs : 0 < criticalBinaryTilt * t := mul_pos hρ ht
  rw [criticalHighStartLeaf, eq_div_iff hs.ne']
  have hexp : Real.exp (-criticalBinaryTilt * t) * Real.exp (criticalBinaryTilt * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc (firstNegativeProgeny t ω).toReal * (criticalBinaryTilt * t)
      = criticalBinaryTilt * t * (firstNegativeProgeny t ω).toReal *
          (Real.exp (-criticalBinaryTilt * t) * Real.exp (criticalBinaryTilt * t)) := by
        rw [hexp]
        ring
    _ = _ := by ring

/-- On the event `|stat_t - c* D| ≤ θ`, the real count from a positive start `t` lies within
`θ e^{ρ t} / (ρ t)` of `c* D e^{ρ t} / (ρ t)`. -/
theorem abs_firstNegativeProgeny_toReal_sub_le {t θ : ℝ} (ht : 0 < t) {ω : ReproductionField}
    (h : |criticalHighStartLeaf t ω - criticalHighStartConstant *
      criticalDerivativeMartingaleLimit ω| ≤ θ) :
    |(firstNegativeProgeny t ω).toReal - criticalHighStartConstant *
        criticalDerivativeMartingaleLimit ω * Real.exp (criticalBinaryTilt * t) /
          (criticalBinaryTilt * t)| ≤
      θ * Real.exp (criticalBinaryTilt * t) / (criticalBinaryTilt * t) := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hs : 0 < criticalBinaryTilt * t := mul_pos hρ ht
  have hk : 0 < Real.exp (criticalBinaryTilt * t) / (criticalBinaryTilt * t) := by positivity
  rw [firstNegativeProgeny_toReal_eq_criticalHighStartLeaf ht]
  calc |criticalHighStartLeaf t ω * Real.exp (criticalBinaryTilt * t) /
          (criticalBinaryTilt * t) - criticalHighStartConstant *
          criticalDerivativeMartingaleLimit ω * Real.exp (criticalBinaryTilt * t) /
          (criticalBinaryTilt * t)|
      = |criticalHighStartLeaf t ω - criticalHighStartConstant *
          criticalDerivativeMartingaleLimit ω| *
          (Real.exp (criticalBinaryTilt * t) / (criticalBinaryTilt * t)) := by
        rw [← abs_of_pos hk, ← abs_mul]
        congr 1
        ring
    _ ≤ θ * (Real.exp (criticalBinaryTilt * t) / (criticalBinaryTilt * t)) :=
        mul_le_mul_of_nonneg_right h hk.le
    _ = _ := by ring

end BGW.BranchingRandomWalk
