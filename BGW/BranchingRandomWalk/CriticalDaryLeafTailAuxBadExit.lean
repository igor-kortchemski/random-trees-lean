/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.UpperExitIndependence
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxHighStart
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxLowerExit

/-!
# Exits whose descendant fields are far from the high-start limit

At the AHZ barrier `L_{n,A}`, the probability that some first strict upper exit `u` has a
descendant field whose high-start statistic at the start `V(u)` is farther than `θ` from `c* D`
is negligible at the scale `n (log n)²`. This is the bound on `E(L_{n,A})^c` in the proof of
Theorem 2(i) of [AidekonHuZindy2013], with the almost-sure form of Lemma 15 in place of
Skorokhod's representation (step K6 of the exit-subtree route, first part).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The event that some first strict upper exit of the barriers `0` and `L` has a descendant field
whose high-start statistic at the exit position is farther than `θ` from `c*` times its
derivative-martingale limit. -/
private def criticalDaryBadHighStartExitEvent (d : ℕ) (hd : 2 ≤ d) (θ L x : ℝ) : Set
  ReproductionField :=
  {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ θ <
    |criticalDaryHighStartLeaf d hd (position x ω u) (criticalDescendantField ω u) -
      criticalDaryHighStartConstant d hd *
        criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u)|}

/-- `P(E(L)^c) ≤ E[H(L)] · ε` once every start `t > L` has `P(|stat_t - c* D| > θ) ≤ ε`. -/
private theorem measure_criticalDaryBadHighStartExitEvent_le (d : ℕ) (hd : 2 ≤ d) (θ L x : ℝ)
  {ε : ℝ≥0∞}
    (hε : ∀ t, L < t → fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | θ <
      |criticalDaryHighStartLeaf d hd t ω - criticalDaryHighStartConstant d hd *
        criticalDaryDerivativeMartingaleLimit d hd ω|} ≤ ε) :
    fieldLaw (sharedShiftCriticalDaryLaw d hd) (criticalDaryBadHighStartExitEvent d hd θ L x) ≤
      ε * ∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  let B : Set (ℝ × ReproductionField) := {p | θ < |criticalDaryHighStartLeaf d hd p.1 p.2 -
    criticalDaryHighStartConstant d hd * criticalDaryDerivativeMartingaleLimit d hd p.2|}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_criticalDaryHighStartLeaf d hd).sub
        (measurable_const.mul ((measurable_criticalDaryDerivativeMartingaleLimit d hd).comp
          measurable_snd))))
  let F : ℝ → ReproductionField → ℝ≥0∞ := fun t ω' => B.indicator 1 (t, ω')
  have hF : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = B.indicator 1 := by
      funext p
      rfl
    rw [this]
    exact measurable_one.indicator hB
  have hFt (t : ℝ) : ∫⁻ ω', F t ω' ∂P = P {ω | θ <
      |criticalDaryHighStartLeaf d hd t ω - criticalDaryHighStartConstant d hd *
        criticalDaryDerivativeMartingaleLimit d hd ω|} := by
    have hs : MeasurableSet {ω : ReproductionField | θ <
        |criticalDaryHighStartLeaf d hd t ω - criticalDaryHighStartConstant d hd *
          criticalDaryDerivativeMartingaleLimit d hd ω|} :=
      measurable_prodMk_left hB
    rw [← lintegral_indicator_one hs]
    rfl
  have hbound := lintegral_tsum_upperExit_descendant_le_general (sharedShiftCriticalDaryLaw d
    hd) L x hF (c := ε)
    (fun t ht => (hFt t).trans_le (hε t ht))
  have hsum : Measurable (fun ω : ReproductionField => ∑' u : Address,
      (upperExitEvent L x u).indicator
        (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω) := by
    refine Measurable.tsum fun u => ?_
    have hEu : MeasurableSet (upperExitEvent L x u) := measurableSet_upperExitEvent L x u
    exact (hF.comp ((measurable_position x u).prodMk
      (measurable_criticalDescendantField u))).indicator hEu
  refine le_trans ?_ hbound
  refine (measure_mono fun ω hω => ?_).trans
    ((meas_ge_le_lintegral_div hsum.aemeasurable one_ne_zero ENNReal.one_ne_top).trans_eq
      (by rw [div_one]))
  obtain ⟨u, hu, hfar⟩ := hω
  simp only [Set.mem_ofPred_eq]
  refine le_trans ?_ (ENNReal.le_tsum u)
  rw [Set.indicator_of_mem hu]
  have hmem : (position x ω u, criticalDescendantField ω u) ∈ B := hfar
  simp [F, Set.indicator_of_mem hmem]

/-- The bound on `E(L_{n,A})^c` at the scale of the leaf tail: for every `A` and `θ > 0`,
`n (log n)² P(E(L_{n,A})^c) → 0`, where `E(L)^c` is `criticalDaryBadHighStartExitEvent d hd θ L
  x`. -/
private theorem tendsto_normalized_measure_criticalDaryBadHighStartExitEvent (d : ℕ) (hd : 2 ≤
  d) {x : ℝ} (hx : 0 ≤ x) (A : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)
        (criticalDaryBadHighStartExitEvent d hd θ (criticalDaryAhzBarrier d n A) x)).toReal)
          atTop (𝓝 0) := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  obtain ⟨C, hC, hH⟩ := criticalDaryAbsorbedAtLevel_expectation_le d hd
  have hρ : 0 < sharedShiftCriticalTilt d := sharedShiftCriticalTilt_pos (by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega))
  set ρ := sharedShiftCriticalTilt d with hρdef
  set K : ℝ := 2 * (C * (1 + ρ * x) * Real.exp (ρ * x) * Real.exp A) with hKdef
  have hK : 0 < K := by positivity
  have hfar := tendsto_measure_criticalDaryHighStartLeaf_far d hd hθ
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro b hb
  have hεpos : 0 < b / (2 * K) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_order.1 hfar).2 (ENNReal.ofReal (b / (2 * K))) (by simpa using hεpos))
  have hratio := tendsto_log_div_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd A
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd A).eventually_ge_atTop 1,
    (tendsto_criticalDaryAhzBarrier d hd A).eventually_ge_atTop x,
    (tendsto_criticalDaryAhzBarrier d hd A).eventually_ge_atTop T,
    hratio.eventually (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with n hn hL hxL hTL hr
  set L := criticalDaryAhzBarrier d n A with hLdef
  have hℓ : 0 < ρ * L := lt_of_lt_of_le zero_lt_one hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbad := measure_criticalDaryBadHighStartExitEvent_le d hd θ L x (ε := ENNReal.ofReal (b
    / (2 * K)))
    (fun t ht => (hT t (hTL.trans ht.le)).le)
  have hHL := hH L x hL hx hxL
  have hle : P (criticalDaryBadHighStartExitEvent d hd θ L x) ≤ ENNReal.ofReal (b / (2 * K) *
      (C * (1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L))) := by
    rw [ENNReal.ofReal_mul hεpos.le]
    exact hbad.trans (by gcongr)
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hexp : Real.exp (ρ * L) = n * Real.log n * Real.exp (-A) :=
    exp_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd hn A
  have hr' : Real.log n / (ρ * L) ≤ 2 := hr
  calc (n * Real.log n ^ 2) * (P (criticalDaryBadHighStartExitEvent d hd θ L x)).toReal
      ≤ (n * Real.log n ^ 2) * (b / (2 * K) *
          (C * (1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L))) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = b / (2 * K) * (C * (1 + ρ * x) * Real.exp (ρ * x) * Real.exp A) *
          (Real.log n / (ρ * L)) := by
        rw [mul_sub, Real.exp_sub, hexp, Real.exp_neg]
        field_simp
    _ ≤ b / (2 * K) * (C * (1 + ρ * x) * Real.exp (ρ * x) * Real.exp A) * 2 := by
        gcongr
    _ = b / 2 := by
        rw [hKdef]
        field_simp
    _ < b := by linarith

end BGW.BranchingRandomWalk
