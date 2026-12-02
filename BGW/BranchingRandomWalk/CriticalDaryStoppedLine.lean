/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingale
import all BGW.BranchingRandomWalk.CriticalDaryStoppedLineAuxBarrier

/-!
# The critical `d`-ary stopped derivative martingale

For the critical deterministic `d`-ary shared-shift branching random walk started at zero, the
first strict descending line below `-t` carries the stopped derivative sum at the actual critical
tilt. The line, its count, and the translation to first-negative progeny are the law-free
interfaces of `CriticalBinaryStoppedLine`. Almost surely, every real line is finite and the
stopped sum converges to the critical `d`-ary generation derivative-martingale limit on the same
field.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- The derivative martingale stopped on the law-free `criticalStoppedLine`, in original
positions and at the critical `d`-ary tilt. It vanishes on the empty line and on the root
singleton for `t < 0`. Simultaneous line finiteness makes the `tsum` an ordinary finite sum
almost surely; otherwise, Mathlib assigns a nonsummable real `tsum` the value zero. The `_hd`
binder fixes the critical probabilistic domain. -/
@[nolint unusedArguments]
def criticalDaryStoppedDerivativeMartingale (d : ℕ) (_hd : 2 ≤ d) (t : ℝ)
    (ω : ReproductionField) : ℝ :=
  -(∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
    position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u)

private theorem position_start_eq_add_position_zero (t : ℝ) (ω : ReproductionField)
    (u : Address) : position t ω u = t + position 0 ω u := by
  rw [position_eq_add_sum_increments, position_eq_add_sum_increments]
  ring

private theorem ae_criticalDaryField (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by
      norm_num [offspringMean]
      exact_mod_cast (show 1 < d by omega)))
  have hu : (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map (fun ω => ω u) =
      sharedShiftCriticalDaryLaw d hd := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map (fun ω => (ω u).1) =
      Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu]
    exact sharedShiftLaw_map_fst _ _ _
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

private theorem ae_totalSurvivingProgeny_ne_top_dary (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      totalSurvivingProgeny x ω ≠ ⊤ := by
  by_cases hx : 0 ≤ x
  · have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
      norm_num [offspringMean]
      exact_mod_cast (show 1 < d by omega)
    have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
      simp [offspringMean]
    have hI : exponentialIntensity (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) = 1 :=
      (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    have : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d)) := isProbabilityMeasure_tiltedStepLaw_of_eq_one _ hI
    have hwalk : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)),
        firstNegative (walkPositions x ξ) ≠ ⊤ := by
      simpa only [sharedShiftCriticalDaryLaw, hmean] using
        critical_firstNegative_ne_top_ae (Measure.dirac d) hm hx
    exact ae_totalSurvivingProgeny_ne_top_of_tendsto _ x
      (tendsto_lintegral_card_survivingGeneration _
        (sharedShiftCriticalTilt_pos (by
          rw [ENNReal.toReal_natCast]
          exact_mod_cast (show 1 < d by omega))).le hI hwalk)
  · exact Filter.Eventually.of_forall fun ω => by
      rw [totalSurvivingProgeny_eq_zero_of_neg (lt_of_not_ge hx)]
      exact ENNReal.zero_ne_top

private theorem totalSurvivingProgeny_mono {x y : ℝ} (hxy : x ≤ y)
    (ω : ReproductionField) : totalSurvivingProgeny x ω ≤ totalSurvivingProgeny y ω := by
  unfold totalSurvivingProgeny
  apply ENNReal.tsum_le_tsum
  intro n
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  rw [mem_survivingGeneration] at hu ⊢
  refine ⟨hu.1, fun k => ?_⟩
  have hk := hu.2 k
  rw [position_start_eq_add_position_zero, position_start_eq_add_position_zero] at hk ⊢
  linarith

/-- Almost surely, every real first strict descending line is finite simultaneously for the
critical deterministic `d`-ary field. -/
theorem ae_criticalDaryStoppedLine_finite (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      ∀ t : ℝ, (criticalStoppedLine t ω).Finite := by
  have hfinite : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      ∀ n : ℕ, totalSurvivingProgeny n ω ≠ ⊤ :=
    ae_all_iff.mpr fun n => ae_totalSurvivingProgeny_ne_top_dary d hd n
  filter_upwards [ae_criticalDaryField d hd, hfinite] with ω hdary hfinite
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsurviving : totalSurvivingProgeny t ω ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinite n) (totalSurvivingProgeny_mono hn ω)
  have hcount : criticalStoppedLineCount t ω ≠ ⊤ := by
    rw [criticalStoppedLineCount_eq_firstNegativeProgeny,
      firstNegativeProgeny_eq_one_add_mul (by omega) hdary hsurviving]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (by finiteness) hsurviving⟩
  change (∑' u : Address,
    (criticalStoppedLine t ω).indicator (fun _ => (1 : ℝ≥0∞)) u) ≠ ⊤ at hcount
  apply (ENNReal.finite_const_le_of_tsum_ne_top hcount one_ne_zero).subset
  intro u hu
  simp [Set.indicator_of_mem hu]

/-- For real `t → ∞`, the stopped derivative sum converges almost surely to the
derivative-martingale limit on that same critical `d`-ary field. -/
theorem ae_tendsto_criticalDaryStoppedDerivativeMartingale (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun t : ℝ => criticalDaryStoppedDerivativeMartingale d hd t ω) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω)) := by
  refine CriticalDaryStoppedLine.stoppedDerivative_of_optional_projection d hd ?_
    (ae_criticalDaryStoppedLine_finite d hd)
  intro a Y ha hY hgen q
  exact CriticalDaryStoppedLine.stoppedBarrier_project d hd a Y ha hY hgen q
    ((ae_criticalDaryStoppedLine_finite d hd).mono fun ω h => h q)

end BGW.BranchingRandomWalk
