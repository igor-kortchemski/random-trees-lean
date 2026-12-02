/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingale
import BGW.Analysis.RegularVariation.CauchyTail
import BGW.BranchingRandomWalk.CriticalDaryDerivativeTailAuxNormalization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Cauchy tails of the critical `d`-ary derivative martingale

The critical `d`-ary derivative-martingale limit `D` has strict Cauchy tail
`s P(D > s) → 1 / sharedShiftCriticalTilt d` and an integrable square root, although `D`
itself has infinite first moment. At `d = 2`, the tail constant is `√2 + 1`; at `d = 3`, it is
`1 / (√6 - 2)`. This is the critical `d`-ary case of [AidekonHuZindy2013], equation (7.13),
which quotes Buraczewski's Theorem 1.2; there `∂W∞ = ρ D` with
`ρ = sharedShiftCriticalTilt d`.

The proof follows the critical `d`-ary travelling-wave route. The smoothing-transform equation of
the Laplace transform of `D` becomes, in logarithmic coordinates, a first-order system whose
critical-wave asymptotics give a first-order Laplace remainder limit `c`. The
multiplicative-martingale argument of Biggins--Kyprianou, Proposition 13, normalizes
`c ρ = 1`. The generic Tauberian corollary
`BGW.Analysis.RegularVariation.tendsto_mul_measureReal_Ioi_of_laplace_remainder` then gives the
strict tail, and a layer-cake estimate gives the square root.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

variable (d : ℕ) (hd : 2 ≤ d)

local notation "𝐏" => fieldLaw (sharedShiftCriticalDaryLaw d hd)
local notation "𝐃" => criticalDaryDerivativeMartingaleLimit d hd

private theorem ae_map_limit_nonneg : ∀ᵐ y ∂𝐏.map 𝐃, 0 ≤ y :=
  (ae_map_iff (measurable_criticalDaryDerivativeMartingaleLimit d hd).aemeasurable
    measurableSet_Ici).mpr
    ((ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun _ h => h.le)

/-- The upper tail of the critical `d`-ary derivative-martingale limit is of strict Cauchy order,
with explicit constant `1/sharedShiftCriticalTilt d`. The event is strict. -/
theorem tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)) := by
  have hc : 0 < 1 / sharedShiftCriticalTilt d :=
    one_div_pos.mpr (sharedShiftCriticalTilt_pos (by
      simp only [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have h := BGW.Analysis.RegularVariation.tendsto_mul_measureReal_Ioi_of_laplace_remainder
    (ae_map_limit_nonneg d hd) hc (tendsto_criticalDaryDerivativeLaplace_remainder d hd)
  refine h.congr fun x => ?_
  rw [map_measureReal_apply (measurable_criticalDaryDerivativeMartingaleLimit d hd)
    measurableSet_Ioi]
  rfl

/-- Layer cake: a law on the nonnegative half line with an eventual `C / x` strict tail has an
integrable square root. -/
private theorem integrable_sqrt_of_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C x₀ : ℝ} (hx₀ : 0 < x₀) (hT : ∀ x, x₀ ≤ x → μ.real (Ioi x) ≤ C / x) :
    Integrable Real.sqrt μ := by
  refine ⟨Real.continuous_sqrt.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => Real.sqrt_nonneg y),
    lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun y => Real.sqrt_nonneg y)
      Real.continuous_sqrt.aemeasurable]
  have ha : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀
  let g : ℝ → ℝ≥0∞ := fun t => (Ioc 0 (Real.sqrt x₀)).indicator 1 t +
    (Ioi (Real.sqrt x₀)).indicator (fun t => ENNReal.ofReal (C * t ^ (-2 : ℝ))) t
  have hg (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : μ {y | t < Real.sqrt y} ≤ g t := by
    have ht0 : 0 < t := ht
    by_cases hta : t ≤ Real.sqrt x₀
    · simp only [g, indicator_of_mem (show t ∈ Ioc 0 (Real.sqrt x₀) from ⟨ht0, hta⟩),
        indicator_of_notMem (show t ∉ Ioi (Real.sqrt x₀) from not_lt.mpr hta), Pi.one_apply,
        add_zero]
      exact prob_le_one
    · replace hta := lt_of_not_ge hta
      simp only [g, indicator_of_notMem (show t ∉ Ioc 0 (Real.sqrt x₀) from
          fun h => absurd h.2 (not_le.mpr hta)),
        indicator_of_mem (show t ∈ Ioi (Real.sqrt x₀) from hta), zero_add]
      have hsub : {y | t < Real.sqrt y} ⊆ Ioi (t ^ 2) := fun y hy =>
        (Real.lt_sqrt ht0.le).mp hy
      have hx : x₀ ≤ t ^ 2 := by
        have h₁ := Real.sq_sqrt hx₀.le
        nlinarith
      calc μ {y | t < Real.sqrt y} ≤ μ (Ioi (t ^ 2)) := measure_mono hsub
        _ = ENNReal.ofReal (μ.real (Ioi (t ^ 2))) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C / t ^ 2) := ENNReal.ofReal_le_ofReal (hT _ hx)
        _ = ENNReal.ofReal (C * t ^ (-2 : ℝ)) := by
          rw [Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi (Real.sqrt x₀)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul C
  calc ∫⁻ t in Ioi 0, μ {y | t < Real.sqrt y} ≤ ∫⁻ t in Ioi 0, g t :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg))
    _ ≤ ∫⁻ t, g t := setLIntegral_le_lintegral _ _
    _ = volume (Ioc 0 (Real.sqrt x₀)) +
          ∫⁻ t in Ioi (Real.sqrt x₀), ENNReal.ofReal (C * t ^ (-2 : ℝ)) := by
        rw [lintegral_add_left (measurable_one.indicator measurableSet_Ioc),
          lintegral_indicator_one measurableSet_Ioc, lintegral_indicator measurableSet_Ioi]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top,
        hint.lintegral_lt_top⟩

/-- The square root of the critical `d`-ary derivative-martingale limit is integrable under its
branching-field law, although the limit itself has infinite first moment. -/
theorem integrable_sqrt_criticalDaryDerivativeMartingaleLimit (d : ℕ) (hd : 2 ≤ d) :
    Integrable (fun ω => Real.sqrt (criticalDaryDerivativeMartingaleLimit d hd ω))
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)) := by
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    ((tendsto_mul_criticalDaryDerivativeMartingaleLimit_tail d hd).eventually
      (gt_mem_nhds (lt_add_one (1 / sharedShiftCriticalTilt d))))
  have hT : ∀ x, max x₁ 1 ≤ x →
      ((fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
        (criticalDaryDerivativeMartingaleLimit d hd)).real (Ioi x) ≤
        (1 / sharedShiftCriticalTilt d + 1) / x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hx)
    have h := hx₁ x ((le_max_left _ _).trans hx)
    have hpre : (criticalDaryDerivativeMartingaleLimit d hd) ⁻¹' Ioi x =
        {ω | x < (criticalDaryDerivativeMartingaleLimit d hd) ω} := rfl
    rw [map_measureReal_apply (measurable_criticalDaryDerivativeMartingaleLimit d hd)
      measurableSet_Ioi,
      hpre, le_div_iff₀ hx0, mul_comm]
    exact h.le
  have h := integrable_sqrt_of_tail_le (μ := (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
    (criticalDaryDerivativeMartingaleLimit d hd))
    (lt_of_lt_of_le one_pos (le_max_right x₁ 1)) hT
  exact (integrable_map_measure Real.continuous_sqrt.aestronglyMeasurable
    (measurable_criticalDaryDerivativeMartingaleLimit d hd).aemeasurable).mp h

end BGW.BranchingRandomWalk
