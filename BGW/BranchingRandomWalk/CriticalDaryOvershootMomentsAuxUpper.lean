/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxMoments
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWeightedExit

/-!
# Private higher upper weight for critical `d`-ary fields

The exponential residual of the tilted Laplace step supplies the higher terminal weight. The
weighted upper-exit induction lives in `CriticalDaryReverseExitAuxWeightedExit`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalDaryOvershootMoments

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- Exponential residual of a symmetric Laplace law above a nonnegative threshold. -/
private theorem lintegral_upperResidual {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫⁻ u in Ioi t, ENNReal.ofReal (Real.exp (a / 2 * (u - t))) ∂laplaceLaw a) =
      2 * laplaceLaw a (Ioi t) := by
  rw [laplaceLaw_Ioi ha ht, laplaceLaw, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hpoint (u : ℝ) (hu : 0 ≤ u) :
      a / 2 * Real.exp (-a * |u|) * Real.exp (a / 2 * (u - t)) =
        (a / 2 * Real.exp (-(a / 2) * t)) * Real.exp (-(a / 2) * u) := by
    rw [abs_of_nonneg hu]
    calc
      _ = a / 2 * (Real.exp (-(a / 2) * u) * Real.exp (-(a / 2) * u)) *
          (Real.exp (a / 2 * u) * Real.exp (-(a / 2) * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2 <;> ring
      _ = _ := by
        have hcancel : Real.exp (-(a / 2) * u) * Real.exp (a / 2 * u) = 1 := by
          rw [← Real.exp_add]
          simp
        calc
          a / 2 * (Real.exp (-(a / 2) * u) * Real.exp (-(a / 2) * u)) *
              (Real.exp (a / 2 * u) * Real.exp (-(a / 2) * t)) =
              (a / 2 * Real.exp (-(a / 2) * t)) * Real.exp (-(a / 2) * u) *
                (Real.exp (-(a / 2) * u) * Real.exp (a / 2 * u)) := by ring
          _ = _ := by rw [hcancel, mul_one]
  have he : (fun u : ℝ => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
      ENNReal.ofReal (Real.exp (a / 2 * (u - t)))) =ᵐ[volume.restrict (Ioi t)]
      fun u => ENNReal.ofReal ((a / 2 * Real.exp (-(a / 2) * t)) *
        Real.exp (-(a / 2) * u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (hpoint u (ht.trans hu.le))
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(a / 2) < 0),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  · congr 1
    rw [show 2 * (Real.exp (-a * t) / 2) = Real.exp (-a * t) by ring]
    calc
      _ = Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t) := by
        field_simp [ha.ne']
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring
  · exact (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) t).const_mul _
  · exact ae_of_all _ fun _ => by positivity

/-- Twice the upper-exit potential in the box, with the higher terminal weight above it. -/
def higherUpperWeight (d : ℕ) (L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (z - L))) *
    ((Icc 0 L).indicator (fun y => 2 * ENNReal.ofReal (upperProfile
      (1 - sharedShiftCriticalTilt d) L y)) z +
      (Ioi L).indicator (fun y => ENNReal.ofReal
        (Real.exp ((1 - sharedShiftCriticalTilt d) / 2 * (y - L)))) z)

theorem measurable_higherUpperWeight (d : ℕ) (L : ℝ) :
    Measurable (higherUpperWeight d L) := by
  unfold higherUpperWeight upperProfile
  exact (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal
    (Real.exp (sharedShiftCriticalTilt d * (z - L))))).mul
    (((by fun_prop : Measurable (fun y : ℝ => 2 * ENNReal.ofReal
      ((1 + (1 - sharedShiftCriticalTilt d) * y) /
        (2 + (1 - sharedShiftCriticalTilt d) * L)))).indicator measurableSet_Icc).add
      ((by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp
        ((1 - sharedShiftCriticalTilt d) / 2 * (y - L))))).indicator measurableSet_Ioi))

theorem higherUpperWeight_of_mem {d : ℕ} {L x : ℝ} (hx : x ∈ Icc 0 L) :
    higherUpperWeight d L x =
      2 * upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L x := by
  have hnot : x ∉ Ioi L := not_lt.mpr hx.2
  simp [higherUpperWeight, upperWeight, upperBoundary, hx, hnot, mul_left_comm]

theorem higherUpperWeight_of_exit {d : ℕ} {L z : ℝ} (hz : L < z) :
    higherUpperWeight d L z = ENNReal.ofReal (Real.exp
      ((sharedShiftCriticalTilt d + (1 - sharedShiftCriticalTilt d) / 2) * (z - L))) := by
  have hbox : z ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hz
  have hupper : z ∈ Ioi L := hz
  simp only [higherUpperWeight, indicator_of_notMem hbox, indicator_of_mem hupper, zero_add]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_mul]

theorem higherUpperWeight_step (d : ℕ) (hd : 2 ≤ d) {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, higherUpperWeight d L (z + u)
      ∂intensity (sharedShiftCriticalDaryLaw d hd)) ≤ higherUpperWeight d L z := by
  let ρ := sharedShiftCriticalTilt d
  let a := 1 - ρ
  let R := sharedShiftCriticalDaryLaw d hd
  let f (u : ℝ) := (Icc 0 L).indicator
    (fun y => ENNReal.ofReal (upperProfile a L y)) (z + u)
  have hf : Measurable f := ((by unfold upperProfile; fun_prop : Measurable (fun y =>
      ENNReal.ofReal (upperProfile a L y))).indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  have ht : 0 ≤ L - z := sub_nonneg.mpr hz.2
  have hW (u : ℝ) : higherUpperWeight d L (z + u) =
      ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
        (2 * f u + (Ioi (L - z)).indicator
          (fun v => ENNReal.ofReal (Real.exp (a / 2 * (v - (L - z))))) u) := by
    have hroot : z + u - L = (z - L) + u := by ring
    have hupper : z + u ∈ Ioi L ↔ u ∈ Ioi (L - z) := by
      simp only [mem_Ioi]
      constructor <;> intro h <;> linarith
    simp [higherUpperWeight, f, ρ, a, hroot, indicator_apply, hupper, mul_ite,
      show (z - L) + u = u - (L - z) by ring]
  have hB (u : ℝ) : upperBoundary a L (z + u) =
      f u + (Ioi (L - z)).indicator 1 u := by
    by_cases hb : z + u ∈ Icc 0 L
    · have ht' : u ∉ Ioi (L - z) := fun h => by
        have hu : L - z < u := h
        linarith [hb.2]
      simp [f, upperBoundary, hb, ht']
    · have hiff : L - z < u ↔ L < z + u := by constructor <;> intro h <;> linarith
      dsimp only [f]
      rw [upperBoundary, ite_eq_right hb, indicator_of_notMem hb, zero_add]
      simp [indicator_apply, hiff]
  let g := (Ioi (L - z)).indicator
    (fun u => ENNReal.ofReal (Real.exp (a / 2 * (u - (L - z)))))
  have hg : Measurable g := (by fun_prop : Measurable (fun u =>
    ENNReal.ofReal (Real.exp (a / 2 * (u - (L - z)))))).indicator measurableSet_Ioi
  simp_rw [hW]
  change (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
      (2 * f u + g u) ∂intensity R) ≤ _
  have hc := criticalDaryLaw_isCriticalLaw d hd
  have hρa : CriticalLaw R d ρ a := hc
  have hf₂ : Measurable (fun u => 2 * f u) := measurable_const.mul hf
  change (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
    ((fun u => 2 * f u) + g) u ∂intensity R) ≤ _
  rw [hρa.lintegral_step (z - L) (hf₂.add hg)]
  simp only [Pi.add_apply]
  rw [lintegral_add_left hf₂, lintegral_const_mul _ hf]
  dsimp only [g]
  rw [lintegral_indicator measurableSet_Ioi,
    lintegral_upperResidual hρa.params.a_pos ht, ← mul_add,
    ← lintegral_indicator_one (μ := laplaceLaw a) measurableSet_Ioi, ← lintegral_add_left hf]
  simp_rw [← hB]
  rw [lintegral_upperBoundary hρa.params.a_pos hz, higherUpperWeight_of_mem hz]
  simp [upperWeight, upperBoundary, hz, ρ, a, mul_left_comm]

end BGW.BranchingRandomWalk.CriticalDaryOvershootMoments
