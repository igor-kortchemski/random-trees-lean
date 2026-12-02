/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxIntegrability
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernelConstruction
import BGW.Probability.TimeChange.LogJumpGeneratorAuxDynkin
public import BGW.Probability.JumpHold

/-!
# Normalized jump generator of the [BertoinKortchemski2016] cemetery process

The interpolated generator is an integral against the unnormalized jump measure. Normalizing the
destination row and multiplying by its total rate recovers precisely this integral.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private theorem fraction_nonneg' (n : ℕ) (x : ℝ) : 0 ≤ interpFraction n x := by
  have hx : 0 ≤ (n : ℝ) * Real.exp x := by positivity
  exact Nat.zero_le_self_sub_floor hx

private theorem fraction_le_one' (n : ℕ) (x : ℝ) : interpFraction n x ≤ 1 :=
  (Nat.self_sub_floor_lt_one ((n : ℝ) * Real.exp x)).le

private theorem integrable_interp_sub (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (n : ℕ) (x : ℝ) :
    Integrable (fun y => f (x + y) - f x) (interpJumpMeasure data n x) := by
  let _ : IsMarkovKernel data.P := hdata.1
  have h₀ := integrable_logRatioJumpLaw_sub data hdata f hf (interpFloor n x) x
  have h₁ := integrable_logRatioJumpLaw_sub data hdata f hf (interpFloor n x + 1) x
  rw [interpJumpMeasure]
  exact (h₀.smul_measure ENNReal.ofReal_ne_top).add_measure
    (h₁.smul_measure ENNReal.ofReal_ne_top)

/-- Express the interpolated generator with its unnormalized increment measure. -/
theorem interpGenerator_eq_integral (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (n : ℕ) (x : ℝ) :
    interpGenerator data n f x =
      ∫ y, (f (x + y) - f x) ∂interpJumpMeasure data n x := by
  let _ : IsMarkovKernel data.P := hdata.1
  have h₀ := integrable_logRatioJumpLaw_sub data hdata f hf (interpFloor n x) x
  have h₁ := integrable_logRatioJumpLaw_sub data hdata f hf (interpFloor n x + 1) x
  rw [interpJumpMeasure, integral_add_measure
    (h₀.smul_measure ENNReal.ofReal_ne_top) (h₁.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  have hw₀ : 0 ≤ (1 - interpFraction n x) * data.a (interpFloor n x) :=
    mul_nonneg (sub_nonneg.2 (fraction_le_one' n x)) (hdata.2.2.1 _)
  have hw₁ : 0 ≤ interpFraction n x * data.a (interpFloor n x + 1) :=
    mul_nonneg (fraction_nonneg' n x) (hdata.2.2.1 _)
  rw [ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁]
  simp only [smul_eq_mul, interpGenerator, compoundGenerator]
  ring

/-- Generic compensation agrees with the interpolated cemetery generator of
[BertoinKortchemski2016]. -/
theorem jumpHold_generator_normalized (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (n : ℕ) (z : WithTop ℝ) :
    JumpHold.generator (normalizedCemeteryKernel data n) (cemeteryRate data n) f z =
      z.recTopCoe 0 (interpGenerator data n f) := by
  let _ : IsMarkovKernel data.P := hdata.1
  induction z using WithTop.recTopCoe with
  | top => rfl
  | coe x =>
      let μ := interpJumpMeasure data n x
      let q := cemeteryRate data n (x : WithTop ℝ)
      have hq : q = μ univ := cemeteryRate_coe data n x
      have hqtop : q ≠ ⊤ := by
        obtain ⟨D, hD⟩ := bounded_cemeteryRate data n x
        exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hD x le_rfl)
      let _ : IsFiniteMeasure μ := ⟨by rw [← hq]; exact lt_top_iff_ne_top.2 hqtop⟩
      have hsub : Integrable (fun y => f (x + y) - f x) μ :=
        integrable_interp_sub data hdata f hf n x
      have hI : Integrable (fun y => f (x + y)) μ := by
        have h := hsub.add (integrable_const (f x))
        have heq : ((fun y => f (x + y) - f x) + fun _ => f x) = fun y => f (x + y) := by
          funext y
          dsimp
          ring
        rw [heq] at h
        exact h
      change q.toReal * ((∫ y, JumpHold.extend f y
        ∂normalizedCemeteryKernel data n (x : WithTop ℝ)) - f x) =
          interpGenerator data n f x
      rw [interpGenerator_eq_integral data hdata f hf n x]
      change q.toReal * ((∫ y, JumpHold.extend f y
        ∂normalizedCemeteryKernel data n (x : WithTop ℝ)) - f x) =
          ∫ y, (f (x + y) - f x) ∂μ
      by_cases hqzero : q = 0
      · have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp (by rw [← hq, hqzero])
        simp [hqzero, hμ]
      · have hqtop : q ≠ ⊤ := cemeteryRate_ne_top_of_le
          (bounded_cemeteryRate data n) hqzero
        rw [normalizedCemeteryKernel_apply, ite_eq_right hqzero]
        rw [cemeteryJumpMeasure]
        have hext : Measurable (JumpHold.extend f) := by
          have heq : JumpHold.extend f = ({⊤} : Set (WithTop ℝ)).piecewise
              (fun _ => 0) (fun z => f (z.untopD 0)) := by
            funext z
            induction z using WithTop.recTopCoe with
            | top => rfl
            | coe y => rfl
          rw [heq]
          exact measurable_const.piecewise (measurableSet_singleton ⊤)
            (hf.1.continuous.measurable.comp (WithTop.measurable_untopD 0))
        rw [integral_smul_measure]
        change q.toReal * ((q⁻¹).toReal * (∫ y, JumpHold.extend f y
          ∂μ.map (fun y => ((x + y : ℝ) : WithTop ℝ))) - f x) =
            ∫ y, (f (x + y) - f x) ∂μ
        rw [integral_map (by fun_prop : Measurable
          (fun y : ℝ => ((x + y : ℝ) : WithTop ℝ))).aemeasurable hext.aestronglyMeasurable]
        simp only [JumpHold.extend, WithTop.recTopCoe_coe]
        rw [integral_sub hI (integrable_const (f x)), integral_const]
        simp only [Measure.real, ← hq, smul_eq_mul]
        change q.toReal * ((q⁻¹).toReal * (∫ y, f (x + y) ∂μ) - f x) =
          (∫ y, f (x + y) ∂μ) - q.toReal * f x
        rw [ENNReal.toReal_inv, mul_sub, ← mul_assoc,
          mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hqzero, hqtop⟩), one_mul]

end LogJumpApproximation
end BGW.Probability.TimeChange
