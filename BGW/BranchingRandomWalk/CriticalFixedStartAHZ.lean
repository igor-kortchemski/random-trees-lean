/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.RandomStartProgenyTail
public import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.BranchingRandomWalk.CriticalBinaryDerivativeTail
import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxAssembly

/-!
# Fixed-start AHZ asymptotics for the critical binary branching random walk

The first strict lower exits of the critical binary shared-shift branching random walk have the
`n * (log n)^2` tail of [AidekonHuZindy2013]. Since those exits are the leaves of the finite full
binary survivor tree, their number is the total surviving progeny plus one almost surely. The
corresponding strict-tail shift gives the fixed-start total-progeny asymptotic without an AHZ
premise.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## First-negative-leaf tail and its strict shift -/

/-- The real probability of more than `n` first strict lower exits from start `x`. An infinite
count belongs to the event for every natural `n`. For `x < 0`, `firstNegativeProgeny x = 1`;
consequently this tail is one at `n = 0` and zero for every `n ≥ 1`. The source domain in
[AidekonHuZindy2013] is `x ≥ 0`. -/
def criticalFirstNegativeTailStart (x : ℝ) (n : ℕ) : ℝ :=
  (fieldLaw sharedShiftCriticalBinaryLaw
    {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal

private theorem ae_binary_criticalField :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
      sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => (ω u).1) =
      Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) =
        Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
      sharedShiftCriticalBinaryLaw_map_fst]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-- For every real start, the number of first strict lower exits equals the total surviving
progeny plus one almost surely under the critical binary field law. This is the exact binary form
of the deterministic-offset identity in Lemma 2 of [AidekonHuZindy2013]. -/
theorem ae_firstNegativeProgeny_eq_totalSurvivingProgeny_add_one (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      firstNegativeProgeny x ω = totalSurvivingProgeny x ω + 1 := by
  filter_upwards [ae_binary_criticalField, ae_totalSurvivingProgeny_ne_top x] with ω hbin hfin
  exact firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary hbin hfin

/-- Almost-sure finiteness and binarity give `L = Z + 1`, hence the strict tail of `L` at `n + 1`
is exactly the strict tail of `Z` at `n`. This is the deterministic-offset part of Lemma 2 in
[AidekonHuZindy2013], without invoking its general random-walk proof. -/
theorem criticalFirstNegativeTailStart_add_one (x : ℝ) (n : ℕ) :
    criticalFirstNegativeTailStart x (n + 1) = criticalProgenyTailStart x n := by
  unfold criticalFirstNegativeTailStart criticalProgenyTailStart
  congr 1
  apply measure_congr
  filter_upwards [ae_firstNegativeProgeny_eq_totalSurvivingProgeny_add_one x] with ω hω
  simp only [hω, Nat.cast_add, Nat.cast_one,
    ENNReal.add_lt_add_iff_right ENNReal.one_ne_top]


/-! ## The source coefficient and the fixed-start limits -/

/-- The explicit weight of [Kortchemski2013] equals the source expression of
[AidekonHuZindy2013]: the reciprocal binary mean-minus-one, the critical undershoot transform
minus one, the stopped renewal function, and the exponential start tilt. The local probability
instance is the unit-intensity critical tilt instance already used by the renewal and
undershoot computations. -/
theorem criticalFixedStartWeight_eq_source {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (tiltedStepLaw sharedShiftCriticalBinaryLaw
        (sharedShiftCriticalTilt 2)) :=
      by
        simpa only [criticalBinaryStepLaw] using criticalBinaryStepLaw_probability
    criticalFixedStartWeight x =
      (2 - 1 : ℝ)⁻¹ *
        (((∫⁻ ξ, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 *
            firstNegativeUndershoot (walkPositions 0 ξ)))
            ∂Measure.infinitePi (fun _ : ℕ =>
              tiltedStepLaw sharedShiftCriticalBinaryLaw
                (sharedShiftCriticalTilt 2)))).toReal - 1) *
        (stoppedRenewal (tiltedStepLaw sharedShiftCriticalBinaryLaw
          (sharedShiftCriticalTilt 2)) x).toReal *
        Real.exp (sharedShiftCriticalTilt 2 * x) := by
  have hmean : offspringMean (Measure.dirac 2) = 2 := by
    norm_num [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac 2)).toReal := by
    rw [hmean]
    norm_num
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      (by
        simpa only [sharedShiftCriticalBinaryLaw, hmean] using
          exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm)
  have hU := lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (Measure.dirac 2) hm
  have hR := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac 2) hm hx
  simp only [hmean] at hU hR
  rw [criticalFixedStartWeight, ite_eq_left hx]
  simp only [sharedShiftCriticalBinaryLaw]
  rw [hU, hR]
  have hU_nonneg : 0 ≤ (1 + sharedShiftCriticalRate 2) /
      (2 * sharedShiftCriticalRate 2) := by positivity
  have hR_nonneg : 0 ≤ 1 + (1 + sharedShiftCriticalRate 2) * x / 2 := by positivity
  rw [ENNReal.toReal_ofReal hU_nonneg, ENNReal.toReal_ofReal hR_nonneg]
  have hrate : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
    norm_num [sharedShiftCriticalRate]
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    ring
  rw [hrate, htilt]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : 3 - 2 * Real.sqrt 2 ≠ 0 := by
    rw [← hrate]
    exact hlam.ne'
  have htransform : (1 + (3 - 2 * Real.sqrt 2)) / (2 * (3 - 2 * Real.sqrt 2)) - 1 =
      1 + Real.sqrt 2 := by
    field_simp [hsqrt_ne]
    nlinarith
  have hrenewal : 1 + (1 + (3 - 2 * Real.sqrt 2)) * x / 2 =
      1 + (2 - Real.sqrt 2) * x := by ring
  rw [htransform, hrenewal]
  norm_num


private theorem tendsto_normalization_succ_ratio :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) /
      ((n + 1) * Real.log (n + 1) ^ 2)) atTop (𝓝 1) := by
  have hnat0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using hnat0
  have hlogden : Tendsto (fun n : ℕ => Real.log (n + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hdiff : Tendsto (fun n : ℕ =>
      (Real.log (n + 1) - Real.log n) / Real.log (n + 1)) atTop (𝓝 0) :=
    Real.tendsto_log_nat_add_one_sub_log.div_atTop hlogden
  have hlogratio : Tendsto (fun n : ℕ =>
      Real.log n / Real.log (n + 1)) atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
    have heq : (fun n : ℕ => 1 -
        (Real.log (n + 1) - Real.log n) / Real.log (n + 1)) =ᶠ[atTop]
        (fun n : ℕ => Real.log n / Real.log (n + 1)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
        have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hlog : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hn1).ne'
      field_simp [hlog]
      ring
    simpa only [sub_zero] using hlim.congr' heq
  have hprod := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul (hlogratio.pow 2)
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) *
      (Real.log n / Real.log (n + 1)) ^ 2) atTop (𝓝 1) := by
    simpa only [one_mul, one_pow] using hprod
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog1 : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hn1).ne'
  field_simp [hnpos.ne', hn1pos.ne', hlog1]

private theorem fixedStartTail_of_leafTail
    (hleaf : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalFirstNegativeTailStart x n)
        atTop (𝓝 (criticalFixedStartWeight x))) : AHZCriticalBinaryFixedStartTail := by
  intro x hx
  have hshift := (hleaf x hx).comp (tendsto_add_atTop_nat 1)
  have hprod := tendsto_normalization_succ_ratio.mul hshift
  have hlim : Tendsto (fun n : ℕ =>
      ((n * Real.log n ^ 2) / ((n + 1) * Real.log (n + 1) ^ 2)) *
        (((n + 1) * Real.log (n + 1) ^ 2) * criticalFirstNegativeTailStart x (n + 1)))
      atTop (𝓝 (criticalFixedStartWeight x)) := by
    simpa only [one_mul, Function.comp_apply, Nat.cast_add, Nat.cast_one] using hprod
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    linarith
  have hlog1 : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hn1).ne'
  rw [← criticalFirstNegativeTailStart_add_one]
  field_simp [hn1pos.ne', hlog1]


/-- Theorem 2(i) of [AidekonHuZindy2013] for critical binary first-negative leaves, with the
explicit coefficient of [Kortchemski2013]. The proof assembles the high-barrier and
high-start estimates and discharges their critical hypotheses; AHZ, Nerman and
Biggins--Kyprianou are not premises. For `x < 0` the normalized tail and weight both tend
trivially to zero, but the theorem deliberately keeps the source domain `x ≥ 0` and matches
`AHZCriticalBinaryFixedStartTail`. -/
theorem ahzCriticalBinaryLeafTail {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalFirstNegativeTailStart x n)
      atTop (𝓝 (criticalFixedStartWeight x)) :=
  ahzCriticalBinaryLeafTail_of_derivativeTail tendsto_mul_criticalDerivativeMartingaleLimit_tail hx

/-- The unconditional critical binary fixed-start asymptotic of [AidekonHuZindy2013]. It follows
from the leaf-tail limit, almost-sure finiteness and `L = Z + 1`; the deterministic offset does
not change the normalized limit. -/
theorem ahzCriticalBinaryFixedStartTail : AHZCriticalBinaryFixedStartTail :=
  fixedStartTail_of_leafTail fun _ hx => ahzCriticalBinaryLeafTail hx

end BGW.BranchingRandomWalk
