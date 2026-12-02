/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.LargeEndpointLLT
public import BGW.Probability.WeightedBridge.Conditioning

import all BGW.Probability.BridgeConvergence.ArbitraryWeightsAux
import BGW.Probability.BridgeConvergence.LargeEndpointLLTAux
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Arbitrary weights and normalized exponential tilts

This module supplies the normalized-tilt, generating-function, singularity-transport and
mean-matching interface for arbitrary nonnegative weights.
-/

/-
The probability-side declarations through `exists_eventually_tilt_mean` belong here.
-/

@[expose] public section

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Probability.RandomWalk BGW.Skorokhod
open Filter Set MeasureTheory ProbabilityTheory
open scoped Asymptotics BigOperators ENNReal NNReal Topology

/-- The complex generating series of arbitrary nonnegative weights. As with `complexStepPGF`,
`tsum` totalizes a nonsummable series to zero. -/
noncomputable def weightPGF (w : ℕ → ℝ≥0) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (w k : ℂ) * z ^ k

/-- The first positive weight index, written `i_w` in §3.1 of [KortchemskiMarzouk2021],
immediately before Lemma 3.1. Mathlib's natural `sInf` returns zero for the empty set. -/
noncomputable def leastPositiveDegree (w : ℕ → ℝ≥0) : ℕ :=
  sInf {k : ℕ | w k ≠ 0}

/-- The mean ratio for a real tilt. The totalized definition needs no side condition; its
probabilistic and derivative interpretations use nonzero finite mass and summable real series.
The intended domain is `0 < q < ρ`. -/
noncomputable def tiltMean (w : ℕ → ℝ≥0) (q : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * q ^ k) / ∑' k : ℕ, (w k : ℝ) * q ^ k

/-- The named normalization of existing exponentially tilted weights. This is only the
existing `normalizedStepLaw` constructor, not a new PMF construction. The scale and tilt are
nonnegative, and the two explicit mass hypotheses make the result a PMF. For an admissible zero
tilt `q = 0`, the result is `PMF.pure 0`. -/
noncomputable def normalizedTiltStepLaw (w : ℕ → ℝ≥0) (a q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) : PMF ℕ :=
  WeightedBridge.normalizedStepLaw (WeightedBridge.tilt w a q) hq0 hqtop

/-- Normalize the raw tilt `WeightedBridge.tilt w 1 q`. Positive rescaling cancels in
normalization, so no arbitrary generating function is needed to specify this PMF. -/
noncomputable def normalizedTiltAt (w : ℕ → ℝ≥0) (q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞) : PMF ℕ :=
  normalizedTiltStepLaw w 1 q hq0 hqtop

private theorem tiltMass_toReal_eq (w : ℕ → ℝ≥0) (a q : ℝ≥0) :
    (WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q)).toReal =
      ∑' k : ℕ, (a : ℝ) * (q : ℝ) ^ k * (w k : ℝ) := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    simp only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow, ENNReal.coe_toReal]
  · exact fun k => ENNReal.coe_ne_top

private theorem summable_tilt_real_of_pgf (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ : ℝ) (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z) :
    Summable (fun k : ℕ => (w k : ℝ) * (q : ℝ) ^ k) := by
  have hnorm : ‖(q : ℂ)‖ < ρ := by
    calc
      ‖(q : ℂ)‖ = (q : ℝ) :=
        (Complex.norm_real _).trans (Real.norm_of_nonneg (show (0 : ℝ) < q from hq).le)
      _ < ρ := hqρ
  have hsC : Summable (fun k : ℕ => (w k : ℂ) * (q : ℂ) ^ k) := by
    by_contra hs
    have heq := hPGF (q : ℂ) hnorm
    rw [weightPGF, tsum_eq_zero_of_not_summable hs] at heq
    rw [heq] at hqG
    simp at hqG
  apply Complex.summable_ofReal.mp
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hsC

private theorem weightPGF_ofReal (w : ℕ → ℝ≥0) (q : ℝ≥0) :
    weightPGF w (q : ℂ) = ((∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k : ℝ) : ℂ) := by
  rw [weightPGF, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  push_cast
  rfl

/-- Nonzero mass of the raw positive interior tilt follows from PGF agreement and positivity of
the generating function at the base tilt. -/
theorem stepTotalMass_tilt_ne_zero_of_pgf (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ : ℝ) (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0 := by
  have hnorm : ‖(q : ℂ)‖ < ρ := by
    calc
      ‖(q : ℂ)‖ = (q : ℝ) :=
        (Complex.norm_real _).trans (Real.norm_of_nonneg (show (0 : ℝ) < q from hq).le)
      _ < ρ := hqρ
  have heq := hPGF (q : ℂ) hnorm
  rw [weightPGF_ofReal w q] at heq
  intro hzero
  have hm : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal = 0 := by
    rw [hzero]
    rfl
  rw [tiltMass_toReal_eq] at hm
  have hts : (∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k) = 0 := by
    simpa only [NNReal.coe_one, one_mul, mul_comm ((q : ℝ) ^ _)] using hm
  rw [hts] at heq
  have hre : (G (q : ℂ)).re = 0 := by rw [heq]; rfl
  exact (ne_of_gt hqG) hre

/-- Finite mass of the raw positive interior tilt follows from PGF agreement and positivity of
the generating function at the base tilt. -/
theorem stepTotalMass_tilt_ne_top_of_pgf (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ : ℝ) (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞ := by
  have hs := summable_tilt_real_of_pgf w G ρ q hq hqρ hqG hPGF
  rw [WeightedBridge.stepTotalMass]
  apply ENNReal.tsum_coe_ne_top_iff_summable.mpr
  apply NNReal.summable_coe.mp
  simpa only [WeightedBridge.tilt, one_mul, NNReal.coe_mul, NNReal.coe_pow,
    mul_comm ((q : ℝ) ^ _)] using hs

/-- On the positive interior real domain, the raw normalized tilt has real atom
`w_k*q^k/Re G(q)`. -/
theorem normalizedTiltAt_apply (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ : ℝ) (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z) (k : ℕ) :
    (normalizedTiltAt w q hq0 hqtop k).toReal =
      (w k : ℝ) * (q : ℝ) ^ k / (G (q : ℂ)).re := by
  have hnorm : ‖(q : ℂ)‖ < ρ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq.le] using hqρ
  have heq := hPGF (q : ℂ) hnorm
  rw [weightPGF_ofReal w q] at heq
  have hs := summable_tilt_real_of_pgf w G ρ q hq hqρ hqG hPGF
  have ht : Summable (WeightedBridge.tilt w 1 q) := by
    apply NNReal.summable_coe.mp
    simpa only [WeightedBridge.tilt, one_mul, NNReal.coe_mul, NNReal.coe_pow,
      mul_comm ((q : ℝ) ^ _)] using hs
  have hm : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal =
      ∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k := by
    rw [WeightedBridge.stepTotalMass, ← ENNReal.coe_tsum ht,
      ENNReal.coe_toReal, NNReal.coe_tsum]
    apply tsum_congr
    intro j
    simp only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow, one_mul]
    exact mul_comm _ _
  rw [normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    ENNReal.toReal_div, hm, heq]
  simp only [WeightedBridge.tilt, one_mul, ENNReal.coe_toReal, NNReal.coe_mul,
    NNReal.coe_pow, Complex.ofReal_re]
  ring

/-- The actual mean of a normalized positive tilt equals the totalized tilt mean. The equality
identifies totalized series without an extra summability premise and gives the PMF's expectation
when the first moment is finite; in the nonsummable case both real series totalize to zero. -/
theorem stepMean_normalizedTiltStepLaw (w : ℕ → ℝ≥0) {a q : ℝ≥0}
    (ha : 0 < a)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) :
    stepMean (normalizedTiltStepLaw w a q hq0 hqtop) = tiltMean w q := by
  let M := (WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q)).toReal
  have hm := tiltMass_toReal_eq w a q
  change (∑' k : ℕ, (k : ℝ) *
    ((normalizedTiltStepLaw w a q hq0 hqtop k).toReal)) = tiltMean w q
  simp_rw [normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    ENNReal.toReal_div, ENNReal.coe_toReal]
  change (∑' k : ℕ, (k : ℝ) *
    (((WeightedBridge.tilt w a q k : ℝ≥0) : ℝ) / M)) = tiltMean w q
  have hterms (k : ℕ) : (k : ℝ) * (((WeightedBridge.tilt w a q k : ℝ≥0) : ℝ) / M) =
      (a : ℝ) * ((k : ℝ) * (w k : ℝ) * (q : ℝ) ^ k) / M := by
    simp only [WeightedBridge.tilt, NNReal.coe_mul, NNReal.coe_pow]
    ring
  simp_rw [hterms, div_eq_mul_inv]
  rw [tsum_mul_right, tsum_mul_left]
  change (a : ℝ) * (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * (q : ℝ) ^ k) * M⁻¹ = _
  rw [show M = (a : ℝ) * (∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k) by
    dsimp [M]
    rw [hm]
    calc
      (∑' k : ℕ, (a : ℝ) * (q : ℝ) ^ k * (w k : ℝ)) =
          ∑' k : ℕ, (a : ℝ) * ((w k : ℝ) * (q : ℝ) ^ k) := by
        apply tsum_congr
        intro k
        ring
      _ = (a : ℝ) * (∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k) := tsum_mul_left]
  unfold tiltMean
  have ha0 : (a : ℝ) ≠ 0 := ne_of_gt ha
  field_simp

/-- Interior summability and PGF agreement identify the tilt mean with the real part of
`q*G'(q)/G(q)`. Differentiation is licensed by agreement on a neighborhood of the base tilt. -/
theorem tiltMean_eq_mul_deriv_div (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ : ℝ) (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z)
    (hsum : ∀ r ∈ Set.Ioo 0 ρ,
      Summable (fun k : ℕ => (w k : ℝ) * r ^ k)) :
    tiltMean w q = (((q : ℂ) * deriv G (q : ℂ)) / G (q : ℂ)).re := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hρ : 0 < ρ := hqR.trans hqρ
  have hF : ∀ z : ℂ, ‖z‖ < ρ →
      HasSum (fun k : ℕ => ((w k : ℂ)) * z ^ k) (G z) := by
    intro z hz
    let r := (‖z‖ + ρ) / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    have hrρ : r < ρ := by dsimp [r]; linarith
    have hsr := hsum r ⟨hr, hrρ⟩
    have hsC : Summable (fun k : ℕ => (w k : ℂ) * z ^ k) := by
      apply hsr.of_norm_bounded
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (w k : ℝ)),
        norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr.le k)
        (by positivity)
    rw [hPGF z hz, weightPGF]
    exact hsC.hasSum
  have hqnorm : ‖(q : ℂ)‖ < ρ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq.le] using hqρ
  have hN := (hasSum_descFactorial_real_of_hasSum_ball (fun k => (w k : ℝ)) G hρ hF
    hq hqρ 1).tsum_eq
  simp only [Nat.descFactorial_one, pow_one, iteratedDeriv_one] at hN
  have hM := hPGF (q : ℂ) hqnorm
  rw [weightPGF_ofReal] at hM
  have hre : (G (q : ℂ)).re = ∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k := by
    rw [hM, Complex.ofReal_re]
  have him : (G (q : ℂ)).im = 0 := by rw [hM, Complex.ofReal_im]
  have hmass : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q)).toReal =
      (G (q : ℂ)).re := by
    calc
      _ = ∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k := by
        rw [tiltMass_toReal_eq]
        apply tsum_congr
        intro k
        simp only [NNReal.coe_one, one_mul]
        ring
      _ = _ := hre.symm
  have hqG : (G (q : ℂ)).re ≠ 0 := by
    intro hzero
    exact ENNReal.toReal_ne_zero.mpr ⟨hq0, hqtop⟩ (hmass.trans hzero)
  have hreal : G (q : ℂ) = (((G (q : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  unfold tiltMean
  calc
    (∑' k : ℕ, (k : ℝ) * (w k : ℝ) * (q : ℝ) ^ k) /
        (∑' k : ℕ, (w k : ℝ) * (q : ℝ) ^ k) =
        (((q : ℂ) * deriv G (q : ℂ)).re) / (G (q : ℂ)).re :=
      congrArg₂ (· / ·) hN hre.symm
    _ = (((q : ℂ) * deriv G (q : ℂ)) / G (q : ℂ)).re := by
      rw [hreal]
      simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      field_simp [hqG]
      simp [Complex.normSq_apply, mul_comm, mul_left_comm]

private theorem stepWeights_normalizedTiltStepLaw (w : ℕ → ℝ≥0) {a q : ℝ≥0}
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) :
    stepWeights (normalizedTiltStepLaw w a q hq0 hqtop) =
      WeightedBridge.tilt w
        (a / (WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q)).toNNReal) q := by
  funext k
  change (((WeightedBridge.tilt w a q k : ℝ≥0∞)) /
    WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q)).toNNReal = _
  rw [ENNReal.toNNReal_div, ENNReal.toNNReal_coe]
  simp only [WeightedBridge.tilt]
  apply NNReal.eq
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow]
  ring

private theorem normalizedTiltStepLaw_toNNReal_pos (w : ℕ → ℝ≥0) (a q : ℝ≥0)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞) :
    0 < (WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q)).toNNReal :=
  ENNReal.toNNReal_pos hq0 hqtop

/-- Positive exponential tilting followed by normalization preserves positivity of every
fixed-endpoint bridge normalizer. -/
theorem normalizer_stepWeights_normalizedTiltStepLaw_pos_iff (w : ℕ → ℝ≥0)
    {a q : ℝ≥0} (ha : 0 < a) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞)
    (n x : ℕ) :
    0 < WeightedBridge.normalizer
        (stepWeights (normalizedTiltStepLaw w a q hq0 hqtop)) n x ↔
      0 < WeightedBridge.normalizer w n x := by
  rw [stepWeights_normalizedTiltStepLaw w hq0 hqtop]
  exact WeightedBridge.normalizer_tilt_pos_iff w
    (div_pos ha (normalizedTiltStepLaw_toNNReal_pos w a q hq0 hqtop)) hq n x

/-- Normalizing by a positive exponential tilt does not change a fixed-endpoint weighted
bridge. This is the PMF form of Lemma 3.1(i) of [KortchemskiMarzouk2021]. The normalized-side
positivity proof is derived from original-row positivity. -/
theorem weightedLaw_normalizedTilt (w : ℕ → ℝ≥0) {a q : ℝ≥0} (ha : 0 < a) (hq : 0 < q)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w a q) ≠ ∞)
    (n x : ℕ) (hpos : 0 < WeightedBridge.normalizer w n x) :
    WeightedBridge.law (stepWeights (normalizedTiltStepLaw w a q hq0 hqtop)) n x
        ((normalizer_stepWeights_normalizedTiltStepLaw_pos_iff
          w ha hq hq0 hqtop n x).2 hpos) =
      WeightedBridge.law w n x hpos := by
  simpa only [stepWeights_normalizedTiltStepLaw w hq0 hqtop] using
    (WeightedBridge.law_tilt w
      (div_pos ha (normalizedTiltStepLaw_toNNReal_pos w a q hq0 hqtop)) hq n x hpos)

/-- The normalized PGF is literally `z ↦ G(qz)/G(q)`. A zero denominator gives the zero function;
its PGF meaning requires positive finite mass at a positive interior real base tilt. -/
noncomputable def normalizedComplexPGF (G : ℂ → ℂ) (q : ℝ≥0) (z : ℂ) : ℂ :=
  G ((q : ℂ) * z) / G (q : ℂ)

/-- The PGF of the step weights underlying any natural-valued PMF is its weight generating
series, for every complex argument and without a radius hypothesis. -/
theorem complexStepPGF_eq_weightPGF_stepWeights (μ : PMF ℕ) (z : ℂ) :
    complexStepPGF μ z = weightPGF (stepWeights μ) z := by
  unfold complexStepPGF weightPGF stepWeights
  apply tsum_congr
  intro k
  simp only [ENNReal.coe_toNNReal_eq_toReal]

/-- At a fixed positive interior base tilt, the raw normalized PMF has complex PGF
`G(qz)/G(q)` throughout the transformed disc. -/
theorem normalizedComplexPGF_complexStepPGF (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ : ℝ) (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z) (z : ℂ) (hz : ‖z‖ < ρ / q) :
    normalizedComplexPGF G q z = complexStepPGF (normalizedTiltAt w q hq0 hqtop) z := by
  have hqnorm : ‖(q : ℂ)‖ < ρ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq.le] using hqρ
  have hM := hPGF (q : ℂ) hqnorm
  rw [weightPGF_ofReal] at hM
  have hGreal : (((G (q : ℂ)).re : ℝ) : ℂ) = G (q : ℂ) := by
    rw [hM, Complex.ofReal_re]
  have hnormq : ‖(q : ℂ)‖ = (q : ℝ) := by simp [Complex.norm_real]
  have hqz : ‖(q : ℂ) * z‖ < ρ := by
    rw [norm_mul, hnormq, mul_comm]
    exact (lt_div_iff₀ (show (0 : ℝ) < q from hq)).mp hz
  rw [normalizedComplexPGF, hPGF _ hqz, weightPGF, div_eq_mul_inv, ← tsum_mul_right,
    complexStepPGF]
  apply tsum_congr
  intro k
  have hatom : ((normalizedTiltAt w q hq0 hqtop k).toReal : ℂ) =
      (w k : ℂ) * (q : ℂ) ^ k / G (q : ℂ) := by
    rw [normalizedTiltAt_apply w G ρ q hq hqρ hqG hq0 hqtop hPGF k,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, hGreal]
  rw [hatom, mul_pow, div_eq_mul_inv]
  ring

/-- Positive scaling and division by a complex constant transport delta analyticity to the
candidate radius `ρ/q`; no interior bound or nonzero denominator is needed. -/
theorem deltaAnalyticAtRadius_normalizedComplexPGF (G : ℂ → ℂ) (ρ : ℝ) (q : ℝ≥0)
    (hq : 0 < q) (hΔ : DeltaAnalyticAtRadius G ρ) :
    DeltaAnalyticAtRadius (normalizedComplexPGF G q) (ρ / q) := by
  rcases hΔ with ⟨hρ, R, φ, hρR, hφ, hφpi, hAn⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnormq : ‖(q : ℂ)‖ = (q : ℝ) := by simp [Complex.norm_real]
  refine ⟨div_pos hρ hq, R / q, φ, div_lt_div_of_pos_right hρR hq, hφ, hφpi, ?_⟩
  intro w hw
  have hsub : (q : ℂ) * w - (ρ : ℂ) =
      (q : ℂ) * (w - ((ρ / q : ℝ) : ℂ)) := by
    rw [mul_sub, ← Complex.ofReal_mul, mul_div_cancel₀ ρ hqR.ne']
  have hscale : (q : ℂ) * w ∈ {w : ℂ | ‖w‖ < R ∧ w ≠ (ρ : ℂ) ∧
      φ < |_root_.Complex.arg (w - (ρ : ℂ))|} := by
    rw [Set.mem_ofPred_eq] at hw ⊢
    refine ⟨?norm, ?ne, ?arg⟩
    · rw [norm_mul, hnormq]
      simpa only [mul_comm] using (lt_div_iff₀ hqR).mp hw.1
    · intro heq
      apply hw.2.1
      have hz : w - ((ρ / q : ℝ) : ℂ) = 0 := by
        apply (mul_eq_zero.mp (show (q : ℂ) * (w - ((ρ / q : ℝ) : ℂ)) = 0 by
          rw [← hsub, heq, sub_self])).resolve_left
        exact Complex.ofReal_ne_zero.mpr (by exact_mod_cast hq.ne')
      exact sub_eq_zero.mp hz
    · rw [hsub]
      have ha : Complex.arg ((q : ℂ) * (w - ((ρ / q : ℝ) : ℂ))) =
          Complex.arg (w - ((ρ / q : ℝ) : ℂ)) := by
        exact Complex.arg_real_mul (w - ((ρ / q : ℝ) : ℂ)) hqR
      rw [ha]
      exact hw.2.2
  exact ((hAn ((q : ℂ) * w) hscale).comp (by fun_prop)).div_const

/-- If `G(q)` is real with nonzero real part, normalization transports an algebraic singularity
with coefficient `c*q^(-α)/(Re G(q))`. No delta analyticity or interior bound is required. -/
theorem algebraicSingularityAtRadius_normalizedComplexPGF (G : ℂ → ℂ) (ρ c α : ℝ)
    (q : ℝ≥0) (hq : 0 < q) (hqG : (G (q : ℂ)).re ≠ 0)
    (hqim : (G (q : ℂ)).im = 0) (hG : AlgebraicSingularityAtRadius G ρ c α) :
    AlgebraicSingularityAtRadius (normalizedComplexPGF G q) (ρ / q)
      (c * q ^ (-α) / (G (q : ℂ)).re) α := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmap : Tendsto (fun z : ℂ => (q : ℂ) * z)
      (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝[{z : ℂ | 0 < z.re}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun z : ℂ => (q : ℂ) * z) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.re}))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        using mul_pos hqR hz
  have hcomp := hG.comp_tendsto hmap
  have hden : G (q : ℂ) ≠ 0 := fun h => hqG (by simp [h])
  have hreal : G (q : ℂ) = (((G (q : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hqim]
  have hdiv := hcomp.div (Asymptotics.IsEquivalent.refl (u := fun _ : ℂ => G (q : ℂ)))
  unfold AlgebraicSingularityAtRadius normalizedComplexPGF
  have hleft : (((fun z : ℂ => G ((ρ : ℂ) - z)) ∘ fun z => (q : ℂ) * z) /
      fun _ : ℂ => G (q : ℂ)) =ᶠ[𝓝[{z : ℂ | 0 < z.re}] 0]
      (fun z => G ((q : ℂ) * (((ρ / q : ℝ) : ℂ) - z)) / G (q : ℂ)) := by
    apply Filter.Eventually.of_forall
    intro z
    change G ((ρ : ℂ) - (q : ℂ) * z) / G (q : ℂ) =
      G ((q : ℂ) * (((ρ / q : ℝ) : ℂ) - z)) / G (q : ℂ)
    have hscale : ((q : ℝ) : ℂ) * ((ρ / q : ℝ) : ℂ) = (ρ : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ ρ hqR.ne']
    rw [mul_sub, hscale]
  have hright : (((fun z : ℂ => (c : ℂ) * z ^ (-(α : ℂ))) ∘ fun z => (q : ℂ) * z) /
      fun _ : ℂ => G (q : ℂ)) =ᶠ[𝓝[{z : ℂ | 0 < z.re}] 0]
      (fun z => ((c * q ^ (-α) / (G (q : ℂ)).re : ℝ) : ℂ) * z ^ (-(α : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      simp at hz
    change ((c : ℂ) * ((q : ℂ) * z) ^ (-(α : ℂ))) / G (q : ℂ) =
      ((c * q ^ (-α) / (G (q : ℂ)).re : ℝ) : ℂ) * z ^ (-(α : ℂ))
    have hp : ((q : ℂ) * z) ^ (-(α : ℂ)) =
        ((((q : ℝ) ^ (-α) : ℝ)) : ℂ) * z ^ (-(α : ℂ)) :=
      positiveScale_cpow (q : ℝ) hqR z hz0 α
    rw [hp, Complex.ofReal_div, Complex.ofReal_mul, ← hreal]
    apply (div_eq_iff hden).2
    rw [mul_right_comm (_ / G (q : ℂ)), div_mul_cancel₀ _ hden]
    exact (mul_assoc _ _ _).symm
  exact (hdiv.congr_left hleft).congr_right hright

/-- General matching on the attainable interior mean range: a target above `i_w` and below the
mean at one positive interior upper witness is attained at a positive interior tilt. -/
theorem exists_tilt_mean (w : ℕ → ℝ≥0) (ρ : ℝ)
    (hw : ∃ k, w k ≠ 0)
    (hsum : ∀ q ∈ Set.Ioo 0 ρ,
      Summable (fun k : ℕ => (w k : ℝ) * q ^ k) ∧
      Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * q ^ k))
    {q₁ : ℝ} (hq₁ : q₁ ∈ Set.Ioo 0 ρ)
    {m : ℝ} (hm : (leastPositiveDegree w : ℝ) < m)
    (hmq₁ : m < tiltMean w q₁) :
    ∃ q, 0 < q ∧ q < ρ ∧ tiltMean w q = m := by
  let i := leastPositiveDegree w
  have hi : w i ≠ 0 := Nat.sInf_mem hw
  let a (k : ℕ) := ((k : ℝ) - m) * (w k : ℝ) * q₁ ^ k
  have h₁ := hsum q₁ hq₁
  have ha : Summable (fun k => ‖a k‖) := summable_signed_weight hq₁.1.le h₁.1 h₁.2
  have hz (k : ℕ) (hk : k < i) : a k = 0 := by
    have hwk : w k = 0 := by
      by_contra h
      exact hk.not_ge (Nat.sInf_le (show k ∈ {j : ℕ | w j ≠ 0} from h))
    simp [a, hwk]
  have hai : a i < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hm)
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hi))) (pow_pos hq₁.1 _)
  have hone : 0 < ∑' k, a k := by
    change 0 < ∑' k : ℕ, ((k : ℝ) - m) * (w k : ℝ) * q₁ ^ k
    rw [tsum_signed_weight h₁.1 h₁.2, sub_pos]
    exact (lt_div_iff₀ (weightSeries_pos hq₁.1 h₁.1 hi)).1 hmq₁
  obtain ⟨x, hx, hroot⟩ := exists_zero_of_leadingCoefficient_neg a i ha hz hai hone
  have hq : q₁ * x ∈ Ioo 0 ρ :=
    ⟨mul_pos hq₁.1 hx.1, (mul_le_of_le_one_right hq₁.1.le hx.2).trans_lt hq₁.2⟩
  refine ⟨q₁ * x, hq.1, hq.2, ?_⟩
  have hs := hsum _ hq
  have he : (∑' k : ℕ, ((k : ℝ) - m) * (w k : ℝ) * (q₁ * x) ^ k) = 0 := by
    rw [← hroot]
    apply tsum_congr
    intro k
    simp only [a, mul_pow]
    ring
  rw [tsum_signed_weight hs.1 hs.2, sub_eq_zero] at he
  exact (div_eq_iff (weightSeries_pos hq.1 hs.1 hi).ne').2 he

/-- An algebraic singularity makes the upper mean endpoint infinite. The nonzero support,
interior summability, and arbitrarily high upper witnesses required by `exists_tilt_mean` are
proved from the singularity and PGF hypotheses. -/
theorem exists_tilt_mean_of_algebraicSingularity (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ c α : ℝ)
    (hc : 0 < c) (hα : 0 < α) (hρ : 0 < ρ)
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z)
    {m : ℝ} (hm : (leastPositiveDegree w : ℝ) < m) :
    ∃ q : ℝ, 0 < q ∧ q < ρ ∧ tiltMean w q = m := by
  have hgrowth := singular_realPart_tendsto_atTop G hc hα hG
  have hF (z : ℂ) (hz : ‖z‖ < ρ) :
      HasSum (fun k : ℕ => (w k : ℂ) * z ^ k) (G z) := by
    obtain ⟨r, hr, hrG⟩ := exists_r_lt_radius_of_tendsto_re hgrowth hz 0
    have hr0 : 0 < r := (norm_nonneg z).trans_lt hr.1
    let q : ℝ≥0 := ⟨r, hr0.le⟩
    have hs := summable_tilt_real_of_pgf w G ρ q hr0 hr.2 hrG hPGF
    rw [hPGF z hz, weightPGF]
    apply (hs.of_norm_bounded ?_).hasSum
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _), norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hr.1.le k)
      (NNReal.coe_nonneg _)
  have hsum (r : ℝ) (hr : r ∈ Ioo 0 ρ) :
      Summable (fun k : ℕ => (w k : ℝ) * r ^ k) ∧
        Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * r ^ k) := by
    have hnorm : ‖(r : ℂ)‖ < ρ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2
    refine ⟨?_, ?_⟩
    · apply Complex.summable_ofReal.mp
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using (hF _ hnorm).summable
    · have h := hasSum_descFactorial_real_of_hasSum_ball
        (fun k => (w k : ℝ)) G hρ hF hr.1 hr.2 1
      simpa only [Nat.descFactorial_one] using h.summable
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm.le
  obtain ⟨N, hN⟩ := exists_nat_ge (m + 1)
  let d (k : ℕ) : ℝ := if k < N then (m + 1) * (w k : ℝ) * ρ ^ k else 0
  have hd : Summable d := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro k hk
    simp [d, show ¬ k < N from fun h => hk (Finset.mem_range.mpr h)]
  have hd0 : 0 ≤ ∑' k, d k := tsum_nonneg fun k => by
    dsimp [d]
    split_ifs <;> positivity
  obtain ⟨r, hr, hrG⟩ := exists_r_lt_radius_of_tendsto_re hgrowth hρ (∑' k, d k)
  have hmass : (G (r : ℂ)).re = ∑' k : ℕ, (w k : ℝ) * r ^ k := by
    have hn : ‖(r : ℂ)‖ < ρ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2
    let q : ℝ≥0 := ⟨r, hr.1.le⟩
    have he : G (r : ℂ) = ((∑' k : ℕ, (w k : ℝ) * r ^ k : ℝ) : ℂ) :=
      (hPGF _ hn).trans (weightPGF_ofReal w q)
    rw [he, Complex.ofReal_re]
  rw [hmass] at hrG
  have hnonzero : ∃ k, w k ≠ 0 := by
    by_contra! h
    simp [h] at hrG
    exact hrG.not_ge hd0
  have hs := hsum r hr
  have hdom (k : ℕ) : (w k : ℝ) * r ^ k - d k ≤ ((k : ℝ) - m) * (w k : ℝ) * r ^ k := by
    by_cases hk : k < N
    · have hrw : (w k : ℝ) * r ^ k ≤ (w k : ℝ) * ρ ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le k) (by positivity)
      have he := mul_le_mul_of_nonneg_left hrw (by linarith : 0 ≤ m + 1)
      have hk0 : 0 ≤ (k : ℝ) * ((w k : ℝ) * r ^ k) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hr.1.le _))
      simp only [d, ite_eq_left hk]
      nlinarith
    · have hk' : m + 1 ≤ (k : ℝ) := hN.trans (by exact_mod_cast Nat.le_of_not_gt hk)
      have hl : (1 : ℝ) ≤ (k : ℝ) - m := by linarith
      have hwq : 0 ≤ (w k : ℝ) * r ^ k :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hr.1.le _)
      simpa only [d, ite_eq_right hk, sub_zero, one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hl hwq
  have hh := (hs.1.sub hd).tsum_le_tsum hdom (summable_signed_weight hr.1.le hs.1 hs.2).of_norm
  rw [hs.1.tsum_sub hd, tsum_signed_weight hs.1 hs.2] at hh
  refine exists_tilt_mean w ρ hnonzero hsum hr hm ?_
  apply (lt_div_iff₀ (hd0.trans_lt hrG)).2
  linarith

/-- Fix a positive interior base tilt `q`. All row tilts are positive and strictly subradius;
exact mean matching is eventual. Early rows use relative tilt `b n = 1`, and the singular
regime supplies arbitrarily large means. -/
theorem exists_eventually_tilt_mean (w : ℕ → ℝ≥0) (G : ℂ → ℂ) (ρ c α : ℝ)
    (q : ℝ) (hc : 0 < c) (hα : 0 < α) (hq : 0 < q) (hqρ : q < ρ)
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z) (x : ℕ → ℕ)
    (hlower : ∀ᶠ n in atTop, (leastPositiveDegree w : ℝ) < (x n : ℝ) / (n : ℝ)) :
    ∃ b : ℕ → ℝ,
      (∀ n, 0 < b n ∧ q * b n < ρ) ∧
      ∀ᶠ n in atTop, tiltMean w (q * b n) = (x n : ℝ) / (n : ℝ) := by
  classical
  have hex (n : ℕ) (hn : (leastPositiveDegree w : ℝ) < (x n : ℝ) / (n : ℝ)) :
      ∃ r, 0 < r ∧ r < ρ ∧ tiltMean w r = (x n : ℝ) / (n : ℝ) :=
    exists_tilt_mean_of_algebraicSingularity w G ρ c α hc hα (hq.trans hqρ) hG hPGF hn
  let b (n : ℕ) : ℝ :=
    if hn : (leastPositiveDegree w : ℝ) < (x n : ℝ) / (n : ℝ)
    then (hex n hn).choose / q else 1
  refine ⟨b, ?_, ?_⟩
  · intro n
    dsimp [b]
    split_ifs with hn
    · rw [mul_div_cancel₀ _ hq.ne']
      exact ⟨div_pos (hex n hn).choose_spec.1 hq, (hex n hn).choose_spec.2.1⟩
    · exact ⟨one_pos, by simpa using hqρ⟩
  · filter_upwards [hlower] with n hn
    simpa only [b, dite_eq_left hn, mul_div_cancel₀ _ hq.ne'] using (hex n hn).choose_spec.2.2

end BGW.Probability.BridgeConvergence
