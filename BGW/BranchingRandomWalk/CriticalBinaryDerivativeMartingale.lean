/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryField
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Support
import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxBK
import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxBarrierLimit

/-!
# The critical binary derivative martingale

For the critical binary shared-shift branching random walk, the derivative martingale converges
almost surely to a strictly positive limit with infinite first moment. The proof uses the
uniformly integrable strict upper-barrier martingales and the binary smoothing identity.
-/



@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem criticalBinary_offspringMean :
    offspringMean (Measure.dirac (2 : ℕ)) = 2 := by
  simp [offspringMean]

private theorem criticalBinary_offspringMean_gt :
    1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
  rw [criticalBinary_offspringMean]
  norm_num

/-- Every derivative-martingale approximant is measurable. -/
theorem measurable_criticalDerivativeMartingale (n : ℕ) :
    Measurable (criticalDerivativeMartingale n) := by
  classical
  unfold criticalDerivativeMartingale
  apply Measurable.neg
  have hm : Measurable (fun ω : ReproductionField => ∑' u : Address,
      (↑(generation (tree ω) n) : Set Address).indicator (fun u => position 0 ω u *
        Real.exp (criticalBinaryTilt * position 0 ω u)) u) := by
    apply Measurable.tsum
    intro u
    apply Measurable.indicator
    · exact (measurable_position 0 u).mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_position 0 u)))
    · exact (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp measurable_tree)
  convert hm using 1
  funext ω
  rw [sum_eq_tsum_indicator]

private theorem criticalBinaryDerivative_normalization (n : ℕ) (ω : ReproductionField) :
    criticalBinaryDerivativeNormalizedSum criticalBinaryTilt n ω =
      criticalBinaryTilt * criticalDerivativeMartingale n ω := by
  exact criticalBinaryDerivativeNormalizedSum_eq criticalBinaryTilt n ω

/-- The totalized derivative-martingale limit is measurable. -/
theorem measurable_criticalDerivativeMartingaleLimit :
    Measurable criticalDerivativeMartingaleLimit := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  exact (measurable_criticalDerivativeMartingale n).stronglyMeasurable

/-! ## Survival and discharged boundary-case hypotheses -/

private theorem criticalBinaryDerivative_ae_binary :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
      sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
  have h : ((fieldLaw sharedShiftCriticalBinaryLaw).map fun ω => (ω u).1) =
      Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) =
      Prod.fst ∘ (fun ω => ω u) from rfl, ← Measure.map_map measurable_fst
        (measurable_pi_apply u), hu, sharedShiftCriticalBinaryLaw_map_fst]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, h, ae_dirac_iff hs]

private theorem criticalBinaryDerivative_generation_card (ω : ReproductionField)
    (hω : ∀ u, (ω u).1 = 2) (n : ℕ) : (generation (tree ω) n).card = 2 ^ n := by
  induction n generalizing ω with
  | zero => simp [generation]
  | succ n ih =>
    change generationSize (tree ω) (n + 1) = 2 ^ (n + 1)
    rw [generationSize_succ_eq_sum]
    have hdeg : degree (tree ω) = 2 := hω []
    rw [hdeg, Fin.sum_univ_two]
    change generationSize (child (tree ω) 1) n +
      generationSize (child (tree ω) 2) n = 2 ^ (n + 1)
    have hchild (j : ℕ) (hj : j = 1 ∨ j = 2) :
        child (tree ω) j = tree (subfield ω j) := by
      apply child_tree_eq
      rw [hω []]
      omega
    rw [hchild 1 (Or.inl rfl), hchild 2 (Or.inr rfl)]
    have h₁ : generationSize (tree (subfield ω 1)) n = 2 ^ n :=
      ih (subfield ω 1) (fun u => hω (1 :: u))
    have h₂ : generationSize (tree (subfield ω 2)) n = 2 ^ n :=
      ih (subfield ω 2) (fun u => hω (2 :: u))
    rw [h₁, h₂]
    omega

/-- The deterministic binary field survives almost surely: all its generations are nonempty. -/
theorem ae_criticalBinary_generation_nonempty :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ n : ℕ, (generation (tree ω) n).Nonempty := by
  filter_upwards [criticalBinaryDerivative_ae_binary] with ω hω n
  rw [← Finset.card_pos, criticalBinaryDerivative_generation_card ω hω n]
  positivity

/-- Deterministic binary reproduction has every finite moment. In particular this discharges the
`1 + δ` hypothesis and the stronger exponent-greater-than-two hypothesis of
[AidekonHuZindy2013]. -/
theorem criticalBinary_offspring_memLp (p : ℝ≥0) :
    MemLp (fun r : Reproduction => (r.1 : ℝ)) p sharedShiftCriticalBinaryLaw := by
  have h : MemLp (fun n : ℕ => (n : ℝ)) p (Measure.dirac 2) :=
    memLp_dirac (by simp)
  rw [← sharedShiftCriticalBinaryLaw_map_fst] at h
  change MemLp ((fun n : ℕ => (n : ℝ)) ∘ Prod.fst) p sharedShiftCriticalBinaryLaw
  exact h.comp_of_map measurable_fst.aemeasurable

private theorem criticalBinary_exponentialIntensity_eq {t : ℝ}
    (ht : -criticalBinaryRate < t ∧ t < 1) :
    exponentialIntensity sharedShiftCriticalBinaryLaw t = 2 * ENNReal.ofReal
      (criticalBinaryRate / ((1 - t) * (criticalBinaryRate + t))) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  simpa only [criticalBinaryRate, criticalBinaryTilt, sharedShiftCriticalBinaryLaw,
    criticalBinary_offspringMean] using exponentialIntensity_sharedShiftLaw_exp
      (μ := Measure.dirac (2 : ℕ)) (sharedShiftCriticalRate_pos (by norm_num)) ht

/-- The exponential intensity is uniformly bounded on a closed neighbourhood of zero and the
critical tilt, discharging the exponential-moment hypothesis of [AidekonHuZindy2013]. -/
theorem criticalBinary_exponentialMoment_bounded :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0,
      ∀ t ∈ Set.Icc (-δ) (criticalBinaryTilt + δ),
        exponentialIntensity sharedShiftCriticalBinaryLaw t ≤ (M : ℝ≥0∞) := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  have hρ : criticalBinaryTilt < 1 := sharedShiftCriticalTilt_lt_one (by norm_num)
  let δ := min (criticalBinaryRate / 2) ((1 - criticalBinaryTilt) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδlam : δ < criticalBinaryRate :=
    (min_le_left _ _).trans_lt (by linarith)
  have hδρ : δ < 1 - criticalBinaryTilt :=
    (min_le_right _ _).trans_lt (by linarith)
  let B := criticalBinaryRate /
    ((1 - criticalBinaryTilt - δ) * (criticalBinaryRate - δ))
  have hBden : 0 < (1 - criticalBinaryTilt - δ) * (criticalBinaryRate - δ) :=
    mul_pos (by linarith) (by linarith)
  have hB : 0 < B := div_pos hlam hBden
  let C := 2 * B
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hB.le
  refine ⟨δ, hδ, ⟨⟨C, hC⟩, ?_⟩⟩
  intro t ht
  have ht' : -criticalBinaryRate < t ∧ t < 1 := by
    rw [Set.mem_Icc] at ht
    constructor <;> linarith [ht.1, ht.2]
  have h₁ : 1 - criticalBinaryTilt - δ ≤ 1 - t := by
    rw [Set.mem_Icc] at ht
    linarith [ht.2]
  have h₂ : criticalBinaryRate - δ ≤ criticalBinaryRate + t := by
    rw [Set.mem_Icc] at ht
    linarith [ht.1]
  have hq : criticalBinaryRate / ((1 - t) * (criticalBinaryRate + t)) ≤ B :=
    div_le_div_of_nonneg_left hlam.le hBden
      (mul_le_mul h₁ h₂ (by linarith) (by linarith [ht'.2]))
  rw [criticalBinary_exponentialIntensity_eq ht']
  calc
    2 * ENNReal.ofReal (criticalBinaryRate / ((1 - t) * (criticalBinaryRate + t))) ≤
        2 * ENNReal.ofReal B := mul_le_mul_right (ENNReal.ofReal_le_ofReal hq) _
    _ = ENNReal.ofReal C := by
      rw [show C = 2 * B from rfl, ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ = ENNReal.ofNNReal (NNReal.mk C hC) := ENNReal.ofReal_eq_coe_nnreal hC

/-- The critical tilted step law has full topological support: its normalized double-exponential
density is strictly positive on every nonempty open interval. Finite nonzero unit intensity and
the strictly positive exponential tilting weight preserve the required null sets. -/
theorem criticalBinaryStepLaw_support : criticalBinaryStepLaw.support = Set.univ := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal
    (criticalBinaryRate * 2 / (1 + criticalBinaryRate) *
      Real.exp (-(1 + criticalBinaryRate) * |u| / 2))
  have hlaw : criticalBinaryStepLaw = volume.withDensity f := by
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
      isProbabilityMeasure_expMeasure hlam
    simpa only [criticalBinaryStepLaw, criticalBinaryRate, criticalBinaryTilt, f,
      sharedShiftCriticalBinaryLaw, criticalBinary_offspringMean, ENNReal.toReal_ofNat] using
      tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ))
        criticalBinary_offspringMean_gt
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hfpos (u : ℝ) : f u ≠ 0 := by
    dsimp [f]
    exact (ENNReal.ofReal_pos.mpr (mul_pos
      (div_pos (mul_pos hlam (by norm_num)) (by positivity)) (Real.exp_pos _))).ne'
  rw [hlaw]
  let _ : Measure.IsOpenPosMeasure (volume.withDensity f) := ⟨fun U hU hUne hzero => by
    have hnull := (withDensity_apply_eq_zero hf).mp hzero
    simp only [hfpos, ne_eq, not_false_eq_true, Set.ofPred_true, Set.univ_inter] at hnull
    exact hU.measure_ne_zero volume hUne hnull⟩
  exact Measure.support_eq_univ

/-- On the transform domain, the implemented logarithmic intensity has derivative
`1 / (1 - t) - 1 / (λ + t)`. -/
theorem hasDerivAt_sharedShiftPsi_criticalBinary {t : ℝ}
    (ht : -criticalBinaryRate < t ∧ t < 1) :
    HasDerivAt
      (sharedShiftPsi 2 criticalBinaryRate)
      (1 / (1 - t) - 1 / (criticalBinaryRate + t)) t := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  have h₁ : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
  have h₂ : criticalBinaryRate + t ≠ 0 := by linarith [ht.1]
  have hq := ((hasDerivAt_const t criticalBinaryRate).div
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
      ((hasDerivAt_const t criticalBinaryRate).add (hasDerivAt_id t)))
    (mul_ne_zero h₁ h₂)).log (div_ne_zero hlam.ne' (mul_ne_zero h₁ h₂))
  have h := (hasDerivAt_const t (Real.log (2 : ℝ))).add hq
  simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_mul, zero_sub, zero_add, mul_one] at h
  unfold sharedShiftPsi
  simp only [ENNReal.toReal_ofNat]
  convert h using 1
  · funext y
    rfl
  · have h₃ : criticalBinaryRate - criticalBinaryRate * t + t - t ^ 2 ≠ 0 := by
      rw [show criticalBinaryRate - criticalBinaryRate * t + t - t ^ 2 =
        (1 - t) * (criticalBinaryRate + t) by ring]
      exact mul_ne_zero h₁ h₂
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, id_eq]
    field_simp [hlam.ne', h₁, h₂, h₃]
    ring

/-- The critical binary tilt is a zero of the derivative of `sharedShiftPsi`. -/
theorem hasDerivAt_sharedShiftPsi_criticalBinaryTilt :
    HasDerivAt
      (sharedShiftPsi 2 criticalBinaryRate)
      0 criticalBinaryTilt := by
  have h := hasDerivAt_sharedShiftPsi_criticalBinary
    (t := criticalBinaryTilt)
    ⟨neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt (by norm_num),
      sharedShiftCriticalTilt_lt_one (by norm_num)⟩
  have heq : 1 - criticalBinaryTilt = criticalBinaryRate + criticalBinaryTilt := by
    rw [show criticalBinaryTilt = (1 - criticalBinaryRate) / 2 from
      sharedShiftCriticalTilt_eq _]
    ring
  rw [heq, sub_self] at h
  exact h

private theorem criticalBinaryDerivative_exponentialIntensity :
    exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt = 1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  simpa only [criticalBinaryRate, criticalBinaryTilt, sharedShiftCriticalBinaryLaw,
    criticalBinary_offspringMean, ENNReal.toReal_ofNat] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac (2 : ℕ))
      criticalBinary_offspringMean_gt

private theorem criticalBinaryDerivativeStepLaw_density :
    ∃ c a : ℝ, 0 ≤ c ∧ 0 < a ∧ criticalBinaryStepLaw =
      volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)) := by
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  refine ⟨criticalBinaryRate * 2 / (1 + criticalBinaryRate), (1 + criticalBinaryRate) / 2,
    by positivity, by positivity, ?_⟩
  exact criticalBinaryDerivative_stepDensity

private theorem criticalBinaryDerivativeStepLaw_memLp : MemLp id 2 criticalBinaryStepLaw := by
  obtain ⟨c, a, hc, ha, hlaw⟩ := criticalBinaryDerivativeStepLaw_density
  rw [hlaw]
  exact criticalBinaryDerivative_doubleExp_memLp c a hc ha

private theorem criticalBinaryDerivative_ae_binary_reproduction :
    ∀ᵐ r ∂sharedShiftCriticalBinaryLaw, r.1 = 2 := by
  exact criticalBinaryDerivative_ae_binary_litter

private theorem criticalBinaryDerivative_twoTilt_intensity_ne_top :
    exponentialIntensity sharedShiftCriticalBinaryLaw (2 * criticalBinaryTilt) ≠ ⊤ := by
  have hρpos : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hlam : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnonneg := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have ht : -criticalBinaryRate < 2 * criticalBinaryTilt ∧ 2 * criticalBinaryTilt < 1 := by
    constructor
    · linarith
    · rw [criticalBinaryTilt_eq]
      linarith
  rw [criticalBinary_exponentialIntensity_eq ht]
  finiteness

private theorem criticalBinaryDerivative_squareMoment :
    (∫⁻ r, ∑ i : Fin r.1, ENNReal.ofReal
      ((criticalBinaryTilt * r.2 i) ^ 2 * Real.exp (criticalBinaryTilt * r.2 i))
      ∂sharedShiftCriticalBinaryLaw) < ⊤ := by
  exact criticalBinaryDerivative_squareMoment_lt_top sharedShiftCriticalBinaryLaw criticalBinaryTilt
    criticalBinaryDerivative_exponentialIntensity criticalBinaryDerivativeStepLaw_memLp

private theorem criticalBinaryDerivative_X1_weighted :
    Integrable (fun r => criticalBinaryDerivativeX1 criticalBinaryTilt r *
      criticalBinaryDerivativeL1 (criticalBinaryDerivativeX1 criticalBinaryTilt r)) sharedShiftCriticalBinaryLaw := by
  exact criticalBinaryDerivative_integrable_X1_weighted sharedShiftCriticalBinaryLaw criticalBinaryTilt
    criticalBinaryDerivative_ae_binary_reproduction

private theorem criticalBinaryDerivative_X2_sq :
    Integrable (fun r => (criticalBinaryDerivativeX2 criticalBinaryTilt r) ^ 2)
      sharedShiftCriticalBinaryLaw := by
  exact criticalBinaryDerivative_integrable_X2_sq sharedShiftCriticalBinaryLaw criticalBinaryTilt
    criticalBinaryDerivative_ae_binary_reproduction criticalBinaryDerivative_twoTilt_intensity_ne_top

private theorem criticalBinaryDerivative_X2_weighted :
    Integrable (fun r => criticalBinaryDerivativeX2 criticalBinaryTilt r *
      criticalBinaryDerivativeL2 (criticalBinaryDerivativeX2 criticalBinaryTilt r)) sharedShiftCriticalBinaryLaw := by
  exact criticalBinaryDerivative_integrable_X2_weighted sharedShiftCriticalBinaryLaw criticalBinaryTilt
    criticalBinaryDerivative_ae_binary_reproduction criticalBinaryDerivative_twoTilt_intensity_ne_top

private theorem criticalBinaryDerivative_stoppedRenewal {x : ℝ} (hx : 0 ≤ x) :
    let _ : IsProbabilityMeasure (criticalBinaryStepLaw.map fun y => -criticalBinaryTilt * y) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 criticalBinaryStepLaw_probability
    stoppedRenewal (criticalBinaryStepLaw.map fun y => -criticalBinaryTilt * y) x =
      ENNReal.ofReal (1 + (1 + criticalBinaryRate) * (x / criticalBinaryTilt) / 2) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : IsProbabilityMeasure (criticalBinaryStepLaw.map fun y => -criticalBinaryTilt * y) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  obtain ⟨c, a, hc, ha, hlaw⟩ := criticalBinaryDerivativeStepLaw_density
  have hsymm : criticalBinaryStepLaw.map Neg.neg = criticalBinaryStepLaw := by
    rw [hlaw]
    exact criticalBinaryDerivative_doubleExp_map_neg c a
  change stoppedRenewal (criticalBinaryStepLaw.map fun y => -criticalBinaryTilt * y) x =
    ENNReal.ofReal (1 + (1 + criticalBinaryRate) * (x / criticalBinaryTilt) / 2)
  rw [criticalBinaryDerivative_stoppedRenewal_map_neg_mul criticalBinaryStepLaw hsymm hρ x]
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  have hrenewal := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac (2 : ℕ))
    criticalBinary_offspringMean_gt (x := x / criticalBinaryTilt) (div_nonneg hx hρ.le)
  simpa only [criticalBinaryStepLaw, criticalBinaryRate, criticalBinaryTilt,
    sharedShiftCriticalBinaryLaw, criticalBinary_offspringMean, ENNReal.toReal_ofNat] using
    hrenewal

private def criticalBinaryDerivativeAdditiveZeroAndUpperBound : Prop :=
  ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (criticalBinaryTilt * position 0 ω u)) atTop (𝓝 0) ∧
    ∃ a : ℕ, ∀ u, Present (tree ω) u → position 0 ω u ≤ a

private theorem criticalBinaryDerivative_limit_of_truncated
    (hadditive : criticalBinaryDerivativeAdditiveZeroAndUpperBound)
    (htruncated : ∀ a : ℕ, 0 < a → ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∃ l, Tendsto (fun n => criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
        ((1 + criticalBinaryRate) / 2) a n ω) atTop (𝓝 l)) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n : ℕ => criticalDerivativeMartingale n ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  have hRate : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  have hnext : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ a : ℕ,
      ∃ l, Tendsto (fun n => criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
        ((1 + criticalBinaryRate) / 2) (a + 1 : ℕ) n ω) atTop (𝓝 l) :=
    ae_all_iff.mpr fun a => htruncated (a + 1) (Nat.succ_pos a)
  unfold criticalBinaryDerivativeAdditiveZeroAndUpperBound at hadditive
  filter_upwards [hadditive, hnext]
    with ω ⟨hW, a, ha⟩ hH
  obtain ⟨l, hl⟩ := hH a
  have hcap (u : Address) (hu : Present (tree ω) u) : position 0 ω u < ((a + 1 : ℕ) : ℝ) :=
    (ha u hu).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self a))
  have hD : Tendsto (fun n : ℕ => criticalDerivativeMartingale n ω) atTop
      (𝓝 (l / ((1 + criticalBinaryRate) / 2))) :=
    criticalBinaryDerivative_tendsto_of_truncated (by positivity) hcap hW hl
  simpa only [criticalDerivativeMartingaleLimit, hD.limUnder_eq] using hD

private theorem criticalBinaryDerivative_limit_not_integrable_of_truncated
    (hadditive : criticalBinaryDerivativeAdditiveZeroAndUpperBound)
    (htruncated : ∀ a : ℕ, 0 < a → ∃ Y : ReproductionField → ℝ,
      Integrable Y (fieldLaw sharedShiftCriticalBinaryLaw) ∧
      (∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
        Tendsto (fun n => criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
          ((1 + criticalBinaryRate) / 2) a n ω) atTop (𝓝 (Y ω))) ∧
      (∫ ω, Y ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
        1 + ((1 + criticalBinaryRate) / 2) * a) :
    ¬Integrable criticalDerivativeMartingaleLimit (fieldLaw sharedShiftCriticalBinaryLaw) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let c := (1 + criticalBinaryRate) / 2
  have hRate : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hD := criticalBinaryDerivative_limit_of_truncated hadditive fun a ha => by
    obtain ⟨Y, _, hY, _⟩ := htruncated a ha
    exact hY.mono fun ω hω => ⟨Y ω, hω⟩
  intro hInt
  obtain ⟨a, ha⟩ := exists_nat_gt (max 0 (∫ ω, criticalDerivativeMartingaleLimit ω ∂μ))
  have haPos : 0 < a := Nat.cast_pos.mp ((le_max_left _ _).trans_lt ha)
  obtain ⟨Y, hYi, hY, hMean⟩ := htruncated a haPos
  unfold criticalBinaryDerivativeAdditiveZeroAndUpperBound at hadditive
  have hdom : Y ≤ᵐ[μ] fun ω => c * criticalDerivativeMartingaleLimit ω := by
    filter_upwards [hY, hD, hadditive]
      with ω ht hω ⟨hW, _⟩
    have hr := ((tendsto_const_nhds (x := 1 + c * (a : ℝ))).mul hW).add
      ((tendsto_const_nhds (x := c)).mul hω)
    have hr' : Tendsto (fun n => (1 + c * a) *
        (∑ u ∈ generation (tree ω) n, Real.exp (criticalBinaryTilt * position 0 ω u)) +
        c * criticalDerivativeMartingale n ω) atTop
        (𝓝 (c * criticalDerivativeMartingaleLimit ω)) := by
      simpa only [criticalBinaryTilt, mul_zero, zero_add] using hr
    apply le_of_tendsto_of_tendsto ht hr'
    filter_upwards [criticalBinaryDerivative_eventually_endpoints_nonpos hρ hW] with n hn
    exact criticalBinaryDerivative_upperTruncated_le_of_endpoints hc.le n ω fun u hu =>
      (hn u hu).trans (Nat.cast_nonneg a)
  have hle := integral_mono_ae hYi (hInt.const_mul c) hdom
  rw [hMean, integral_const_mul] at hle
  have hlt := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt ha) hc
  change 1 + c * (a : ℝ) ≤ c * ∫ ω, criticalDerivativeMartingaleLimit ω ∂μ at hle
  linarith

private theorem criticalBinaryDerivative_sum_derivative_cons (ω : ReproductionField) (j n : ℕ) :
    -(∑ u ∈ generation (tree (subfield ω j)) n,
      position 0 ω (j :: u) * Real.exp (criticalBinaryTilt * position 0 ω (j :: u))) =
    Real.exp (criticalBinaryTilt * (ω []).2 (j - 1)) *
      (criticalDerivativeMartingale n (subfield ω j) -
        (ω []).2 (j - 1) * ∑ u ∈ generation (tree (subfield ω j)) n,
          Real.exp (criticalBinaryTilt * position 0 (subfield ω j) u)) := by
  rw [criticalDerivativeMartingale, sub_eq_add_neg, ← neg_add, mul_neg, neg_inj]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hp : position 0 ω (j :: u) =
      (ω []).2 (j - 1) + position 0 (subfield ω j) u := by
    simp [position_eq_add_sum_increments]
  rw [hp, mul_add, Real.exp_add]
  ring

private theorem criticalBinaryDerivative_ae_limit_smoothing
    (hadditive : criticalBinaryDerivativeAdditiveZeroAndUpperBound)
    (hD : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n => criticalDerivativeMartingale n ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω))) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      criticalDerivativeMartingaleLimit ω =
        Real.exp (criticalBinaryTilt * (ω []).2 0) *
          criticalDerivativeMartingaleLimit (subfield ω 1) +
        Real.exp (criticalBinaryTilt * (ω []).2 1) *
          criticalDerivativeMartingaleLimit (subfield ω 2) := by
  unfold criticalBinaryDerivativeAdditiveZeroAndUpperBound at hadditive
  have hsub (j : ℕ) :
      ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
        Tendsto (fun n => criticalDerivativeMartingale n (subfield ω j)) atTop
          (𝓝 (criticalDerivativeMartingaleLimit (subfield ω j))) ∧
        Tendsto (fun n => ∑ u ∈ generation (tree (subfield ω j)) n,
          Real.exp (criticalBinaryTilt * position 0 (subfield ω j) u)) atTop (𝓝 0) := by
    have h : ∀ᵐ ζ ∂(fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => subfield ω j),
        Tendsto (fun n => criticalDerivativeMartingale n ζ) atTop
          (𝓝 (criticalDerivativeMartingaleLimit ζ)) ∧
        Tendsto (fun n => ∑ u ∈ generation (tree ζ) n,
          Real.exp (criticalBinaryTilt * position 0 ζ u)) atTop (𝓝 0) := by
      rw [fieldLaw_map_subfield]
      exact hD.and (hadditive.mono fun _ h => h.1)
    exact ae_of_ae_map (measurable_subfield j).aemeasurable h
  filter_upwards [hD, hsub 1, hsub 2, criticalBinaryDerivative_ae_binary] with ω hω h1 h2 hb
  apply tendsto_nhds_unique (hω.comp (tendsto_add_atTop_nat 1))
  have hlocal (j : ℕ)
      (hd : Tendsto (fun n => criticalDerivativeMartingale n (subfield ω j)) atTop
        (𝓝 (criticalDerivativeMartingaleLimit (subfield ω j))))
      (hw : Tendsto (fun n => ∑ u ∈ generation (tree (subfield ω j)) n,
        Real.exp (criticalBinaryTilt * position 0 (subfield ω j) u)) atTop (𝓝 0)) :
      Tendsto (fun n => -(∑ u ∈ generation (tree (subfield ω j)) n,
        position 0 ω (j :: u) * Real.exp (criticalBinaryTilt * position 0 ω (j :: u)))) atTop
        (𝓝 (Real.exp (criticalBinaryTilt * (ω []).2 (j - 1)) *
          criticalDerivativeMartingaleLimit (subfield ω j))) := by
    simp_rw [criticalBinaryDerivative_sum_derivative_cons]
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := Real.exp (criticalBinaryTilt * (ω []).2 (j - 1)))).mul
        (hd.sub ((tendsto_const_nhds (x := (ω []).2 (j - 1))).mul hw))
  have heq (n : ℕ) : criticalDerivativeMartingale (n + 1) ω =
      -(∑ u ∈ generation (tree (subfield ω 1)) n,
        position 0 ω (1 :: u) * Real.exp (criticalBinaryTilt * position 0 ω (1 :: u))) +
      -(∑ u ∈ generation (tree (subfield ω 2)) n,
        position 0 ω (2 :: u) * Real.exp (criticalBinaryTilt * position 0 ω (2 :: u))) := by
    rw [criticalDerivativeMartingale, criticalBinaryDerivative_sum_binary_succ (hb []), neg_add]
  simpa only [Function.comp_def, heq, Nat.reduceSub] using
    (hlocal 1 h1.1 h1.2).add (hlocal 2 h2.1 h2.2)

private theorem criticalBinaryDerivative_ae_limit_nonneg
    (hadditive : criticalBinaryDerivativeAdditiveZeroAndUpperBound)
    (hD : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n => criticalDerivativeMartingale n ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω))) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      0 ≤ criticalDerivativeMartingaleLimit ω := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  unfold criticalBinaryDerivativeAdditiveZeroAndUpperBound at hadditive
  filter_upwards [hD, hadditive] with ω hω ⟨hW, _⟩
  apply ge_of_tendsto hω
  filter_upwards [criticalBinaryDerivative_eventually_endpoints_nonpos hρ hW] with n hn
  exact neg_nonneg.mpr <| Finset.sum_nonpos fun u hu =>
    mul_nonpos_of_nonpos_of_nonneg (hn u hu) (Real.exp_pos _).le

private theorem criticalBinaryDerivative_limit_pos_of_converges
    (hadditive : criticalBinaryDerivativeAdditiveZeroAndUpperBound)
    (hD : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n => criticalDerivativeMartingale n ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω)))
    (hI : ¬Integrable criticalDerivativeMartingaleLimit
      (fieldLaw sharedShiftCriticalBinaryLaw)) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      0 < criticalDerivativeMartingaleLimit ω := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let Z : Set ReproductionField := {ω | criticalDerivativeMartingaleLimit ω = 0}
  have hZ : MeasurableSet Z :=
    measurable_criticalDerivativeMartingaleLimit (measurableSet_singleton 0)
  have hn := criticalBinaryDerivative_ae_limit_nonneg hadditive hD
  have hchild (j : ℕ) :
      ∀ᵐ ω ∂μ, 0 ≤ criticalDerivativeMartingaleLimit (subfield ω j) := by
    have hm : ∀ᵐ η ∂μ.map (fun ω => subfield ω j),
        0 ≤ criticalDerivativeMartingaleLimit η := by
      simpa only [μ, fieldLaw_map_subfield] using hn
    exact ae_of_ae_map (measurable_subfield j).aemeasurable hm
  let G : ReproductionField → Reproduction × (Fin 2 → ReproductionField) :=
    fun ω => (ω [], fun i => subfield ω (i.val + 1))
  let A : Set (Reproduction × (Fin 2 → ReproductionField)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => Z)
  have hA : MeasurableSet A := MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ => hZ)
  have hG : Measurable G := (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hrestrict : μ.restrict {ω | (ω []).1 = 2} = μ :=
    Measure.restrict_eq_self_of_ae_mem (criticalBinaryDerivative_ae_binary.mono fun ω h => h [])
  have hrestrictL : sharedShiftCriticalBinaryLaw.restrict {r | r.1 = 2} =
      sharedShiftCriticalBinaryLaw :=
    Measure.restrict_eq_self_of_ae_mem criticalBinaryDerivative_ae_binary_reproduction
  have hjoint : μ.map G = sharedShiftCriticalBinaryLaw.prod (Measure.pi fun _ : Fin 2 => μ) := by
    simpa only [μ, G, hrestrict, hrestrictL] using
      fieldLaw_restrict_root sharedShiftCriticalBinaryLaw 2
  have he : Z =ᵐ[μ] G ⁻¹' A := by
    filter_upwards [criticalBinaryDerivative_ae_limit_smoothing hadditive hD, hchild 1, hchild 2] with ω hs h1 h2
    have ha : ω ∈ G ⁻¹' A ↔
        criticalDerivativeMartingaleLimit (subfield ω 1) = 0 ∧
        criticalDerivativeMartingaleLimit (subfield ω 2) = 0 := by
      simp [G, A, Z, Fin.forall_fin_two]
    change (criticalDerivativeMartingaleLimit ω = 0) = (ω ∈ G ⁻¹' A)
    rw [hs, ha, add_eq_zero_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le h1)
      (mul_nonneg (Real.exp_pos _).le h2)]
    simp [Real.exp_ne_zero]
  have hfix : μ Z = μ Z * μ Z := by
    conv_lhs => rw [measure_congr he, ← Measure.map_apply hG hA, hjoint]
    change sharedShiftCriticalBinaryLaw.prod (Measure.pi fun _ : Fin 2 => μ)
      (Set.univ ×ˢ Set.pi Set.univ (fun _ => Z)) = μ Z * μ Z
    rw [Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi, Fin.prod_univ_two]
  have hzero : μ Z = 0 := by
    by_contra hne
    have h1 := (ENNReal.mul_eq_left hne (measure_ne_top μ Z)).mp hfix.symm
    have hae : criticalDerivativeMartingaleLimit =ᵐ[μ] 0 :=
      (mem_ae_iff_prob_eq_one hZ).mpr h1
    exact hI ((integrable_zero _ _ μ).congr hae.symm)
  filter_upwards [hn, measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω hne
  exact lt_of_le_of_ne hω (Ne.symm hne)

private theorem criticalBinaryDerivative_barrier_limits (a : ℕ) (ha : 0 < a) :
    ∃ Y : ReproductionField → ℝ, Integrable Y (fieldLaw sharedShiftCriticalBinaryLaw) ∧
      (∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
        Tendsto (fun n => criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
          ((1 + criticalBinaryRate) / 2) a n ω) atTop (𝓝 (Y ω))) ∧
      (∫ ω, Y ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
        1 + ((1 + criticalBinaryRate) / 2) * a :=
  criticalBinaryDerivative_upperTruncated_limit_mean (Nat.cast_pos.mpr ha)

/-! ## Biggins--Kyprianou conclusions -/

/-- Almost every critical binary field has its derivative martingale converging to the totalized
limit; see [BigginsKyprianou2004], Theorems 5.1--5.2, as applied by [AidekonHuZindy2013]. -/
theorem ae_tendsto_criticalDerivativeMartingale :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n : ℕ => criticalDerivativeMartingale n ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  exact criticalBinaryDerivative_limit_of_truncated CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound
    fun _ ha => criticalBinaryDerivative_ae_upperTruncated_converges (Nat.cast_pos.mpr ha)

private theorem criticalBinaryDerivative_nonintegrable_limit :
    ¬Integrable criticalDerivativeMartingaleLimit (fieldLaw sharedShiftCriticalBinaryLaw) :=
  criticalBinaryDerivative_limit_not_integrable_of_truncated
    CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound criticalBinaryDerivative_barrier_limits

/-- In the always-surviving binary model, the derivative-martingale limit is almost surely
strictly positive; see [BigginsKyprianou2004], Theorems 5.1--5.2, as applied by
[AidekonHuZindy2013]. -/
theorem ae_criticalDerivativeMartingaleLimit_pos :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      0 < criticalDerivativeMartingaleLimit ω := by
  exact criticalBinaryDerivative_limit_pos_of_converges CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound
    ae_tendsto_criticalDerivativeMartingale criticalBinaryDerivative_nonintegrable_limit

/-- The derivative-martingale limit has infinite first moment under the critical binary field
law; see [BigginsKyprianou2004], Theorems 5.1--5.2, as applied by [AidekonHuZindy2013]. -/
theorem criticalDerivativeMartingaleLimit_not_integrable :
    ¬Integrable criticalDerivativeMartingaleLimit
      (fieldLaw sharedShiftCriticalBinaryLaw) := by
  exact criticalBinaryDerivative_nonintegrable_limit

end BGW.BranchingRandomWalk
