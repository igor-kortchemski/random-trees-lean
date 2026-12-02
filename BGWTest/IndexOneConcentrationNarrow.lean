/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Concentration
public import BGW.StableTrees.IndexOne.SmallMaximum
public import BGW.StableTrees.IndexOne.Witness
public import BGW.LocallyFinite.SurvivalBridges

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Narrow checks for lattice concentration

Public-interface checks for sharp inversion at a point mass, the consecutive-atom spectral gap,
the product-law identity, sample-size arithmetic, and the two concrete witness local models.
-/

@[expose] public section

namespace BGWTest.IndexOneConcentrationNarrow

open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.RandomWalk
open BGW.StableTrees BGW.StableTrees.IndexOne BGW.StableTrees.Attraction
open BGW.LocallyFinite (offspringMean offspringMean_toMeasure)
open scoped BigOperators ENNReal

private theorem intWalk_dirac_zero (j : ℕ) :
    intWalk (Measure.dirac (0 : ℤ)) j = Measure.dirac 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [intWalk, ih]

example (j : ℕ) :
    intWalkProb (Measure.dirac (0 : ℤ)) j 0 = 1 ∧
      (2 * Real.pi)⁻¹ *
        (∫ t in -Real.pi..Real.pi, ‖integerCharFun (Measure.dirac (0 : ℤ)) t‖ ^ j) = 1 ∧
      intWalkProb (Measure.dirac (0 : ℤ)) j 0 ≤ (2 * Real.pi)⁻¹ *
        ∫ t in -Real.pi..Real.pi, ‖integerCharFun (Measure.dirac (0 : ℤ)) t‖ ^ j := by
  refine ⟨?_, ?_, intWalk_atom_le_integral_norm_integerCharFun _ _ _⟩
  · rw [intWalkProb, intWalk_dirac_zero]
    simp [measureReal_def]
  · simp [integerCharFun_apply]
    field_simp [Real.pi_ne_zero]
    norm_num

example : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : ℝ, 1 / 4 ≤ |x| → |x| ≤ 1 / 2 →
    ‖integerCharFun
      ((ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℤ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℤ))) (2 * Real.pi * x)‖ ≤ ρ := by
  let ν : Measure ℤ := ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 2) • Measure.dirac 1
  let _ : IsProbabilityMeasure ν := ⟨by
    norm_num [ν]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have ha : 0 < ν.real {0} := by norm_num [ν, measureReal_def]
  have hb : 0 < ν.real {0 + 1} := by norm_num [ν, measureReal_def]
  exact integerCharFun_spectralGap ν ha hb (1 / 4) (by norm_num)

private theorem pi_sum_real_eq_intWalkProb (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (j : ℕ) (z : ℤ) :
    (Measure.pi fun _ : Fin j => ν).real {ω | ∑ i, ω i = z} = intWalkProb ν j z := by
  rw [intWalkProb, measureReal_def, measureReal_def, ← map_sum_pi_eq_intWalk ν j,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  rfl

example (ν : Measure ℤ) [IsProbabilityMeasure ν] (j : ℕ) (z : ℤ) :
    (Measure.pi fun _ : Fin j => ν).real {ω | ∑ i, ω i = z} = intWalkProb ν j z :=
  pi_sum_real_eq_intWalkProb ν j z

example (n : ℕ) : n ≤ 3 * ((n + 2) / 3) ∧ 3 * ((n + 2) / 3) ≤ 3 * n := by
  omega

example : 4 ≤ 3 * ((4 + 2) / 3) ∧ 3 * ((4 + 2) / 3) ≤ 3 * 4 := by
  norm_num

private theorem indexOneLogScale_pos' {x : ℝ} (hx : 0 < x) : 0 < indexOneLogScale x := by
  have hlog : 0 < Real.log (x + Real.exp 1) := by
    apply Real.log_pos
    have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  exact div_pos zero_lt_one (sq_pos_of_pos hlog)

private theorem indexOneLogScale_measurable' : Measurable indexOneLogScale := by
  unfold indexOneLogScale
  fun_prop

private theorem indexOneLogScale_slowlyVarying' : SlowlyVarying indexOneLogScale := by
  intro a ha
  have hlog := (tendsto_log_mul_add_div_log_add_atTop ha (Real.exp 1) (Real.exp 1)).inv₀
    one_ne_zero
  have hpow := hlog.pow 2
  have heq : (fun x : ℝ => indexOneLogScale (a * x) / indexOneLogScale x) =ᶠ[atTop]
      (fun x : ℝ => (Real.log (a * x + Real.exp 1) /
        Real.log (x + Real.exp 1))⁻¹ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h₁ := indexOneLogScale_pos' (mul_pos ha hx)
    have h₂ := indexOneLogScale_pos' hx
    dsimp only [indexOneLogScale, Pi.inv_apply, Pi.pow_apply]
    field_simp [h₁.ne', h₂.ne']
  simpa only [inv_one, one_pow] using hpow.congr' heq.symm

private theorem stepLaw_real_nat_atom (μ : PMF ℕ) (n : ℕ) :
    (stepLaw μ).real {z : ℤ | z = (n : ℤ)} = (μ (n + 1)).toReal := by
  change ((stepLaw μ) _).toReal = _
  unfold stepLaw
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have hset : (fun k : ℕ => (k : ℤ) - 1) ⁻¹' {z : ℤ | z = (n : ℤ)} = {n + 1} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  rw [hset, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]

private theorem indexOneWitness_stepLaw_atom (n : ℕ) :
    (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} =
      indexOneTail (n + 1) - indexOneTail (n + 2) := by
  rw [stepLaw_real_nat_atom]
  have hset : Set.Ici (n + 1) \ Set.Ici (n + 2) = {n + 1} := by
    ext k
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff]
    omega
  have hdiff := measureReal_sdiff (μ := indexOneWitness.toMeasure)
    (s₁ := Set.Ici (n + 1)) (s₂ := Set.Ici (n + 2))
    (fun k hk => Set.Ici_subset_Ici.mpr (by omega : n + 1 ≤ n + 2) hk)
    MeasurableSet.of_discrete
  rw [hset] at hdiff
  simp only [measureReal_def] at hdiff
  rw [indexOneWitness_tail (by omega : 1 ≤ n + 1),
    indexOneWitness_tail (by omega : 1 ≤ n + 2)] at hdiff
  simpa only [
    PMF.toMeasure_apply_singleton indexOneWitness _ (measurableSet_singleton _)] using hdiff


private theorem nat_add_div_self_tendsto_one (j : ℕ) :
    Tendsto (fun n : ℕ => ((n + j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ => (j : ℝ) * (1 / (n : ℝ))) atTop (𝓝 ((j : ℝ) * 0)) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j : ℝ)
  have ht0 : Tendsto (fun n : ℕ => (j : ℝ) / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using hdiv
  have ht : Tendsto (fun n : ℕ => 1 + (j : ℝ) / n) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ht0
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  push_cast
  field_simp [hn]

private theorem indexOneLogScale_shift_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => indexOneLogScale (n + j) / indexOneLogScale n) atTop (𝓝 1) := by
  have hr := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
    indexOneLogScale_measurable' (fun _ hx => (indexOneLogScale_pos' hx).le)
    indexOneLogScale_slowlyVarying' one_pos tendsto_natCast_atTop_atTop
    (nat_add_div_self_tendsto_one j)
  apply hr.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]
  simp only [Nat.cast_add]

private theorem indexOneLogRatio_shift (j : ℕ) :
    Tendsto (fun n : ℕ => Real.log ((n + j : ℕ) + Real.exp 1) /
      Real.log (n + Real.exp 1)) atTop (𝓝 1) := by
  have h := (tendsto_log_mul_add_div_log_add_atTop one_pos
    ((j : ℝ) + Real.exp 1) (Real.exp 1)).comp tendsto_natCast_atTop_atTop
  simpa only [one_mul, Nat.cast_add, add_assoc, Function.comp_def] using h

private theorem nat_sq_div_add_one_add_two :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))) atTop (𝓝 1) := by
  have h₁ := (nat_add_div_self_tendsto_one 1).inv₀ one_ne_zero
  have h₂ := (nat_add_div_self_tendsto_one 2).inv₀ one_ne_zero
  have h := h₁.mul h₂
  simp only [inv_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  push_cast
  field_simp [hn]

private theorem witness_local_ratio_algebra (N A B D R₁ R₂ : ℝ)
    (hN : N ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) :
    ((D * R₁)⁻¹ ^ 2 / A - (D * R₂)⁻¹ ^ 2 / B) / (D⁻¹ ^ 2 / N ^ 2) =
      N ^ 2 / (A * B) * ((B * R₂ ^ 2 - A * R₁ ^ 2) / (R₁ ^ 2 * R₂ ^ 2)) := by
  field_simp [hN, hA, hB, hD, hR₁, hR₂]

private theorem indexOneWitness_localModel :
    Tendsto (fun n : ℕ => (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} /
      (indexOneLogScale n / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
  have hR₁ := indexOneLogRatio_shift 1
  have hR₂ := indexOneLogRatio_shift 2
  have hR₁sq := hR₁.pow 2
  have hR₂sq := hR₂.pow 2
  have hcoef := nat_sq_div_add_one_add_two
  have hD : Tendsto (fun n : ℕ => Real.log (n + Real.exp 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ (Real.exp 1) tendsto_natCast_atTop_atTop)
  have hlogDiff : Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (Real.log ((n : ℝ) + 2 + Real.exp 1) - Real.log ((n : ℝ) + 1 + Real.exp 1)) /
        Real.log (n + Real.exp 1)) atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun n => by
        apply div_nonneg
        · apply mul_nonneg (by positivity)
          exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
        · exact Real.log_nonneg (by
            have := Real.one_lt_exp_iff.mpr zero_lt_one
            linarith))
      ?_ (hD.inv_tendsto_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hA : (0 : ℝ) < (n : ℝ) + 1 + Real.exp 1 := by positivity
    have hB : (0 : ℝ) < (n : ℝ) + 2 + Real.exp 1 := by positivity
    have hlogA : 0 < Real.log ((n : ℝ) + 1 + Real.exp 1) :=
      Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith)
    have hle : Real.log ((n : ℝ) + 2 + Real.exp 1) -
        Real.log ((n : ℝ) + 1 + Real.exp 1) ≤
        1 / ((n : ℝ) + 1 + Real.exp 1) := by
      rw [← Real.log_div hB.ne' hA.ne']
      calc
        Real.log (((n : ℝ) + 2 + Real.exp 1) / ((n : ℝ) + 1 + Real.exp 1)) ≤
            ((n : ℝ) + 2 + Real.exp 1) / ((n : ℝ) + 1 + Real.exp 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hB hA)
        _ = 1 / ((n : ℝ) + 1 + Real.exp 1) := by field_simp [hA.ne']; ring
    have hnonneg : 0 ≤ Real.log ((n : ℝ) + 2 + Real.exp 1) -
        Real.log ((n : ℝ) + 1 + Real.exp 1) := by
      apply sub_nonneg.mpr
      apply Real.log_le_log (by positivity)
      linarith
    have hlogpos : 0 < Real.log (n + Real.exp 1) :=
      Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith)
    change ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 2 + Real.exp 1) -
        Real.log ((n : ℝ) + 1 + Real.exp 1)) / Real.log (n + Real.exp 1) ≤
      (Real.log (n + Real.exp 1))⁻¹
    apply (div_le_iff₀ hlogpos).2
    rw [inv_mul_cancel₀ hlogpos.ne']
    calc
      ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 2 + Real.exp 1) -
          Real.log ((n : ℝ) + 1 + Real.exp 1)) ≤
          (n + 1) / ((n : ℝ) + 1 + Real.exp 1) := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 1 := (div_le_one (by positivity)).2 (by have := Real.exp_pos 1; linarith)
  have hRdiff : Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1) -
        Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1))) atTop (𝓝 0) := by
    apply hlogDiff.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hlog : Real.log (n + Real.exp 1) ≠ 0 := by
      apply Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith) |>.ne'
    push_cast
    field_simp [hlog]
  have hterm : Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      ((Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2 -
        (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2))
      atTop (𝓝 0) := by
    have hadd := hR₂.add hR₁
    have hmul := hRdiff.mul hadd
    rw [zero_mul] at hmul
    apply hmul.congr'
    filter_upwards [] with n
    ring
  have hbracket : Tendsto (fun n : ℕ =>
      (((n : ℝ) + 2) * (Real.log ((n + 2 : ℕ) + Real.exp 1) /
        Real.log (n + Real.exp 1)) ^ 2 -
       ((n : ℝ) + 1) * (Real.log ((n + 1 : ℕ) + Real.exp 1) /
        Real.log (n + Real.exp 1)) ^ 2)) atTop (𝓝 1) := by
    have h := hR₂sq.add hterm
    simp only [one_pow, add_zero] at h
    apply h.congr'
    filter_upwards [] with n
    ring
  have hden : Tendsto (fun n : ℕ =>
      (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2 *
      (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2)
      atTop (𝓝 1) := by simpa only [one_pow, mul_one] using hR₁sq.mul hR₂sq
  have hfinal := (hcoef.mul hbracket).div hden one_ne_zero
  simp only [one_mul, div_one] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [indexOneWitness_stepLaw_atom]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : Real.log (n + Real.exp 1) ≠ 0 :=
    Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith) |>.ne'
  have hA : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hB : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hR₁0 := indexOneLogScale_pos' (show (0 : ℝ) < n + 1 by positivity)
  have hR₂0 := indexOneLogScale_pos' (show (0 : ℝ) < n + 2 by positivity)
  have hLn0 := indexOneLogScale_pos' hnR
  have htail₁ : indexOneTail (n + 1) =
      (Real.log (n + Real.exp 1) *
        (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)))⁻¹ ^ 2 /
        ((n : ℝ) + 1) := by
    rw [indexOneTail, ite_eq_right (by omega : n + 1 ≠ 0)]
    push_cast
    field_simp [hD]
  have htail₂ : indexOneTail (n + 2) =
      (Real.log (n + Real.exp 1) *
        (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)))⁻¹ ^ 2 /
        ((n : ℝ) + 2) := by
    rw [indexOneTail, ite_eq_right (by omega : n + 2 ≠ 0)]
    push_cast
    field_simp [hD]
  have hLn : indexOneLogScale n = (Real.log (n + Real.exp 1))⁻¹ ^ 2 := by
    unfold indexOneLogScale
    ring
  rw [htail₁, htail₂, hLn]
  simpa only [Pi.div_apply, mul_div_assoc] using
    (witness_local_ratio_algebra (n : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 2)
    (Real.log (n + Real.exp 1))
    (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1))
    (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1))
    hnR.ne' hA hB hD
    (div_ne_zero (Real.log_pos (by
      have := Real.one_lt_exp_iff.mpr zero_lt_one
      have he := Real.exp_pos 1
      push_cast
      linarith)).ne' hD)
    (div_ne_zero (Real.log_pos (by
      have := Real.one_lt_exp_iff.mpr zero_lt_one
      have he := Real.exp_pos 1
      push_cast
      linarith)).ne' hD)).symm

private theorem indexOneWitness_offspringMean_ne_top :
    offspringMean indexOneWitness.toMeasure ≠ ⊤ := by
  rw [offspringMean_toMeasure]
  exact indexOneWitness_mean_ne_top

/-- The mixture weight `q = (m_w + 1)⁻¹`, where `m_w` is the witness's offspring mean. -/
noncomputable def dilutionWeight : ℝ≥0∞ :=
  (offspringMean indexOneWitness.toMeasure + 1)⁻¹

private theorem dilutionWeight_ne_zero : dilutionWeight ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
    ⟨indexOneWitness_offspringMean_ne_top, ENNReal.one_ne_top⟩)

private theorem dilutionWeight_le_one : dilutionWeight ≤ 1 :=
  ENNReal.inv_le_one.mpr le_add_self

private theorem dilutionWeight_ne_top : dilutionWeight ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top dilutionWeight_le_one

private theorem dilutionWeight_toReal_pos : 0 < dilutionWeight.toReal :=
  ENNReal.toReal_pos dilutionWeight_ne_zero dilutionWeight_ne_top

/-- The offspring witness diluted by `δ₀`: `q • w + (1 - q) • δ₀`. -/
noncomputable def dilutedWitnessMeasure : Measure ℕ :=
  dilutionWeight • indexOneWitness.toMeasure + (1 - dilutionWeight) • Measure.dirac 0

local instance isProbabilityMeasure_dilutedWitnessMeasure :
    IsProbabilityMeasure dilutedWitnessMeasure := by
  constructor
  simp only [dilutedWitnessMeasure, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le dilutionWeight_le_one

/-- The diluted offspring law as a PMF. -/
noncomputable def dilutedWitness : PMF ℕ :=
  dilutedWitnessMeasure.toPMF

private theorem dilutedWitness_toMeasure : dilutedWitness.toMeasure = dilutedWitnessMeasure :=
  Measure.toPMF_toMeasure _

private theorem offspringMean_dilutedWitnessMeasure :
    offspringMean dilutedWitnessMeasure =
      dilutionWeight * offspringMean indexOneWitness.toMeasure := by
  rw [offspringMean, offspringMean, dilutedWitnessMeasure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac]
  simp only [Nat.cast_zero, smul_eq_mul, mul_zero, add_zero]

/-- The diluted law is subcritical: its mean is `q m_w = m_w / (m_w + 1) < 1`. -/
theorem dilutedWitness_subcritical : offspringMean dilutedWitness.toMeasure < 1 := by
  rw [dilutedWitness_toMeasure, offspringMean_dilutedWitnessMeasure]
  have hm := indexOneWitness_offspringMean_ne_top
  have hne : offspringMean indexOneWitness.toMeasure + 1 ≠ 0 := by positivity
  have hnt : offspringMean indexOneWitness.toMeasure + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hm, ENNReal.one_ne_top⟩
  calc dilutionWeight * offspringMean indexOneWitness.toMeasure
      < dilutionWeight * (offspringMean indexOneWitness.toMeasure + 1) :=
        (ENNReal.mul_lt_mul_iff_right dilutionWeight_ne_zero dilutionWeight_ne_top).mpr
          (ENNReal.lt_add_right hm one_ne_zero)
    _ = 1 := ENNReal.inv_mul_cancel hne hnt

private theorem stepLaw_dilutedWitness :
    stepLaw dilutedWitness = dilutionWeight • stepLaw indexOneWitness +
      (1 - dilutionWeight) • Measure.dirac (-1 : ℤ) := by
  rw [stepLaw, dilutedWitness_toMeasure, dilutedWitnessMeasure,
    Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_dirac' (measurable_of_countable _)]
  norm_num [stepLaw]

private theorem stepLaw_dilutedWitness_real {s : Set ℤ} (hs : (-1 : ℤ) ∉ s) :
    (stepLaw dilutedWitness).real s =
      dilutionWeight.toReal * (stepLaw indexOneWitness).real s := by
  simp only [measureReal_def, stepLaw_dilutedWitness, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_of_notMem hs, smul_eq_mul, mul_zero, add_zero,
    ENNReal.toReal_mul]

private theorem dilutedWitness_tail :
    IsRegVaryAtTop
      (fun x : ℝ => (stepLaw dilutedWitness).real {z : ℤ | x < (z : ℝ)}) (-1) := by
  intro c hc
  have hmem : ∀ y : ℝ, 0 ≤ y → (-1 : ℤ) ∉ {z : ℤ | y < (z : ℝ)} := by
    intro y hy h
    simp only [Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one] at h
    linarith
  apply (indexOneWitness_isIndexOneStepLaw.tail c hc).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  show (stepLaw indexOneWitness).real {z : ℤ | c * x < (z : ℝ)} /
      (stepLaw indexOneWitness).real {z : ℤ | x < (z : ℝ)} =
    (stepLaw dilutedWitness).real {z : ℤ | c * x < (z : ℝ)} /
      (stepLaw dilutedWitness).real {z : ℤ | x < (z : ℝ)}
  rw [stepLaw_dilutedWitness_real (hmem _ (mul_nonneg hc.le hx)),
    stepLaw_dilutedWitness_real (hmem x hx), mul_div_mul_left _ _ dilutionWeight_toReal_pos.ne']

/-- The diluted increment law satisfies the index-one hypotheses. -/
theorem dilutedWitness_isIndexOneStepLaw : IsIndexOneStepLaw (stepLaw dilutedWitness) := by
  refine isIndexOneStepLaw_stepLaw ?_ dilutedWitness_tail
  rw [← offspringMean_toMeasure]
  exact dilutedWitness_subcritical.ne_top

/-- The witness's local model, scaled by the same mixture weight `q`. -/
noncomputable def dilutedLogScale (x : ℝ) : ℝ :=
  dilutionWeight.toReal * indexOneLogScale x

private theorem dilutedLogScale_pos {x : ℝ} (hx : 0 < x) : 0 < dilutedLogScale x :=
  mul_pos dilutionWeight_toReal_pos (indexOneLogScale_pos' hx)

private theorem dilutedLogScale_measurable : Measurable dilutedLogScale := by
  unfold dilutedLogScale
  exact measurable_const.mul indexOneLogScale_measurable'

private theorem dilutedLogScale_slowlyVarying : SlowlyVarying dilutedLogScale := by
  intro c hc
  apply (indexOneLogScale_slowlyVarying' c hc).congr'
  filter_upwards with x
  show indexOneLogScale (c * x) / indexOneLogScale x =
    dilutionWeight.toReal * indexOneLogScale (c * x) /
      (dilutionWeight.toReal * indexOneLogScale x)
  rw [mul_div_mul_left _ _ dilutionWeight_toReal_pos.ne']

private theorem scaled_local_ratio {q w l d : ℝ} (hq : q ≠ 0) :
    q * w / (q * l / d) = w / (l / d) := by
  rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_assoc, mul_div_mul_left _ _ hq]

private theorem dilutedWitness_localModel :
    Tendsto (fun n : ℕ => (stepLaw dilutedWitness).real {z : ℤ | z = (n : ℤ)} /
      (dilutedLogScale n / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
  apply indexOneWitness_localModel.congr'
  filter_upwards with n
  have hmem : (-1 : ℤ) ∉ {z : ℤ | z = (n : ℤ)} := by
    simp only [Set.mem_ofPred_eq]
    omega
  show (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} /
      (indexOneLogScale n / (n : ℝ) ^ 2) =
    (stepLaw dilutedWitness).real {z : ℤ | z = (n : ℤ)} /
      (dilutedLogScale n / (n : ℝ) ^ 2)
  rw [stepLaw_dilutedWitness_real hmem, dilutedLogScale,
    scaled_local_ratio dilutionWeight_toReal_pos.ne']


private theorem stepLaw_real_neg_one (μ : PMF ℕ) :
    (stepLaw μ).real {-1} = (μ 0).toReal := by
  change ((stepLaw μ) _).toReal = _
  unfold stepLaw
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have hset : (fun k : ℕ => (k : ℤ) - 1) ⁻¹' {-1} = {0} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hset, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]

private theorem indexOneWitness_zero_toReal_pos : 0 < (indexOneWitness 0).toReal := by
  have hzero : indexOneWitness 0 = ENNReal.ofReal (1 - indexOneTail 1) := by
    rfl
  have hlog0 : 0 < Real.log ((1 : ℝ) + Real.exp 1) := by
    apply Real.log_pos
    have := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hlog : 1 < Real.log ((1 : ℝ) + Real.exp 1) := by
    apply Real.lt_log_iff_exp_lt (by positivity) |>.2
    linarith
  have htail : indexOneTail 1 < 1 := by
    simp only [indexOneTail, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul]
    rw [div_lt_one (sq_pos_of_pos hlog0)]
    nlinarith
  rw [hzero, ENNReal.toReal_ofReal (sub_nonneg.mpr htail.le)]
  exact sub_pos.mpr htail

private theorem apply_zero_ne_zero_of_subcritical (μ : PMF ℕ)
    (hsub : offspringMean μ.toMeasure < 1) : μ 0 ≠ 0 := by
  intro hzero
  have hle : (1 : ℝ≥0∞) ≤ offspringMean μ.toMeasure := by
    rw [offspringMean_toMeasure, ← PMF.tsum_coe μ]
    apply ENNReal.tsum_le_tsum
    intro j
    cases j with
    | zero => simp [hzero]
    | succ j =>
      exact le_mul_of_one_le_left' (by exact_mod_cast Nat.succ_pos j)
  exact (not_le_of_gt hsub) hle

private theorem dilutedWitness_zero_toReal_pos : 0 < (dilutedWitness 0).toReal :=
  ENNReal.toReal_pos (apply_zero_ne_zero_of_subcritical _ dilutedWitness_subcritical)
    (PMF.apply_ne_top _ _)

private theorem pi_real_singleton_const (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (j : ℕ) (z : ℤ) :
    (Measure.pi fun _ : Fin j => ν).real {fun _ => z} = (ν.real {z}) ^ j := by
  simp [measureReal_def, Measure.pi_singleton]

private theorem intWalkProb_neg_nat_pos (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hminus : 0 < ν.real {-1}) (n : ℕ) : 0 < intWalkProb ν n (-(n : ℤ)) := by
  rw [← pi_sum_real_eq_intWalkProb]
  have hsub : {fun _ : Fin n => (-1 : ℤ)} ⊆ {ω | ∑ i, ω i = -(n : ℤ)} := by
    intro ω hω
    simp only [Set.mem_singleton_iff] at hω
    subst ω
    simp
  calc
    0 < (ν.real {-1}) ^ n := pow_pos hminus n
    _ = (Measure.pi fun _ : Fin n => ν).real {fun _ => (-1 : ℤ)} :=
      (pi_real_singleton_const ν n (-1)).symm
    _ ≤ (Measure.pi fun _ : Fin n => ν).real {ω | ∑ i, ω i = -(n : ℤ)} :=
      measureReal_mono hsub (measure_ne_top _ _)


example : HasSpan (stepLaw indexOneWitness) 1 ∧
    Tendsto (fun n : ℕ => tailQuantile (stepLaw indexOneWitness) n / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => tailQuantile (stepLaw indexOneWitness) n /
      ((n : ℝ) * indexOneLogScale (tailQuantile (stepLaw indexOneWitness) n)))
      atTop (𝓝 1) := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  exact ⟨hasSpan_one_of_local _ indexOneWitness_localModel,
    hν.tendsto_scale_div_nat ha,
    hν.tendsto_scale_div_nat_mul (fun _ hx => indexOneLogScale_pos' hx)
      indexOneLogScale_measurable'
      indexOneLogScale_slowlyVarying' indexOneWitness_localModel ha⟩

example :
    (∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < |x| → |x| ≤ x₀ →
      c * |x| * indexOneLogScale (1 / |x|) ≤
        1 - ‖integerCharFun (stepLaw indexOneWitness) (2 * Real.pi * x)‖ ^ 2) ∧
    (∃ B : ℝ, 0 < B ∧ ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, M ≤ n →
      ∀ j : ℕ, n ≤ 3 * j →
      (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi,
        ‖integerCharFun (stepLaw indexOneWitness) t‖ ^ j) ≤
          B / tailQuantile (stepLaw indexOneWitness) n) := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  have hminus : 0 < (stepLaw indexOneWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact indexOneWitness_zero_toReal_pos
  exact ⟨integerCharFun_smallFrequency _ (fun _ hx => indexOneLogScale_pos' hx)
      indexOneLogScale_measurable' indexOneLogScale_slowlyVarying'
      indexOneWitness_localModel hminus,
    cauchy_integerCharFun_integral_bound hν (fun _ hx => indexOneLogScale_pos' hx)
      indexOneLogScale_measurable' indexOneLogScale_slowlyVarying'
      indexOneWitness_localModel hminus ha⟩

example (n : ℕ) : 0 < intWalkProb (stepLaw indexOneWitness) n (-(n : ℤ)) := by
  apply intWalkProb_neg_nat_pos
  rw [stepLaw_real_neg_one]
  exact indexOneWitness_zero_toReal_pos

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧
    (∀ n : ℕ, N ≤ n → intWalkProb (stepLaw indexOneWitness) n (-(n : ℤ)) ≤
      C / tailQuantile (stepLaw indexOneWitness) n) ∧
    (∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      intWalkProb (stepLaw indexOneWitness) ((n + 2) / 3) z ≤
        C / tailQuantile (stepLaw indexOneWitness) n) ∧
    ∀ᶠ n : ℕ in atTop, C / tailQuantile (stepLaw indexOneWitness) n < 1 := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  have hminus : 0 < (stepLaw indexOneWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact indexOneWitness_zero_toReal_pos
  obtain ⟨C, hC, N, hN, hatom⟩ := hν.intWalk_concentration_scale
    (fun _ hx => indexOneLogScale_pos' hx)
    indexOneLogScale_measurable' indexOneLogScale_slowlyVarying'
    indexOneWitness_localModel hminus ha
  refine ⟨C, hC, N, hN, ?_, ?_, (hν.tendsto_scale_atTop ha).const_div_atTop C |>.eventually
    (gt_mem_nhds zero_lt_one)⟩
  · intro n hn
    exact hatom n hn n (by omega) (by omega) (-(n : ℤ))
  · intro n hn z
    exact hatom n hn ((n + 2) / 3) (by omega) (by omega) z

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧
    (∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      (Measure.pi fun _ : Fin n => stepLaw indexOneWitness).real
        {ω | ∑ i, ω i = z} ≤ C / tailQuantile (stepLaw indexOneWitness) n) ∧
    (∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      (Measure.pi fun _ : Fin ((n + 2) / 3) => stepLaw indexOneWitness).real
        {ω | ∑ i, ω i = z} ≤ C / tailQuantile (stepLaw indexOneWitness) n) := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  have hminus : 0 < (stepLaw indexOneWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact indexOneWitness_zero_toReal_pos
  obtain ⟨C, hC, N, hN, hprod⟩ := hν.pi_sum_concentration_scale
    (fun _ hx => indexOneLogScale_pos' hx)
    indexOneLogScale_measurable' indexOneLogScale_slowlyVarying'
    indexOneWitness_localModel hminus ha
  refine ⟨C, hC, N, hN, ?_, ?_⟩
  · intro n hn z
    exact hprod n hn n (by omega) (by omega) z
  · intro n hn z
    exact hprod n hn ((n + 2) / 3) (by omega) (by omega) z

example : HasSpan (stepLaw dilutedWitness) 1 ∧
    Tendsto (fun n : ℕ => tailQuantile (stepLaw dilutedWitness) n / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => tailQuantile (stepLaw dilutedWitness) n /
      ((n : ℝ) * dilutedLogScale (tailQuantile (stepLaw dilutedWitness) n)))
      atTop (𝓝 1) := by
  have hν := dilutedWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw dilutedWitness) hν
  exact ⟨hasSpan_one_of_local _ dilutedWitness_localModel,
    hν.tendsto_scale_div_nat ha,
    hν.tendsto_scale_div_nat_mul (fun _ hx => dilutedLogScale_pos hx)
      dilutedLogScale_measurable dilutedLogScale_slowlyVarying dilutedWitness_localModel ha⟩

example :
    (∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < |x| → |x| ≤ x₀ →
      c * |x| * dilutedLogScale (1 / |x|) ≤
        1 - ‖integerCharFun (stepLaw dilutedWitness) (2 * Real.pi * x)‖ ^ 2) ∧
    (∃ B : ℝ, 0 < B ∧ ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, M ≤ n →
      ∀ j : ℕ, n ≤ 3 * j →
      (2 * Real.pi)⁻¹ * (∫ t in -Real.pi..Real.pi,
        ‖integerCharFun (stepLaw dilutedWitness) t‖ ^ j) ≤
          B / tailQuantile (stepLaw dilutedWitness) n) := by
  have hν := dilutedWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw dilutedWitness) hν
  have hminus : 0 < (stepLaw dilutedWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact dilutedWitness_zero_toReal_pos
  exact ⟨integerCharFun_smallFrequency _ (fun _ hx => dilutedLogScale_pos hx)
      dilutedLogScale_measurable dilutedLogScale_slowlyVarying
      dilutedWitness_localModel hminus,
    cauchy_integerCharFun_integral_bound hν (fun _ hx => dilutedLogScale_pos hx)
      dilutedLogScale_measurable dilutedLogScale_slowlyVarying
      dilutedWitness_localModel hminus ha⟩

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧
    (∀ n : ℕ, N ≤ n → ∀ z : ℤ, intWalkProb (stepLaw dilutedWitness) n z ≤
      C / tailQuantile (stepLaw dilutedWitness) n) ∧
    (∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      intWalkProb (stepLaw dilutedWitness) ((n + 2) / 3) z ≤
        C / tailQuantile (stepLaw dilutedWitness) n) ∧
    ∀ᶠ n : ℕ in atTop, C / tailQuantile (stepLaw dilutedWitness) n < 1 := by
  have hν := dilutedWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw dilutedWitness) hν
  have hminus : 0 < (stepLaw dilutedWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact dilutedWitness_zero_toReal_pos
  obtain ⟨C, hC, N, hN, hatom⟩ := hν.intWalk_concentration_scale
    (fun _ hx => dilutedLogScale_pos hx) dilutedLogScale_measurable
    dilutedLogScale_slowlyVarying dilutedWitness_localModel hminus ha
  refine ⟨C, hC, N, hN, ?_, ?_, (hν.tendsto_scale_atTop ha).const_div_atTop C |>.eventually
    (gt_mem_nhds zero_lt_one)⟩
  · intro n hn z
    exact hatom n hn n (by omega) (by omega) z
  · intro n hn z
    exact hatom n hn ((n + 2) / 3) (by omega) (by omega) z

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧
    (∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      (Measure.pi fun _ : Fin n => stepLaw dilutedWitness).real
        {ω | ∑ i, ω i = z} ≤ C / tailQuantile (stepLaw dilutedWitness) n) ∧
    (∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      (Measure.pi fun _ : Fin ((n + 2) / 3) => stepLaw dilutedWitness).real
        {ω | ∑ i, ω i = z} ≤ C / tailQuantile (stepLaw dilutedWitness) n) := by
  have hν := dilutedWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw dilutedWitness) hν
  have hminus : 0 < (stepLaw dilutedWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact dilutedWitness_zero_toReal_pos
  obtain ⟨C, hC, N, hN, hprod⟩ := hν.pi_sum_concentration_scale
    (fun _ hx => dilutedLogScale_pos hx) dilutedLogScale_measurable
    dilutedLogScale_slowlyVarying dilutedWitness_localModel hminus ha
  refine ⟨C, hC, N, hN, ?_, ?_⟩
  · intro n hn z
    exact hprod n hn n (by omega) (by omega) z
  · intro n hn z
    exact hprod n hn ((n + 2) / 3) (by omega) (by omega) z


example (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ N : ℕ, 0 < N ∧ ∃ R : ℝ, ∃ z : ℤ,
      R * tailQuantile (stepLaw indexOneWitness) N ≤ (z : ℝ) ∧
      0 < (stepLaw indexOneWitness).real {z} ∧
      0 < τ * ((N : ℝ) * (stepLaw indexOneWitness).real {z}) ∧
      (Measure.pi fun _ : Fin N => stepLaw indexOneWitness).real
        {x | ∑ i, x i = z + ⌊truncCentering (stepLaw indexOneWitness)
          (tailQuantile (stepLaw indexOneWitness)) N⌋ ∧
          ∀ i, (x i : ℝ) ≤ δ * (z : ℝ)} ≤
        τ * ((N : ℝ) * (stepLaw indexOneWitness).real {z}) := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  have hminus : 0 < (stepLaw indexOneWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact indexOneWitness_zero_toReal_pos
  obtain ⟨δ, hδ, hδhalf, N, R, hbound⟩ := hν.pi_sum_smallMax
    (fun _ hx => indexOneLogScale_pos' hx) indexOneLogScale_measurable'
    indexOneLogScale_slowlyVarying' indexOneWitness_localModel hminus ha τ hτ
  have ha0 : tailQuantile (stepLaw indexOneWitness) 0 = 0 := by
    have hempty : {x : ℝ | 0 ≤ x ∧ (stepLaw indexOneWitness).real
        {z : ℤ | x < (z : ℝ)} ≤ 0} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨_hx, htail⟩
      have hpos := hν.tail_pos x
      exact (not_le_of_gt hpos) htail
    simp [tailQuantile, hempty]
  have hN : 0 < N := by
    by_contra hN
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst N
    have hzero := hbound 0 le_rfl 0 (by rw [ha0]; norm_num)
    norm_num [ha0, truncCentering, measureReal_def] at hzero
  have hatom : ∀ᶠ n : ℕ in atTop, 0 < (stepLaw indexOneWitness).real {(n : ℤ)} := by
    have hevent := indexOneWitness_localModel.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hevent, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < indexOneLogScale n / (n : ℝ) ^ 2 :=
      div_pos (indexOneLogScale_pos' hnR) (sq_pos_of_pos hnR)
    have hratio : 0 < (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} /
        (indexOneLogScale n / (n : ℝ) ^ 2) := hn
    simpa only [Set.ofPred_eq_eq_singleton] using (div_pos_iff_of_pos_right hden).mp hratio
  obtain ⟨K, hK⟩ := eventually_atTop.1 hatom
  let z : ℤ := max ⌈R * tailQuantile (stepLaw indexOneWitness) N⌉ (K : ℤ)
  have hzK : (K : ℤ) ≤ z := le_max_right _ _
  have hznonneg : 0 ≤ z := (Int.natCast_nonneg K).trans hzK
  have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznonneg
  have hrange : R * tailQuantile (stepLaw indexOneWitness) N ≤ (z : ℝ) := by
    calc
      _ ≤ (⌈R * tailQuantile (stepLaw indexOneWitness) N⌉ : ℝ) := Int.le_ceil _
      _ ≤ ((max ⌈R * tailQuantile (stepLaw indexOneWitness) N⌉ (K : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast le_max_left ⌈R * tailQuantile (stepLaw indexOneWitness) N⌉ (K : ℤ)
      _ = (z : ℝ) := rfl
  have hatomz : 0 < (stepLaw indexOneWitness).real {z} := by
    have hh := hK z.toNat (by omega)
    rw [hzNat] at hh
    exact hh
  have hposrhs : 0 < τ * ((N : ℝ) * (stepLaw indexOneWitness).real {z}) := by
    have hnR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  exact ⟨δ, hδ, hδhalf, N, hN, R, z, hrange, hatomz, hposrhs,
    hbound N le_rfl z hrange⟩


/-- The seven hypotheses needed by Berger's local limit, supplied by the concrete index-one
witness used throughout this test module. -/
theorem indexOneWitness_bergerLocalLimit_hypotheses :
    IsIndexOneStepLaw (stepLaw indexOneWitness) ∧
      (∀ x : ℝ, 0 < x → 0 < indexOneLogScale x) ∧
      Measurable indexOneLogScale ∧ SlowlyVarying indexOneLogScale ∧
      Tendsto (fun n : ℕ => (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} /
        (indexOneLogScale n / (n : ℝ) ^ 2)) atTop (𝓝 1) ∧
      0 < (stepLaw indexOneWitness).real {-1} ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (stepLaw indexOneWitness).real
        {z : ℤ | tailQuantile (stepLaw indexOneWitness) n ≤ (z : ℝ)})
        atTop (𝓝 1) := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  have hminus : 0 < (stepLaw indexOneWitness).real {-1} := by
    rw [stepLaw_real_neg_one]
    exact indexOneWitness_zero_toReal_pos
  exact ⟨hν, (fun _ hx => indexOneLogScale_pos' hx), indexOneLogScale_measurable',
    indexOneLogScale_slowlyVarying', indexOneWitness_localModel, hminus, ha⟩

end BGWTest.IndexOneConcentrationNarrow
