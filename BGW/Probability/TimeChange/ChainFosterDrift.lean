/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpData
public import BGW.Probability.TimeChange.AbsorptionMeanConvergence
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import BGW.Probability.TimeChange.ChainFosterDriftAuxPower
import BGW.Probability.TimeChange.ChainFosterDriftAuxEntrance
import BGW.Probability.TimeChange.ChainFosterDriftAuxLaplace
import BGW.Probability.TimeChange.ChainFosterDriftAuxRecurrence
import BGW.Probability.TimeChange.ChainFosterDriftAuxDecay
import BGW.Probability.TimeChange.ChainFosterDriftAuxCutoffs
import BGW.Probability.TimeChange.ChainFosterDriftAuxModulation
import BGW.Probability.TimeChange.ChainFosterDriftAuxPositivity
/-!
# [BertoinKortchemski2016] source drift and Foster absorption
This module converts the regularly varying source hypotheses into whole-line drift, stopped
power supermartingales, absorption finiteness and Foster rate-power premises.
-/
@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace BGW.Probability.TimeChange
open BGW.Skorokhod BGW.Probability BGW.Analysis.RegularVariation
/-! ## 1. Integrability, source predicates and whole-line drift -/
/-- The compensated exponential integrand in the [BertoinKortchemski2016] normalization. -/
noncomputable def levyLaplaceExponentIntegrand (β : ℝ) : ℝ → ℝ :=
  fun y => Real.exp (β * y) - 1 -
    Set.indicator (Icc (-1 : ℝ) 1) (fun z => β * z) y
/-- The real Laplace exponent associated with the [BertoinKortchemski2016] data. -/
-- Its meaningful case assumes Bochner integrability of `levyLaplaceExponentIntegrand β`
-- under `data.Pi`; without it, the nonintegrable integral contributes the totalized value zero.
noncomputable def levyLaplaceExponent (data : LogJumpGeneratorData) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β ^ 2 + data.b * β +
    ∫ y, levyLaplaceExponentIntegrand β y ∂data.Pi
/-- The whole-line scaled compound logarithmic drift. -/
-- Its meaningful case assumes Bochner integrability of `fun y => Real.exp (β * y) - 1`
-- under `logRatioJumpLaw data.P n`; otherwise the integral contributes the totalized value zero.
noncomputable def compoundWholeLineDrift (data : LogJumpGeneratorData) (n : ℕ) (β : ℝ) : ℝ :=
  data.a n * ∫ y, (Real.exp (β * y) - 1) ∂logRatioJumpLaw data.P n
/-- The scaled exponential tail above logarithmic level one. -/
-- Its meaningful case assumes Bochner integrability of `fun y => Real.exp (β * y)` on
-- `Ici 1` under `logRatioJumpLaw data.P n`; otherwise the integral contributes zero.
noncomputable def upwardExponentialTail (data : LogJumpGeneratorData) (n : ℕ) (β : ℝ) : ℝ :=
  data.a n * ∫ y in Ici (1 : ℝ), Real.exp (β * y) ∂logRatioJumpLaw data.P n
/-- Eventual tail integrability together with a uniform real ceiling. -/
def UpwardTailBound (data : LogJumpGeneratorData) (β : ℝ) : Prop :=
  ∃ C : ℝ, (∀ᶠ n in atTop, IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1)
      (logRatioJumpLaw data.P n)) ∧
    ∀ᶠ n in atTop, upwardExponentialTail data n β ≤ C
/-- Source hypothesis A3 at one positive exponential exponent. -/
def HasUpwardTailBoundAtPositiveExponent (data : LogJumpGeneratorData) : Prop :=
  ∃ β : ℝ, 0 < β ∧ UpwardTailBound data β
/-- Source hypothesis A4 with genuine limiting integrability and negative exponent. -/
def HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex (data : LogJumpGeneratorData) (β₀ γ : ℝ) : Prop :=
  0 < γ ∧ γ < β₀ ∧ UpwardTailBound data β₀ ∧
    Integrable (levyLaplaceExponentIntegrand β₀) data.Pi ∧
    levyLaplaceExponent data β₀ < 0
/-- Finite power moments above the accessible cutoff. -/
def PowerMomentsAboveCutoff (data : LogJumpGeneratorData) (K : ℕ) (β₀ : ℝ) : Prop :=
  ∀ n, K < n → Integrable (fun k : ℕ => (k : ℝ) ^ β₀) (data.P n)
/-- Finite power moments at every positive state. -/
def PositiveStateMoments (data : LogJumpGeneratorData) (β₀ : ℝ) : Prop :=
  ∀ n, 1 ≤ n → Integrable (fun k : ℕ => (k : ℝ) ^ β₀) (data.P n)
/-- Positive probability of eventually reaching the low-state set from every positive start. -/
def LowStateAccessible (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K : ℕ) : Prop :=
  ∀ j, 1 ≤ j → 0 <
    (canonicalChainMeasure P j).real {x | ∃ k, x k ∈ Iic K}
/-- A4 supplies integrability of the limiting Laplace integrand through validity, A1 and the
tail bound. A2 is unnecessary for this bridge. -/
theorem integrable_levyLaplaceExponentIntegrand (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) {β : ℝ}
    (hβ : 0 < β) (htail : UpwardTailBound data β) :
    Integrable (levyLaplaceExponentIntegrand β) data.Pi := by
  let G (m : ℕ) (y : ℝ) := FosterEstimates.tailTest β m (vagueRatioExp y)
  have hG (m : ℕ) : Measurable (G m) :=
    (FosterEstimates.continuous_tailTest hβ.le m).measurable.comp
      (ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable)
  have hg0 (m : ℕ) (y : ℝ) : 0 ≤ G m y := FosterEstimates.tailTest_nonneg β m _
  have hlow (m : ℕ) {y : ℝ} (hy : y ≤ 1) : G m y = 0 :=
    FosterEstimates.tailTest_zero (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy))
  have hweight := hdata.2.2.2.2.2.2.2
  have hfin : data.Pi (Ici (1 : ℝ)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hweight.measure_ge_lt_top zero_lt_one).ne (measure_mono ?_)
    intro y (hy : 1 ≤ y)
    exact le_min le_rfl (by nlinarith)
  have hcut (m : ℕ) :
      (Ici (1 : ℝ)).indicator (G m) = G m := by
    ext y
    by_cases hy : y ∈ Ici (1 : ℝ)
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, hlow m (le_of_not_ge hy)]
  have hGi (m : ℕ) : Integrable (G m) data.Pi := by
    have hbnd : IntegrableOn (G m) (Ici 1) data.Pi := by
      apply (integrableOn_const (C := (Real.exp 2 + m) ^ β) hfin).mono'
        (hG m).aestronglyMeasurable
      exact ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hg0 m y)]
        exact FosterEstimates.tailTest_le hβ.le m _
    exact hcut m ▸ (integrable_indicator_iff measurableSet_Ici).2 hbnd
  obtain ⟨C, hti, htb⟩ := htail
  have hbound (m : ℕ) : (∫ y, G m y ∂data.Pi) ≤ C := by
    let F : C(VagueRatioState, ℝ) :=
      ⟨fun z => FosterEstimates.tailTest β m z, (FosterEstimates.continuous_tailTest hβ.le m).comp
        continuous_subtype_val⟩
    let S : Set VagueRatioState := Subtype.val ⁻¹' Ici (ENNReal.ofReal (Real.exp 1))
    have hs1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp 1) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
      exact Real.one_lt_exp_iff.mpr zero_lt_one
    have hS : IsCompact S := by
      apply Subtype.isCompact_iff.mpr
      have hsub : Ici (ENNReal.ofReal (Real.exp 1)) ⊆
          Set.range (Subtype.val : VagueRatioState → ℝ≥0∞) := by
        intro z hz
        have hne : z ≠ 1 := fun he => hs1.not_ge (he ▸ hz)
        exact ⟨⟨z, hne⟩, rfl⟩
      rw [Set.image_preimage_eq_inter_range, inter_eq_left.mpr hsub]
      exact isClosed_Ici.isCompact
    have hF : HasCompactSupport F := by
      apply HasCompactSupport.of_support_subset_isCompact hS
      intro z hz
      change ENNReal.ofReal (Real.exp 1) ≤ z.val
      by_contra! h
      exact hz (FosterEstimates.tailTest_zero h.le)
    have heq (y : ℝ) : vagueRatioExtend F (vagueRatioExp y) = G m y := by
      by_cases hy : vagueRatioExp y = 1
      · simp only [vagueRatioExtend, hy, dite_true]
        exact (FosterEstimates.tailTest_zero (hy.le.trans hs1.le)).symm
      · simp only [vagueRatioExtend, hy, dite_false]
        rfl
    apply le_of_tendsto (by simpa only [heq] using hA1 F hF)
    filter_upwards [hti, htb] with n hn hCn
    have hcomp : (∫ y in Ici (1 : ℝ), G m y ∂logRatioJumpLaw data.P n) ≤
        ∫ y in Ici (1 : ℝ), Real.exp (β * y) ∂logRatioJumpLaw data.P n := by
      have hI := hn.mono' (hG m).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hg0 m y)]
        exact FosterEstimates.tailTest_exp_le hβ.le m y)
      exact integral_mono hI hn (FosterEstimates.tailTest_exp_le hβ.le m)
    rw [← hcut m, integral_indicator measurableSet_Ici]
    exact (mul_le_mul_of_nonneg_left hcomp (hdata.2.2.1 n)).trans hCn
  have hhigh : IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ioi 2) data.Pi := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp (β * y)) _)
      (ae_of_all _ fun _ => Real.exp_nonneg _)).mp
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    let I (m : ℕ) (y : ℝ) := ENNReal.ofReal (G m y)
    calc
      _ ≤ ∫⁻ y in Ioi (2 : ℝ), liminf (fun m => I m y) atTop ∂data.Pi := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (2 : ℝ)))] with y hy
        have he := FosterEstimates.eventually_tailTest_eq β hy.le
        have hlim : Tendsto (fun m => I m y) atTop (𝓝 (ENNReal.ofReal (Real.exp (β * y)))) :=
          tendsto_const_nhds.congr' (he.mono fun _ h => congrArg ENNReal.ofReal h.symm)
        exact hlim.liminf_eq.ge
      _ ≤ liminf (fun m => ∫⁻ y in Ioi (2 : ℝ), I m y ∂data.Pi) atTop :=
        lintegral_liminf_le (fun m => (hG m).ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := by
        have hb : ∀ᶠ m in atTop, (∫⁻ y in Ioi (2 : ℝ), I m y ∂data.Pi) ≤ ENNReal.ofReal C :=
          Eventually.of_forall fun m => calc
            _ ≤ ∫⁻ y, I m y ∂data.Pi := setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (∫ y, G m y ∂data.Pi) :=
              (ofReal_integral_eq_lintegral_ofReal (hGi m) (ae_of_all _ (hg0 m))).symm
            _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hbound m)
        exact le_trans liminf_le_limsup (limsup_le_of_le (h := hb))
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  refine ⟨FosterEstimates.integrableOn_compensated_exp_low hβ hweight, ?_⟩
  have hfin2 : data.Pi (Ioi (2 : ℝ)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfin (measure_mono ?_)
    intro y (hy : 2 < y)
    exact show 1 ≤ y by linarith
  apply (hhigh.sub (integrableOn_const (C := (1 : ℝ)) hfin2)).congr_fun ?_ measurableSet_Ioi
  intro y (hy : 2 < y)
  simp [levyLaplaceExponentIntegrand, indicator_of_notMem
    (show y ∉ Icc (-1 : ℝ) 1 from fun hy' => by linarith [hy'.2])]
/-- Package the source form of A4 with the integrability derived from A1, validity and
the tail bound. A2 is still a standing source hypothesis but is not needed here. -/
theorem hasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex_of_tailBound_of_neg (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) {β₀ γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β₀)
    (htail : UpwardTailBound data β₀) (hneg : levyLaplaceExponent data β₀ < 0) :
    HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data β₀ γ := by
  exact ⟨hγ, hγβ, htail, integrable_levyLaplaceExponentIntegrand data hdata hA1
    (hγ.trans hγβ) htail, hneg⟩
/-- Tail control makes each sufficiently late whole-line drift integral genuine. -/
theorem compoundWholeLineDrift_integrable (data : LogJumpGeneratorData) (hdata : data.Valid)
    {β : ℝ} (hβ : 0 < β) (htail : UpwardTailBound data β) :
    ∀ᶠ n in atTop, Integrable (fun y : ℝ => Real.exp (β * y) - 1)
      (logRatioJumpLaw data.P n) := by
  let _ : IsMarkovKernel data.P := hdata.1
  obtain ⟨C, hint, hbound⟩ := htail
  filter_upwards [hint] with n hn
  have hfinite : IsFiniteMeasure (logRatioJumpLaw data.P n) := by
    by_cases hzero : n = 0
    · simpa [logRatioJumpLaw, hzero] using (inferInstance : IsFiniteMeasure (0 : Measure ℝ))
    · simp only [logRatioJumpLaw, hzero, ↓reduceIte]
      infer_instance
  let _ := hfinite
  have hlow : IntegrableOn (fun y : ℝ => Real.exp (β * y) - 1) (Iic 1)
      (logRatioJumpLaw data.P n) := by
    apply (integrableOn_const (C := Real.exp β + 1) (by simp)).mono'
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp (β * y) - 1) _)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have hexp : Real.exp (β * y) ≤ Real.exp β := by
      apply Real.exp_le_exp.mpr
      simpa using mul_le_mul_of_nonneg_left hy hβ.le
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.exp_pos (β * y)]
  have hhigh : IntegrableOn (fun y : ℝ => Real.exp (β * y) - 1) (Ici 1)
      (logRatioJumpLaw data.P n) := hn.sub (by simp)
  rw [← integrableOn_univ, ← Iic_union_Ici_of_le le_rfl, integrableOn_union]
  exact ⟨hlow, hhigh⟩
/-- H42 at `β₀` gives H42 at every smaller positive exponent, including at state zero. -/
-- State zero is handled as a destination of the transition.
theorem powerMomentsAboveCutoff_mono (data : LogJumpGeneratorData) {K : ℕ} {β' β₀ : ℝ}
    (hβ' : 0 < β') (hle : β' ≤ β₀)
    (hH42 : PowerMomentsAboveCutoff data K β₀) : PowerMomentsAboveCutoff data K β' := by
  intro n hn
  apply (hH42 n hn).mono' (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with k
  have hcast : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hcast β')]
  rcases k with _ | k
  · simp [Real.zero_rpow hβ'.ne', Real.zero_rpow (hβ'.trans_le hle).ne']
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) hle
private theorem upwardTailBound_mono (data : LogJumpGeneratorData) (hdata : data.Valid)
    {β' β : ℝ} (hle : β' ≤ β) (htail : UpwardTailBound data β) :
    UpwardTailBound data β' := by
  obtain ⟨C, hint, hbound⟩ := htail
  refine ⟨C, ?_, ?_⟩
  · filter_upwards [hint] with n hn
    apply hn.mono' (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp (β' * y)) _)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hy))
  · filter_upwards [hint, hbound] with n hn hCn
    have hnew : IntegrableOn (fun y : ℝ => Real.exp (β' * y)) (Ici 1)
        (logRatioJumpLaw data.P n) := by
      apply hn.mono' (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp (β' * y)) _)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hy))
    have hleint : (∫ y in Ici (1 : ℝ), Real.exp (β' * y) ∂logRatioJumpLaw data.P n) ≤
        ∫ y in Ici (1 : ℝ), Real.exp (β * y) ∂logRatioJumpLaw data.P n := by
      apply setIntegral_mono_on hnew hn measurableSet_Ici
      intro y hy
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hy))
    calc
      upwardExponentialTail data n β' ≤ upwardExponentialTail data n β :=
        mul_le_mul_of_nonneg_left hleint (hdata.2.2.1 n)
      _ ≤ C := hCn
private theorem levyLaplaceExponent_neg_of_lt (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (htail : UpwardTailBound data β₀) (hneg : levyLaplaceExponent data β₀ < 0)
    {β' : ℝ} (hβ' : 0 < β') (hlt : β' < β₀) : levyLaplaceExponent data β' < 0 := by
  let t : ℝ := β' / β₀
  have ht0 : 0 < t := div_pos hβ' hβ₀
  have ht1 : t < 1 := (div_lt_one hβ₀).mpr hlt
  have htβ : t * β₀ = β' := by
    dsimp [t]
    field_simp
  have hI₀ := integrable_levyLaplaceExponentIntegrand data hdata hA1 hβ₀ htail
  have hI' := integrable_levyLaplaceExponentIntegrand data hdata hA1 hβ'
    (upwardTailBound_mono data hdata hlt.le htail)
  have hpoint (y : ℝ) : levyLaplaceExponentIntegrand β' y ≤
      t * levyLaplaceExponentIntegrand β₀ y := by
    have hexp : Real.exp (β' * y) ≤ (1 - t) * Real.exp ((0 : ℝ) * y) +
        t * Real.exp (β₀ * y) := by
      rw [show β' * y = (1 - t) * (0 : ℝ) * y + t * (β₀ * y) by
        rw [← htβ]
        ring]
      have hc : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := convexOn_exp
      have hx : (0 : ℝ) * y ∈ (Set.univ : Set ℝ) := mem_univ _
      have hy : β₀ * y ∈ (Set.univ : Set ℝ) := mem_univ _
      simpa only [smul_eq_mul, mul_assoc] using hc.2 hx hy
        (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    have hlin : Set.indicator (Icc (-1 : ℝ) 1) (fun z => β' * z) y =
        t * Set.indicator (Icc (-1 : ℝ) 1) (fun z => β₀ * z) y := by
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hy]
        rw [← htβ]
        ring
      · simp [Set.indicator_of_notMem hy]
    rw [levyLaplaceExponentIntegrand, levyLaplaceExponentIntegrand, hlin]
    simp only [zero_mul, Real.exp_zero] at hexp
    linarith
  have hint : (∫ y, levyLaplaceExponentIntegrand β' y ∂data.Pi) ≤
      t * ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi := by
    have hmul : Integrable (fun y => t * levyLaplaceExponentIntegrand β₀ y) data.Pi :=
      hI₀.const_mul t
    have hle := integral_mono hI' hmul hpoint
    rwa [integral_const_mul] at hle
  have hpoly : (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β' ^ 2 + data.b * β' ≤
      t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀) := by
    rw [← htβ]
    have hA : 0 ≤ (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 := by positivity
    calc
      (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * (t * β₀) ^ 2 + data.b * (t * β₀) =
          t ^ 2 * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2) + t * (data.b * β₀) := by
        ring
      _ ≤ t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2) + t * (data.b * β₀) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith : t ^ 2 ≤ t) hA) le_rfl
      _ = t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀) := by ring
  have hle : levyLaplaceExponent data β' ≤ t * levyLaplaceExponent data β₀ := by
    unfold levyLaplaceExponent
    calc
      (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β' ^ 2 + data.b * β' +
          ∫ y, levyLaplaceExponentIntegrand β' y ∂data.Pi ≤
        t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀) +
          t * ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi := add_le_add hpoly hint
      _ = t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀ +
          ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi) := by ring
  exact hle.trans_lt (mul_neg_of_pos_of_neg ht0 hneg)
/-- Source `eq:claim`, at an exponent strictly below the integrable A3 exponent.
`_hrv`, `_hpos`, `_hγ` and `_hβ` are retained as source context. -/
-- `_hrv`, `_hpos` and `_hγ` describe regular variation and positive rates of the source scale.
-- `_hβ` is genuinely unused: positivity follows from `0 < β₀ < β`.
@[nolint unusedArguments]
theorem compoundWholeLineDrift_tendsto_and_levyLaplaceExponent_neg (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) {β β₀ γ : ℝ}
    (hA3 : UpwardTailBound data β) (_hrv : RegularlyVaryingSeq γ data.a)
    (_hpos : ∀ n, 1 ≤ n → 0 < data.a n)
    (_hγ : 0 < γ) (_hβ : 0 < β) (hβ₀ : 0 < β₀) (hinterior : β₀ < β)
    (hneg : levyLaplaceExponent data β₀ < 0) :
    (Tendsto (fun n => compoundWholeLineDrift data n β₀) atTop
      (𝓝 (levyLaplaceExponent data β₀))) ∧ levyLaplaceExponent data β₀ < 0 := by
  refine ⟨?_, hneg⟩
  let _ : IsMarkovKernel data.P := hdata.1
  let μ := logRatioJumpLaw data.P
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := by
    by_cases hn : n = 0
    · simpa [μ, logRatioJumpLaw, hn] using (inferInstance : IsFiniteMeasure (0 : Measure ℝ))
    · simp only [μ, logRatioJumpLaw, hn, ↓reduceIte]
      infer_instance
  let S := Icc (-1 : ℝ) 1
  let L := S.indicator (fun y => β₀ * y)
  let Q := S.indicator (fun y => (β₀ ^ 2 / 2) * y ^ 2)
  have hweights := hdata.2.2.2.2.2.2.2
  have hiQ (ρ : Measure ℝ) (h : IntegrableOn (fun y : ℝ => y ^ 2) S ρ) :
      Integrable Q ρ := (integrable_indicator_iff measurableSet_Icc).2 (h.const_mul _)
  have hL (n : ℕ) : Integrable L (μ n) := (integrable_indicator_iff measurableSet_Icc).2
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc)
  have hQ (n : ℕ) : Integrable Q (μ n) := hiQ _
    ((continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hQν := hiQ data.Pi (FosterEstimates.integrableOn_truncated_square hweights)
  have hLQ (y : ℝ) : FosterEstimates.expRemainder β₀ y + Q y =
      levyLaplaceExponentIntegrand β₀ y := by
    unfold FosterEstimates.expRemainder levyLaplaceExponentIntegrand
    by_cases hy : y ∈ S
    · simp only [Q, S, indicator_of_mem hy]
      ring
    · simp only [Q, S, indicator_of_notMem hy, add_zero]
  have hcomp (y : ℝ) : FosterEstimates.expRemainder β₀ y + Q y + L y = Real.exp (β₀ * y) - 1 := by
    rw [hLQ, levyLaplaceExponentIntegrand]
    exact sub_add_cancel _ _
  have hIν := integrable_levyLaplaceExponentIntegrand data hdata hA1 hβ₀
    (upwardTailBound_mono data hdata hinterior.le hA3)
  have hiν : Integrable (FosterEstimates.expRemainder β₀) data.Pi := by
    refine (hIν.sub hQν).congr (ae_of_all _ fun y => ?_)
    rw [Pi.sub_apply, ← hLQ, add_sub_cancel_right]
  have hiμ : ∀ᶠ n in atTop, Integrable (FosterEstimates.expRemainder β₀) (μ n) := by
    filter_upwards [compoundWholeLineDrift_integrable data hdata hβ₀
      (upwardTailBound_mono data hdata hinterior.le hA3)] with n hn
    refine ((hn.sub (hL n)).sub (hQ n)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply, ← hcomp y, add_sub_cancel_right]
  have htν : IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1) data.Pi := by
    have hfin : data.Pi (Ici (1 : ℝ)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hweights.measure_ge_lt_top zero_lt_one).ne (measure_mono ?_)
      intro y (hy : 1 ≤ y)
      exact le_min le_rfl (by nlinarith)
    have hi := (integrable_levyLaplaceExponentIntegrand data hdata hA1 (hβ₀.trans hinterior)
      hA3).integrableOn.add (integrableOn_const (C := (1 : ℝ)) hfin)
    apply hi.congr
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (1 : ℝ))),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hdata.2.2.2.2.2.2.1)] with y hy hy'
    have hy₁ : 1 < y := lt_of_le_of_ne hy (Ne.symm (show y ≠ 1 from hy'))
    simp [levyLaplaceExponentIntegrand, indicator_of_notMem
      (show y ∉ Icc (-1 : ℝ) 1 from fun hz => hy₁.not_ge hz.2)]
  obtain ⟨A, htμ, hA⟩ := hA3
  have htest (f : C(VagueRatioState, ℝ)) (y : ℝ) :
      vagueRatioExtend f (vagueRatioExp y) =
        (if h : ENNReal.ofReal (Real.exp y) = 1 then 0 else f ⟨_, h⟩) := by
    by_cases hy : ENNReal.ofReal (Real.exp y) = 1 <;> simp [vagueRatioExtend, vagueRatioExp, hy]
  have hR := FosterEstimates.tendsto_expRemainder data.a hdata.2.2.1 μ data.Pi
    (fun f hf => by simpa only [htest] using hA1 f hf)
    hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.1 hweights hβ₀ hinterior
    hA2.2 hiν hiμ htν htμ hA
  have hIQ (ρ : Measure ℝ) : ∫ y, Q y ∂ρ = (β₀ ^ 2 / 2) * ∫ y in S, y ^ 2 ∂ρ := by
    change (∫ y, S.indicator (fun z => (β₀ ^ 2 / 2) * z ^ 2) y ∂ρ) = _
    rw [integral_indicator measurableSet_Icc, integral_const_mul]
  have hIL (ρ : Measure ℝ) : ∫ y, L y ∂ρ = β₀ * ∫ y in S, y ∂ρ := by
    change (∫ y, S.indicator (fun z => β₀ * z) y ∂ρ) = _
    rw [integral_indicator measurableSet_Icc, integral_const_mul]
  have hQlim := hA2.2.const_mul (β₀ ^ 2 / 2)
  have hLlim := hA2.1.const_mul β₀
  have hlim := (hR.add hQlim).add hLlim
  have hlimEq : (∫ y, FosterEstimates.expRemainder β₀ y ∂data.Pi) +
      (β₀ ^ 2 / 2) * ((data.σ : ℝ) ^ 2 + ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂data.Pi) +
      β₀ * data.b = levyLaplaceExponent data β₀ := by
    unfold levyLaplaceExponent
    have hc : (∫ y, FosterEstimates.expRemainder β₀ y ∂data.Pi) + (∫ y, Q y ∂data.Pi) =
        ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi := by
      rw [← integral_add hiν hQν]
      exact integral_congr_ae (ae_of_all _ hLQ)
    rw [hIQ] at hc
    dsimp [S] at hc
    linarith only [hc]
  rw [hlimEq] at hlim
  apply hlim.congr'
  filter_upwards [hiμ] with n hn
  change (data.a n * ∫ y, FosterEstimates.expRemainder β₀ y ∂μ n) +
      (β₀ ^ 2 / 2) * (data.a n * ∫ y in S, y ^ 2 ∂μ n) +
      β₀ * (data.a n * ∫ y in S, y ∂μ n) = _
  rw [mul_left_comm (β₀ ^ 2 / 2), mul_left_comm β₀, ← hIQ, ← hIL, ← mul_add, ← mul_add]
  unfold compoundWholeLineDrift
  congr 1
  rw [← integral_add hn (hQ n)]
  change (∫ y, (FosterEstimates.expRemainder β₀ + Q) y ∂μ n) + (∫ y, L y ∂μ n) = _
  rw [← integral_add (hn.add (hQ n)) (hL n)]
  exact integral_congr_ae (ae_of_all _ hcomp)
/-- Under drift to `−∞`, select an interior exponent below the same positive A3 exponent.
The marginal identity is required only for positive exponents with tail control.
`_hrv`, `_hpos` and `_hγ` are retained as source context. -/
-- `_hrv`, `_hpos` and `_hγ` describe regular variation and positive rates of the source scale.
@[nolint unusedArguments]
theorem exists_eventually_nonpos_compoundWholeLineDrift_of_tendsto_atBot (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) {γ : ℝ}
    (hA3 : HasUpwardTailBoundAtPositiveExponent data) (_hrv : RegularlyVaryingSeq γ data.a)
    (_hpos : ∀ n, 1 ≤ n → 0 < data.a n) (_hγ : 0 < γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) (x₀ : Ω₀ → DLoc)
    (hx₀ : Measurable x₀) (hdecay : ∀ᵐ ω ∂(ν : Measure Ω₀),
      Tendsto (x₀ ω).1 atTop atBot)
    (hexp : ∀ β : ℝ, 0 < β → UpwardTailBound data β → ∀ s : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (β * (x₀ ω).1 s)) ∂(ν : Measure Ω₀)) =
        ENNReal.ofReal (Real.exp ((s : ℝ) * levyLaplaceExponent data β))) :
    ∃ β β₀ : ℝ, 0 < β₀ ∧ β₀ < β ∧ UpwardTailBound data β ∧
      Integrable (levyLaplaceExponentIntegrand β₀) data.Pi ∧
      levyLaplaceExponent data β₀ < 0 ∧
      ∃ M : ℕ, ∀ n, M ≤ n → compoundWholeLineDrift data n β₀ ≤ 0 := by
  obtain ⟨β, hβ, htail⟩ := hA3
  obtain ⟨β₀, hβ₀, hlt, hneg⟩ := FosterEstimates.exists_negative_exponent (ν : Measure Ω₀)
    (fun s ω => (x₀ ω).1 s) (fun s => (DLoc.measurable_eval s).comp hx₀)
    (levyLaplaceExponent data) hβ hdecay
    (fun q hq hle => hexp q hq (upwardTailBound_mono data hdata hle htail))
  have htail₀ := upwardTailBound_mono data hdata hlt.le htail
  have hlim := (compoundWholeLineDrift_tendsto_and_levyLaplaceExponent_neg data hdata hA1 hA2 htail _hrv _hpos _hγ hβ hβ₀ hlt hneg).1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hneg))
  exact ⟨β, β₀, hβ₀, hlt, htail, integrable_levyLaplaceExponentIntegrand data hdata hA1 hβ₀ htail₀,
    hneg, M, fun n hn => (hM n hn).le⟩
/-! ## 2. Stopped supermartingales and recurrence -/
/-- Lemma `lem:utile(iii)`, high-start case: stopped state powers are positive supermartingales.
The state `0`, a zero drift level and nonpositive rates are explicitly excluded. The proof must
identify the whole-line exponential drift with the one-step power drift before using the
stopped-power API. -/
-- Positivity is proved separately in `ae_stoppedPower_pos_of_lt_start`.
-- `_hβ₀` is the positive source exponent, `_hM` the positive cutoff, and `_hi` the
-- high-start condition.
@[nolint unusedArguments]
theorem stoppedPower_supermartingale_of_lt_start (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {β₀ : ℝ} (_hβ₀ : 0 < β₀) (M i : ℕ) (_hM : 1 ≤ M)
    (hpos : ∀ j, M < j → 0 < data.a j) (hP0 : ∀ j, M < j → data.P j {0} = 0)
    (hH42 : PowerMomentsAboveCutoff data M β₀)
    (hdrift : ∀ j, M < j → compoundWholeLineDrift data j β₀ ≤ 0) (_hi : M < i) :
    Supermartingale
      (stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β₀)
        (hittingAfter (fun k ω => ω k) (Iic M) 0))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure data.P i) := by
  apply supermartingale_stoppedProcess_rpow_of_kernel M i hH42
  intro j hj
  have hdr := hdrift j hj
  have hj0 := Nat.zero_lt_of_lt hj
  simp only [compoundWholeLineDrift, logRatioJumpLaw, hj0.ne', ↓reduceIte] at hdr
  exact FosterEstimates.integral_rpow_le_of_log_drift data.P hj0 (hpos j hj) (hP0 j hj) (hH42 j hj) hdr
/-- The `i = M` strict-return case of `lem:utile(iii)`, using the first eligible index one.
Before the strict return, the chain can visit any state at or above `M`; positivity, zero-state
exclusion, moment integrability and nonpositive drift therefore hold at every such state. -/
-- Positivity is proved separately in `ae_strictReturn_stoppedPower_pos`.
theorem strictReturn_stoppedPower_supermartingale
    (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (M : ℕ) (hM : 1 ≤ M)
    (hpos : ∀ j, M ≤ j → 0 < data.a j) (hP0 : ∀ j, M ≤ j → data.P j {0} = 0)
    (hH42 : ∀ j, M ≤ j → Integrable (fun k : ℕ => (k : ℝ) ^ β₀) (data.P j))
    (hdrift : ∀ j, M ≤ j → compoundWholeLineDrift data j β₀ ≤ 0) :
    Supermartingale
      (stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β₀)
        (hittingAfter (fun k ω => ω k) (Iic M) 1))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure data.P M) := by
  apply FosterEstimates.supermartingale_strictReturn_of_rpow data.P hβ₀ M hM hH42
  intro j hjM
  have hj0 : 0 < j := by omega
  have hdr := hdrift j hjM
  simp only [compoundWholeLineDrift, logRatioJumpLaw, hj0.ne', ↓reduceIte] at hdr
  exact FosterEstimates.integral_rpow_le_of_log_drift data.P hj0 (hpos j hjM) (hP0 j hjM)
    (hH42 j hjM) hdr
/-- Lemma `lem:utile(iii)`, high start: the chain starts above `M`, so the time-zero and strict
entrance times into `Iic M` agree almost surely. -/
theorem ae_hittingAfter_zero_eq_one_of_lt_start (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (M i : ℕ) (hi : M < i) :
    hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0
      =ᵐ[canonicalChainMeasure data.P i]
        hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 1 := by
  exact FosterEstimates.ae_hittingAfter_zero_eq_one data.P M i hi
/-- Lemma `lem:utile(iii)`, high start: the stopped state powers are almost surely positive at every
time, since no state above `M` jumps to `0`. A positive base admits every real exponent. -/
theorem ae_stoppedPower_pos_of_lt_start (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (β : ℝ) (M i : ℕ) (hi : M < i) (hP0 : ∀ j, M < j → data.P j {0} = 0) :
    ∀ᵐ ω ∂canonicalChainMeasure data.P i, ∀ k : ℕ,
      0 < stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 0) k ω := by
  exact FosterEstimates.ae_stoppedProcess_rpow_pos data.P β M M 0 i le_rfl (by omega) hi hP0
/-- Lemma `lem:utile(iii)`, the `i = M` strict-return case: stopped at the first eligible index one,
the state powers are almost surely positive at every time; the support bound covers the entrance
jump itself. -/
theorem ae_strictReturn_stoppedPower_pos (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hP0 : ∀ j, M ≤ j → data.P j {0} = 0) :
    ∀ᵐ ω ∂canonicalChainMeasure data.P M, ∀ k : ℕ,
      0 < stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 1) k ω := by
  exact FosterEstimates.ae_stoppedProcess_rpow_pos data.P β M (M - 1) 1 M (Nat.sub_le _ _)
    (by omega) (by omega) (fun j hj => hP0 j (by omega))
/-- The strict first entrance time, with first eligible index one. -/
-- If there is no eligible entrance, the value is `⊤`.
noncomputable def strictAbsorptionTime {Ω : Type*} (X : ℕ → Ω → ℕ) (K : ℕ)
    (ω : Ω) : ℝ≥0∞ := ENat.toENNReal (hittingAfter X (Iic K) 1 ω)
/-- Lemma `lem:utile(iv)`: accessible positive-state recurrence from every positive start. `_hK`
is derivable from accessibility and positive-state support, and is retained explicitly. Converting
unbounded-time accessibility to the bounded-exists form uses continuity of measure from
below; the proof also uses the whole-line/one-step identity and the accessibility API. -/
@[nolint unusedArguments]
theorem ae_strictAbsorptionTime_ne_top_of_accessible (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {K M : ℕ} (_hK : 1 ≤ K) (hKM : K ≤ M)
    (hpos : ∀ j, M < j → 0 < data.a j) (hP0 : ∀ j, 0 < j → data.P j {0} = 0)
    (hH42 : PowerMomentsAboveCutoff data M β₀)
    (hdrift : ∀ j, M < j → compoundWholeLineDrift data j β₀ ≤ 0)
    (haccess : LowStateAccessible data.P K) (i : ℕ) (hi : 1 ≤ i) :
    ∀ᵐ ω ∂canonicalChainMeasure data.P i,
      strictAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K ω ≠ ⊤ := by
  apply FosterEstimates.ae_strict_entrance hKM hβ₀ (hP0 i hi)
  · intro j hj
    exact FosterEstimates.exists_bounded_access (canonicalChainMeasure data.P j) K (haccess j (by omega))
  · intro j hj
    exact stoppedPower_supermartingale_of_lt_start data hβ₀ M j (by omega)
      hpos (fun k hk => hP0 k (by omega)) hH42 hdrift hj
/-- **Lemma `lem:utile2(i)`.** Uniform negative drift holds at each interior exponent `γ < β' < β₀`.
`_hH42`, `_hrv` and `_hpos` are retained as source context; `K` occurs in the cutoff
conclusion. -/
-- `_hrv` and `_hpos` describe regular variation and positive rates of the source scale.
-- `_hH42` supplies the power moments used downstream.
@[nolint unusedArguments]
theorem compoundWholeLineDrift_eventually_le_neg_of_interior (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) {β₀ γ : ℝ} (K : ℕ)
    (hA4 : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data β₀ γ) (_hH42 : PowerMomentsAboveCutoff data K β₀)
    (_hrv : RegularlyVaryingSeq γ data.a) (_hpos : ∀ n, 1 ≤ n → 0 < data.a n) :
    ∀ β' : ℝ, γ < β' → β' < β₀ →
      ∃ M : ℕ, K ≤ M ∧ ∃ c : ℝ, 0 < c ∧
        ∀ n, M < n → compoundWholeLineDrift data n β' ≤ -c := by
  intro β' hγβ' hβ'β₀
  have hβ₀ : 0 < β₀ := hA4.1.trans hA4.2.1
  have hβ' : 0 < β' := hA4.1.trans hγβ'
  have hneg : levyLaplaceExponent data β' < 0 :=
    levyLaplaceExponent_neg_of_lt data hdata hA1 hβ₀ hA4.2.2.1 hA4.2.2.2.2 hβ' hβ'β₀
  have hlim := (compoundWholeLineDrift_tendsto_and_levyLaplaceExponent_neg data hdata hA1 hA2 hA4.2.2.1 _hrv _hpos hA4.1
    hβ₀ hβ' hβ'β₀ hneg).1
  have hlt : levyLaplaceExponent data β' < levyLaplaceExponent data β' / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hlt))
  refine ⟨max K N, le_max_left _ _, -levyLaplaceExponent data β' / 2, by linarith, ?_⟩
  intro n hn
  have hNn : N ≤ n := (le_max_right K N).trans hn.le
  have h := (hN n hNn).le
  linarith
/-- One-step power integrability and the modulated Foster drift estimate. -/
def FosterDrift (P : Kernel ℕ ℕ) (a : ℕ → ℝ) (M : ℕ) (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ j, M < j → Integrable (fun k => a k ^ p) (P j)) ∧
    (∀ j, M < j →
      (∫ k, a k ^ p ∂P j) - a j ^ p ≤ -c * a j ^ (p - 1))
/-- A positive nonnegative monotone scale asymptotic to the source scale. -/
def EquivalentMonotoneScale (a a' : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ a' j) ∧ (∀ j, 1 ≤ j → 0 < a' j) ∧ Monotone a' ∧
    Tendsto (fun n => a' n / a n) atTop (𝓝 1)
/-- Interior source drift gives Foster drift on a monotone equivalent scale, not on the raw scale.
The exponent pair is `(b / γ, b / γ)`, in the equality branch. -/
-- This is the A4 equivalent-scale specialization used in `lem:cvdom`.
theorem foster_modulated_drift (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) {b β₀ γ : ℝ} {K : ℕ}
    (hA4 : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data β₀ γ) (hH42 : PowerMomentsAboveCutoff data K β₀)
    (hrv : RegularlyVaryingSeq γ data.a)
    (hpos : ∀ n, 1 ≤ n → 0 < data.a n) (hb : γ < b) (hbβ : b < β₀) :
    ∃ a' : ℕ → ℝ, EquivalentMonotoneScale data.a a' ∧ RegularlyVaryingSeq γ a' ∧
      ∃ M : ℕ, K ≤ M ∧ FosterDrift data.P a' M (b / γ) := by
  let r := (b + β₀) / 2
  have hbr : b < r := by dsimp [r]; linarith
  have hrβ : r < β₀ := by dsimp [r]; linarith
  have hr : 0 < r := (hA4.1.trans hb).trans hbr
  let _ : IsMarkovKernel data.P := hdata.1
  obtain ⟨N, hKN, c, hc, hd⟩ :=
    compoundWholeLineDrift_eventually_le_neg_of_interior data hdata hA1 hA2 K hA4 hH42 hrv hpos r (hb.trans hbr) hrβ
  have hint (n : ℕ) (hn : N < n) : Integrable (fun k : ℕ => (k : ℝ) ^ r) (data.P n) :=
    powerMomentsAboveCutoff_mono data hr hrβ.le hH42 n (hKN.trans_lt hn)
  have hdr (n : ℕ) (hn : N < n) :
      (∫ k, (k : ℝ) ^ r ∂data.P n) - (n : ℝ) ^ r ≤ -c * (n : ℝ) ^ r / data.a n := by
    have hn₀ : 0 < n := by omega
    have ha := hpos n hn₀
    have hn' : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast hn₀) _
    have h := hd n hn
    simp only [compoundWholeLineDrift, logRatioJumpLaw, hn₀.ne', ↓reduceIte] at h
    rw [FosterEstimates.integral_log_drift_eq_rpow data.P hn₀ (hdata.2.1 n hn₀) (hint n hn)] at h
    have h' : (∫ k, (k : ℝ) ^ r ∂data.P n) / (n : ℝ) ^ r - 1 ≤ -c / data.a n :=
      (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    have h'' := mul_le_mul_of_nonneg_right h' hn'.le
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul, div_mul_eq_mul_div] at h''
    exact h''
  obtain ⟨a', ha', hm, he, hv, M, hNM, hd'⟩ :=
    FosterEstimates.exists_modulated_power_drift data.P hA4.1 hb hbr hc hrv hpos hint hdr
  exact ⟨a', ⟨fun j => (ha' j).le, fun j _ => ha' j, hm, he⟩, hv, M, hKN.trans hNM, hd'⟩
/-! ## 3. The low-state modified chain and mean transfer -/
/-- Replace transitions at and below the cutoff by a supplied kernel. -/
noncomputable def lowStateModifiedKernel (P Q : Kernel ℕ ℕ) (K : ℕ) : Kernel ℕ ℕ :=
  Kernel.piecewise (MeasurableSet.of_discrete (s := {j : ℕ | j ≤ K})) Q P
/-- The piecewise modification is Markov whenever both input kernels are. This instance
lets clients form canonical chain measures for the modified kernel; it is scoped to
`BGW.Probability.TimeChange`. -/
scoped instance {P Q : Kernel ℕ ℕ} [IsMarkovKernel P] [IsMarkovKernel Q] (K : ℕ) :
    IsMarkovKernel (lowStateModifiedKernel P Q K) := by
  unfold lowStateModifiedKernel
  infer_instance
/-- The modified kernel agrees with the original strictly above `K`. -/
@[simp] theorem lowStateModifiedKernel_apply_of_lt (P Q : Kernel ℕ ℕ) {K j : ℕ}
    (hj : K < j) : lowStateModifiedKernel P Q K j = P j := by
  simp [lowStateModifiedKernel, Kernel.piecewise_apply, not_le.mpr hj]
/-- Before the first entrance into `Iic K`, a high-start chain and its low-state modification
have the same absorption-time law. This is the required modified-chain transfer. -/
theorem firstEntrance_law_modified (P Q : Kernel ℕ ℕ)
    [IsMarkovKernel P] [IsMarkovKernel Q] {K i : ℕ} (hi : K < i) :
    (canonicalChainMeasure P i).map
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K) =
      (canonicalChainMeasure (lowStateModifiedKernel P Q K) i).map
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K) := by
  exact FosterEstimates.map_entrance_eq P (lowStateModifiedKernel P Q K) K
    (fun j hj => (lowStateModifiedKernel_apply_of_lt P Q hj).symm) i hi
/-- The modified kernel uses `Q` at every state at or below `K`. -/
@[simp] theorem lowStateModifiedKernel_apply_of_le (P Q : Kernel ℕ ℕ) {K j : ℕ}
    (hj : j ≤ K) : lowStateModifiedKernel P Q K j = Q j := by
  simp [lowStateModifiedKernel, Kernel.piecewise_apply, hj]
/-- Full positive support, zero mass at state zero and finite moments for the low-state choice.
-/
theorem exists_lowStateModification (K : ℕ) (β₀ : ℝ) :
    ∃ Q : Kernel ℕ ℕ, IsMarkovKernel Q ∧
      (∀ j, j ≤ K → Q j {0} = 0) ∧
      (∀ j, j ≤ K → ∀ k, 1 ≤ k → 0 < (Q j).real {k}) ∧
      (∀ j, j ≤ K → Integrable (fun k : ℕ => (k : ℝ) ^ β₀) (Q j)) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp0 : p ≠ 0 := by
    intro hp
    have h := congrArg (fun q : unitInterval => (q : ℝ)) hp
    norm_num [p] at h
  have hp1 : p ≠ 1 := by
    intro hp
    have h := congrArg (fun q : unitInterval => (q : ℝ)) hp
    norm_num [p] at h
  let μ : Measure ℕ := (geometricMeasure p).map Nat.succ
  let Q : Kernel ℕ ℕ := Kernel.const ℕ μ
  have hμprob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let _ := hμprob
  refine ⟨Q, inferInstance, ?_, ?_, ?_⟩
  · intro j hj
    change ((geometricMeasure p).map Nat.succ) {0} = 0
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton 0)]
    have hpre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
    rw [hpre, measure_empty]
  · intro j hj k hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    change 0 < (((geometricMeasure p).map Nat.succ).real {l + 1})
    rw [Measure.real, Measure.map_apply (measurable_of_countable _)
      (MeasurableSet.singleton (l + 1))]
    have hpre : Nat.succ ⁻¹' ({l + 1} : Set ℕ) = {l} := by
      ext n
      simp [Nat.succ_eq_add_one]
    rw [hpre]
    exact geometricMeasure_real_singleton_pos hp0 hp1 l
  · intro j hj
    change Integrable (fun k : ℕ => (k : ℝ) ^ β₀) μ
    apply (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).2
    rw [integrable_geometricMeasure_iff hp0]
    let N := ⌈β₀⌉₊
    have hgeo : Summable (fun n : ℕ => (n : ℝ) ^ N * (1 / 2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one N (by norm_num)
    have hshift : Summable (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ) ^ N * (1 / 2 : ℝ) ^ (n + 1))) :=
      (summable_nat_add_iff 1).2 hgeo
    have hmajor : Summable (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) ^ N * ((1 - p : ℝ) ^ n * p)) := by
      apply hshift.congr
      intro n
      rw [show (1 - p : ℝ) = 1 / 2 by norm_num [p],
        show (p : ℝ) = 1 / 2 by norm_num [p], pow_succ]
    apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hmajor
    rw [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [mul_comm]
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hpow : ((n + 1 : ℕ) : ℝ) ^ β₀ ≤ ((n + 1 : ℕ) : ℝ) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (Nat.le_ceil β₀)
    simpa only [Nat.succ_eq_add_one] using
      mul_le_mul_of_nonneg_right hpow (geometricMeasure_nonneg p n)
private theorem fosterDrift_mean_bound (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {a' : ℕ → ℝ} {b β₀ γ : ℝ} {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    (hH42 : PowerMomentsAboveCutoff data K β₀) (haccess : LowStateAccessible data.P K)
    (hγ : 0 < γ) (hb : γ < b) (hbβ : b < β₀)
    (hP0 : ∀ j, 0 < j → data.P j {0} = 0)
    (hscale : EquivalentMonotoneScale data.a a') (hrv : RegularlyVaryingSeq γ a')
    (hdrift : FosterDrift data.P a' M (b / γ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ j, K < j →
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure data.P j) ≤ D * (1 + ENNReal.ofReal (a' j ^ (b / γ))) := by
  classical
  let p := b / γ
  let V (j : ℕ) := ENNReal.ofReal (a' j ^ p)
  have hp : 1 < p := (one_lt_div hγ).mpr hb
  have hV (j : ℕ) : V j ≠ ⊤ := ENNReal.ofReal_ne_top
  have hv (j : ℕ) : 0 ≤ a' j ^ p := Real.rpow_nonneg (hscale.1 j) _
  obtain ⟨Q, hQ, _, _, _⟩ := exists_lowStateModification K β₀
  let _ : IsMarkovKernel Q := hQ
  let R := lowStateModifiedKernel data.P Q K
  obtain ⟨c, hc, hint, hd⟩ := hdrift
  have hrow (j : ℕ) (hj : K < j) : R j = data.P j := lowStateModifiedKernel_apply_of_lt _ _ hj
  have hintR (j : ℕ) (hj : M < j) : Integrable (fun k => a' k ^ p) (R j) := by
    rw [hrow j (hKM.trans_lt hj)]
    exact hint j hj
  have hdR (j : ℕ) (hj : M < j) :
      (∫ k, a' k ^ p ∂R j) - a' j ^ p ≤ -c * a' j ^ (p - 1) := by
    rw [hrow j (hKM.trans_lt hj)]
    exact hd j hj
  have hfinite (j : ℕ) (hj : K < j) : (∫⁻ k, V k ∂R j) ≠ ⊤ := by
    rw [hrow j hj]
    have hi := FosterEstimates.integrable_scale_power hrv hscale.1 hscale.2.1 hscale.2.2.1
      hγ hb hbβ (hP0 j (by omega)) (hH42 j hj)
    exact ne_of_lt ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hv)).mp hi.hasFiniteIntegral)
  let S := Finset.Ioc K M
  let A := 1 + ∑ j ∈ S, ∫⁻ k, V k ∂R j
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr
    fun j hj => hfinite j (Finset.mem_Ioc.mp hj).1⟩
  have hstep (j : ℕ) (hj : K < j) : (∫⁻ k, V k ∂R j) ≤ A * (1 + V j) := by
    by_cases hjM : M < j
    · have hle : (∫ k, a' k ^ p ∂R j) ≤ a' j ^ p := by
        have h := hdR j hjM
        have hz := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          (Real.rpow_nonneg (hscale.1 j) (p - 1))
        linarith
      change (∫⁻ k, ENNReal.ofReal (a' k ^ p) ∂R j) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (hintR j hjM) (ae_of_all _ hv)]
      calc
        _ ≤ V j := ENNReal.ofReal_le_ofReal hle
        _ ≤ A * (1 + V j) := by
          simpa only [one_mul] using
            mul_le_mul' (show 1 ≤ A from le_add_of_nonneg_right zero_le)
              (show V j ≤ 1 + V j from le_add_of_nonneg_left zero_le)
    · have hs : j ∈ S := Finset.mem_Ioc.mpr ⟨hj, le_of_not_gt hjM⟩
      have hle : (∫⁻ k, V k ∂R j) ≤ A := by
        exact (Finset.single_le_sum (f := fun j : ℕ => ∫⁻ k, V k ∂R j)
          (fun _ _ => zero_le) hs).trans (le_add_of_nonneg_left zero_le)
      exact hle.trans (by
        simpa only [mul_one] using mul_le_mul_right (show 1 ≤ 1 + V j by simp) A)
  obtain ⟨B, hB, hmean⟩ := FosterEstimates.exists_foster_mean_majorant hp.le hc hscale.1
    (fun j (hj : M < j) => hscale.2.1 j (by omega)) hintR hdR
  let T (L : ℕ) := extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) L
  have hm (L : ℕ) : Measurable (T L) := measurable_extendedAbsorptionTime _ measurable_pi_apply L
  have htransport (j : ℕ) (hj : K < j) :
      (canonicalChainMeasure data.P j).map (T K) = (canonicalChainMeasure R j).map (T K) :=
    firstEntrance_law_modified data.P Q hj
  have haccessR (j : ℕ) (hj : K < j) :
      ∃ r : ℕ, 0 < (canonicalChainMeasure R j).real {x | ∃ k ≤ r, x k ∈ Iic K} := by
    let E (r : ℕ) : Set (ℕ → ℕ) := {x | ∃ k ≤ r, x k ∈ Iic K}
    obtain ⟨r, hr⟩ := FosterEstimates.exists_bounded_access (canonicalChainMeasure data.P j) K
      (haccess j (by omega))
    have heq : T K ⁻¹' Iic (r : ℝ≥0∞) = E r :=
      Set.ext (FosterEstimates.entrance_le_nat_iff K r)
    have h := congrArg (fun μ : Measure ℝ≥0∞ => μ (Iic (r : ℝ≥0∞))) (htransport j hj)
    change ((canonicalChainMeasure data.P j).map (T K)) (Iic (r : ℝ≥0∞)) =
      ((canonicalChainMeasure R j).map (T K)) (Iic (r : ℝ≥0∞)) at h
    rw [Measure.map_apply (hm K) measurableSet_Iic,
      Measure.map_apply (hm K) measurableSet_Iic, heq] at h
    exact ⟨r, ENNReal.toReal_pos (h ▸ (ENNReal.toReal_pos_iff.mp hr).1.ne')
      (measure_ne_top _ _)⟩
  obtain ⟨D, hD, hbound⟩ := FosterEstimates.canonicalChain_entrance_mean_le_of_foster_return hKM V hV
    hA hB hstep hmean (fun j hj _ => haccessR j hj)
  refine ⟨D, hD, fun j hj => ?_⟩
  change (∫⁻ x, T K x ∂canonicalChainMeasure data.P j) ≤ D * (1 + V j)
  calc
    _ = ∫⁻ t, t ∂(canonicalChainMeasure data.P j).map (T K) :=
      (lintegral_map (f := id) measurable_id (hm K)).symm
    _ = ∫⁻ t, t ∂(canonicalChainMeasure R j).map (T K) := by rw [htransport j hj]
    _ = ∫⁻ x, T K x ∂canonicalChainMeasure R j :=
      lintegral_map (f := id) measurable_id (hm K)
    _ ≤ _ := hbound j
/-- Lemma `lem:utile2(ii)`: finite high-start means, using the equivalent-scale Foster drift.
`_hA4`, `_hrv` and `_hpos` retain the source context; the transfer consumes
`hscale` and `hdrift` directly. Its proof must compare first-entrance laws before the low change
and derive the Foster input from `foster_modulated_drift` at the source boundary.
A4 supplies the equivalent-scale Foster drift upstream. This transfer takes that drift as a
hypothesis. -/
-- This theorem consumes the supplied Foster drift `hdrift`.
@[nolint unusedArguments]
theorem absorptionTime_mean_ne_top_of_fosterDrift_of_lt (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {b β₀ γ : ℝ} {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    (_hA4 : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data β₀ γ) (hH42 : PowerMomentsAboveCutoff data K β₀)
    (haccess : LowStateAccessible data.P K) (_hrv : RegularlyVaryingSeq γ data.a)
    (_hpos : ∀ n, 1 ≤ n → 0 < data.a n) (hγ : 0 < γ) (hb : γ < b) (hbβ : b < β₀)
    (hP0 : ∀ j, 0 < j → data.P j {0} = 0) {a' : ℕ → ℝ}
    (hscale : EquivalentMonotoneScale data.a a') (hrv' : RegularlyVaryingSeq γ a')
    (hdrift : FosterDrift data.P a' M (b / γ)) (i : ℕ) (hi : K < i) :
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
      ∂canonicalChainMeasure data.P i) ≠ ⊤ := by
  obtain ⟨D, hD, hbound⟩ :=
    fosterDrift_mean_bound data hK hKM hH42 haccess hγ hb hbβ hP0 hscale hrv' hdrift
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hD
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)) (hbound i hi)
/-- Lemma `lem:utile2(iii)`: positive-state moments give finite strict-return means. The
underscored hypotheses preserve source context made redundant by the supplied equivalent-scale
package.
A4 supplies the equivalent-scale Foster drift upstream. This transfer takes that drift as a
hypothesis. -/
@[nolint unusedArguments]
theorem strictAbsorptionTime_mean_ne_top_of_fosterDrift (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {b β₀ γ : ℝ} {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    (_hA4 : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data β₀ γ) (hA5 : PositiveStateMoments data β₀)
    (haccess : LowStateAccessible data.P K) (_hrv : RegularlyVaryingSeq γ data.a)
    (_hpos : ∀ n, 1 ≤ n → 0 < data.a n) (hγ : 0 < γ) (hb : γ < b) (hbβ : b < β₀)
    (hP0 : ∀ j, 0 < j → data.P j {0} = 0) {a' : ℕ → ℝ}
    (hscale : EquivalentMonotoneScale data.a a') (hrv' : RegularlyVaryingSeq γ a')
    (hdrift : FosterDrift data.P a' M (b / γ)) (i : ℕ) (hi : 1 ≤ i) :
    (∫⁻ x, strictAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
      ∂canonicalChainMeasure data.P i) ≠ ⊤ := by
  have hH42 : PowerMomentsAboveCutoff data K β₀ := fun j hj => hA5 j (by omega)
  obtain ⟨D, hD, hbound⟩ :=
    fosterDrift_mean_bound data hK hKM hH42 haccess hγ hb hbβ hP0 hscale hrv' hdrift
  let V (j : ℕ) := ENNReal.ofReal (a' j ^ (b / γ))
  have hint := FosterEstimates.integrable_scale_power hrv' hscale.1 hscale.2.1 hscale.2.2.1
    hγ hb hbβ (hP0 i hi) (hA5 i hi)
  have hfin : (∫⁻ j, V j ∂data.P i) ≠ ⊤ :=
    ne_of_lt ((hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun j => Real.rpow_nonneg (hscale.1 j) _)).mp hint.hasFiniteIntegral)
  have hbound' (j : ℕ) :
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure data.P j) ≤ D * (1 + V j) := by
    by_cases hj : K < j
    · exact hbound j hj
    · have hz : (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
          ∂canonicalChainMeasure data.P j) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [ae_apply_zero_canonicalChainMeasure data.P j] with x hx
        exact extendedAbsorptionTime_eq_zero_of_mem (hx ▸ le_of_not_gt hj)
      rw [hz]
      exact bot_le
  unfold strictAbsorptionTime
  rw [FosterEstimates.lintegral_strict_entrance]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ne_top_of_le_ne_top ?_
    (lintegral_mono hbound')⟩
  rw [lintegral_const_mul D (measurable_of_countable (fun j => 1 + V j)),
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_ne_top hD (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hfin⟩)
/-! ## 4. Raw-scale mean target -/
/-- **General raw-scale mean target through the non-monotone bridge.** Apply
`tendsto_absorptionTime_mean_div` to `a'`, with `p = β = b / γ`, its monotonicity supplied by
`hscale`, whose positivity clauses also supply the two rate hypotheses, and the Foster package
`hdrift`. The ratio clause of `hscale` transports the limit to the raw scale. The exponent is not
an independent `Psi`: both the marginal identity and conclusion use `levyLaplaceExponent data γ`.
The proof must derive its sign, selected-law identity and restricted convergence on `a'`, and
obtain `hKmean` from `firstEntrance_law_modified`. `_hK` and `_hP0` retain the source support
conditions. -/
-- This is conditional transport with premises `hexp`, `hPsi`, `hrestricted` and `hKmean`;
-- their canonical derivations are supplied separately.
-- `_hK` makes the positive target nonempty. `_hP0` identifies entrance into `Iic K` with
-- entrance into the positive target along positive-start paths.
@[nolint unusedArguments]
theorem tendsto_absorptionTime_mean_div_of_equivalentScale (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {a' : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) data.P a' n)
    {K M : ℕ} {b γ : ℝ} (_hK : 1 ≤ K) (hKM : K ≤ M)
    (hscale : EquivalentMonotoneScale data.a a')
    (hrv' : RegularlyVaryingSeq γ a') (hγ : 0 < γ) (hb : γ < b)
    (_hP0 : ∀ j, 0 < j → data.P j {0} = 0)
    (hdrift : FosterDrift data.P a' M (b / γ))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hexp : ∀ s : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (x₀ ω).1 s))
      ∂(ν : Measure Ω₀)) =
        ENNReal.ofReal (Real.exp ((s : ℝ) * levyLaplaceExponent data γ)))
    (hPsi : levyLaplaceExponent data γ < 0)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hKmean : ∀ j, K < j → j ≤ M →
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure data.P j) ≠ ⊤) :
    Tendsto (fun n => (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x).toReal
        ∂canonicalChainMeasure data.P n) / data.a n) atTop
      (𝓝 (-(levyLaplaceExponent data γ)⁻¹)) := by
  obtain ⟨c, hc, hint, hdrift⟩ := hdrift
  have hp : 1 < b / γ := (one_lt_div hγ).mpr hb
  have hmean := tendsto_absorptionTime_mean_div C hKM hrv' hscale.2.2.1 hscale.2.1 hγ
    (BGW.Probability.IsFosterExponentPair.of_one_le hp.le) hp hc hscale.1 hint hdrift ν hx₀
    hdecay₀ hexp hPsi hrestricted hKmean
  have hprod := hmean.mul hscale.2.2.2
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ha' := (hscale.2.1 n hn).ne'
  field_simp
end BGW.Probability.TimeChange
