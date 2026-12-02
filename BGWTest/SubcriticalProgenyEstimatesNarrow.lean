/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates

/-!
# Narrow consumer for the subcritical deterministic d-ary progeny estimates

The examples instantiate the whole interface at the rational fixture `d = 3`, `λ = 1/10` (roots
`2/5` and `1/2`, renewal weight `6 - 5 exp (-x/10)`) and at `d = 2`, `λ = 1/10`, check downstream
instance search for the scoped probability instance, the unit exponential intensities at both
roots, the renewal bridge at `x = 10`, strict positivity of `P₀(Z > 2)` at `d = 3` from a root
event, finiteness at `x = -1, 0, 1`, and one uniform constant at three pairs `(x, n)`. Only public
declarations are used.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Domain certificates -/

private theorem narrow_hd3 : 2 ≤ 3 := by norm_num

private theorem narrow_hd2 : 2 ≤ 2 := le_rfl

private theorem narrow_hlam : (0 : ℝ) < 1 / 10 := by norm_num

private theorem narrow_sqrt6 : Real.sqrt 6 < 49 / 20 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem narrow_sqrt2 : Real.sqrt 2 < 29 / 20 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem narrow_rate3 : sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) = 5 - 2 * Real.sqrt 6 := by
  unfold sharedShiftCriticalRate
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_rate2 : sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) = 3 - 2 * Real.sqrt 2 := by
  unfold sharedShiftCriticalRate
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_hsub3 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) := by
  rw [narrow_rate3]
  linarith [narrow_sqrt6]

private theorem narrow_hsub2 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) := by
  rw [narrow_rate2]
  linarith [narrow_sqrt2]

private theorem narrow_hdR3 : 1 < ((3 : ℕ) : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_hdR2 : 1 < ((2 : ℕ) : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_natCast]
  norm_num

/-! ## Downstream instance search -/

example : IsProbabilityMeasure
    (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3) :=
  inferInstance

example : IsProbabilityMeasure
    (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2) :=
  inferInstance

/-! ## The roots -/

private theorem narrow_disc3 :
    ((1 : ℝ) / 10) ^ 2 - 2 * (1 / 10) * (2 * ((3 : ℕ) : ℝ≥0∞).toReal - 1) + 1 =
      (1 / 10) ^ 2 := by
  rw [ENNReal.toReal_natCast]
  norm_num

private theorem narrow_rhoMinus3 : sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 2 / 5 := by
  unfold sharedShiftRhoMinus
  rw [narrow_disc3, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem narrow_rhoPlus3 : sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 1 / 2 := by
  unfold sharedShiftRhoPlus
  rw [narrow_disc3, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem narrow_exponent3 :
    -sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) / sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) =
      -5 / 4 := by
  rw [narrow_rhoPlus3, narrow_rhoMinus3]
  norm_num

example : 0 < sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) :=
  sharedShiftRhoMinus_pos narrow_hdR3 narrow_hlam narrow_hsub3

example : sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10) <
    sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) :=
  sharedShiftRhoMinus_lt_sharedShiftRhoPlus narrow_hdR3 narrow_hlam narrow_hsub3

example : sharedShiftPsi ((3 : ℕ) : ℝ≥0∞) (1 / 10)
    (sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) = 0 :=
  sharedShiftPsi_rhoMinus narrow_hdR3 narrow_hlam narrow_hsub3

example : sharedShiftPsi ((3 : ℕ) : ℝ≥0∞) (1 / 10)
    (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) = 0 :=
  sharedShiftPsi_rhoPlus narrow_hdR3 narrow_hlam narrow_hsub3.le

example : sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) < 1 :=
  sharedShiftRhoPlus_lt_one narrow_hdR3 narrow_hlam narrow_hsub3.le

example : sharedShiftPsi ((3 : ℕ) : ℝ≥0∞) (1 / 10) (2 / 5) = 0 := by
  rw [← narrow_rhoMinus3]
  exact sharedShiftPsi_rhoMinus narrow_hdR3 narrow_hlam narrow_hsub3

example : sharedShiftPsi ((3 : ℕ) : ℝ≥0∞) (1 / 10) (1 / 2) = 0 := by
  rw [← narrow_rhoPlus3]
  exact sharedShiftPsi_rhoPlus narrow_hdR3 narrow_hlam narrow_hsub3.le

example : 0 < sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10) :=
  sharedShiftRhoMinus_pos narrow_hdR2 narrow_hlam narrow_hsub2

example : sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10) <
    sharedShiftRhoPlus ((2 : ℕ) : ℝ≥0∞) (1 / 10) :=
  sharedShiftRhoMinus_lt_sharedShiftRhoPlus narrow_hdR2 narrow_hlam narrow_hsub2

example : sharedShiftPsi ((2 : ℕ) : ℝ≥0∞) (1 / 10)
    (sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10)) = 0 :=
  sharedShiftPsi_rhoMinus narrow_hdR2 narrow_hlam narrow_hsub2

example : sharedShiftPsi ((2 : ℕ) : ℝ≥0∞) (1 / 10)
    (sharedShiftRhoPlus ((2 : ℕ) : ℝ≥0∞) (1 / 10)) = 0 :=
  sharedShiftPsi_rhoPlus narrow_hdR2 narrow_hlam narrow_hsub2.le

/-! ## Unit exponential intensities at both roots -/

private theorem narrow_mean (d : ℕ) : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

private theorem narrow_unit {d : ℕ} (hd : 2 ≤ d) (hsub : (1 : ℝ) / 10 < sharedShiftCriticalRate d)
    {t : ℝ} (ht : -(1 / 10) < t ∧ t < 1)
    (hψ : sharedShiftPsi (d : ℝ≥0∞) (1 / 10) t = 0) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd (1 / 10) narrow_hlam hsub) t = 1 := by
  have hm0 : 0 < offspringMean (Measure.dirac d) := by
    rw [narrow_mean]
    exact_mod_cast (show 0 < d by omega)
  have hmfin : offspringMean (Measure.dirac d) ≠ ⊤ := by
    rw [narrow_mean]
    exact ENNReal.natCast_ne_top d
  have h := exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi (Measure.dirac d) narrow_hlam
    hm0 hmfin ht
  rw [narrow_mean, hψ, Real.exp_zero, ENNReal.ofReal_one] at h
  exact h

private theorem narrow_rhoMinus_dom {d : ℕ} (hdR : 1 < ((d : ℕ) : ℝ≥0∞).toReal)
    (hsub : (1 : ℝ) / 10 < sharedShiftCriticalRate d) :
    -(1 / 10) < sharedShiftRhoMinus d (1 / 10) ∧ sharedShiftRhoMinus d (1 / 10) < 1 := by
  have h1 := sharedShiftRhoMinus_pos hdR narrow_hlam hsub
  have h2 := sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR narrow_hlam hsub
  have h3 := sharedShiftRhoPlus_lt_one hdR narrow_hlam hsub.le
  constructor <;> linarith

private theorem narrow_rhoPlus_dom {d : ℕ} (hdR : 1 < ((d : ℕ) : ℝ≥0∞).toReal)
    (hsub : (1 : ℝ) / 10 < sharedShiftCriticalRate d) :
    -(1 / 10) < sharedShiftRhoPlus d (1 / 10) ∧ sharedShiftRhoPlus d (1 / 10) < 1 :=
  ⟨neg_lam_lt_sharedShiftRhoPlus hdR narrow_hlam hsub.le,
    sharedShiftRhoPlus_lt_one hdR narrow_hlam hsub.le⟩

private theorem narrow_unit_rhoPlus3 :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
      narrow_hsub3) (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) = 1 :=
  narrow_unit narrow_hd3 narrow_hsub3 (narrow_rhoPlus_dom narrow_hdR3 narrow_hsub3)
    (sharedShiftPsi_rhoPlus narrow_hdR3 narrow_hlam narrow_hsub3.le)

example : exponentialIntensity (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3) (sharedShiftRhoMinus ((3 : ℕ) : ℝ≥0∞) (1 / 10)) = 1 :=
  narrow_unit narrow_hd3 narrow_hsub3 (narrow_rhoMinus_dom narrow_hdR3 narrow_hsub3)
    (sharedShiftPsi_rhoMinus narrow_hdR3 narrow_hlam narrow_hsub3)

example : exponentialIntensity (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3) (2 / 5) = 1 := by
  rw [← narrow_rhoMinus3]
  exact narrow_unit narrow_hd3 narrow_hsub3 (narrow_rhoMinus_dom narrow_hdR3 narrow_hsub3)
    (sharedShiftPsi_rhoMinus narrow_hdR3 narrow_hlam narrow_hsub3)

example : exponentialIntensity (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3) (1 / 2) = 1 := by
  rw [← narrow_rhoPlus3]
  exact narrow_unit_rhoPlus3

example : exponentialIntensity (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam
    narrow_hsub2) (sharedShiftRhoMinus ((2 : ℕ) : ℝ≥0∞) (1 / 10)) = 1 :=
  narrow_unit narrow_hd2 narrow_hsub2 (narrow_rhoMinus_dom narrow_hdR2 narrow_hsub2)
    (sharedShiftPsi_rhoMinus narrow_hdR2 narrow_hlam narrow_hsub2)

example : exponentialIntensity (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam
    narrow_hsub2) (sharedShiftRhoPlus ((2 : ℕ) : ℝ≥0∞) (1 / 10)) = 1 :=
  narrow_unit narrow_hd2 narrow_hsub2 (narrow_rhoPlus_dom narrow_hdR2 narrow_hsub2)
    (sharedShiftPsi_rhoPlus narrow_hdR2 narrow_hlam narrow_hsub2.le)

/-! ## The renewal weight -/

private theorem narrow_renewal3 {x : ℝ} (hx : 0 ≤ x) :
    subcriticalDaryRenewalFunction 3 (1 / 10) x = 6 - 5 * Real.exp (-x / 10) := by
  have hκ : (2 * (1 / 2 : ℝ) + 1 / 10 - 1) = 1 / 10 := by norm_num
  unfold subcriticalDaryRenewalFunction
  simp only [hx, ↓reduceIte, narrow_rhoPlus3, hκ]
  have h1 : (1 / 2 + 1 / 10 : ℝ) / (1 / 10) = 6 := by norm_num
  have h2 : (1 / 2 - 1 : ℝ) / (1 / 10) = -5 := by norm_num
  rw [h1, h2, show -(1 / 10 : ℝ) * x = -x / 10 by ring]
  ring

private theorem narrow_renewal_ten :
    subcriticalDaryRenewalFunction 3 (1 / 10) 10 = 6 - 5 / Real.exp 1 := by
  rw [narrow_renewal3 (by norm_num), show -(10 : ℝ) / 10 = -1 by norm_num, Real.exp_neg,
    div_eq_mul_inv]

example : subcriticalDaryRenewalFunction 3 (1 / 10) 0 = 1 :=
  subcriticalDaryRenewalFunction_zero 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3

example : subcriticalDaryRenewalFunction 3 (1 / 10) 0 = 6 - 5 * Real.exp (-0 / 10) :=
  narrow_renewal3 le_rfl

example {x : ℝ} (hx : 0 ≤ x) : 0 < subcriticalDaryRenewalFunction 3 (1 / 10) x :=
  subcriticalDaryRenewalFunction_pos 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 hx

example {x : ℝ} (hx : x < 0) : subcriticalDaryRenewalFunction 3 (1 / 10) x = 0 := by
  unfold subcriticalDaryRenewalFunction
  simp [not_le.mpr hx]

example : subcriticalDaryRenewalFunction 2 (1 / 10) 0 = 1 :=
  subcriticalDaryRenewalFunction_zero 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2

example {x : ℝ} (hx : 0 ≤ x) : 0 < subcriticalDaryRenewalFunction 2 (1 / 10) x :=
  subcriticalDaryRenewalFunction_pos 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2 hx

/-! ## The renewal bridge -/

/-- The guarded renewal bridge at `x = 10` for the main fixture. -/
example : @stoppedRenewal (tiltedStepLaw
    (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
      (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)))
    (isProbabilityMeasure_tiltedStepLaw_of_eq_one _ narrow_unit_rhoPlus3) 10 =
      ENNReal.ofReal (6 - 5 / Real.exp 1) :=
  (stoppedRenewal_sharedShiftSubcriticalDaryLaw_eq 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3 (x := 10) (by norm_num)).trans (congrArg ENNReal.ofReal narrow_renewal_ten)

example {x : ℝ} (hx : 0 ≤ x) :=
  stoppedRenewal_sharedShiftSubcriticalDaryLaw_eq 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2 hx

/-! ## Finiteness -/

example : ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3), totalSurvivingProgeny (-1) ω ≠ ⊤ :=
  ae_subcriticalDaryTotalSurvivingProgeny_ne_top 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 (-1)

example : ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3), totalSurvivingProgeny 0 ω ≠ ⊤ :=
  ae_subcriticalDaryTotalSurvivingProgeny_ne_top 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 0

example : ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3), totalSurvivingProgeny 1 ω ≠ ⊤ :=
  ae_subcriticalDaryTotalSurvivingProgeny_ne_top 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 1

example (x : ℝ) : ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam
    narrow_hsub2), totalSurvivingProgeny x ω ≠ ⊤ :=
  ae_subcriticalDaryTotalSurvivingProgeny_ne_top 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2 x

/-! ## The uniform bound with one constant -/

example : ∃ C : ℝ, 0 < C ∧
    subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 0 1 ≤
      C * Real.exp (1 / 2 * 0) * (1 : ℝ) ^ (-5 / 4 : ℝ) ∧
    subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 1 2 ≤
      C * Real.exp (1 / 2 * 1) * (2 : ℝ) ^ (-5 / 4 : ℝ) ∧
    subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 10 2 ≤
      C * Real.exp (1 / 2 * 10) * (2 : ℝ) ^ (-5 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ :=
    subcritical_dary_progeny_tail_le 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · have h1 := h 0 le_rfl 1 le_rfl
    rw [narrow_exponent3, narrow_rhoPlus3] at h1
    exact_mod_cast h1
  · have h1 := h 1 zero_le_one 2 (by norm_num)
    rw [narrow_exponent3, narrow_rhoPlus3] at h1
    exact_mod_cast h1
  · have h1 := h 10 (by norm_num) 2 (by norm_num)
    rw [narrow_exponent3, narrow_rhoPlus3] at h1
    exact_mod_cast h1

example := subcritical_dary_progeny_tail_le 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2

/-! ## Strict positivity of `P₀(Z > 2)` at `d = 3` -/

private theorem narrow_expOne_probability : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem narrow_expTenth_probability : IsProbabilityMeasure (expMeasure ((1 : ℝ) / 10)) :=
  isProbabilityMeasure_expMeasure narrow_hlam

attribute [local instance] narrow_expOne_probability narrow_expTenth_probability

private theorem narrow_law3 :
    sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 =
      sharedShiftLaw (Measure.dirac 3) (expMeasure 1) (expMeasure (1 / 10)) := rfl

private theorem narrow_map_fst3 :
    (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3).map
      Prod.fst = Measure.dirac 3 := by
  rw [narrow_law3]
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  have hT : Measurable T := by fun_prop
  change (Measure.map T (((Measure.dirac (3 : ℕ)).prod (expMeasure (1 : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure ((1 : ℝ) / 10)))).map Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change Measure.map (Prod.fst ∘ Prod.fst)
    (((Measure.dirac (3 : ℕ)).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure ((1 : ℝ) / 10))) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private theorem narrow_root3 :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3),
      (ω []).1 = 3 := by
  have hm : Measurable (fun ω : ReproductionField => (ω []).1) :=
    measurable_fst.comp (measurable_pi_apply [])
  have hs : MeasurableSet {k : ℕ | k = 3} := measurableSet_singleton _
  have hmap : (fieldLaw (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
      narrow_hsub3)).map (fun ω => (ω []).1) = Measure.dirac 3 := by
    rw [show (fun ω : ReproductionField => (ω []).1) = Prod.fst ∘ (fun ω => ω []) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply []), fieldLaw_map_root,
      narrow_map_fst3]
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-- With three root children of nonnegative displacement, the zero start has at least four
surviving particles. -/
private theorem narrow_two_lt_totalSurvivingProgeny {ω : ReproductionField} (h3 : (ω []).1 = 3)
    (hpos : ∀ j < 3, 0 ≤ (ω []).2 j) : ((2 : ℕ) : ℝ≥0∞) < totalSurvivingProgeny 0 ω := by
  have hmem : ∀ j < 3, [j + 1] ∈ survivingGeneration 0 ω 1 := by
    intro j hj
    rw [mem_survivingGeneration, mem_generation]
    refine ⟨⟨?_, by simp⟩, ?_⟩
    · rw [present_cons]
      exact ⟨by omega, by rw [degree_tree, h3]; omega, present_nil _⟩
    · intro k
      have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
        have := k.isLt
        simp only [List.length_singleton] at this
        omega
      rcases hk with hk | hk <;> simp [hk, hpos j hj]
  have hsub : ({[1], [2], [3]} : Finset Address) ⊆ survivingGeneration 0 ω 1 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hmem 0 (by norm_num)
    · exact hmem 1 (by norm_num)
    · exact hmem 2 (by norm_num)
  have hcard : (3 : ℝ≥0∞) ≤ (survivingGeneration 0 ω 1).card := by
    have h := Finset.card_le_card hsub
    have h3c : ({[1], [2], [3]} : Finset Address).card = 3 := by decide
    rw [h3c] at h
    exact_mod_cast h
  have h0 : ((survivingGeneration 0 ω 0).card : ℝ≥0∞) = 1 := by
    simp [survivingGeneration_zero]
  calc ((2 : ℕ) : ℝ≥0∞) < 1 + 3 := by norm_num
    _ ≤ ((survivingGeneration 0 ω 0).card : ℝ≥0∞) + (survivingGeneration 0 ω 1).card := by
      rw [h0]
      gcongr
    _ = ∑ n ∈ Finset.range 2, ((survivingGeneration 0 ω n).card : ℝ≥0∞) := by
      simp [Finset.sum_range_succ]
    _ ≤ totalSurvivingProgeny 0 ω := ENNReal.sum_le_tsum _

/-- The common clock above one and the three sibling clocks at most one: the root event has
positive probability. -/
private theorem narrow_good_pos :
    0 < sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3
      {r : Reproduction | ∀ j < 3, 0 ≤ r.2 j} := by
  have hG : MeasurableSet {r : Reproduction | ∀ j < 3, 0 ≤ r.2 j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
  rw [narrow_law3]
  unfold sharedShiftLaw
  rw [Measure.map_apply (by fun_prop) hG]
  have hbox : (Set.univ ×ˢ Set.Ioi (1 : ℝ)) ×ˢ
      Set.pi (↑(Finset.range 3)) (fun _ : ℕ => Set.Iic (1 : ℝ)) ⊆
      (fun p : (ℕ × ℝ) × (ℕ → ℝ) => (p.1.1, fun i => p.1.2 - p.2 i)) ⁻¹'
        {r : Reproduction | ∀ j < 3, 0 ≤ r.2 j} := by
    rintro ⟨⟨k, e⟩, y⟩ ⟨⟨-, he⟩, hy⟩ j hj
    have he' : 1 < e := he
    have hyj : y j ≤ 1 := hy j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    show 0 ≤ e - y j
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono hbox)
  have hpi : (Measure.infinitePi fun _ : ℕ => expMeasure ((1 : ℝ) / 10))
      (Set.pi (↑(Finset.range 3)) (fun _ : ℕ => Set.Iic (1 : ℝ))) =
      ∏ i ∈ Finset.range 3, expMeasure ((1 : ℝ) / 10) (Set.Iic 1) :=
    Measure.infinitePi_pi (μ := fun _ : ℕ => expMeasure ((1 : ℝ) / 10))
      (s := Finset.range 3) (t := fun _ : ℕ => Set.Iic (1 : ℝ)) (fun i _ => measurableSet_Iic)
  rw [Measure.prod_prod, Measure.prod_prod]
  erw [hpi]
  simp only [measure_univ, one_mul, Finset.prod_const, Finset.card_range]
  have hA : expMeasure (1 : ℝ) (Set.Ioi 1) ≠ 0 := by
    have hc : expMeasure (1 : ℝ) (Set.Iic 1) < 1 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp only [zero_le_one, ↓reduceIte]
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (by linarith [Real.exp_pos (-(1 * 1))])
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    exact (tsub_pos_of_lt hc).ne'
  have hB : expMeasure ((1 : ℝ) / 10) (Set.Iic 1) ≠ 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq narrow_hlam]
    simp only [zero_le_one, ↓reduceIte]
    have h := Real.exp_lt_one_iff.mpr (show -(1 / 10 * (1 : ℝ)) < 0 by norm_num)
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact ENNReal.mul_pos hA (pow_ne_zero _ hB)

example :
    0 < subcriticalDaryProgenyTailStart 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 0 2 := by
  unfold subcriticalDaryProgenyTailStart
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  have hae : {ω : ReproductionField | ∀ j < 3, 0 ≤ (ω []).2 j} ≤ᵐ[fieldLaw
      (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)]
      {ω | ((2 : ℕ) : ℝ≥0∞) < totalSurvivingProgeny 0 ω} :=
    narrow_root3.mono fun ω h3 hω => narrow_two_lt_totalSurvivingProgeny h3 hω
  have hG : MeasurableSet {r : Reproduction | ∀ j < 3, 0 ≤ r.2 j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
  have hroot : fieldLaw (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam
      narrow_hsub3) {ω : ReproductionField | ∀ j < 3, 0 ≤ (ω []).2 j} =
      sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3
        {r : Reproduction | ∀ j < 3, 0 ≤ r.2 j} := by
    rw [show {ω : ReproductionField | ∀ j < 3, 0 ≤ (ω []).2 j} =
      (fun ω => ω []) ⁻¹' {r : Reproduction | ∀ j < 3, 0 ≤ r.2 j} from rfl,
      ← Measure.map_apply (measurable_pi_apply []) hG, fieldLaw_map_root]
  exact (lt_of_lt_of_le (hroot ▸ narrow_good_pos) (measure_mono_ae hae)).ne'

end BGW.BranchingRandomWalk
