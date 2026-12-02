/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxBound
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxRenewal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subcritical deterministic d-ary progeny estimates

For deterministic d-ary shared-shift branching random walks below the critical rate, this module
defines the two roots, the explicit renewal weight and the fixed-start progeny tail. It states
almost-sure finiteness and the uniform subcritical tail bound.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The smaller unit-intensity root, `(1 - λ - √Δ) / 2`, with Δ the discriminant used by
`sharedShiftRhoPlus`. Its probabilistic interpretation requires exactly `1 < d.toReal`, `0 < λ`,
and `λ < sharedShiftCriticalRate d`. Totalization sends `⊤.toReal` to zero and `Real.sqrt` of a
negative discriminant to zero; at the critical boundary the two roots coalesce. -/
def sharedShiftRhoMinus (d : ℝ≥0∞) (lam : ℝ) : ℝ :=
  (1 - lam - Real.sqrt (lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1)) / 2

/-! ## The two roots -/

private theorem sharedShift_disc_pos_of_one_lt {d : ℝ≥0∞} (hd : 1 < d.toReal) {lam : ℝ}
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1 := by
  have hsub' : lam < 2 * d.toReal - 1 - 2 * Real.sqrt (d.toReal * (d.toReal - 1)) := hsub
  have hs_sq : Real.sqrt (d.toReal * (d.toReal - 1)) ^ 2 = d.toReal * (d.toReal - 1) :=
    Real.sq_sqrt (by nlinarith)
  have hs : 0 ≤ Real.sqrt (d.toReal * (d.toReal - 1)) := Real.sqrt_nonneg _
  have hfirst : 0 < 2 * d.toReal - 1 - 2 * Real.sqrt (d.toReal * (d.toReal - 1)) - lam := by
    linarith
  have hsecond : 0 < 2 * d.toReal - 1 + 2 * Real.sqrt (d.toReal * (d.toReal - 1)) - lam := by
    linarith
  nlinarith [mul_pos hfirst hsecond]

/-- The discriminant is positive strictly below the critical rate, for every extended mean. -/
private theorem sharedShift_disc_pos {d : ℝ≥0∞} {lam : ℝ}
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1 := by
  rcases le_or_gt d.toReal 1 with ha | ha
  · have ha0 : 0 ≤ d.toReal := ENNReal.toReal_nonneg
    have hsub' : lam < 2 * d.toReal - 1 - 2 * Real.sqrt (d.toReal * (d.toReal - 1)) := hsub
    have hs : Real.sqrt (d.toReal * (d.toReal - 1)) = 0 :=
      Real.sqrt_eq_zero'.mpr (by nlinarith)
    rw [hs, mul_zero, sub_zero] at hsub'
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha), pow_pos (sub_pos.mpr hsub') 2]
  · exact sharedShift_disc_pos_of_one_lt ha hsub

private theorem sharedShift_lam_lt_one {d : ℝ≥0∞} (hd : 1 < d.toReal) {lam : ℝ}
    (hsub : lam < sharedShiftCriticalRate d) : lam < 1 := by
  have ht := sharedShiftCriticalTilt_pos hd
  rw [sharedShiftCriticalTilt_eq] at ht
  linarith

private theorem sharedShiftRho_sum (d : ℝ≥0∞) (lam : ℝ) :
    sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam = 1 - lam := by
  unfold sharedShiftRhoMinus sharedShiftRhoPlus
  ring

private theorem sharedShiftRho_prod {d : ℝ≥0∞} {lam : ℝ}
    (hΔ : 0 ≤ lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1) :
    sharedShiftRhoMinus d lam * sharedShiftRhoPlus d lam = lam * (d.toReal - 1) := by
  have hsq := Real.sq_sqrt hΔ
  unfold sharedShiftRhoMinus sharedShiftRhoPlus
  linear_combination (-1 / 4 : ℝ) * hsq

/-- The smaller root is positive throughout the strictly subcritical deterministic d-ary domain. -/
theorem sharedShiftRhoMinus_pos {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    0 < sharedShiftRhoMinus d lam := by
  have hΔ := sharedShift_disc_pos_of_one_lt hd hsub
  have hlam1 := sharedShift_lam_lt_one hd hsub
  have hlt : lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1 < (1 - lam) ^ 2 := by
    nlinarith [mul_pos hlam (sub_pos.mpr hd)]
  have h := Real.sqrt_lt_sqrt hΔ.le hlt
  rw [Real.sqrt_sq (by linarith)] at h
  unfold sharedShiftRhoMinus
  linarith

/-- The two unit-intensity roots are strictly ordered below the critical rate. The proof factors
the discriminant at its two rate roots. The unused positive-rate hypothesis records the guarded
domain; this strict-order proof does
not use it. -/
@[nolint unusedArguments]
theorem sharedShiftRhoMinus_lt_sharedShiftRhoPlus {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (_hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    sharedShiftRhoMinus d lam < sharedShiftRhoPlus d lam := by
  have h := Real.sqrt_pos.mpr (sharedShift_disc_pos_of_one_lt hd hsub)
  unfold sharedShiftRhoMinus sharedShiftRhoPlus
  linarith

/-- The smaller root is a zero of the shared-shift logarithmic exponential intensity. -/
theorem sharedShiftPsi_rhoMinus {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    sharedShiftPsi d lam (sharedShiftRhoMinus d lam) = 0 := by
  have hsum := sharedShiftRho_sum d lam
  have hprod := sharedShiftRho_prod (d := d) (sharedShift_disc_pos_of_one_lt hd hsub).le
  have hfac : (1 - sharedShiftRhoMinus d lam) * (lam + sharedShiftRhoMinus d lam) =
      lam * d.toReal := by
    linear_combination (-sharedShiftRhoMinus d lam) * hsum + hprod
  have hq : lam / ((1 - sharedShiftRhoMinus d lam) * (lam + sharedShiftRhoMinus d lam)) =
      1 / d.toReal := by
    rw [hfac, div_mul_eq_div_div, div_self hlam.ne']
  simp [sharedShiftPsi, hq, one_div, Real.log_inv]

/-- The subcritical deterministic d-ary shared-shift law. The argument certificates fix the
probabilistic domain `d ≥ 2` and `0 < λ < λ_c(d)`. -/
@[nolint unusedArguments]
def sharedShiftSubcriticalDaryLaw (d : ℕ) (_hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (_hsub : lam < sharedShiftCriticalRate d) : Measure Reproduction :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure lam)

/-- The subcritical deterministic d-ary reproduction law is a probability measure. -/
scoped instance sharedShiftSubcriticalDaryLaw_probability (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    IsProbabilityMeasure (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
  unfold sharedShiftSubcriticalDaryLaw
  exact @sharedShiftLaw_probability _ _ _ _ (isProbabilityMeasure_expMeasure zero_lt_one)
    (isProbabilityMeasure_expMeasure hlam)

/-! ## The subcritical law -/

-- Adapted from `CriticalDaryProgenyEstimatesAux.sharedShiftLaw_map_fst`.
private theorem sharedShiftLaw_map_fst' (μ : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (sharedShiftLaw μ η ξ).map Prod.fst = μ := by
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  have hT : Measurable T := by fun_prop
  change (Measure.map T ((μ.prod η).prod (Measure.infinitePi fun _ : ℕ => ξ))).map
    Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change Measure.map (Prod.fst ∘ Prod.fst)
    ((μ.prod η).prod (Measure.infinitePi fun _ : ℕ => ξ)) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private theorem subcriticalDaryLaw_map_fst (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub).map Prod.fst = Measure.dirac d := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  exact sharedShiftLaw_map_fst' (Measure.dirac d) (expMeasure 1) (expMeasure lam)

private theorem toReal_natCast_two_le {d : ℕ} (hd : 2 ≤ d) : 1 < ((d : ℝ≥0∞)).toReal := by
  rw [ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)

private theorem subcriticalDaryLaw_expIntensity (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (hθ : -lam < θ ∧ θ < 1) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ =
      ENNReal.ofReal ((d : ℝ) * (lam / ((1 - θ) * (lam + θ)))) := by
  have h := exponentialIntensity_sharedShiftLaw_exp (Measure.dirac d) hlam hθ
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by simp [offspringMean]
  rw [hmean] at h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact h

private theorem subcriticalDaryLaw_key (d : ℕ) (lam θ : ℝ)
    (hsub : lam < sharedShiftCriticalRate d) :
    (1 - θ) * (lam + θ) - d * lam =
      (θ - sharedShiftRhoMinus d lam) * (sharedShiftRhoPlus d lam - θ) := by
  have hsum := sharedShiftRho_sum (d : ℝ≥0∞) lam
  have hprod := sharedShiftRho_prod (d := (d : ℝ≥0∞)) (sharedShift_disc_pos hsub).le
  rw [ENNReal.toReal_natCast] at hprod
  linear_combination (-θ) * hsum + hprod

private theorem subcriticalDaryLaw_expIntensity_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ}
    (h1 : sharedShiftRhoMinus d lam ≤ θ) (h2 : θ ≤ sharedShiftRhoPlus d lam) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ ≤ 1 := by
  have hdR := toReal_natCast_two_le hd
  have hpos := sharedShiftRhoMinus_pos hdR hlam hsub
  have hp1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  rw [subcriticalDaryLaw_expIntensity d hd lam hlam hsub ⟨by linarith, by linarith⟩,
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < (1 - θ) * (lam + θ) := mul_pos (by linarith) (by linarith)
  rw [← mul_div_assoc, div_le_one hden]
  have hkey := subcriticalDaryLaw_key d lam θ hsub
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private theorem subcriticalDaryLaw_expIntensity_lt (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ}
    (h1 : sharedShiftRhoMinus d lam < θ) (h2 : θ < sharedShiftRhoPlus d lam) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ < 1 := by
  have hdR := toReal_natCast_two_le hd
  have hpos := sharedShiftRhoMinus_pos hdR hlam hsub
  have hp1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  rw [subcriticalDaryLaw_expIntensity d hd lam hlam hsub ⟨by linarith, by linarith⟩,
    ← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
  have hden : 0 < (1 - θ) * (lam + θ) := mul_pos (by linarith) (by linarith)
  rw [← mul_div_assoc, div_lt_one hden]
  have hkey := subcriticalDaryLaw_key d lam θ hsub
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

private theorem subcriticalDaryLaw_expIntensity_ne_top (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ < 1) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ ≠ ⊤ := by
  rw [subcriticalDaryLaw_expIntensity d hd lam hlam hsub ⟨by linarith, h1⟩]
  exact ENNReal.ofReal_ne_top

private theorem subcriticalDaryLaw_intensity_Ici_ne_zero (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (Set.Ici 2) ≠ 0 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by simp [offspringMean]
  change intensity (sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure lam))
    (Set.Ici 2) ≠ 0
  rw [intensity_sharedShiftLaw, hmean, Measure.smul_apply, smul_eq_mul]
  refine mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) ?_
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  rw [Measure.map_apply hmeas measurableSet_Ici]
  have hsub3 : Set.Ici (3 : ℝ) ×ˢ Set.Iic (1 : ℝ) ⊆
      (fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' Set.Ici 2 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have ha' : (3 : ℝ) ≤ a := ha
    have hb' : b ≤ 1 := hb
    show (2 : ℝ) ≤ a - b
    linarith
  have hA : expMeasure (1 : ℝ) (Set.Ici 3) ≠ 0 := by
    have hc : expMeasure (1 : ℝ) (Set.Iic 3) < 1 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp only [show (0 : ℝ) ≤ 3 by norm_num, ↓reduceIte]
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (by linarith [Real.exp_pos (-(1 * 3))])
    have hcompl : expMeasure (1 : ℝ) (Set.Iic 3)ᶜ = 1 - expMeasure (1 : ℝ) (Set.Iic 3) :=
      prob_compl_eq_one_sub measurableSet_Iic
    have hsubset : (Set.Iic (3 : ℝ))ᶜ ⊆ Set.Ici 3 := by
      intro y hy
      have hy' : ¬y ≤ 3 := hy
      exact (le_of_not_ge hy')
    have hpos : 0 < expMeasure (1 : ℝ) (Set.Iic 3)ᶜ := by
      rw [hcompl]
      exact tsub_pos_of_lt hc
    exact (lt_of_lt_of_le hpos (measure_mono hsubset)).ne'
  have hB : expMeasure lam (Set.Iic 1) ≠ 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hlam]
    simp only [zero_le_one, ↓reduceIte]
    have h := Real.exp_lt_one_iff.mpr (show -(lam * 1) < 0 by linarith)
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hprod : 0 < ((expMeasure (1 : ℝ)).prod (expMeasure lam))
      (Set.Ici (3 : ℝ) ×ˢ Set.Iic (1 : ℝ)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hA hB
  exact (lt_of_lt_of_le hprod (measure_mono hsub3)).ne'

/-- From a start `x`, the surviving generation `n` has at most `Σ exp (t V(u))` members for
`t ≥ 0`, the sum running over the whole generation. -/
private theorem card_survivingGeneration_le_sum {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (ω : ReproductionField) (n : ℕ) :
    ((survivingGeneration x ω n).card : ℝ≥0∞) ≤
      (generation (tree ω) n).attach.sum
        (fun u => ENNReal.ofReal (Real.exp (t * position x ω u.val))) := by
  classical
  rw [Finset.sum_attach (generation (tree ω) n)
    (fun u => ENNReal.ofReal (Real.exp (t * position x ω u)))]
  calc ((survivingGeneration x ω n).card : ℝ≥0∞) =
        ∑ u ∈ survivingGeneration x ω n, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ u ∈ survivingGeneration x ω n, ENNReal.ofReal (Real.exp (t * position x ω u)) := by
        apply Finset.sum_le_sum
        intro u hu
        have hs := ((mem_survivingGeneration x ω n u).mp hu).2
        have h0 : 0 ≤ position x ω u := by
          have h := hs ⟨u.length, by omega⟩
          simpa using h
        exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg ht h0))
    _ ≤ _ := Finset.sum_le_sum_of_subset
        (fun u hu => ((mem_survivingGeneration x ω n u).mp hu).1)

/-- Feller's closed form for the renewal function `R` ([Kortchemski2013], proof of
`thm:tail2`(ii)), extended by zero to
negative starts. The proof of its renewal identification uses the two-sided step-density
prefactor `λd / (1 + λ)`. The denominator
`2ρ₊ + λ - 1` is `√Δ` on the subcritical domain. At the critical boundary it is zero,
and Lean's totalized division makes the displayed expression zero. Off the
probabilistic domain this is only
a total algebraic expression. -/
def subcriticalDaryRenewalFunction (d : ℕ) (lam : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    let rho := sharedShiftRhoPlus d lam
    let kappa := 2 * rho + lam - 1
    (rho + lam) / kappa + ((rho - 1) / kappa) * Real.exp (-kappa * x)
  else 0

/-- The explicit formula is the stopped renewal function of the `ρ₊`-tilted subcritical walk.
The probability instance comes from the unit-intensity theorem at `ρ₊`. The proof
iterates the killed-step Green identity `μ = δ₀ + μ K` for `μ = δ₀ + a e^{(b−a)y} 1_{y<0} dy`
(`a = 1 − ρ₊`, `b = λ + ρ₊`), with a geometrically small remainder, and evaluates on `[-x, ∞)`,
giving Feller's closed form with density prefactor `λd / (1 + λ)`
([Kortchemski2013], proof of `thm:tail2`(ii)). -/
theorem stoppedRenewal_sharedShiftSubcriticalDaryLaw_eq (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {x : ℝ} (hx : 0 ≤ x) :
    let ν : Measure ℝ := tiltedStepLaw
      (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (sharedShiftRhoPlus d lam)
    letI : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one _ (by
      have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
        simp [offspringMean]
      have hdirac : 1 < (offspringMean (Measure.dirac d)).toReal := by
        rw [hmean]
        exact_mod_cast (show 1 < d by omega)
      have hle : lam ≤ sharedShiftCriticalRate (offspringMean (Measure.dirac d)) := by
        simpa only [hmean] using hsub.le
      simpa only [ν, sharedShiftSubcriticalDaryLaw, hmean] using
        (exponentialIntensity_sharedShiftLaw_rhoPlus (Measure.dirac d) hdirac hlam hle))
    stoppedRenewal ν x = ENNReal.ofReal (subcriticalDaryRenewalFunction d lam x) := by
  have hdR := toReal_natCast_two_le hd
  have hp1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have hpl := neg_lam_lt_sharedShiftRhoPlus hdR hlam hsub.le
  have hΔ := sharedShift_disc_pos_of_one_lt hdR hsub
  have hκeq : 2 * sharedShiftRhoPlus d lam + lam - 1 =
      Real.sqrt (lam ^ 2 - 2 * lam * (2 * ((d : ℝ≥0∞)).toReal - 1) + 1) := by
    unfold sharedShiftRhoPlus
    ring
  have hκ : 0 < 2 * sharedShiftRhoPlus d lam + lam - 1 := by
    rw [hκeq]
    exact Real.sqrt_pos.mpr hΔ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hE : exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) = 1 := by
    rw [subcriticalDaryLaw_expIntensity d hd lam hlam hsub ⟨hpl, hp1⟩]
    have hkey := subcriticalDaryLaw_key d lam (sharedShiftRhoPlus d lam) hsub
    rw [sub_self, mul_zero, sub_eq_zero] at hkey
    rw [hkey, ← mul_div_assoc, div_self (mul_ne_zero hd0.ne' hlam.ne'), ENNReal.ofReal_one]
  have hν : tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) = volume.withDensity (fun u => ENNReal.ofReal
        (SubcriticalProgenyEstimatesAux.twoSidedExpDensity (1 - sharedShiftRhoPlus d lam)
          (lam + sharedShiftRhoPlus d lam) u)) :=
    SubcriticalProgenyEstimatesAux.tiltedStepLaw_sharedShiftLaw_eq (Measure.dirac d) hlam
      ⟨hpl, hp1⟩ hE
  have inst : IsProbabilityMeasure (tiltedStepLaw
      (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (sharedShiftRhoPlus d lam)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _ hE
  show @stoppedRenewal (tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
    (sharedShiftRhoPlus d lam)) _ x = _
  refine (@SubcriticalProgenyEstimatesAux.stoppedRenewal_twoSided _ inst _ _ (by linarith)
    (by linarith) hν x hx).trans ?_
  congr 1
  unfold subcriticalDaryRenewalFunction
  simp only [hx, ↓reduceIte]
  have hκne : 2 * sharedShiftRhoPlus d lam + lam - 1 ≠ 0 := hκ.ne'
  rw [show lam + sharedShiftRhoPlus d lam - (1 - sharedShiftRhoPlus d lam) =
    2 * sharedShiftRhoPlus d lam + lam - 1 by ring, neg_mul, one_add_div hκne,
    div_mul_eq_mul_div, ← add_div]
  congr 1
  ring

/-- Feller's renewal weight is strictly positive at every nonnegative subcritical start. -/
theorem subcriticalDaryRenewalFunction_pos (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < subcriticalDaryRenewalFunction d lam x := by
  have hdR := toReal_natCast_two_le hd
  have hΔ := sharedShift_disc_pos_of_one_lt hdR hsub
  have hp1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have hκeq : 2 * sharedShiftRhoPlus d lam + lam - 1 =
      Real.sqrt (lam ^ 2 - 2 * lam * (2 * ((d : ℝ≥0∞)).toReal - 1) + 1) := by
    unfold sharedShiftRhoPlus
    ring
  have hκ : 0 < 2 * sharedShiftRhoPlus d lam + lam - 1 := by
    rw [hκeq]
    exact Real.sqrt_pos.mpr hΔ
  unfold subcriticalDaryRenewalFunction
  simp only [hx, ↓reduceIte]
  have hneg : (sharedShiftRhoPlus d lam - 1) / (2 * sharedShiftRhoPlus d lam + lam - 1) ≤ 0 := by
    rw [div_le_iff₀ hκ]
    linarith
  have he : Real.exp (-(2 * sharedShiftRhoPlus d lam + lam - 1) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hone : (sharedShiftRhoPlus d lam + lam) / (2 * sharedShiftRhoPlus d lam + lam - 1) +
      (sharedShiftRhoPlus d lam - 1) / (2 * sharedShiftRhoPlus d lam + lam - 1) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hκ.ne']
    ring
  nlinarith [mul_le_mul_of_nonpos_left he hneg]

/-- The renewal function at the origin is one. The unused degree and positive-rate hypotheses record
the guarded interface; this algebraic
proof needs only strict subcriticality to make the denominator nonzero. -/
@[nolint unusedArguments]
theorem subcriticalDaryRenewalFunction_zero (d : ℕ) (_hd : 2 ≤ d)
    (lam : ℝ) (_hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    subcriticalDaryRenewalFunction d lam 0 = 1 := by
  have hΔ := sharedShift_disc_pos hsub
  have hκeq : 2 * sharedShiftRhoPlus d lam + lam - 1 =
      Real.sqrt (lam ^ 2 - 2 * lam * (2 * ((d : ℝ≥0∞)).toReal - 1) + 1) := by
    unfold sharedShiftRhoPlus
    ring
  have hκ : 0 < 2 * sharedShiftRhoPlus d lam + lam - 1 := by
    rw [hκeq]
    exact Real.sqrt_pos.mpr hΔ
  unfold subcriticalDaryRenewalFunction
  simp only [le_refl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
  rw [← add_div, div_eq_one_iff_eq hκ.ne']
  ring

/-- The real strict fixed-start tail of total surviving progeny under the subcritical law.
Negative starts have zero progeny. At `n = 0` the tail is one for a nonnegative start because the
root survives; infinite progeny belongs to every finite strict tail. The extended count is
compared before the finite event probability in `[0,1]` is converted by `.toReal`. -/
def subcriticalDaryProgenyTailStart (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (x : ℝ) (n : ℕ) : ℝ :=
  (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
    {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal

/-- Total surviving progeny is almost surely finite from every real start, including negative
starts, under the subcritical deterministic d-ary field. -/
theorem ae_subcriticalDaryTotalSurvivingProgeny_ne_top (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      totalSurvivingProgeny x ω ≠ ⊤ := by
  have hdR := toReal_natCast_two_le hd
  have hpos := sharedShiftRhoMinus_pos hdR hlam hsub
  have hlt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR hlam hsub
  have hm := subcriticalDaryLaw_expIntensity_lt d hd lam hlam hsub
    (θ := (sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam) / 2) (by linarith) (by linarith)
  have ht0 : 0 ≤ (sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam) / 2 := by linarith
  have hZm : Measurable (fun ω => totalSurvivingProgeny x ω) := by
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using measurable_totalSurvivingProgeny.comp hmx
  have hgen (n : ℕ) : (∫⁻ ω, ((survivingGeneration x ω n).card : ℝ≥0∞)
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) ≤
      ENNReal.ofReal (Real.exp ((sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam) / 2 * x)) *
        exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
          ((sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam) / 2) ^ n := by
    rw [exponentialIntensity, ← lintegral_sum_generation_exp]
    exact lintegral_mono fun ω => card_survivingGeneration_le_sum ht0 x ω n
  have hlin : (∫⁻ ω, totalSurvivingProgeny x ω
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) ≠ ⊤ := by
    unfold totalSurvivingProgeny
    have hcm (n : ℕ) : Measurable (fun ω : ReproductionField =>
        ((survivingGeneration x ω n).card : ℝ≥0∞)) :=
      (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp
        (measurable_card_survivingGeneration x n)
    rw [lintegral_tsum fun n => (hcm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hgen)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hm).ne')
  exact (ae_lt_top hZm hlin).mono fun ω h => h.ne

/-- The uniform subcritical progeny estimate of [Kortchemski2013], with one positive `C₂(d,λ)` for
every `x ≥ 0`
and `n ≥ 1`; no estimate or finiteness premise is exposed. -/
theorem subcritical_dary_progeny_tail_le (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      subcriticalDaryProgenyTailStart d hd lam hlam hsub x n ≤
        C * Real.exp (sharedShiftRhoPlus d lam * x) *
          (n : ℝ) ^ (-sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) := by
  have hdR := toReal_natCast_two_le hd
  have hpos := sharedShiftRhoMinus_pos hdR hlam hsub
  have hlt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR hlam hsub
  have hsum := sharedShiftRho_sum (d : ℝ≥0∞) lam
  obtain ⟨C, hC, h⟩ := SubcriticalProgenyEstimatesAux.progeny_tail_le
    (subcriticalDaryLaw_map_fst d hd lam hlam hsub) hpos hlt (by linarith)
    (subcriticalDaryLaw_expIntensity_le d hd lam hlam hsub le_rfl hlt.le)
    (subcriticalDaryLaw_expIntensity_le d hd lam hlam hsub hlt.le le_rfl)
    (fun θ h1 h2 => subcriticalDaryLaw_expIntensity_lt d hd lam hlam hsub h1 h2)
    (fun θ h0 h1 => subcriticalDaryLaw_expIntensity_ne_top d hd lam hlam hsub h0 h1)
    (subcriticalDaryLaw_intensity_Ici_ne_zero d hd lam hlam hsub)
  exact ⟨C, hC, fun x hx n hn => h x hx n hn⟩

end BGW.BranchingRandomWalk

