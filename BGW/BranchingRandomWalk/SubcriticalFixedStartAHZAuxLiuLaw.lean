/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxMoments
public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxRenewal

/-!
# The Liu martingale limit of the subcritical d-ary law

Implementation helpers for the Liu tail of the subcritical deterministic d-ary shared-shift
branching random walk ([AidekonHuZindy2013], (8.18)). At the smaller unit-intensity root
`ρ₋ = sharedShiftRhoMinus d λ`, the generation sums `Σ_{|u| = n} exp (ρ₋ V(u))` of the field
started at zero converge almost surely to the Liu limit `R`; `R` is almost surely nonnegative,
solves the smoothing fixed point along the root litter, has finite moments of every order
`q < ρ₊ / ρ₋` and unit mean. The exponential intensity of the law is
`d λ / ((1 - θ) (λ + θ))` on `(-λ, 1)`; it equals one at both roots and is below one between them.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite

/-- The Liu limit of the subcritical d-ary shared-shift field: the totalized `limUnder` of the
generation sums `Σ_{|u| = n} exp (ρ₋ V(u))` of the field started at zero,
`ρ₋ = sharedShiftRhoMinus d λ`. It is the normalized ρ₋-martingale limit of
[AidekonHuZindy2013], (8.18), and the solution `R` of the smoothing equation of
[JelenkovicOlvera2012], Theorem 4.2, for the weights `exp (ρ₋ ΔV)`. -/
def subcriticalLiuLimit (d : ℕ) (lam : ℝ) (ω : ReproductionField) : ℝ :=
  additiveMartingaleLimit (sharedShiftRhoMinus d lam) ω

/-! ## The law -/

private theorem toReal_natCast_of_two_le {d : ℕ} (hd : 2 ≤ d) : 1 < ((d : ℝ≥0∞)).toReal := by
  rw [ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)

private theorem disc_pos {d : ℝ≥0∞} (hd : 1 < d.toReal) {lam : ℝ}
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

private theorem rho_sum (d : ℝ≥0∞) (lam : ℝ) :
    sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam = 1 - lam := by
  unfold sharedShiftRhoMinus sharedShiftRhoPlus
  ring

private theorem rho_prod {d : ℝ≥0∞} {lam : ℝ}
    (hΔ : 0 ≤ lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1) :
    sharedShiftRhoMinus d lam * sharedShiftRhoPlus d lam = lam * (d.toReal - 1) := by
  have hsq := Real.sq_sqrt hΔ
  unfold sharedShiftRhoMinus sharedShiftRhoPlus
  linear_combination (-1 / 4 : ℝ) * hsq

/-- The factorization of the intensity denominator at the two roots. -/
private theorem subcriticalDary_key (d : ℕ) (hd : 2 ≤ d) (lam θ : ℝ)
    (hsub : lam < sharedShiftCriticalRate d) :
    (1 - θ) * (lam + θ) - d * lam =
      (θ - sharedShiftRhoMinus d lam) * (sharedShiftRhoPlus d lam - θ) := by
  have hsum := rho_sum (d : ℝ≥0∞) lam
  have hprod := rho_prod (d := (d : ℝ≥0∞)) (disc_pos (toReal_natCast_of_two_le hd) hsub).le
  rw [ENNReal.toReal_natCast] at hprod
  linear_combination (-θ) * hsum + hprod

/-- The subcritical d-ary law has deterministic litters of size `d`. -/
theorem sharedShiftSubcriticalDaryLaw_map_fst (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub).map Prod.fst = Measure.dirac d := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  have hT : Measurable T := by fun_prop
  change (Measure.map T (((Measure.dirac d).prod (expMeasure 1)).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure lam))).map Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change Measure.map (Prod.fst ∘ Prod.fst)
    (((Measure.dirac d).prod (expMeasure 1)).prod (Measure.infinitePi fun _ : ℕ => expMeasure lam))
      = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private theorem law_expIntensity (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (hθ : -lam < θ ∧ θ < 1) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ =
      ENNReal.ofReal ((d : ℝ) * (lam / ((1 - θ) * (lam + θ)))) := by
  have h := exponentialIntensity_sharedShiftLaw_exp (Measure.dirac d) hlam hθ
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by simp [offspringMean]
  rw [hmean] at h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact h

/-- Basic facts on the two roots on the subcritical domain. -/
theorem subcriticalDary_roots (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < sharedShiftRhoMinus d lam ∧ sharedShiftRhoMinus d lam < sharedShiftRhoPlus d lam ∧
      sharedShiftRhoPlus d lam < 1 ∧
      sharedShiftRhoPlus d lam + sharedShiftRhoMinus d lam = 1 - lam ∧
      1 - sharedShiftRhoPlus d lam < lam + sharedShiftRhoPlus d lam := by
  have hdR := toReal_natCast_of_two_le hd
  refine ⟨sharedShiftRhoMinus_pos hdR hlam hsub,
    sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR hlam hsub,
    sharedShiftRhoPlus_lt_one hdR hlam hsub.le, by linarith [rho_sum (d : ℝ≥0∞) lam], ?_⟩
  have hΔ := disc_pos hdR hsub
  have h := Real.sqrt_pos.mpr hΔ
  have hκ : 2 * sharedShiftRhoPlus d lam + lam - 1 =
      Real.sqrt (lam ^ 2 - 2 * lam * (2 * ((d : ℝ≥0∞)).toReal - 1) + 1) := by
    unfold sharedShiftRhoPlus
    ring
  linarith

/-- The exponential intensity of the subcritical d-ary law is one at both unit-intensity roots. -/
theorem exponentialIntensity_subcriticalDary_eq_one (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ}
    (hθ : θ = sharedShiftRhoMinus d lam ∨ θ = sharedShiftRhoPlus d lam) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ = 1 := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hθ1 : -lam < θ ∧ θ < 1 := by
    rcases hθ with rfl | rfl <;> constructor <;> linarith
  rw [law_expIntensity d hd lam hlam hsub hθ1]
  have hkey := subcriticalDary_key d hd lam θ hsub
  have hzero : (θ - sharedShiftRhoMinus d lam) * (sharedShiftRhoPlus d lam - θ) = 0 := by
    rcases hθ with rfl | rfl <;> ring
  rw [hzero, sub_eq_zero] at hkey
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [hkey, ← mul_div_assoc, div_self (mul_ne_zero hd0.ne' hlam.ne'), ENNReal.ofReal_one]

private theorem expIntensity_lt_one (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (h1 : sharedShiftRhoMinus d lam < θ)
    (h2 : θ < sharedShiftRhoPlus d lam) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) θ < 1 := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  rw [law_expIntensity d hd lam hlam hsub ⟨by linarith, by linarith⟩, ← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
  have hden : 0 < (1 - θ) * (lam + θ) := mul_pos (by linarith) (by linarith)
  rw [← mul_div_assoc, div_lt_one hden]
  have hkey := subcriticalDary_key d hd lam θ hsub
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

/-- The ρ₊-tilted displacement intensity of the subcritical law is the two-sided exponential law
with decays `1 - ρ₊` and `λ + ρ₊`. -/
theorem lintegral_intensity_exp_rhoPlus_mul (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * y)) * G y
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ∫⁻ y, ENNReal.ofReal (SubcriticalProgenyEstimatesAux.twoSidedExpDensity
        (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) y) * G y := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hE := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub
    (θ := sharedShiftRhoPlus d lam) (Or.inr rfl)
  have hν : tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) = volume.withDensity (fun u => ENNReal.ofReal
        (SubcriticalProgenyEstimatesAux.twoSidedExpDensity (1 - sharedShiftRhoPlus d lam)
          (lam + sharedShiftRhoPlus d lam) u)) :=
    SubcriticalProgenyEstimatesAux.tiltedStepLaw_sharedShiftLaw_eq (Measure.dirac d) hlam
      ⟨by linarith, hs1⟩ hE
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one _ hE, weightedIntensity] at hν
  have hm1 : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * y)) :=
    by fun_prop
  have hm2 : Measurable fun y : ℝ => ENNReal.ofReal
      (SubcriticalProgenyEstimatesAux.twoSidedExpDensity (1 - sharedShiftRhoPlus d lam)
        (lam + sharedShiftRhoPlus d lam) y) := by
    unfold SubcriticalProgenyEstimatesAux.twoSidedExpDensity
    exact (measurable_const.mul (Measurable.ite measurableSet_Ici (by fun_prop)
      (by fun_prop))).ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * y)) * G y
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      = ∫⁻ y, G y ∂(intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).withDensity
          (fun y => ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * y))) :=
        (lintegral_withDensity_eq_lintegral_mul _ hm1 hG).symm
    _ = ∫⁻ y, G y ∂volume.withDensity (fun u => ENNReal.ofReal
          (SubcriticalProgenyEstimatesAux.twoSidedExpDensity (1 - sharedShiftRhoPlus d lam)
            (lam + sharedShiftRhoPlus d lam) u)) := by rw [hν]
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ hm2 hG

/-! ## The Liu limit -/

/-- The ρ₋ generation martingale converges almost surely to the Liu limit. -/
private theorem ae_tendsto_subcriticalLiuMartingale (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      Tendsto (fun n => additiveMartingale (sharedShiftRhoMinus d lam) n ω) atTop
        (𝓝 (subcriticalLiuLimit d lam ω)) :=
  ae_tendsto_additiveMartingale _
    (exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (Or.inl rfl))

/-- The Liu limit is almost surely nonnegative. -/
theorem ae_subcriticalLiuLimit_nonneg (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      0 ≤ subcriticalLiuLimit d lam ω := by
  filter_upwards [ae_tendsto_subcriticalLiuMartingale d hd lam hlam hsub] with ω hω
  exact ge_of_tendsto' hω fun n => additiveMartingale_nonneg _ n ω

/-- Almost surely, every subfield of the root has a nonnegative Liu limit. -/
theorem ae_subcriticalLiuLimit_subfield_nonneg (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      ∀ j : ℕ, 0 ≤ subcriticalLiuLimit d lam (subfield ω j) := by
  filter_upwards [ae_tendsto_additiveMartingale_subfield _
    (exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (Or.inl rfl))] with ω hω j
  exact ge_of_tendsto' (hω j) fun n => additiveMartingale_nonneg _ n _

/-- The smoothing fixed point of the Liu limit along the root litter:
`R = Σ_j exp (ρ₋ X_j) R^{(j)}` almost surely, the `R^{(j)}` being the Liu limits of the root
subfields. -/
theorem ae_subcriticalLiuLimit_eq_sum (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      subcriticalLiuLimit d lam ω = ∑ j ∈ Finset.range d,
        Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
          subcriticalLiuLimit d lam (subfield ω (j + 1)) :=
  ae_additiveMartingaleLimit_eq_sum _ (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub)
    (exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (Or.inl rfl))

/-- The Liu limit has a finite moment of every order `q < ρ₊ / ρ₋`, `q > 1`. -/
theorem exists_lintegral_rpow_subcriticalLiuLimit_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {q : ℝ} (hq : 1 < q)
    (hqα : q < sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) :
    ∃ X : ℝ, ∫⁻ ω, ENNReal.ofReal (subcriticalLiuLimit d lam ω ^ q)
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤ ENNReal.ofReal X := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hm := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub
    (θ := sharedShiftRhoMinus d lam) (Or.inl rfl)
  have hmq : exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (q * sharedShiftRhoMinus d lam) < 1 := by
    apply expIntensity_lt_one d hd lam hlam hsub
    · nlinarith
    · rwa [lt_div_iff₀ hr0] at hqα
  obtain ⟨X, hX⟩ := exists_lintegral_rpow_additiveMartingale_le _
    (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub) hq hm hmq
  exact ⟨X, lintegral_rpow_additiveMartingaleLimit_le _ (by linarith) hm hX⟩

/-- The Liu limit has unit mean (lintegral form). -/
theorem lintegral_subcriticalLiuLimit (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∫⁻ ω, ENNReal.ofReal (subcriticalLiuLimit d lam ω)
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) = 1 := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hm := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub
    (θ := sharedShiftRhoMinus d lam) (Or.inl rfl)
  set q := (1 + sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) / 2 with hqdef
  have hα : 1 < sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam := by
    rw [lt_div_iff₀ hr0]
    linarith
  have hmq : exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (q * sharedShiftRhoMinus d lam) < 1 := by
    have hqr : q * sharedShiftRhoMinus d lam =
        (sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam) / 2 := by
      rw [hqdef]
      field_simp
    rw [hqr]
    exact expIntensity_lt_one d hd lam hlam hsub (by linarith) (by linarith)
  exact lintegral_additiveMartingaleLimit _
    (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub)
    (by rw [hqdef]; linarith) hm hmq

/-- The Liu limit has unit mean: `R` is the normalized ρ₋-martingale limit. -/
private theorem integral_subcriticalLiuLimit (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∫ ω, subcriticalLiuLimit d lam ω
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_subcriticalLiuLimit_nonneg d hd lam hlam hsub)
    (measurable_additiveMartingaleLimit _).aestronglyMeasurable,
    lintegral_subcriticalLiuLimit d hd lam hlam hsub, ENNReal.toReal_one]

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
