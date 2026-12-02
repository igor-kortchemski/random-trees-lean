/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.TiltedSpinalChange
public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates
public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxRenewal
public import BGW.Probability.ExponentialRace
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.StrongLaw
public import BGW.Probability.ExponentialSums
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Subcritical test fixtures

This ordinary-import companion proves the five killed-harmonic clauses and positive-drift
crossing for the two `rhoPlus` fixtures. All probability calculations are local to this test
module; no library definition is unfolded through `import all`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology BGW.BranchingRandomWalk

namespace BGWTest.TiltedSpinalChangeFixtures

open BGW BGW.Probability BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux

private def feller (a b y : ℝ) : ℝ :=
  if 0 ≤ y then b / (b - a) + (-a / (b - a)) * Real.exp (-(b - a) * y) else 0

private theorem p_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    0 ≤ twoSidedExpDensity a b z := by
  unfold twoSidedExpDensity
  positivity

private theorem p_measurable (a b : ℝ) : Measurable (twoSidedExpDensity a b) := by
  unfold twoSidedExpDensity
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop) |>.const_mul _

private theorem p_nonpos (a b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    twoSidedExpDensity a b z = a * b / (a + b) * Real.exp (b * z) := by
  by_cases hz0 : z = 0
  · subst z
    simp [twoSidedExpDensity]
  · simp [twoSidedExpDensity, show ¬0 ≤ z by exact not_le.mpr (lt_of_le_of_ne hz hz0)]

private theorem feller_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) {y : ℝ} (hy : 0 ≤ y) :
    0 < feller a b y := by
  have hk : 0 < b - a := by linarith
  have he : Real.exp (-(b - a) * y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hy
  have he0 : 0 < Real.exp (-(b - a) * y) := Real.exp_pos _
  simp only [feller, hy, ↓reduceIte]
  rw [show b / (b - a) + (-a / (b - a)) * Real.exp (-(b - a) * y) =
    1 + a / (b - a) * (1 - Real.exp (-(b - a) * y)) by
      field_simp [hk.ne']; ring]
  positivity

private theorem feller_le {a b : ℝ} (ha : 0 < a) (hab : a < b) {y : ℝ} (hy : 0 ≤ y) :
    feller a b y ≤ b / (b - a) := by
  have hk : 0 < b - a := by linarith
  simp only [feller, hy, ↓reduceIte]
  have hn : -a / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
  have he : 0 ≤ Real.exp (-(b - a) * y) := (Real.exp_pos _).le
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hn he]

private theorem integral_exp_interval (c l u : ℝ) (hc : c ≠ 0) :
    (∫ x in l..u, Real.exp (c * x)) = (Real.exp (c * u) - Real.exp (c * l)) / c := by
  have hd (x : ℝ) : deriv (fun y => Real.exp (c * y) / c) x = Real.exp (c * x) := by
    simpa [hc] using (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).deriv
  rw [intervalIntegral.integral_deriv_eq_sub'
    (f := fun y => Real.exp (c * y) / c) (funext hd)
    (fun x _ => (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).differentiableAt) (by fun_prop)]
  ring

private theorem feller_mid_exp {a b y : ℝ} (_ha : 0 < a) (_hab : a < b) (_hy : 0 ≤ y)
    (z : ℝ) (hz : z ∈ Set.Ioc (-y) 0) :
    twoSidedExpDensity a b z * feller a b (y + z) =
      (a * b / (a + b) * (b / (b - a))) * Real.exp (b * z) +
        (a * b / (a + b) * ((-a / (b - a)) * Real.exp (-(b - a) * y))) *
          Real.exp (a * z) := by
  have hyz : 0 ≤ y + z := by linarith [hz.1]
  have he : Real.exp (b * z) * Real.exp (-(b - a) * (y + z)) =
      Real.exp (-(b - a) * y) * Real.exp (a * z) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    twoSidedExpDensity a b z * feller a b (y + z) =
        a * b / (a + b) * Real.exp (b * z) *
          (b / (b - a) + (-a / (b - a)) * Real.exp (-(b - a) * (y + z))) := by
      rw [p_nonpos a b hz.2]
      simp only [feller, hyz, ↓reduceIte]
    _ = (a * b / (a + b) * (b / (b - a))) * Real.exp (b * z) +
        (a * b / (a + b) * (-a / (b - a))) *
          (Real.exp (b * z) * Real.exp (-(b - a) * (y + z))) := by ring
    _ = _ := by rw [he]; ring
private theorem feller_mid {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 ≤ y) :
    (∫ z in Set.Ioc (-y) 0, twoSidedExpDensity a b z * feller a b (y + z)) =
      (a * b / (a + b)) * ((b / (b - a)) * (1 - Real.exp (-b * y)) / b +
        (-a / (b - a)) * Real.exp (-(b - a) * y) * (1 - Real.exp (-a * y)) / a) := by
  have hb : 0 < b := ha.trans hab
  have hk : 0 < b - a := by linarith
  have hform := feller_mid_exp ha hab hy
  have hi₁ : IntegrableOn (fun z : ℝ => Real.exp (b * z)) (Set.Ioc (-y) 0) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi₂ : IntegrableOn (fun z : ℝ => Real.exp (a * z)) (Set.Ioc (-y) 0) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioc hform,
    integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul,
    integral_const_mul, ← intervalIntegral.integral_of_le (neg_nonpos.mpr hy),
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hy),
    integral_exp_interval _ _ _ hb.ne', integral_exp_interval _ _ _ ha.ne']
  simp only [mul_zero, Real.exp_zero, neg_mul]
  ring

private theorem feller_right_exp {a b y : ℝ} (_ha : 0 < a) (_hab : a < b) (hy : 0 ≤ y)
    (z : ℝ) (hz : z ∈ Set.Ioi 0) :
    twoSidedExpDensity a b z * feller a b (y + z) =
      (a * b / (a + b) * (b / (b - a))) * Real.exp (-a * z) +
        (a * b / (a + b) * ((-a / (b - a)) * Real.exp (-(b - a) * y))) *
          Real.exp (-b * z) := by
  have hyz : 0 ≤ y + z := add_nonneg hy hz.le
  have he : Real.exp (-(a * z)) * Real.exp (-(b - a) * (y + z)) =
      Real.exp (-(b - a) * y) * Real.exp (-(b * z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    twoSidedExpDensity a b z * feller a b (y + z) =
        a * b / (a + b) * Real.exp (-(a * z)) *
          (b / (b - a) + (-a / (b - a)) * Real.exp (-(b - a) * (y + z))) := by
      simp [twoSidedExpDensity, feller, hz.le, hyz]
    _ = (a * b / (a + b) * (b / (b - a))) * Real.exp (-(a * z)) +
        (a * b / (a + b) * (-a / (b - a))) *
          (Real.exp (-(a * z)) * Real.exp (-(b - a) * (y + z))) := by ring
    _ = _ := by rw [he]; ring
private theorem feller_right {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 ≤ y) :
    (∫ z in Set.Ioi 0, twoSidedExpDensity a b z * feller a b (y + z)) =
      (a * b / (a + b)) * ((b / (b - a)) / a +
        (-a / (b - a)) * Real.exp (-(b - a) * y) / b) := by
  have hb : 0 < b := ha.trans hab
  have hk : 0 < b - a := by linarith
  have hform := feller_right_exp ha hab hy
  have hi₁ : IntegrableOn (fun z : ℝ => Real.exp (-a * z)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hi₂ : IntegrableOn (fun z : ℝ => Real.exp (-b * z)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0
  rw [setIntegral_congr_fun measurableSet_Ioi hform,
    integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul,
    integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha),
    integral_exp_mul_Ioi (neg_neg_of_pos hb)]
  simp only [neg_mul, mul_zero, Real.exp_zero]
  ring

private theorem fellerRealIntegral {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 ≤ y) :
    (∫ z, twoSidedExpDensity a b z *
      (if 0 ≤ y + z then feller a b (y + z) else 0)) = feller a b y := by
  have hb : 0 < b := ha.trans hab
  have hk : 0 < b - a := by linarith
  have hset (z : ℝ) : twoSidedExpDensity a b z *
      (if 0 ≤ y + z then feller a b (y + z) else 0) =
        Set.indicator (Set.Ici (-y))
          (fun t => twoSidedExpDensity a b t * feller a b (y + t)) z := by
    by_cases hz : -y ≤ z
    · have hyz : 0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hyz]
    · have hyz : ¬0 ≤ y + z := by linarith
      simp [Set.indicator, hz, hyz]
  simp_rw [hset]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hsplit : Set.Ioc (-y) 0 ∪ Set.Ioi 0 = Set.Ioi (-y) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hy)]
  rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  · rw [feller_mid ha hab hy, feller_right ha hab hy]
    simp only [feller, hy, ↓reduceIte]
    field_simp [ha.ne', hb.ne', hk.ne', show a + b ≠ 0 by positivity]
    rw [show Real.exp (-(b * y)) =
      Real.exp (-((b - a) * y)) * Real.exp (-(a * y)) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  · have hi₁ : IntegrableOn (fun z : ℝ => Real.exp (b * z)) (Set.Ioc (-y) 0) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hi₂ : IntegrableOn (fun z : ℝ => Real.exp (a * z)) (Set.Ioc (-y) 0) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact IntegrableOn.congr_fun ((hi₁.const_mul _).add (hi₂.const_mul _))
      (fun z hz => (feller_mid_exp ha hab hy z hz).symm) measurableSet_Ioc
  · have hi₁ : IntegrableOn (fun z : ℝ => Real.exp (-a * z)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
    have hi₂ : IntegrableOn (fun z : ℝ => Real.exp (-b * z)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0
    exact IntegrableOn.congr_fun ((hi₁.const_mul _).add (hi₂.const_mul _))
      (fun z hz => (feller_right_exp ha hab hy z hz).symm) measurableSet_Ioi


private theorem feller_measurable (a b : ℝ) : Measurable (feller a b) := by
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private theorem feller_killedHarmonic {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν = volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u))) :
    IsKilledHarmonic ν (feller a b) := by
  have hb : 0 < b := ha.trans hab
  have hk : 0 < b - a := by linarith
  refine ⟨feller_measurable a b, ?_, fun _ hy => feller_pos ha hab hy, ?_, ?_⟩
  · intro y hy
    simp [feller, not_le.mpr hy]
  · intro y hy
    have hmeas : Measurable (fun z => if 0 ≤ y + z then feller a b (y + z) else 0) :=
      Measurable.ite (measurableSet_le measurable_const (measurable_const.add measurable_id))
        ((feller_measurable a b).comp (measurable_const.add measurable_id)) measurable_const
    have hint : Integrable (fun z => if 0 ≤ y + z then feller a b (y + z) else 0) ν := by
      refine Integrable.mono' (integrable_const (b / (b - a))) hmeas.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      by_cases hyz : 0 ≤ y + z
      · simp only [hyz, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (feller_pos ha hab hyz).le]
        exact feller_le ha hab hyz
      · simp [hyz, div_nonneg hb.le hk.le]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => by
      by_cases hyz : 0 ≤ y + z
      · simp only [hyz, ↓reduceIte]
        exact (feller_pos ha hab hyz).le
      · simp [hyz])]
    congr 1
    rw [hν, integral_withDensity_eq_integral_toReal_smul (p_measurable a b).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (p_nonneg ha hb _), smul_eq_mul]
    exact fellerRealIntegral ha hab hy
  · intro L
    refine ⟨b / (b - a), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact feller_le ha hab hy.1


private theorem rhoPlus_disc_pos {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < lam ^ 2 - 2 * lam * (2 * ((d : ℝ≥0∞)).toReal - 1) + 1 := by
  have hdR : 1 < ((d : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hsub' : lam < 2 * ((d : ℝ≥0∞)).toReal - 1 -
      2 * Real.sqrt (((d : ℝ≥0∞)).toReal * (((d : ℝ≥0∞)).toReal - 1)) := hsub
  have hs_sq : Real.sqrt (((d : ℝ≥0∞)).toReal * (((d : ℝ≥0∞)).toReal - 1)) ^ 2 =
      ((d : ℝ≥0∞)).toReal * (((d : ℝ≥0∞)).toReal - 1) :=
    Real.sq_sqrt (by nlinarith)
  have hs : 0 ≤ Real.sqrt (((d : ℝ≥0∞)).toReal * (((d : ℝ≥0∞)).toReal - 1)) :=
    Real.sqrt_nonneg _
  have hfirst : 0 < 2 * ((d : ℝ≥0∞)).toReal - 1 -
      2 * Real.sqrt (((d : ℝ≥0∞)).toReal * (((d : ℝ≥0∞)).toReal - 1)) - lam := by linarith
  have hsecond : 0 < 2 * ((d : ℝ≥0∞)).toReal - 1 +
      2 * Real.sqrt (((d : ℝ≥0∞)).toReal * (((d : ℝ≥0∞)).toReal - 1)) - lam := by linarith
  nlinarith [mul_pos hfirst hsecond]

private theorem rhoPlus_kappa_pos {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < 2 * sharedShiftRhoPlus d lam + lam - 1 := by
  have hΔ := rhoPlus_disc_pos hd hsub
  have heq : 2 * sharedShiftRhoPlus d lam + lam - 1 =
      Real.sqrt (lam ^ 2 - 2 * lam * (2 * ((d : ℝ≥0∞)).toReal - 1) + 1) := by
    unfold sharedShiftRhoPlus
    ring
  rw [heq]
  exact Real.sqrt_pos.mpr hΔ

 theorem subcriticalDary_unit_rhoPlus {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) = 1 := by
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by simp [offspringMean]
  have hdirac : 1 < (offspringMean (Measure.dirac d)).toReal := by
    rw [hmean, ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hle : lam ≤ sharedShiftCriticalRate (offspringMean (Measure.dirac d)) := by
    rw [hmean]
    exact hsub.le
  simpa only [sharedShiftSubcriticalDaryLaw, hmean] using
    exponentialIntensity_sharedShiftLaw_rhoPlus (Measure.dirac d) hdirac hlam hle

private theorem feller_eq_subcritical (d : ℕ) (lam : ℝ) :
    feller (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) =
      subcriticalDaryRenewalFunction d lam := by
  funext y
  by_cases hy : 0 ≤ y
  · simp only [feller, subcriticalDaryRenewalFunction, hy, ↓reduceIte]
    rw [show lam + sharedShiftRhoPlus d lam - (1 - sharedShiftRhoPlus d lam) =
      2 * sharedShiftRhoPlus d lam + lam - 1 by ring,
      show -(1 - sharedShiftRhoPlus d lam) = sharedShiftRhoPlus d lam - 1 by ring]
    ring
  · simp [feller, subcriticalDaryRenewalFunction, hy]

 theorem subcriticalDary_killedHarmonic (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    IsKilledHarmonic (tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam)) (subcriticalDaryRenewalFunction d lam) := by
  have hdR : 1 < ((d : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hρ1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have ha : 0 < 1 - sharedShiftRhoPlus d lam := by linarith
  have hk := rhoPlus_kappa_pos hd hsub
  have hab : 1 - sharedShiftRhoPlus d lam < lam + sharedShiftRhoPlus d lam := by linarith
  have hI := subcriticalDary_unit_rhoPlus hd hlam hsub
  let ν := tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
    (sharedShiftRhoPlus d lam)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one _ hI
  have hν : ν = volume.withDensity (fun u => ENNReal.ofReal
      (twoSidedExpDensity (1 - sharedShiftRhoPlus d lam)
        (lam + sharedShiftRhoPlus d lam) u)) := by
    exact tiltedStepLaw_sharedShiftLaw_eq (Measure.dirac d) hlam
      ⟨neg_lam_lt_sharedShiftRhoPlus hdR hlam hsub.le, hρ1⟩ hI
  rw [← feller_eq_subcritical d lam]
  exact feller_killedHarmonic ha hab ν hν


private theorem twoSidedExpDensity_of_nonneg (a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    twoSidedExpDensity a b u = a * b / (a + b) * Real.exp (-(a * u)) := by
  simp [twoSidedExpDensity, hu]

private theorem twoSidedExpDensity_of_neg (a b : ℝ) {u : ℝ} (hu : u < 0) :
    twoSidedExpDensity a b u = a * b / (a + b) * Real.exp (b * u) := by
  simp [twoSidedExpDensity, not_le.mpr hu]

private theorem exponentialPDFKernel (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ z, exponentialPDF a (u + z) * exponentialPDF b z ∂volume) =
      ENNReal.ofReal (twoSidedExpDensity a b u) := by
  have hab : 0 < a + b := by linarith
  let c := max 0 (-u)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hcu : -u ≤ c := le_max_right _ _
  have hpoint (z : ℝ) : exponentialPDF a (u + z) * exponentialPDF b z =
      (Set.Ici c).indicator
        (fun z => ENNReal.ofReal ((a * b * Real.exp (-a * u)) *
          Real.exp ((-(a + b)) * z))) z := by
    by_cases hz : z ∈ Set.Ici c
    · have hz0 : 0 ≤ z := hc0.trans hz
      have hzc : c ≤ z := hz
      have huz : 0 ≤ u + z := by linarith
      have hreal : (a * Real.exp (-(a * (u + z)))) * (b * Real.exp (-(b * z))) =
          (a * b * Real.exp (-a * u)) * Real.exp ((-(a + b)) * z) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (a * b), ← Real.exp_add]
        congr 2
        ring
      simp only [Set.indicator_of_mem hz]
      rw [exponentialPDF_of_nonneg huz, exponentialPDF_of_nonneg hz0,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ a * Real.exp (-(a * (u + z)))), hreal]
    · have hz0 : z < 0 ∨ u + z < 0 := by
        by_contra h
        push Not at h
        have hc_le : c ≤ z := max_le h.1 (by linarith [h.2])
        exact hz hc_le
      simp only [Set.indicator_of_notMem hz]
      rcases hz0 with hz0 | huz
      · rw [exponentialPDF_of_neg hz0, mul_zero]
      · rw [exponentialPDF_of_neg huz, zero_mul]
  have hX : (a * b * Real.exp (-a * u)) * (-Real.exp ((-(a + b)) * c) / (-(a + b))) =
      a * b / (a + b) * Real.exp (-a * u + (-(a + b)) * c) := by
    rw [Real.exp_add, neg_div_neg_eq, div_eq_mul_inv, div_eq_mul_inv]
    ring
  calc
    _ = ∫⁻ z, (Set.Ici c).indicator
        (fun z => ENNReal.ofReal ((a * b * Real.exp (-a * u)) *
          Real.exp ((-(a + b)) * z))) z ∂volume := lintegral_congr hpoint
    _ = ∫⁻ z in Set.Ici c, ENNReal.ofReal ((a * b * Real.exp (-a * u)) *
        Real.exp ((-(a + b)) * z)) ∂volume := lintegral_indicator measurableSet_Ici _
    _ = ∫⁻ z in Set.Ioi c, ENNReal.ofReal ((a * b * Real.exp (-a * u)) *
        Real.exp ((-(a + b)) * z)) ∂volume := setLIntegral_congr Ioi_ae_eq_Ici.symm
    _ = ENNReal.ofReal (∫ z in Set.Ioi c, (a * b * Real.exp (-a * u)) *
        Real.exp ((-(a + b)) * z)) := by
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact (integrableOn_exp_mul_Ioi (by linarith : -(a + b) < 0) c).const_mul _
      · exact ae_of_all _ fun z => by positivity
    _ = ENNReal.ofReal ((a * b * Real.exp (-a * u)) *
        (-Real.exp ((-(a + b)) * c) / (-(a + b)))) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(a + b) < 0)]
    _ = ENNReal.ofReal (twoSidedExpDensity a b u) := by
      rw [hX]
      congr 1
      by_cases hu : 0 ≤ u
      · have hcz : c = 0 := max_eq_left (by linarith)
        rw [hcz, twoSidedExpDensity_of_nonneg a b hu]
        congr 2
        ring
      · have hu' : u < 0 := lt_of_not_ge hu
        have hcz : c = -u := max_eq_right (by linarith)
        rw [hcz, twoSidedExpDensity_of_neg a b hu']
        congr 2
        ring

-- Adapted from the private `KilledRenewal.map_subExp_self` (equal rates there).
private theorem map_subExp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((expMeasure a).prod (expMeasure b)).map (fun p => p.1 - p.2) =
      volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) := by
  have hF : Measurable (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) :=
    (p_measurable a b).ennreal_ofReal
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hb
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (by fun_prop)]
  calc
    _ = ∫⁻ e, ∫⁻ z, g (e - z) ∂expMeasure b ∂expMeasure a :=
      lintegral_prod _ (by fun_prop)
    _ = ∫⁻ e, exponentialPDF a e *
        (∫⁻ z, g (e - z) ∂volume.withDensity (exponentialPDF b)) ∂volume := by
      change (∫⁻ e, ∫⁻ z, g (e - z) ∂volume.withDensity (exponentialPDF b)
        ∂volume.withDensity (exponentialPDF a)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (BGW.Probability.measurable_exponentialPDF a)
        (by fun_prop)]
      rfl
    _ = ∫⁻ e, (∫⁻ z, g (e - z) * exponentialPDF b z ∂volume) *
        exponentialPDF a e ∂volume := by
      apply lintegral_congr
      intro e
      rw [lintegral_withDensity_eq_lintegral_mul _ (BGW.Probability.measurable_exponentialPDF b)
        (show Measurable (fun z => g (e - z)) from
          hg.comp (measurable_const.sub measurable_id))]
      simp only [Pi.mul_apply]
      have hi : (∫⁻ z, exponentialPDF b z * g (e - z) ∂volume) =
          ∫⁻ z, g (e - z) * exponentialPDF b z ∂volume :=
        lintegral_congr fun z => mul_comm _ _
      rw [hi]
      exact mul_comm _ _
    _ = ∫⁻ e, ∫⁻ z, (g (e - z) * exponentialPDF b z) *
        exponentialPDF a e ∂volume ∂volume := by
      apply lintegral_congr
      intro e
      rw [lintegral_mul_const _ (show Measurable
        (fun z => g (e - z) * exponentialPDF b z) from
        (hg.comp (measurable_const.sub measurable_id)).mul
          (BGW.Probability.measurable_exponentialPDF b))]
    _ = ∫⁻ z, ∫⁻ e, (g (e - z) * exponentialPDF b z) *
        exponentialPDF a e ∂volume ∂volume := by
      apply lintegral_lintegral_swap
      exact (((hg.comp (measurable_fst.sub measurable_snd)).mul
        ((BGW.Probability.measurable_exponentialPDF b).comp measurable_snd)).mul
        ((BGW.Probability.measurable_exponentialPDF a).comp measurable_fst)).aemeasurable
    _ = ∫⁻ z, ∫⁻ u, (g u * exponentialPDF b z) *
        exponentialPDF a (u + z) ∂volume ∂volume := by
      apply lintegral_congr
      intro z
      simpa only [add_sub_cancel_right] using (lintegral_add_right_eq_self
        (fun e => (g (e - z) * exponentialPDF b z) * exponentialPDF a e) z).symm
    _ = ∫⁻ u, ∫⁻ z, (g u * exponentialPDF b z) *
        exponentialPDF a (u + z) ∂volume ∂volume := by
      apply lintegral_lintegral_swap
      exact (((hg.comp measurable_snd).mul
        ((BGW.Probability.measurable_exponentialPDF b).comp measurable_fst)).mul
        ((BGW.Probability.measurable_exponentialPDF a).comp
          (measurable_snd.add measurable_fst))).aemeasurable
    _ = ∫⁻ u, g u * ENNReal.ofReal (twoSidedExpDensity a b u) ∂volume := by
      apply lintegral_congr
      intro u
      simp_rw [mul_assoc]
      rw [lintegral_const_mul _ (show Measurable
        (fun z => exponentialPDF b z * exponentialPDF a (u + z)) from
        (BGW.Probability.measurable_exponentialPDF b).mul
          ((BGW.Probability.measurable_exponentialPDF a).comp
            (measurable_const.add measurable_id)))]
      congr 1
      simpa only [mul_comm] using exponentialPDFKernel a b u ha hb
    _ = ∫⁻ u, g u ∂volume.withDensity
        (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hF hg]
      apply lintegral_congr
      intro u
      exact mul_comm _ _

private theorem exp_id_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (expMeasure r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmem : MemLp id 2 (expMeasure r) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    exact integrable_pow_of_integrable_exp_mul (X := id) (t := r / 2) (by positivity)
      (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr
        (by linarith : r / 2 < r)).1)
      (by simpa using (BGW.Probability.integral_exp_mul_expMeasure hr
        (by linarith : -(r / 2) < r)).1) 2
  exact hmem.integrable (by norm_num)

private theorem exp_id_integral {r : ℝ} (hr : 0 < r) :
    (∫ x, x ∂expMeasure r) = 1 / r := by
  have hmeasure : ∀ g : ℝ → ℝ, (∫ x, g x ∂expMeasure r) =
      ∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * g x := by
    intro g
    change (∫ x, g x ∂volume.withDensity (exponentialPDF r)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (BGW.Probability.measurable_exponentialPDF r) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    calc
      (∫ x, (exponentialPDF r x).toReal • g x) =
          ∫ x in Set.Ici 0, r * Real.exp (-(r * x)) * g x := by
        conv_rhs => rw [← integral_indicator measurableSet_Ici]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : 0 ≤ x
        · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), smul_eq_mul,
            exponentialPDF_of_nonneg hx,
            ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le)]
        · rw [exponentialPDF_of_neg (lt_of_not_ge hx)]
          simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
      _ = _ := integral_Ici_eq_integral_Ioi
  rw [hmeasure]
  calc
    (∫ x in Set.Ioi 0, r * Real.exp (-(r * x)) * x) =
        r * ∫ x in Set.Ioi 0, x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      norm_num [Real.rpow_one]
      ring
    _ = r * ((1 / r) ^ (2 : ℝ) * Real.Gamma 2) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
    _ = 1 / r := by
      rw [show Real.Gamma 2 = 1 by norm_num [Real.Gamma_add_one, Real.Gamma_one],
        mul_one, one_div, Real.rpow_two]
      field_simp

private theorem crossing_expDifference {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x L : ℝ} (_hxL : x ≤ L) :
    let ν := ((expMeasure a).prod (expMeasure b)).map (fun p => p.1 - p.2)
    let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
    let _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure (ha.trans hab)
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν), ∃ n, L < walkPositions x ξ n := by
  dsimp only
  let hb : 0 < b := ha.trans hab
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  let _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hb
  let ν := ((expMeasure a).prod (expMeasure b)).map (fun p => p.1 - p.2)
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let _ : IsProbabilityMeasure ν := inferInstance
  let _ : IsProbabilityMeasure P := inferInstance
  have hprod : Integrable (fun p : ℝ × ℝ => p.1 - p.2) ((expMeasure a).prod (expMeasure b)) :=
    ((exp_id_integrable ha).comp_fst _).sub ((exp_id_integrable hb).comp_snd _)
  have hintν : Integrable id ν := by
    apply (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable
      (by fun_prop : AEMeasurable (fun p : ℝ × ℝ => p.1 - p.2)
        ((expMeasure a).prod (expMeasure b)))).2
    exact hprod
  have hmean : ∫ z, id z ∂ν = 1 / a - 1 / b := by
    rw [show (∫ z, id z ∂ν) = ∫ p : ℝ × ℝ, p.1 - p.2
      ∂(expMeasure a).prod (expMeasure b) from
        integral_map (by fun_prop) stronglyMeasurable_id.aestronglyMeasurable]
    rw [integral_sub ((exp_id_integrable ha).comp_fst _) ((exp_id_integrable hb).comp_snd _),
      integral_fun_fst (fun z : ℝ => z), integral_fun_snd (fun z : ℝ => z),
      probReal_univ, probReal_univ,
      one_smul, one_smul, exp_id_integral ha, exp_id_integral hb]
  have hcoord (i : ℕ) : Measurable (fun ξ : ℕ → ℝ => ξ i) := measurable_pi_apply i
  have hint : Integrable (fun ξ : ℕ → ℝ => ξ 0) P := by
    have h : Integrable id (P.map (fun ξ : ℕ → ℝ => ξ 0)) := by
      rw [Measure.infinitePi_map_eval]
      exact hintν
    exact (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable
      (hcoord 0).aemeasurable).1 h
  have hident (i : ℕ) : IdentDistrib (fun ξ : ℕ → ℝ => ξ i) (fun ξ => ξ 0) P P :=
    ⟨(hcoord i).aemeasurable, (hcoord 0).aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ => ν) i).trans
        (Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0).symm⟩
  have hlln := ProbabilityTheory.strong_law_ae_real (fun (i : ℕ) (ξ : ℕ → ℝ) => ξ i) hint
    (fun _ _ hne => (iIndepFun_infinitePi (X := fun _ => id)
      (fun _ => measurable_id)).indepFun hne) hident
  have hμ : 0 < 1 / a - 1 / b := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
  filter_upwards [hlln] with ξ hξ
  have hmeanP : ∫ ξ : ℕ → ℝ, ξ 0 ∂P = 1 / a - 1 / b := by
    calc
      _ = ∫ z, id z ∂P.map (fun ξ : ℕ → ℝ => ξ 0) :=
(integral_map (hcoord 0).aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
      _ = ∫ z, id z ∂ν := by rw [Measure.infinitePi_map_eval]
      _ = _ := hmean
  rw [hmeanP] at hξ
  have hwalk : Tendsto (fun n : ℕ => walkPositions x ξ n / n) atTop (𝓝 (1 / a - 1 / b)) := by
    have hxzero : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using (tendsto_const_nhds (x := x)).mul
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := hxzero.add hξ
    simp only [zero_add] at hlim
    apply hlim.congr'
    filter_upwards with n
    rw [walkPositions, BGW.Probability.RealWalk.partialSum, add_div]
  have hc : 0 < (1 / a - 1 / b) / 2 := by positivity
  have hchalf : (1 / a - 1 / b) / 2 < 1 / a - 1 / b := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (L / ((1 / a - 1 / b) / 2))
  obtain ⟨n, hnN, hlower⟩ := ((eventually_gt_atTop N).and
    ((tendsto_order.1 hwalk).1 _ hchalf)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hnN)
  have hNr : (N : ℝ) < n := by exact_mod_cast hnN
  have hLn : L < (n : ℝ) * ((1 / a - 1 / b) / 2) :=
    (div_lt_iff₀ hc).mp (hN.trans hNr)
  have hSn : ((1 / a - 1 / b) / 2) * n < walkPositions x ξ n :=
    (lt_div_iff₀ hn0).mp hlower
  exact ⟨n, by nlinarith⟩


 theorem subcriticalDary_step_eq_expDifference (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (sharedShiftRhoPlus d lam) =
      ((expMeasure (1 - sharedShiftRhoPlus d lam)).prod
        (expMeasure (lam + sharedShiftRhoPlus d lam))).map (fun p => p.1 - p.2) := by
  have hdR : 1 < ((d : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hρ1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have ha : 0 < 1 - sharedShiftRhoPlus d lam := by linarith
  have hk := rhoPlus_kappa_pos hd hsub
  have hb : 0 < lam + sharedShiftRhoPlus d lam := by
    have hρ0 := sharedShiftRhoPlus_pos hdR hlam hsub.le
    linarith
  have hI := subcriticalDary_unit_rhoPlus hd hlam hsub
  calc
    _ = volume.withDensity (fun u => ENNReal.ofReal
        (twoSidedExpDensity (1 - sharedShiftRhoPlus d lam)
          (lam + sharedShiftRhoPlus d lam) u)) :=
      tiltedStepLaw_sharedShiftLaw_eq (Measure.dirac d) hlam
        ⟨neg_lam_lt_sharedShiftRhoPlus hdR hlam hsub.le, hρ1⟩ hI
    _ = _ := (map_subExp _ _ ha hb).symm


 theorem subcriticalDary_crossing (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    TiltedWalkCrossing (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) (subcriticalDary_unit_rhoPlus hd hlam hsub) := by
  unfold TiltedWalkCrossing WalkCrossesAbove
  have hdR : 1 < ((d : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hρ0 := sharedShiftRhoPlus_pos hdR hlam hsub.le
  have hρ1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have ha : 0 < 1 - sharedShiftRhoPlus d lam := by linarith
  have hb : 0 < lam + sharedShiftRhoPlus d lam := by linarith
  have hab : 1 - sharedShiftRhoPlus d lam < lam + sharedShiftRhoPlus d lam := by
    have hk := rhoPlus_kappa_pos hd hsub
    linarith
  let _ : IsProbabilityMeasure (expMeasure (1 - sharedShiftRhoPlus d lam)) :=
    isProbabilityMeasure_expMeasure ha
  let _ : IsProbabilityMeasure (expMeasure (lam + sharedShiftRhoPlus d lam)) :=
    isProbabilityMeasure_expMeasure hb
  intro x L hxL
  rw [subcriticalDary_step_eq_expDifference]
  exact crossing_expDifference ha hab hxL


private theorem fixture_hd3 : 2 ≤ 3 := by norm_num

private theorem fixture_hd2 : 2 ≤ 2 := le_rfl

private theorem fixture_hlam : (0 : ℝ) < 1 / 10 := by norm_num

private theorem fixture_hsub3 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) := by
  have hs : Real.sqrt 6 < 49 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr : sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) = 5 - 2 * Real.sqrt 6 := by
    unfold sharedShiftCriticalRate
    rw [ENNReal.toReal_natCast]
    norm_num
  rw [hr]
  linarith

private theorem fixture_hsub2 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) := by
  have hs : Real.sqrt 2 < 29 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr : sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) = 3 - 2 * Real.sqrt 2 := by
    unfold sharedShiftCriticalRate
    rw [ENNReal.toReal_natCast]
    norm_num
  rw [hr]
  linarith

example : sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10) = 1 / 2 := by
  have hdisc : ((1 : ℝ) / 10) ^ 2 - 2 * (1 / 10) *
      (2 * ((3 : ℕ) : ℝ≥0∞).toReal - 1) + 1 = (1 / 10) ^ 2 := by
    rw [ENNReal.toReal_natCast]
    norm_num
  unfold sharedShiftRhoPlus
  rw [hdisc, Real.sqrt_sq (by norm_num)]
  norm_num

example : IsKilledHarmonic
    (tiltedStepLaw (sharedShiftSubcriticalDaryLaw 3 fixture_hd3 (1 / 10) fixture_hlam fixture_hsub3)
      (sharedShiftRhoPlus 3 (1 / 10))) (subcriticalDaryRenewalFunction 3 (1 / 10)) :=
  subcriticalDary_killedHarmonic 3 fixture_hd3 (1 / 10) fixture_hlam fixture_hsub3

example : IsKilledHarmonic
    (tiltedStepLaw (sharedShiftSubcriticalDaryLaw 2 fixture_hd2 (1 / 10) fixture_hlam fixture_hsub2)
      (sharedShiftRhoPlus 2 (1 / 10))) (subcriticalDaryRenewalFunction 2 (1 / 10)) :=
  subcriticalDary_killedHarmonic 2 fixture_hd2 (1 / 10) fixture_hlam fixture_hsub2

example : TiltedWalkCrossing
    (sharedShiftSubcriticalDaryLaw 3 fixture_hd3 (1 / 10) fixture_hlam fixture_hsub3)
    (sharedShiftRhoPlus 3 (1 / 10))
    (subcriticalDary_unit_rhoPlus fixture_hd3 fixture_hlam fixture_hsub3) :=
  subcriticalDary_crossing 3 fixture_hd3 (1 / 10) fixture_hlam fixture_hsub3

example : TiltedWalkCrossing
    (sharedShiftSubcriticalDaryLaw 2 fixture_hd2 (1 / 10) fixture_hlam fixture_hsub2)
    (sharedShiftRhoPlus 2 (1 / 10))
    (subcriticalDary_unit_rhoPlus fixture_hd2 fixture_hlam fixture_hsub2) :=
  subcriticalDary_crossing 2 fixture_hd2 (1 / 10) fixture_hlam fixture_hsub2

example {L x : ℝ} (hxL : x ≤ L) :=
  tiltedMarkedFieldLaw_stoppedOffSpine_independence
    (sharedShiftSubcriticalDaryLaw 3 fixture_hd3 (1 / 10) fixture_hlam fixture_hsub3)
    (sharedShiftRhoPlus 3 (1 / 10))
    (subcriticalDary_unit_rhoPlus fixture_hd3 fixture_hlam fixture_hsub3)
    (subcriticalDary_crossing 3 fixture_hd3 (1 / 10) fixture_hlam fixture_hsub3) hxL


end BGWTest.TiltedSpinalChangeFixtures
