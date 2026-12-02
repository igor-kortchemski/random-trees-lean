/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxOffSpine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniform integrability of the strict upper-barrier martingale

An exponential test function with a constant boundary correction loses a positive exponential
cost at each step of the killed Laplace walk. This drift pays for the second moment of the
off-spine branching term, and the resulting uniform second-moment bound preserves the barrier
mean in the limit of the killed sums.

The spine estimate is kept private here. The killed critical `d`-ary walk is the Laplace walk of
rate `1 - ρ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BGW.BranchingRandomWalk

namespace BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux

set_option hygiene false in
local notation "𝓛" => sharedShiftCriticalDaryLaw d hd

set_option hygiene false in
local notation "μ" => fieldLaw (sharedShiftCriticalDaryLaw d hd)

set_option hygiene false in
local notation "ρ" => sharedShiftCriticalTilt d

/-! ## A potential for the killed Laplace walk -/

private theorem laplace_right {c b q x : ℝ} (hb : b < c) (hx : 0 ≤ x) :
    IntegrableOn (fun z => q * Real.exp (-c * |z|) * Real.exp (b * z)) (Set.Ici x) ∧
    (∫ z in Set.Ici x, q * Real.exp (-c * |z|) * Real.exp (b * z)) =
      q / (c - b) * Real.exp ((b - c) * x) := by
  have heq (z : ℝ) (hz : z ∈ Set.Ici x) :
      q * Real.exp (-c * |z|) * Real.exp (b * z) = q * Real.exp ((b - c) * z) := by
    rw [abs_of_nonneg (hx.trans hz), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi := (integrableOn_exp_mul_Ioi (sub_neg.mpr hb) x).const_mul q
  have hi' : IntegrableOn (fun z => q * Real.exp ((b - c) * z)) (Set.Ici x) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hi
  refine ⟨hi'.congr_fun (fun z hz => (heq z hz).symm) measurableSet_Ici, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ici heq, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hb)]
  rw [show b - c = -(c - b) by ring]
  simp only [neg_mul, div_neg]
  ring

private theorem laplace_left {c b q : ℝ} (hb : 0 < c + b) :
    IntegrableOn (fun z => q * Real.exp (-c * |z|) * Real.exp (b * z)) (Set.Iic 0) ∧
    (∫ z in Set.Iic 0, q * Real.exp (-c * |z|) * Real.exp (b * z)) = q / (c + b) := by
  have heq (z : ℝ) (hz : z ∈ Set.Iic (0 : ℝ)) :
      q * Real.exp (-c * |z|) * Real.exp (b * z) = q * Real.exp ((c + b) * z) := by
    rw [abs_of_nonpos hz, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi : IntegrableOn (fun z => q * Real.exp ((c + b) * z)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic hb 0).const_mul q
  refine ⟨hi.congr_fun
    (fun z hz => (heq z hz).symm) measurableSet_Iic, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul,
    integral_exp_mul_Iic hb, mul_zero, Real.exp_zero]
  ring

private theorem laplace_right_law {ν : Measure ℝ} {c b q x : ℝ} (hq : 0 ≤ q)
    (hν : ν = volume.withDensity (fun z => ENNReal.ofReal (q * Real.exp (-c * |z|))))
    (hb : b < c) (hx : 0 ≤ x) :
    (∫ z in Set.Ici x, Real.exp (b * z) ∂ν) = q / (c - b) * Real.exp ((b - c) * x) := by
  rw [hν, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ici]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hq (Real.exp_pos _).le), smul_eq_mul] using
    (laplace_right (q := q) hb hx).2

private theorem laplace_mgf {ν : Measure ℝ} {c b q : ℝ} (hq : 0 ≤ q)
    (hν : ν = volume.withDensity (fun z => ENNReal.ofReal (q * Real.exp (-c * |z|))))
    (hb : b < c) (hb' : 0 < c + b) :
    Integrable (fun z => Real.exp (b * z)) ν ∧
    (∫ z, Real.exp (b * z) ∂ν) = q / (c - b) + q / (c + b) := by
  have hL := laplace_left (q := q) hb'
  have hR := laplace_right (q := q) hb (x := 0) le_rfl
  have hi : Integrable (fun z => q * Real.exp (-c * |z|) * Real.exp (b * z)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hL.1.union hR.1
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hi
  have hsum : (∫ z, q * Real.exp (-c * |z|) * Real.exp (b * z)) =
      q / (c - b) + q / (c + b) := by
    rw [← hsplit, Set.compl_Iic, ← integral_Ici_eq_integral_Ioi, hL.2, hR.2]
    simp [add_comm]
  have hpdf : Measurable (fun z : ℝ => ENNReal.ofReal (q * Real.exp (-c * |z|))) := by
    fun_prop
  rw [hν]
  constructor
  · apply (integrable_withDensity_iff hpdf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hq (Real.exp_pos _).le), mul_comm] using hi
  · rw [integral_withDensity_eq_integral_toReal_smul hpdf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hq (Real.exp_pos _).le), smul_eq_mul] using
      hsum

/-- Boundary-corrected exponential for a Laplace walk of rate `c`, killed at zero. -/
private def spinePotential (c b x : ℝ) : ℝ :=
  if 0 < x then c / (c - b) - Real.exp (-b * x) else 0

private theorem spinePotential_nonneg {c b : ℝ} (hb : 0 ≤ b) (hbc : b < c) (x : ℝ) :
    0 ≤ spinePotential c b x := by
  unfold spinePotential
  split
  · rename_i hx
    apply sub_nonneg.mpr
    have hexp : Real.exp (-b * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact hexp.trans ((le_div_iff₀ (sub_pos.mpr hbc)).mpr (by linarith))
  · rfl

/-- Under the killed transition, the potential loses a strictly positive exponential cost at
each step. The integral of the unrestricted test function on the killed tail is zero. -/
private theorem spinePotential_drift {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c b q : ℝ} (hq : 0 < q)
    (hν : ν = volume.withDensity (fun z => ENNReal.ofReal (q * Real.exp (-c * |z|))))
    (hb : 0 < b) (hbc : b < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x →
      (∫⁻ z, ENNReal.ofReal (spinePotential c b (x - z)) ∂ν) +
        ENNReal.ofReal (δ * Real.exp (-b * x)) = ENNReal.ofReal (spinePotential c b x) := by
  let A := c / (c - b)
  let m := q / (c - b) + q / (c + b)
  have hc : 0 < c := hb.trans hbc
  have hden : 0 < c - b := sub_pos.mpr hbc
  have hplus : 0 < c + b := by positivity
  have hm := laplace_mgf hq.le hν hbc hplus
  have hone := (laplace_mgf (b := 0) hq.le hν hc (by simpa)).2
  have hnorm : 1 = q / c + q / c := by simpa using hone
  have hfactor : c = q + q := by
    have h := congrArg (· * c) hnorm
    simpa only [one_mul, add_mul, div_mul_cancel₀ _ hc.ne'] using h
  have hmpos : 1 < m := by
    unfold m
    rw [div_add_div _ _ hden.ne' hplus.ne', lt_div_iff₀ (mul_pos hden hplus)]
    nlinarith [sq_pos_of_pos hb]
  refine ⟨m - 1, sub_pos.mpr hmpos, fun x hx => ?_⟩
  let e := Real.exp (-b * x)
  let F : ℝ → ℝ := fun z => A - e * Real.exp (b * z)
  have hF : Integrable F ν := (integrable_const A).sub (hm.1.const_mul e)
  have hfull : (∫ z, F z ∂ν) = A - e * m := by
    simp [F, m, integral_sub (integrable_const A) (hm.1.const_mul e),
      integral_const_mul, hm.2]
  have htail : (∫ z in Set.Ici x, F z ∂ν) = 0 := by
    have hmass := laplace_right_law (b := 0) hq.le hν hc hx.le
    have hZ : ν.real (Set.Ici x) = q / c * Real.exp (-c * x) := by
      simpa [measureReal_def] using hmass
    rw [show (fun z => F z) = fun z => A - e * Real.exp (b * z) from rfl,
      integral_sub (integrable_const A) ((hm.1.const_mul e).restrict),
      setIntegral_const, smul_eq_mul, hZ, integral_const_mul,
      laplace_right_law hq.le hν hbc hx.le]
    dsimp only [A, e]
    rw [show Real.exp (-b * x) * (q / (c - b) * Real.exp ((b - c) * x)) =
        q / (c - b) * (Real.exp (-b * x) * Real.exp ((b - c) * x)) by ring,
      ← Real.exp_add, show -b * x + (b - c) * x = -c * x by ring]
    field_simp
    simp
  have hfun : (fun z => spinePotential c b (x - z)) = (Set.Iio x).indicator F := by
    funext z
    unfold spinePotential Set.indicator
    by_cases hz : z < x
    · rw [ite_eq_left (sub_pos.mpr hz), ite_eq_left (show z ∈ Set.Iio x from hz)]
      have heq : -b * (x - z) = -b * x + b * z := by ring
      simp only [heq, Real.exp_add, F, A, e]
    · rw [ite_eq_right (fun h => hz (sub_pos.mp h)), ite_eq_right (show z ∉ Set.Iio x from hz)]
  have hi : Integrable (fun z => spinePotential c b (x - z)) ν := by
    rw [hfun]
    exact hF.indicator measurableSet_Iio
  have hvalue : (∫ z, spinePotential c b (x - z) ∂ν) = A - e * m := by
    have hs := integral_add_compl (s := Set.Iio x) measurableSet_Iio hF
    rw [Set.compl_Iio, htail, add_zero, hfull] at hs
    rw [hfun, integral_indicator measurableSet_Iio, hs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => spinePotential_nonneg hb.le hbc _),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => spinePotential_nonneg hb.le hbc _)
      (by positivity), hvalue, spinePotential, ite_eq_left hx]
  congr 1
  change A - e * m + (m - 1) * e = A - e
  ring

/-! ## Uniform second moments of the killed sums -/

private theorem gapWeight_square_bound (c r b : ℝ)
    (hc : 0 ≤ c) (hb : b < r) :
    ∃ A > (0 : ℝ), ∀ x > (0 : ℝ),
      ((1 + c * x) * Real.exp (-r * x)) ^ 2 ≤ A * Real.exp (-r * x) * Real.exp (-b * x) := by
  let k := (r - b) / 2
  let D := 1 + c / k
  have hk : 0 < k := by dsimp [k]; linarith
  have hD : 0 ≤ c / k := div_nonneg hc hk.le
  refine ⟨D ^ 2, sq_pos_of_pos (by dsimp [D]; linarith), fun x hx => ?_⟩
  have hlin : 1 + c * x ≤ D * (1 + k * x) := by
    calc
      _ ≤ D + k * x + c * x := by dsimp [D]; linarith [mul_nonneg hk.le hx.le]
      _ = _ := by
        rw [show D = 1 + c / k from rfl]
        field_simp [hk.ne']
        ring
  have hexp : 1 + c * x ≤ D * Real.exp (k * x) :=
    hlin.trans (mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using Real.add_one_le_exp (k * x))
      (by dsimp [D]; positivity))
  have hsq := pow_le_pow_left₀ (show 0 ≤ (1 + c * x) * Real.exp (-r * x) by positivity)
    (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le) 2
  refine hsq.trans_eq ?_
  rw [mul_assoc D, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (k * x + -r * x) = -r * x + -b * x by dsimp [k]; ring,
    Real.exp_add]
  ring

private theorem gapSecondMoment_majorant {d : ℕ} (hd : 2 ≤ d) :
    ∃ H : ℝ → ℝ≥0∞, Measurable H ∧ (∀ x, H x ≠ ⊤) ∧
      ∀ x > 0,
        (∫⁻ z, H (x - z) ∂intensity 𝓛) + ((2 * d + 1 : ℕ) : ℝ≥0∞) * gapWeight d x ^ 2 ≤
          H x := by
  let c := 1 - ρ
  let q := (1 - ρ) / 2
  let b := min c ρ / 2
  have hρ : 0 < ρ := tilt_pos hd
  have hc : 0 < c := laplaceRate_pos hd
  have hq : 0 < q := half_pos (laplaceRate_pos hd)
  have hb : 0 < b := half_pos (lt_min hc hρ)
  have hbc : b < c := (half_lt_self (lt_min hc hρ)).trans_le (min_le_left _ _)
  have hbρ : b < ρ := (half_lt_self (lt_min hc hρ)).trans_le (min_le_right _ _)
  let _ := stepLaw_probability hd
  obtain ⟨δ, hδ, hdrift⟩ := spinePotential_drift (ν := tiltedStepLaw 𝓛 ρ)
    hq (stepLaw_eq hd) hb hbc
  obtain ⟨A, hA, hbound⟩ := gapWeight_square_bound c ρ b hc.le hbρ
  let C := ((2 * d + 1 : ℕ) : ℝ) * A / δ
  have hC : 0 < C := div_pos (mul_pos (by positivity) hA) hδ
  let g (x : ℝ) := ENNReal.ofReal (spinePotential c b x)
  let H (x : ℝ) := ENNReal.ofReal (C * Real.exp (-ρ * x)) * g x
  have hg : Measurable g := by
    unfold g spinePotential
    exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) measurable_const).ennreal_ofReal
  have hH : Measurable H := (by fun_prop : Measurable
    (fun x : ℝ => ENNReal.ofReal (C * Real.exp (-ρ * x)))).mul hg
  refine ⟨H, hH, fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    fun x hx => ?_⟩
  let w := ENNReal.ofReal (C * Real.exp (-ρ * x))
  have hshift : Measurable (fun z : ℝ => g (x - z)) :=
    hg.comp (measurable_const.sub measurable_id)
  have hweighted : Measurable (fun z : ℝ =>
      ENNReal.ofReal (Real.exp (ρ * z)) * g (x - z)) :=
    (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (ρ * z)))).mul hshift
  have htilt : (∫⁻ z, g (x - z) ∂tiltedStepLaw 𝓛 ρ) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (ρ * z)) * g (x - z) ∂intensity 𝓛 := by
    rw [tiltedStepLaw_of_exponentialIntensity_eq_one 𝓛 (unitIntensity hd), weightedIntensity,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hshift]
    rfl
  have honeStep : (∫⁻ z, H (x - z) ∂intensity 𝓛) =
      w * ∫⁻ z, g (x - z) ∂tiltedStepLaw 𝓛 ρ := by
    rw [htilt, ← lintegral_const_mul _ hweighted]
    apply lintegral_congr
    intro z
    have hex : C * Real.exp (-ρ * (x - z)) =
        (C * Real.exp (-ρ * x)) * Real.exp (ρ * z) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    unfold H w
    rw [hex, ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le), mul_assoc]
  have hcost : ((2 * d + 1 : ℕ) : ℝ≥0∞) * gapWeight d x ^ 2 ≤
      w * ENNReal.ofReal (δ * Real.exp (-b * x)) := by
    have hR : 0 ≤ barrierRenewal d x * Real.exp (-ρ * x) :=
      mul_nonneg (barrierRenewal_pos hd hx.le).le (Real.exp_pos _).le
    rw [gapWeight, ite_eq_left hx, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    calc ((2 * d + 1 : ℕ) : ℝ) * (barrierRenewal d x * Real.exp (-ρ * x)) ^ 2
        ≤ ((2 * d + 1 : ℕ) : ℝ) * (A * Real.exp (-ρ * x) * Real.exp (-b * x)) :=
          mul_le_mul_of_nonneg_left (hbound x hx) (Nat.cast_nonneg _)
      _ = C * Real.exp (-ρ * x) * (δ * Real.exp (-b * x)) := by
          have hCδ : C * δ = ((2 * d + 1 : ℕ) : ℝ) * A := div_mul_cancel₀ _ hδ.ne'
          rw [show C * Real.exp (-ρ * x) * (δ * Real.exp (-b * x)) =
            (C * δ) * (Real.exp (-ρ * x) * Real.exp (-b * x)) by ring, hCδ]
          ring
  rw [honeStep]
  exact (add_le_add_right hcost _).trans_eq (by rw [← mul_add, hdrift x hx])

private theorem gapSecondMoment_bounded {d : ℕ} (hd : 2 ≤ d) :
    ∃ H : ℝ → ℝ≥0∞, (∀ x, H x ≠ ⊤) ∧ ∀ n x, gapSecondMoment d hd n x ≤ H x := by
  obtain ⟨H, _, hH, hstep⟩ := gapSecondMoment_majorant hd
  refine ⟨H, hH, fun n x => ?_⟩
  suffices h : ∀ n x, gapSecondMoment d hd n x + 2 * d * gapWeight d x ^ 2 ≤ H x by
    exact le_add_right le_rfl |>.trans (h n x)
  clear n x
  have hcoef (x : ℝ) : gapWeight d x ^ 2 + 2 * d * gapWeight d x ^ 2 =
      ((2 * d + 1 : ℕ) : ℝ≥0∞) * gapWeight d x ^ 2 := by
    push_cast
    ring
  have hnonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
      gapSecondMoment d hd n x + 2 * d * gapWeight d x ^ 2 ≤ H x := by
    simp [gapSecondMoment, gapSum_of_nonpos hx, gapWeight, not_lt.mpr hx]
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hx : 0 < x
    · have h0 : gapSecondMoment d hd 0 x = gapWeight d x ^ 2 := by
        simp only [gapSecondMoment, gapSum_zero, lintegral_const, measure_univ, mul_one]
      rw [h0, hcoef]
      exact (le_add_left le_rfl).trans (hstep x hx)
    · exact hnonpos 0 (le_of_not_gt hx)
  | succ n ih =>
    intro x
    by_cases hx : 0 < x
    · calc
        _ ≤ (∫⁻ z, H (x - z) ∂intensity 𝓛) + 2 * d * gapWeight d x ^ 2 := by
          gcongr
          exact (gapSecondMoment_succ hd hx n).trans (lintegral_mono fun z => ih (x - z))
        _ ≤ (∫⁻ z, H (x - z) ∂intensity 𝓛) +
            ((2 * d + 1 : ℕ) : ℝ≥0∞) * gapWeight d x ^ 2 := by
          rw [← hcoef]
          gcongr
          exact le_add_self
        _ ≤ H x := hstep x hx
    · exact hnonpos (n + 1) (le_of_not_gt hx)

private theorem upperDensity_square_bound {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ≥0, ∀ n, (∫⁻ ω, upperDensity d a n ω ^ 2 ∂μ) ≤ B := by
  obtain ⟨H, hfin, hH⟩ := gapSecondMoment_bounded hd
  let v := gapWeight d a ^ 2
  have hv0 : v ≠ 0 := by
    unfold v gapWeight
    rw [ite_eq_left ha]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr
      (mul_pos (barrierRenewal_pos hd ha.le) (Real.exp_pos _))).ne'
  have hvf : v ≠ ⊤ := ENNReal.pow_ne_top (gapWeight_ne_top d a)
  have hB : v⁻¹ * H a ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hv0) (hfin a)
  refine ⟨(v⁻¹ * H a).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hB]
  have h := hH n a
  simp_rw [gapSecondMoment, gapSum_eq_density hd ha, mul_pow] at h
  rw [lintegral_const_mul v ((measurable_upperDensity hd ha n).pow_const _)] at h
  calc
    _ = v⁻¹ * (v * ∫⁻ ω, upperDensity d a n ω ^ 2 ∂μ) :=
      (ENNReal.inv_mul_cancel_left hv0 hvf).symm
    _ ≤ _ := by gcongr

private theorem upperDensity_uniformIntegrable {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    UniformIntegrable (fun n ω => (upperDensity d a n ω).toReal) 1 μ := by
  obtain ⟨B, hB⟩ := upperDensity_square_bound hd ha
  let D := upperDensity d a
  let f : ℕ → ReproductionField → ℝ := fun n ω => (D n ω).toReal
  have hD (n : ℕ) : Measurable (D n) := measurable_upperDensity hd ha n
  have hf (n : ℕ) : Measurable (f n) := (hD n).ennreal_toReal
  have hnorm (n : ℕ) (ω : ReproductionField) : ‖f n ω‖ₑ = D n ω := by
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (show D n ω ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable) fun ε hε => ?_
  by_cases hεtop : ε = ⊤
  · exact ⟨0, fun _ => hεtop ▸ le_top⟩
  have hε' : ε.toNNReal ≠ 0 := by
    intro hzero
    have h := ENNReal.coe_toNNReal hεtop
    rw [hzero, ENNReal.coe_zero] at h
    exact hε.ne' h.symm
  let C : ℝ≥0 := 1 + B / ε.toNNReal
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_add_right le_rfl)
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCtop : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hBε : B ≤ C * ε.toNNReal := by
    unfold C
    rw [add_mul, div_mul_cancel₀ _ hε']
    exact le_add_left le_rfl
  refine ⟨C, fun n => ?_⟩
  let S : Set ReproductionField := {ω | C ≤ ‖f n ω‖₊}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hf n).nnnorm
  rw [eLpNorm_one_eq_lintegral_enorm ((hf n).indicator hS).aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ ω, (C : ℝ≥0∞)⁻¹ * D n ω ^ 2 ∂μ := by
      apply lintegral_mono
      intro ω
      change ‖S.indicator (f n) ω‖ₑ ≤ (C : ℝ≥0∞)⁻¹ * D n ω ^ 2
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, hnorm]
        have hω' : (C : ℝ≥0∞) ≤ D n ω := by
          rw [← hnorm, enorm_eq_nnnorm]
          exact ENNReal.coe_le_coe.mpr hω
        calc
          D n ω = (C : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * D n ω) :=
            (ENNReal.inv_mul_cancel_left hC0 hCtop).symm
          _ ≤ _ := by rw [pow_two]; gcongr
      · simp [Set.indicator_of_notMem hω]
    _ ≤ (C : ℝ≥0∞)⁻¹ * (C * ε.toNNReal : ℝ≥0) := by
      have hbound : (∫⁻ ω, D n ω ^ 2 ∂μ) ≤ (C * ε.toNNReal : ℝ≥0) :=
        (hB n).trans (ENNReal.coe_le_coe.mpr hBε)
      have hd2 : Measurable (fun ω => D n ω ^ 2) := (hD n).pow_const _
      rw [lintegral_const_mul _ hd2]
      gcongr
    _ = ε := by
      rw [ENNReal.coe_mul, ENNReal.inv_mul_cancel_left hC0 hCtop, ENNReal.coe_toNNReal hεtop]

/-- For a positive barrier, the killed sums converge almost surely to an integrable limit whose
mean is the renewal weight at the barrier. -/
theorem upperTruncated_limit_mean {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ Y : ReproductionField → ℝ, Integrable Y μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => upperTruncated d a n ω) atTop (𝓝 (Y ω))) ∧
      (∫ ω, Y ω ∂μ) = barrierRenewal d a := by
  obtain ⟨Y, hYi, hlim, hYmean⟩ :=
    upperDensity_limit hd ha (upperDensity_uniformIntegrable hd ha)
  refine ⟨fun ω => barrierRenewal d a * Y ω, hYi.const_mul _, ?_,
    by rw [integral_const_mul, hYmean, mul_one]⟩
  have hpos := barrierRenewal_pos hd ha.le
  filter_upwards [hlim] with ω hω
  have ht : Tendsto (fun n => barrierRenewal d a * (upperDensity d a n ω).toReal) atTop
      (𝓝 (barrierRenewal d a * Y ω)) := hω.const_mul (barrierRenewal d a)
  refine ht.congr fun n => ?_
  rw [upperDensity, ENNReal.toReal_ofReal
    (div_nonneg (upperTruncated_nonneg hd a n ω) hpos.le),
    ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']

end BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux
