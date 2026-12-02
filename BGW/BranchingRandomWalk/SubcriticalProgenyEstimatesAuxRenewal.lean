/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.KilledRenewal
import BGW.Probability.ExponentialResidual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The stopped renewal function of a two-sided exponential walk

Implementation helpers for the renewal bridge of the subcritical deterministic d-ary progeny
estimates. At a unit-intensity tilt `ρ`, the tilted step law of the shared-shift reproduction with
a rate-one common clock and rate-`λ` sibling clocks is the two-sided exponential law with density
`a b / (a + b) (exp (-a u) 1_{u ≥ 0} + exp (b u) 1_{u < 0})`, `a = 1 - ρ`, `b = λ + ρ`; the
prefactor is `λ d / (1 + λ)` in the renewal identification for [Kortchemski2013],
`thm:tail2`(ii). For `a < b` (positive drift), the stopped renewal function is
`1 + a (1 - exp (-(b - a) x)) / (b - a)` at every `x ≥ 0` ([Kortchemski2013], Feller's closed
form). The proof writes the stopped occupation sum through the iterates of the step operator
killed on `[0, ∞)`, and identifies the measure `δ₀ + a exp ((b - a) y) 1_{y < 0} dy` as the
Green measure of the killed walk: it satisfies the renewal identity, and the iterated tail
vanishes by an exponential (Chernoff) bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux

open BGW.LocallyFinite

/-! ## The two-sided exponential law -/

/-- The two-sided exponential density with decay `a` on the right and `b` on the left. -/
def twoSidedExpDensity (a b u : ℝ) : ℝ :=
  a * b / (a + b) * (if 0 ≤ u then Real.exp (-(a * u)) else Real.exp (b * u))

private theorem twoSidedExpDensity_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    0 ≤ twoSidedExpDensity a b u := by
  unfold twoSidedExpDensity
  split_ifs <;> positivity

private theorem measurable_twoSidedExpDensity (a b : ℝ) :
    Measurable (twoSidedExpDensity a b) := by
  unfold twoSidedExpDensity
  exact measurable_const.mul (Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop))

private theorem twoSidedExpDensity_of_nonneg (a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    twoSidedExpDensity a b u = a * b / (a + b) * Real.exp (-(a * u)) := by
  simp [twoSidedExpDensity, hu]

private theorem twoSidedExpDensity_of_neg (a b : ℝ) {u : ℝ} (hu : u < 0) :
    twoSidedExpDensity a b u = a * b / (a + b) * Real.exp (b * u) := by
  simp [twoSidedExpDensity, not_le.mpr hu]

-- Adapted from the private `KilledRenewal.exponentialPDF_kernel` (equal rates there).
private theorem exponentialPDF_kernel (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) :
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

-- Adapted from the private `KilledRenewal.map_sub_expMeasure_self` (equal rates there).
private theorem map_sub_expMeasure (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((expMeasure a).prod (expMeasure b)).map (fun p => p.1 - p.2) =
      volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) := by
  have hF : Measurable (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) :=
    (measurable_twoSidedExpDensity a b).ennreal_ofReal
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
      simpa only [mul_comm] using exponentialPDF_kernel a b u ha hb
    _ = ∫⁻ u, g u ∂volume.withDensity
        (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hF hg]
      apply lintegral_congr
      intro u
      exact mul_comm _ _

-- Copied from the private `KilledRenewal.withDensity_map_sub_exp`.
private theorem withDensity_map_sub_exp (μ ν : Measure ℝ) [SFinite ν]
    (t : ℝ) :
    ((μ.prod ν).map (fun p => p.1 - p.2)).withDensity
        (fun u => ENNReal.ofReal (Real.exp (t * u))) =
      (((μ.withDensity (fun e => ENNReal.ofReal (Real.exp (t * e)))).prod
        (ν.withDensity (fun z => ENNReal.ofReal (Real.exp (-(t * z)))))).map
          (fun p => p.1 - p.2)) := by
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun p : ℝ × ℝ => g (p.1 - p.2)) from
        hg.comp (measurable_fst.sub measurable_snd))]
  simp only [Pi.mul_apply]
  rw [lintegral_map (show Measurable
    (fun u => ENNReal.ofReal (Real.exp (t * u)) * g u) from
    (by fun_prop : Measurable (fun u => ENNReal.ofReal (Real.exp (t * u)))).mul hg)
    (by fun_prop)]
  apply lintegral_congr
  intro p
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring_nf

/-- At a unit-intensity tilt `ρ ∈ (-λ, 1)`, the tilted step law of the shared-shift reproduction
with a rate-one common clock and rate-`λ` sibling clocks is the two-sided exponential law with
decays `1 - ρ` and `λ + ρ`. -/
theorem tiltedStepLaw_sharedShiftLaw_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] {lam ρ : ℝ}
    (hlam : 0 < lam) (hρ : -lam < ρ ∧ ρ < 1) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    exponentialIntensity (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) ρ = 1 →
    tiltedStepLaw (sharedShiftLaw μ (expMeasure 1) (expMeasure lam)) ρ =
      volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity (1 - ρ) (lam + ρ) u)) := by
  intro hE
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < lam + ρ := by linarith
  have := isProbabilityMeasure_expMeasure (zero_lt_one : (0 : ℝ) < 1)
  have := isProbabilityMeasure_expMeasure hlam
  have := isProbabilityMeasure_expMeasure h1
  have := isProbabilityMeasure_expMeasure h2
  have hw1 := BGW.Probability.exponential_weighted_law (a := 1) (b := -ρ) zero_lt_one
    (by linarith)
  simp only [neg_mul, neg_neg, ← sub_eq_add_neg] at hw1
  have hw2 := BGW.Probability.exponential_weighted_law (a := lam) (b := ρ) hlam h2
  have hformula := exponentialIntensity_sharedShiftLaw_exp μ hlam hρ
  rw [hE] at hformula
  have hscalar : offspringMean μ * (ENNReal.ofReal (1 / (1 - ρ)) *
      ENNReal.ofReal (lam / (lam + ρ))) = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one h1.le), div_mul_div_comm, one_mul]
    exact hformula.symm
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one _ hE, weightedIntensity,
    intensity_sharedShiftLaw, withDensity_smul_measure, withDensity_map_sub_exp, hw1, hw2,
    Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
    map_sub_expMeasure (1 - ρ) (lam + ρ) h1 h2]
  simp only [smul_smul]
  rw [hscalar, one_smul]

/-! ## Exponential integrals on half-lines -/

private theorem lintegral_Ioi_exp {r : ℝ} (hr : r < 0) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) :
    (∫⁻ x in Ioi s, ENNReal.ofReal (c₀ * Real.exp (r * x))) =
      ENNReal.ofReal (c₀ * (-Real.exp (r * s) / r)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hr s).const_mul _)
    (ae_of_all _ fun x => by positivity), integral_const_mul, integral_exp_mul_Ioi hr]

private theorem lintegral_Iic_exp {r : ℝ} (hr : 0 < r) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) :
    (∫⁻ x in Iic s, ENNReal.ofReal (c₀ * Real.exp (r * x))) =
      ENNReal.ofReal (c₀ * (Real.exp (r * s) / r)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Iic hr s).const_mul _)
    (ae_of_all _ fun x => by positivity), integral_const_mul, integral_exp_mul_Iic hr]

private theorem lintegral_Ici_exp {r : ℝ} (hr : r < 0) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) :
    (∫⁻ x in Ici s, ENNReal.ofReal (c₀ * Real.exp (r * x))) =
      ENNReal.ofReal (c₀ * (-Real.exp (r * s) / r)) := by
  rw [← lintegral_Ioi_exp hr hc₀ s]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

private theorem lintegral_Iio_exp {r : ℝ} (hr : 0 < r) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (s : ℝ) :
    (∫⁻ x in Iio s, ENNReal.ofReal (c₀ * Real.exp (r * x))) =
      ENNReal.ofReal (c₀ * (Real.exp (r * s) / r)) := by
  rw [← lintegral_Iic_exp hr hc₀ s]
  exact setLIntegral_congr Iio_ae_eq_Iic

/-- The exponential moments of the two-sided exponential law. -/
private theorem lintegral_exp_twoSided {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : 0 < a + θ) (h2 : 0 < b - θ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(θ * w))) * ENNReal.ofReal (twoSidedExpDensity a b w)) =
      ENNReal.ofReal (a * b / ((a + θ) * (b - θ))) := by
  have hab : 0 < a + b := by linarith
  have hc : 0 ≤ a * b / (a + b) := by positivity
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ)))]
  have hpos : (∫⁻ w in Ici 0, ENNReal.ofReal (Real.exp (-(θ * w))) *
      ENNReal.ofReal (twoSidedExpDensity a b w)) =
      ENNReal.ofReal (a * b / (a + b) / (a + θ)) := by
    calc (∫⁻ w in Ici 0, ENNReal.ofReal (Real.exp (-(θ * w))) *
          ENNReal.ofReal (twoSidedExpDensity a b w)) =
        ∫⁻ w in Ici 0, ENNReal.ofReal (a * b / (a + b) * Real.exp (-(a + θ) * w)) := by
          refine setLIntegral_congr_fun measurableSet_Ici fun w hw => ?_
          have hw' : (0 : ℝ) ≤ w := hw
          rw [twoSidedExpDensity_of_nonneg a b hw', ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ = ENNReal.ofReal (a * b / (a + b) * (-Real.exp (-(a + θ) * 0) / (-(a + θ)))) :=
          lintegral_Ici_exp (by linarith : -(a + θ) < 0) hc 0
      _ = _ := by
          congr 1
          rw [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
  have hneg : (∫⁻ w in (Ici 0)ᶜ, ENNReal.ofReal (Real.exp (-(θ * w))) *
      ENNReal.ofReal (twoSidedExpDensity a b w)) =
      ENNReal.ofReal (a * b / (a + b) / (b - θ)) := by
    rw [compl_Ici]
    calc (∫⁻ w in Iio 0, ENNReal.ofReal (Real.exp (-(θ * w))) *
          ENNReal.ofReal (twoSidedExpDensity a b w)) =
        ∫⁻ w in Iio 0, ENNReal.ofReal (a * b / (a + b) * Real.exp ((b - θ) * w)) := by
          refine setLIntegral_congr_fun measurableSet_Iio fun w hw => ?_
          have hw' : w < 0 := hw
          rw [twoSidedExpDensity_of_neg a b hw', ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ = ENNReal.ofReal (a * b / (a + b) * (Real.exp ((b - θ) * 0) / (b - θ))) :=
          lintegral_Iio_exp h2 hc 0
      _ = _ := by
          congr 1
          rw [mul_zero, Real.exp_zero, mul_one_div]
  rw [hpos, hneg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-! ## The step operator killed on `[0, ∞)` -/

/-- The step operator killed on `[0, ∞)`: `K h (y) = ∫ 1_{y + u < 0} h (y + u) ν(du)`. -/
private def killedStep (ν : Measure ℝ) (h : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, (Iio 0).indicator h (y + u) ∂ν

/-- The iterates of the killed step operator. -/
private def killedIter (ν : Measure ℝ) : ℕ → (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞
  | 0, h => h
  | n + 1, h => killedStep ν (killedIter ν n h)

private theorem killedIter_succ (ν : Measure ℝ) (n : ℕ) (h : ℝ → ℝ≥0∞) :
    killedIter ν (n + 1) h = killedStep ν (killedIter ν n h) := rfl

private theorem measurable_killedStep (ν : Measure ℝ) [SFinite ν] {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) : Measurable (killedStep ν h) := by
  unfold killedStep
  exact ((hh.indicator measurableSet_Iio).comp
    (measurable_fst.add measurable_snd)).lintegral_prod_right'

private theorem measurable_killedIter (ν : Measure ℝ) [SFinite ν] {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) (n : ℕ) : Measurable (killedIter ν n h) := by
  induction n with
  | zero => exact hh
  | succ n ih => exact measurable_killedStep ν ih

/-- The walk stays strictly negative at the positive times up to `j`. -/
private def negPrefix (y : ℝ) (j : ℕ) : Set (ℕ → ℝ) :=
  {ξ | ∀ k, 1 ≤ k → k ≤ j → walkPositions y ξ k < 0}

private theorem measurableSet_negPrefix (y : ℝ) (j : ℕ) : MeasurableSet (negPrefix y j) := by
  have hm : MeasurableSet (⋂ (k : ℕ), ⋂ (_ : 1 ≤ k), ⋂ (_ : k ≤ j),
      {ξ : ℕ → ℝ | walkPositions y ξ k < 0}) :=
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_walkPositions y k) measurable_const
  convert hm using 1
  ext ξ
  simp [negPrefix]

/-- The stopped occupation functional from a start `y`. -/
private def stoppedOcc (ν : Measure ℝ) (j : ℕ) (h : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, (negPrefix y j).indicator (fun ξ => h (walkPositions y ξ j)) ξ
    ∂Measure.infinitePi fun _ : ℕ => ν

private theorem walkPositions_succ_shift (y : ℝ) (ξ : ℕ → ℝ) (k : ℕ) :
    walkPositions y ξ (k + 1) =
      walkPositions (y + ξ 0) (BGW.Probability.RealWalk.shift 1 ξ) k := by
  simp only [walkPositions]
  rw [add_comm k 1, BGW.Probability.RealWalk.partialSum_add,
    BGW.Probability.RealWalk.blockSum_eq_partialSum_shift]
  have h1 : BGW.Probability.RealWalk.partialSum ξ 1 = ξ 0 := by
    simp [BGW.Probability.RealWalk.partialSum]
  rw [h1]
  ring

private theorem infinitePi_map_head_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ => ν).map
        (fun ξ => (ξ 0, BGW.Probability.RealWalk.shift 1 ξ)) =
      ν.prod (Measure.infinitePi fun _ : ℕ => ν) := by
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hf : Measurable (fun ξ : ℕ → ℝ => ξ 0) := measurable_pi_apply 0
  have hg := BGW.Probability.RealWalk.measurable_shift 1
  have hind : IndepFun (fun ξ : ℕ → ℝ => ξ 0) (BGW.Probability.RealWalk.shift 1)
      (BGW.Probability.RealWalk.iidLaw νp : Measure (ℕ → ℝ)) :=
    (BGW.Probability.RealWalk.indepFun_prefix_shift νp 1).comp
      (measurable_pi_apply (0 : Fin 1)) measurable_id
  have h := hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  rw [BGW.Probability.RealWalk.map_coord νp 0,
    BGW.Probability.RealWalk.iidLaw_map_shift νp 1] at h
  exact h

private theorem stoppedOcc_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℝ → ℝ≥0∞)
    (y : ℝ) : stoppedOcc ν 0 h y = h y := by
  have hset : negPrefix y 0 = univ := by
    ext ξ
    simp only [negPrefix, mem_ofPred_eq, mem_univ, iff_true]
    intro k hk1 hk0
    omega
  simp [stoppedOcc, hset]

private theorem stoppedOcc_succ (ν : Measure ℝ) [IsProbabilityMeasure ν] {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) (j : ℕ) (y : ℝ) :
    stoppedOcc ν (j + 1) h y = killedStep ν (stoppedOcc ν j h) y := by
  obtain ⟨S, hSdef⟩ : ∃ S : Set (ℝ × (ℕ → ℝ)), S = {p | y + p.1 < 0 ∧
      ∀ k, 1 ≤ k → k ≤ j → walkPositions (y + p.1) p.2 k < 0} := ⟨_, rfl⟩
  have hSmem (p : ℝ × (ℕ → ℝ)) : p ∈ S ↔ y + p.1 < 0 ∧
      ∀ k, 1 ≤ k → k ≤ j → walkPositions (y + p.1) p.2 k < 0 := by
    rw [hSdef]
    rfl
  have hS : MeasurableSet S := by
    have hm : MeasurableSet ({p : ℝ × (ℕ → ℝ) | y + p.1 < 0} ∩
        ⋂ (k : ℕ), ⋂ (_ : 1 ≤ k), ⋂ (_ : k ≤ j),
          {p : ℝ × (ℕ → ℝ) | walkPositions (y + p.1) p.2 k < 0}) := by
      refine MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const) ?_
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_lt
          ((measurable_const.add measurable_fst).add
            ((BGW.Probability.RealWalk.measurable_partialSum k).comp measurable_snd))
          measurable_const
    convert hm using 1
    ext p
    rw [hSmem]
    simp
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × (ℕ → ℝ) → ℝ≥0∞,
      Φ = S.indicator (fun p => h (walkPositions (y + p.1) p.2 j)) := ⟨_, rfl⟩
  have hΦ : Measurable Φ := by
    rw [hΦdef]
    exact (hh.comp ((measurable_const.add measurable_fst).add
      ((BGW.Probability.RealWalk.measurable_partialSum j).comp measurable_snd))).indicator hS
  have hpt (ξ : ℕ → ℝ) : (negPrefix y (j + 1)).indicator
      (fun ξ => h (walkPositions y ξ (j + 1))) ξ =
      Φ (ξ 0, BGW.Probability.RealWalk.shift 1 ξ) := by
    have hiff : ξ ∈ negPrefix y (j + 1) ↔ (ξ 0, BGW.Probability.RealWalk.shift 1 ξ) ∈ S := by
      rw [hSmem]
      simp only [negPrefix, mem_ofPred_eq]
      constructor
      · intro hξ
        refine ⟨?_, fun k hk1 hkj => ?_⟩
        · have h1 := hξ 1 le_rfl (by omega)
          rw [walkPositions_succ_shift] at h1
          simpa using h1
        · have h1 := hξ (k + 1) (by omega) (by omega)
          rwa [walkPositions_succ_shift] at h1
      · rintro ⟨h0, hrest⟩ k hk1 hkj
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [walkPositions_succ_shift]
        rcases Nat.eq_zero_or_pos k' with hk' | hk'
        · subst hk'
          simpa using h0
        · exact hrest k' hk' (by omega)
    rw [hΦdef]
    by_cases hξ : ξ ∈ negPrefix y (j + 1)
    · rw [indicator_of_mem hξ, indicator_of_mem (hiff.mp hξ), walkPositions_succ_shift]
    · rw [indicator_of_notMem hξ, indicator_of_notMem (fun h' => hξ (hiff.mpr h'))]
  have hmeas : Measurable (fun ξ : ℕ → ℝ => (ξ 0, BGW.Probability.RealWalk.shift 1 ξ)) :=
    (measurable_pi_apply 0).prodMk (BGW.Probability.RealWalk.measurable_shift 1)
  calc stoppedOcc ν (j + 1) h y =
        ∫⁻ ξ, Φ (ξ 0, BGW.Probability.RealWalk.shift 1 ξ) ∂Measure.infinitePi fun _ : ℕ => ν := by
        unfold stoppedOcc
        exact lintegral_congr hpt
    _ = ∫⁻ p, Φ p ∂ν.prod (Measure.infinitePi fun _ : ℕ => ν) := by
        rw [← infinitePi_map_head_shift ν, lintegral_map hΦ hmeas]
    _ = ∫⁻ u, ∫⁻ ξ', Φ (u, ξ') ∂Measure.infinitePi (fun _ : ℕ => ν) ∂ν :=
        lintegral_prod _ hΦ.aemeasurable
    _ = killedStep ν (stoppedOcc ν j h) y := by
        unfold killedStep
        apply lintegral_congr
        intro u
        by_cases hu : y + u < 0
        · rw [indicator_of_mem (show y + u ∈ Iio 0 from hu)]
          unfold stoppedOcc
          apply lintegral_congr
          intro ξ'
          rw [hΦdef]
          by_cases hξ' : ξ' ∈ negPrefix (y + u) j
          · rw [indicator_of_mem hξ',
              indicator_of_mem (show (u, ξ') ∈ S from (hSmem _).mpr ⟨hu, hξ'⟩)]
          · rw [indicator_of_notMem hξ',
              indicator_of_notMem (fun h' : (u, ξ') ∈ S => hξ' ((hSmem _).mp h').2)]
        · rw [indicator_of_notMem (show y + u ∉ Iio 0 from hu)]
          have h0 : ∀ ξ' : ℕ → ℝ, Φ (u, ξ') = 0 := fun ξ' => by
            rw [hΦdef]
            exact indicator_of_notMem (fun h' : (u, ξ') ∈ S => hu ((hSmem _).mp h').1) _
          simp only [h0, lintegral_zero]

private theorem stoppedOcc_eq_killedIter (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) (j : ℕ) (y : ℝ) :
    stoppedOcc ν j h y = killedIter ν j h y := by
  induction j generalizing y with
  | zero => exact stoppedOcc_zero ν h y
  | succ j ih =>
    rw [stoppedOcc_succ ν hh j y]
    change killedStep ν (stoppedOcc ν j h) y = killedStep ν (killedIter ν j h) y
    congr 1
    funext z
    exact ih z

private theorem stoppedRenewal_eq_tsum_killedIter (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) :
    stoppedRenewal ν x =
      ∑' j, killedIter ν j ((Ici (-x)).indicator (fun _ => (1 : ℝ≥0∞))) 0 := by
  have hh : Measurable ((Ici (-x)).indicator (fun _ : ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ici
  have hsummand (j : ℕ) (ξ : ℕ → ℝ) :
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) then
        Set.indicator (Set.Ici (-x)) (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j) else 0) =
      (negPrefix 0 j).indicator (fun ξ =>
        (Ici (-x)).indicator (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)) ξ := by
    by_cases hτ : (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ)
    · have hmem : ξ ∈ negPrefix 0 j := (lt_firstNonnegative_iff _ j).mp hτ
      simp only [hτ, ↓reduceIte, indicator_of_mem hmem]
    · have hmem : ξ ∉ negPrefix 0 j := fun h' => hτ ((lt_firstNonnegative_iff _ j).mpr h')
      simp only [hτ, ↓reduceIte, indicator_of_notMem hmem]
  have hm (j : ℕ) : Measurable (fun ξ : ℕ → ℝ => (negPrefix 0 j).indicator (fun ξ =>
      (Ici (-x)).indicator (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)) ξ) :=
    (show Measurable (fun ξ : ℕ → ℝ => (Ici (-x)).indicator (fun _ => (1 : ℝ≥0∞))
      (walkPositions 0 ξ j)) from hh.comp (measurable_walkPositions 0 j)).indicator
      (measurableSet_negPrefix 0 j)
  rw [stoppedRenewal]
  simp_rw [hsummand]
  rw [lintegral_tsum fun j => (hm j).aemeasurable]
  congr 1
  funext j
  exact stoppedOcc_eq_killedIter ν hh j 0

/-! ## The Green measure of the killed walk -/

/-- The density `a exp ((b - a) y) 1_{y < 0}` of the Green measure off the origin. -/
private def greenDensity (a b y : ℝ) : ℝ≥0∞ :=
  (Iio 0).indicator (fun y => ENNReal.ofReal (a * Real.exp ((b - a) * y))) y

private theorem measurable_greenDensity (a b : ℝ) : Measurable (greenDensity a b) := by
  unfold greenDensity
  exact (by fun_prop : Measurable fun y : ℝ =>
    ENNReal.ofReal (a * Real.exp ((b - a) * y))).indicator measurableSet_Iio

/-- The kernel identity of the Green density: for `z < 0`,
`f (z) + ∫ g (y) f (z - y) dy = g (z)`. -/
private theorem green_kernel {a b : ℝ} (ha : 0 < a) (hab : a < b) {z : ℝ} (hz : z < 0) :
    ENNReal.ofReal (twoSidedExpDensity a b z) +
      ∫⁻ y, greenDensity a b y * ENNReal.ofReal (twoSidedExpDensity a b (z - y)) =
      ENNReal.ofReal (a * Real.exp ((b - a) * z)) := by
  have hb : 0 < b := by linarith
  have hc : 0 ≤ a * b / (a + b) := by positivity
  have ha' : a ≠ 0 := ha.ne'
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ≥0∞, Φ = fun y => ENNReal.ofReal (a * Real.exp ((b - a) * y)) *
      ENNReal.ofReal (twoSidedExpDensity a b (z - y)) := ⟨_, rfl⟩
  have hfull : (∫⁻ y, Φ y) = ENNReal.ofReal (a * Real.exp ((b - a) * z)) := by
    rw [← lintegral_sub_left_eq_self Φ z]
    have hpt (w : ℝ) : Φ (z - w) = ENNReal.ofReal (a * Real.exp ((b - a) * z)) *
        (ENNReal.ofReal (Real.exp (-((b - a) * w))) *
          ENNReal.ofReal (twoSidedExpDensity a b w)) := by
      simp only [hΦ, sub_sub_cancel]
      have e1 : a * Real.exp ((b - a) * (z - w)) =
          a * Real.exp ((b - a) * z) * Real.exp (-((b - a) * w)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [e1, ENNReal.ofReal_mul (by positivity)]
      ring
    simp_rw [hpt]
    rw [lintegral_const_mul _ (show Measurable (fun w : ℝ =>
        ENNReal.ofReal (Real.exp (-((b - a) * w))) * ENNReal.ofReal (twoSidedExpDensity a b w))
        from (by fun_prop : Measurable fun w : ℝ =>
          ENNReal.ofReal (Real.exp (-((b - a) * w)))).mul
          (measurable_twoSidedExpDensity a b).ennreal_ofReal),
      lintegral_exp_twoSided ha hb (by linarith) (by linarith)]
    have h1 : a * b / ((a + (b - a)) * (b - (b - a))) = 1 := by
      rw [show (a + (b - a)) * (b - (b - a)) = a * b by ring]
      exact div_self (mul_ne_zero ha' hb.ne')
    rw [h1, ENNReal.ofReal_one, mul_one]
  have hsplit := lintegral_add_compl (μ := volume) Φ (measurableSet_Iio (a := (0 : ℝ)))
  rw [hfull] at hsplit
  have hleft : (∫⁻ y in Iio 0, Φ y) =
      ∫⁻ y, greenDensity a b y * ENNReal.ofReal (twoSidedExpDensity a b (z - y)) := by
    rw [← lintegral_indicator measurableSet_Iio]
    apply lintegral_congr
    intro y
    unfold greenDensity
    by_cases hy : y ∈ Iio (0 : ℝ)
    · rw [indicator_of_mem hy, indicator_of_mem hy, hΦ]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  have hright : (∫⁻ y in (Iio 0)ᶜ, Φ y) = ENNReal.ofReal (twoSidedExpDensity a b z) := by
    rw [compl_Iio, twoSidedExpDensity_of_neg a b hz]
    have heq : ∀ y ∈ Ici (0 : ℝ), Φ y =
        ENNReal.ofReal (a * (a * b / (a + b)) * Real.exp (b * z) * Real.exp ((-a) * y)) := by
      intro y hy
      have hy0 : (0 : ℝ) ≤ y := hy
      simp only [hΦ]
      rw [twoSidedExpDensity_of_neg a b (by linarith),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show a * Real.exp ((b - a) * y) * (a * b / (a + b) * Real.exp (b * (z - y))) =
        a * (a * b / (a + b)) * (Real.exp ((b - a) * y) * Real.exp (b * (z - y))) by ring,
        ← Real.exp_add, mul_assoc (a * (a * b / (a + b))), ← Real.exp_add]
      congr 2
      ring
    rw [setLIntegral_congr_fun measurableSet_Ici heq,
      lintegral_Ici_exp (by linarith : -a < 0) (by positivity) 0]
    congr 1
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
    field_simp
  rw [hleft, hright] at hsplit
  rw [add_comm]
  exact hsplit

/-- The Green identity: `K h (0) + ∫ g (K h) = ∫ g h` for the killed step operator of the
two-sided exponential law. -/
private theorem green_identity (ν : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hν : ν = volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)))
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    killedStep ν h 0 + ∫⁻ y, greenDensity a b y * killedStep ν h y =
      ∫⁻ y, greenDensity a b y * h y := by
  have hF : Measurable (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) :=
    (measurable_twoSidedExpDensity a b).ennreal_ofReal
  have hind : Measurable ((Iio (0 : ℝ)).indicator h) := hh.indicator measurableSet_Iio
  have hK (y : ℝ) : killedStep ν h y =
      ∫⁻ z, (Iio 0).indicator h z * ENNReal.ofReal (twoSidedExpDensity a b (z - y)) := by
    unfold killedStep
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hF
      (show Measurable (fun u => (Iio (0 : ℝ)).indicator h (y + u)) from
        hind.comp (measurable_const.add measurable_id))]
    simp only [Pi.mul_apply]
    rw [← lintegral_sub_right_eq_self (fun u =>
      ENNReal.ofReal (twoSidedExpDensity a b u) * (Iio 0).indicator h (y + u)) y]
    apply lintegral_congr
    intro z
    rw [show y + (z - y) = z by ring]
    exact mul_comm _ _
  have hK0 : killedStep ν h 0 =
      ∫⁻ z, (Iio 0).indicator h z * ENNReal.ofReal (twoSidedExpDensity a b z) := by
    rw [hK 0]
    simp only [sub_zero]
  have hswap : (∫⁻ y, greenDensity a b y * killedStep ν h y) =
      ∫⁻ z, (Iio 0).indicator h z * ∫⁻ y, greenDensity a b y *
        ENNReal.ofReal (twoSidedExpDensity a b (z - y)) := by
    simp_rw [hK]
    calc (∫⁻ y, greenDensity a b y * ∫⁻ z, (Iio 0).indicator h z *
          ENNReal.ofReal (twoSidedExpDensity a b (z - y))) =
        ∫⁻ y, ∫⁻ z, greenDensity a b y * ((Iio 0).indicator h z *
          ENNReal.ofReal (twoSidedExpDensity a b (z - y))) := by
          apply lintegral_congr
          intro y
          rw [lintegral_const_mul _ (show Measurable (fun z => (Iio (0 : ℝ)).indicator h z *
            ENNReal.ofReal (twoSidedExpDensity a b (z - y))) from
            hind.mul (hF.comp (measurable_id.sub measurable_const)))]
      _ = ∫⁻ z, ∫⁻ y, greenDensity a b y * ((Iio 0).indicator h z *
          ENNReal.ofReal (twoSidedExpDensity a b (z - y))) := by
          apply lintegral_lintegral_swap
          exact ((measurable_greenDensity a b).comp measurable_fst).mul
            ((hind.comp measurable_snd).mul (hF.comp (measurable_snd.sub measurable_fst)))
            |>.aemeasurable
      _ = _ := by
          apply lintegral_congr
          intro z
          rw [← lintegral_const_mul _ (show Measurable (fun y => greenDensity a b y *
            ENNReal.ofReal (twoSidedExpDensity a b (z - y))) from (measurable_greenDensity a b).mul
            (hF.comp (measurable_const.sub measurable_id)))]
          apply lintegral_congr
          intro y
          ring
  rw [hK0, hswap, ← lintegral_add_left (show Measurable (fun z => (Iio (0 : ℝ)).indicator h z *
    ENNReal.ofReal (twoSidedExpDensity a b z)) from hind.mul hF)]
  apply lintegral_congr
  intro z
  rw [← mul_add]
  by_cases hz : z < 0
  · rw [green_kernel ha hab hz, indicator_of_mem (show z ∈ Iio 0 from hz)]
    unfold greenDensity
    rw [indicator_of_mem (show z ∈ Iio 0 from hz)]
    exact mul_comm _ _
  · rw [indicator_of_notMem (show z ∉ Iio 0 from hz), zero_mul]
    unfold greenDensity
    rw [indicator_of_notMem (show z ∉ Iio 0 from hz), zero_mul]

private theorem green_iterate (ν : Measure ℝ) [SFinite ν] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hν : ν = volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)))
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) (N : ℕ) :
    (∫⁻ y, greenDensity a b y * h y) + h 0 =
      ∑ j ∈ Finset.range N, killedIter ν j h 0 +
        ((∫⁻ y, greenDensity a b y * killedIter ν N h y) + killedIter ν N h 0) := by
  induction N with
  | zero => simp [killedIter]
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, killedIter_succ,
      ← green_identity ν ha hab hν (measurable_killedIter ν hh N)]
    ring

/-- The stopped renewal function of a two-sided exponential walk with positive drift. -/
theorem stoppedRenewal_twoSided (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hν : ν = volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)))
    {x : ℝ} (hx : 0 ≤ x) :
    stoppedRenewal ν x =
      ENNReal.ofReal (1 + a * (1 - Real.exp (-((b - a) * x))) / (b - a)) := by
  have hb : 0 < b := by linarith
  have hκ : 0 < b - a := by linarith
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ → ℝ≥0∞, h = (Ici (-x)).indicator (fun _ => (1 : ℝ≥0∞)) :=
    ⟨_, rfl⟩
  have hh : Measurable h := by
    rw [hhdef]
    exact measurable_const.indicator measurableSet_Ici
  have hh1 : ∀ y, h y ≤ 1 := by
    intro y
    rw [hhdef]
    exact indicator_le_self' (fun _ _ => zero_le) y
  -- Chernoff exponent and constants.
  set θ : ℝ := (b - a) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθκ : θ < b - a := by linarith
  set m : ℝ≥0∞ := ENNReal.ofReal (a * b / ((a + θ) * (b - θ))) with hmdef
  have hm1 : m < 1 := by
    rw [hmdef, ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    rw [div_lt_one (by nlinarith)]
    nlinarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ≥0∞, B = fun y => ENNReal.ofReal (Real.exp (-(θ * y))) :=
    ⟨_, rfl⟩
  have hBm : Measurable B := by
    rw [hBdef]
    fun_prop
  have hFm : Measurable (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) :=
    (measurable_twoSidedExpDensity a b).ennreal_ofReal
  have hKB : ∀ y, (∫⁻ u, B (y + u) ∂ν) = B y * m := by
    intro y
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hFm
      (show Measurable (fun u => B (y + u)) from hBm.comp (measurable_const.add measurable_id))]
    simp only [Pi.mul_apply]
    rw [hmdef, ← lintegral_exp_twoSided ha hb (by linarith) (by linarith),
      ← lintegral_const_mul _ (show Measurable (fun w => ENNReal.ofReal (Real.exp (-(θ * w))) *
        ENNReal.ofReal (twoSidedExpDensity a b w)) by fun_prop)]
    apply lintegral_congr
    intro u
    simp only [hBdef]
    have e1 : Real.exp (-(θ * (y + u))) = Real.exp (-(θ * y)) * Real.exp (-(θ * u)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  have hiter : ∀ N : ℕ, ∀ y, killedIter ν (N + 1) h y ≤ m ^ (N + 1) * B y := by
    intro N
    induction N with
    | zero =>
      intro y
      change (∫⁻ u, (Iio 0).indicator h (y + u) ∂ν) ≤ m ^ (0 + 1) * B y
      calc (∫⁻ u, (Iio 0).indicator h (y + u) ∂ν) ≤ ∫⁻ u, B (y + u) ∂ν := by
            apply lintegral_mono
            intro u
            dsimp only
            by_cases hu : y + u < 0
            · rw [indicator_of_mem (show y + u ∈ Iio 0 from hu)]
              refine (hh1 _).trans ?_
              rw [hBdef]
              exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by nlinarith))
            · rw [indicator_of_notMem (show y + u ∉ Iio 0 from hu)]
              exact zero_le
        _ = m ^ (0 + 1) * B y := by rw [hKB, zero_add, pow_one, mul_comm]
    | succ N ih =>
      intro y
      change (∫⁻ u, (Iio 0).indicator (killedIter ν (N + 1) h) (y + u) ∂ν) ≤
        m ^ (N + 1 + 1) * B y
      calc (∫⁻ u, (Iio 0).indicator (killedIter ν (N + 1) h) (y + u) ∂ν) ≤
            ∫⁻ u, m ^ (N + 1) * B (y + u) ∂ν := by
            apply lintegral_mono
            intro u
            dsimp only
            by_cases hu : y + u < 0
            · rw [indicator_of_mem (show y + u ∈ Iio 0 from hu)]
              exact ih _
            · rw [indicator_of_notMem (show y + u ∉ Iio 0 from hu)]
              exact zero_le
        _ = m ^ (N + 1) * (B y * m) := by
            rw [lintegral_const_mul _ (show Measurable (fun u => B (y + u)) from
              hBm.comp (measurable_const.add measurable_id)), hKB]
        _ = m ^ (N + 1 + 1) * B y := by ring
  -- The tail constant.
  have hT : (∫⁻ y, greenDensity a b y * B y) + B 0 =
      ENNReal.ofReal (a * (Real.exp ((b - a - θ) * 0) / (b - a - θ))) + 1 := by
    have hB0 : B 0 = 1 := by simp [hBdef]
    rw [hB0, ← lintegral_Iio_exp (by linarith : 0 < b - a - θ) ha.le 0,
      ← lintegral_indicator measurableSet_Iio]
    congr 1
    apply lintegral_congr
    intro y
    unfold greenDensity
    by_cases hy : y ∈ Iio (0 : ℝ)
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      simp only [hBdef]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  set T : ℝ≥0∞ := ENNReal.ofReal (a * (Real.exp ((b - a - θ) * 0) / (b - a - θ))) + 1 with hTdef
  have hTfin : T ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have htail : ∀ N : ℕ, (∫⁻ y, greenDensity a b y * killedIter ν (N + 1) h y) +
      killedIter ν (N + 1) h 0 ≤ m ^ (N + 1) * T := by
    intro N
    rw [← hT, mul_add, ← lintegral_const_mul _ (show Measurable (fun y =>
      greenDensity a b y * B y) from (measurable_greenDensity a b).mul hBm)]
    refine add_le_add (lintegral_mono fun y => ?_) (hiter N 0)
    calc greenDensity a b y * killedIter ν (N + 1) h y ≤
          greenDensity a b y * (m ^ (N + 1) * B y) := mul_le_mul_right (hiter N y) _
      _ = m ^ (N + 1) * (greenDensity a b y * B y) := by ring
  -- The value of the Green measure on `h`.
  have hvalue : (∫⁻ y, greenDensity a b y * h y) + h 0 =
      ENNReal.ofReal (1 + a * (1 - Real.exp (-((b - a) * x))) / (b - a)) := by
    have h0 : h 0 = 1 := by
      rw [hhdef, indicator_of_mem (show (0 : ℝ) ∈ Ici (-x) by simp [hx])]
    have hint : (∫⁻ y, greenDensity a b y * h y) =
        ∫⁻ y in Ico (-x) 0, ENNReal.ofReal (a * Real.exp ((b - a) * y)) := by
      rw [← lintegral_indicator measurableSet_Ico]
      apply lintegral_congr
      intro y
      unfold greenDensity
      rw [hhdef]
      by_cases h1 : y < 0
      · by_cases h2 : -x ≤ y
        · rw [indicator_of_mem (show y ∈ Iio 0 from h1), indicator_of_mem (show y ∈ Ici (-x)
            from h2), indicator_of_mem (show y ∈ Ico (-x) 0 from ⟨h2, h1⟩), mul_one]
        · rw [indicator_of_notMem (show y ∉ Ici (-x) from h2), indicator_of_notMem
            (show y ∉ Ico (-x) 0 from fun h' => h2 h'.1), mul_zero]
      · rw [indicator_of_notMem (show y ∉ Iio 0 from h1), indicator_of_notMem
          (show y ∉ Ico (-x) 0 from fun h' => h1 h'.2), zero_mul]
    have hunion : Iio (0 : ℝ) = Ico (-x) 0 ∪ Iio (-x) := by
      ext y
      simp only [mem_Iio, mem_union, mem_Ico]
      constructor
      · intro hy
        by_cases h2 : -x ≤ y
        · exact Or.inl ⟨h2, hy⟩
        · exact Or.inr (lt_of_not_ge h2)
      · rintro (⟨_, hy⟩ | hy)
        · exact hy
        · linarith
    have hdisj : Disjoint (Ico (-x) 0) (Iio (-x)) :=
      Set.disjoint_left.mpr fun y hy hy' => absurd hy.1 (not_le.mpr hy')
    have hsplit := lintegral_union (μ := volume)
      (f := fun y => ENNReal.ofReal (a * Real.exp ((b - a) * y))) measurableSet_Iio hdisj
    rw [← hunion, lintegral_Iio_exp hκ ha.le 0, lintegral_Iio_exp hκ ha.le (-x)] at hsplit
    have hsub := ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsplit.symm
    have hle : Real.exp ((b - a) * -x) ≤ Real.exp ((b - a) * 0) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hPQ : 0 ≤ a * (Real.exp ((b - a) * 0) / (b - a)) -
        a * (Real.exp ((b - a) * -x) / (b - a)) := by
      have h' : a * (Real.exp ((b - a) * -x) / (b - a)) ≤
          a * (Real.exp ((b - a) * 0) / (b - a)) := by gcongr
      linarith
    rw [hint, h0, hsub, ← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hPQ zero_le_one]
    congr 1
    simp only [mul_zero, Real.exp_zero]
    rw [show (b - a) * -x = -((b - a) * x) by ring]
    field_simp
    ring
  -- Conclusion.
  rw [stoppedRenewal_eq_tsum_killedIter ν x, ← hhdef, ← hvalue]
  apply le_antisymm
  · refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [green_iterate ν ha hab hν hh N]
    exact le_self_add
  · have hlim : Tendsto (fun N : ℕ => (∑' j, killedIter ν j h 0) + m ^ (N + 1) * T) atTop
        (𝓝 ((∑' j, killedIter ν j h 0) + 0 * T)) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr hTfin))
      exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hm1).comp (tendsto_add_atTop_nat 1)
    rw [zero_mul, add_zero] at hlim
    refine ge_of_tendsto' hlim fun N => ?_
    rw [green_iterate ν ha hab hν hh (N + 1)]
    exact add_le_add (ENNReal.sum_le_tsum _) (htail N)

end BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux
