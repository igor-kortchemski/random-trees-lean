/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.PositiveSpinalChange
import BGW.BranchingRandomWalk.TiltedSpinalChange
import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxRenewal
import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import BGW.BranchingRandomWalk.CriticalBinaryHighBarrierBasic
import BGW.BranchingRandomWalk.ManyToOne
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Subcritical fixtures for positive spinal changes

Ordinary importers discharge both consumer obligations at `ρ₊` for the fixtures
`(d, λ) = (3, 1/10)` and `(2, 1/10)`: the five `IsKilledHarmonic` clauses for the Feller
weight and `TiltedWalkCrossing` from the strong law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology BGW.BranchingRandomWalk

namespace BGWTest.PositiveSpinalChangeFixtures

open BGW BGW.Probability BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux

/-! ## Subcritical deterministic `d`-ary law at `ρ₊` -/

private theorem narrow_mean (d : ℕ) : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

private theorem narrow_one_lt_mean {d : ℕ} (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  rw [narrow_mean, ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)


/-! ### Exponential integrals on half-lines -/

private theorem integrableOn_Ici_exp {r : ℝ} (hr : r < 0) (s : ℝ) :
    IntegrableOn (fun z => Real.exp (r * z)) (Set.Ici s) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi hr s)

private theorem integrableOn_Iio_exp {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun z => Real.exp (r * z)) (Set.Iio s) :=
  (integrableOn_Iic_iff_integrableOn_Iio).mp (integrableOn_exp_mul_Iic hr s)

private theorem integral_Ici_exp {r : ℝ} (hr : r < 0) (s : ℝ) :
    ∫ z in Set.Ici s, Real.exp (r * z) = -Real.exp (r * s) / r := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi hr]

private theorem integral_Iio_exp {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∫ z in Set.Iio s, Real.exp (r * z) = Real.exp (r * s) / r := by
  rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hr]

private theorem integral_Ioi_mul_exp {r : ℝ} (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(r * t)) = 1 / r ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hr
  have hG : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hG, mul_one, Real.rpow_two, one_div_pow] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Real.rpow_one]

private theorem integral_Iic_mul_exp {r : ℝ} (hr : 0 < r) :
    ∫ z in Set.Iic (0 : ℝ), z * Real.exp (r * z) = -(1 / r ^ 2) := by
  have h := integral_comp_neg_Ioi (0 : ℝ) (fun z => z * Real.exp (r * z))
  rw [neg_zero] at h
  rw [← h, ← integral_Ioi_mul_exp hr, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  change -t * Real.exp (r * -t) = -(t * Real.exp (-(r * t)))
  rw [mul_neg, neg_mul]

/-! ### The two-sided exponential law -/

private theorem twoSidedExpDensity_nonneg' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    0 ≤ twoSidedExpDensity a b u := by
  unfold twoSidedExpDensity
  split_ifs <;> positivity

private theorem measurable_twoSidedExpDensity' (a b : ℝ) :
    Measurable (twoSidedExpDensity a b) := by
  unfold twoSidedExpDensity
  exact measurable_const.mul (Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) (by fun_prop))

/-- First moment of the two-sided exponential law: it is integrable with mean
`ab/(a+b) · (1/a² - 1/b²)`. -/
private theorem twoSided_integrable_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun z : ℝ => z)
        (volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u))) ∧
      ∫ z, z ∂volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) =
        a * b / (a + b) * (1 / a ^ 2 - 1 / b ^ 2) := by
  have hD : Measurable (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) :=
    (measurable_twoSidedExpDensity' a b).ennreal_ofReal
  have hlt : ∀ᵐ u ∂(volume : Measure ℝ), ENNReal.ofReal (twoSidedExpDensity a b u) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hdec : (fun u => (ENNReal.ofReal (twoSidedExpDensity a b u)).toReal • u) =
      fun u => a * b / (a + b) *
        (Set.indicator (Set.Ici 0) (fun t => t * Real.exp (-(a * t))) u +
          Set.indicator (Set.Iio 0) (fun t => t * Real.exp (b * t)) u) := by
    funext u
    rw [ENNReal.toReal_ofReal (twoSidedExpDensity_nonneg' ha hb u), smul_eq_mul]
    unfold twoSidedExpDensity
    by_cases hu : 0 ≤ u
    · rw [ite_eq_left hu, Set.indicator_of_mem (show u ∈ Set.Ici (0 : ℝ) from hu),
        Set.indicator_of_notMem (show u ∉ Set.Iio (0 : ℝ) from not_lt.mpr hu)]
      ring
    · rw [ite_eq_right hu, Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from hu),
        Set.indicator_of_mem (show u ∈ Set.Iio (0 : ℝ) from not_le.mp hu)]
      ring
  have hI1 : Integrable (Set.indicator (Set.Ici (0 : ℝ)) (fun t => t * Real.exp (-(a * t)))) := by
    have h : IntegrableOn (fun t : ℝ => t * Real.exp (-(a * t))) (Set.Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [integral_Ioi_mul_exp ha]; positivity)
    exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr h).integrable_indicator measurableSet_Ici
  have hI2 : Integrable (Set.indicator (Set.Iio (0 : ℝ)) (fun t => t * Real.exp (b * t))) := by
    have h : IntegrableOn (fun t : ℝ => t * Real.exp (b * t)) (Set.Iic 0) :=
      Integrable.of_integral_ne_zero (by
        rw [integral_Iic_mul_exp hb]
        exact neg_ne_zero.mpr (by positivity))
    exact ((integrableOn_Iic_iff_integrableOn_Iio).mp h).integrable_indicator measurableSet_Iio
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul' hD hlt, hdec]
    exact (hI1.add hI2).const_mul _
  · rw [integral_withDensity_eq_integral_toReal_smul hD hlt, hdec, integral_const_mul,
      integral_add hI1 hI2, integral_indicator measurableSet_Ici,
      integral_indicator measurableSet_Iio, integral_Ici_eq_integral_Ioi,
      integral_Ioi_mul_exp ha, ← integral_Iic_eq_integral_Iio, integral_Iic_mul_exp hb]
    ring

/-- Strong-law crossing: a walk with integrable steps of positive mean crosses every level. -/
private theorem crossing_of_pos_mean (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℝ => z) ν) (hmean : 0 < ∫ z, z ∂ν) (x L : ℝ) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν), ∃ n : ℕ, L < walkPositions x ξ n := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have he (i : ℕ) : μ.map (fun ω => ω i) = ν := Measure.infinitePi_map_eval _ i
  have hi : Integrable (X 0) μ := by
    rw [← he 0] at hint
    exact hint.comp_aemeasurable (measurable_pi_apply 0).aemeasurable
  have hindep : iIndepFun X μ :=
    iIndepFun_infinitePi (X := fun _ (z : ℝ) => z) (fun _ => measurable_id)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (he i).trans (he 0).symm⟩
  have hm : (∫ ω, X 0 ω ∂μ) = ∫ z, z ∂ν := by
    change (∫ ω, ω 0 ∂μ) = _
    rw [← he 0, integral_map
      (show Measurable (fun ω : ℕ → ℝ => ω 0) from measurable_pi_apply 0).aemeasurable
      (show Measurable (fun z : ℝ => z) from measurable_id').aestronglyMeasurable]
  have hslln := strong_law_ae_real X hi (fun _ _ hne => hindep.indepFun hne) hid
  filter_upwards [hslln] with ω hω
  rw [hm] at hω
  have hm2 : 0 < (∫ z, z ∂ν) / 2 := half_pos hmean
  have hev := hω.eventually (lt_mem_nhds (half_lt_self hmean))
  have hev2 : ∀ᶠ n : ℕ in atTop, (L - x) / ((∫ z, z ∂ν) / 2) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and (hev2.and (eventually_gt_atTop 0))).exists
  refine ⟨n, ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn3
  have h1 : (∫ z, z ∂ν) / 2 * n < ∑ i ∈ Finset.range n, ω i := by
    rw [lt_div_iff₀ hnpos] at hn1
    linarith
  have h2 : L - x < (∫ z, z ∂ν) / 2 * n := by
    rw [div_lt_iff₀ hm2] at hn2
    linarith
  rw [walkPositions_eq]
  unfold BGW.Probability.RealWalk.partialSum
  linarith

/-! ### Feller's weight is killed-harmonic for the two-sided law -/

/-- Feller's weight in decay form, `b/(b-a) - a/(b-a) e^{-(b-a)x}` on `[0, ∞)` and zero below. -/
private def fellerWeight (a b x : ℝ) : ℝ :=
  if 0 ≤ x then b / (b - a) + (-a / (b - a)) * Real.exp (-(b - a) * x) else 0

private theorem measurable_fellerWeight (a b : ℝ) : Measurable (fellerWeight a b) := by
  unfold fellerWeight
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop)
    measurable_const

private theorem fellerWeight_ge_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ fellerWeight a b x := by
  rw [fellerWeight, ite_eq_left hx]
  have hκ : 0 < b - a := sub_pos.mpr hab
  have he : Real.exp (-(b - a) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : b / (b - a) + -a / (b - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hκ.ne']
    ring
  have hc : -a / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
  have h2 := mul_le_mul_of_nonpos_left he hc
  rw [mul_one] at h2
  linarith

private theorem fellerWeight_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    fellerWeight a b x ≤ b / (b - a) := by
  have hκ : 0 < b - a := sub_pos.mpr hab
  unfold fellerWeight
  split_ifs with hx
  · have : -a / (b - a) * Real.exp (-(b - a) * x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le)
        (Real.exp_pos _).le
    linarith
  · exact div_nonneg (by linarith) hκ.le

private def fellerP (a b y z : ℝ) : ℝ :=
  a * b / (a + b) / (b - a) *
    (b * Real.exp (-a * z) - a * Real.exp (-(b - a) * y) * Real.exp (-b * z))

private def fellerQ (a b y z : ℝ) : ℝ :=
  a * b / (a + b) / (b - a) *
    (b * Real.exp (b * z) - a * Real.exp (-(b - a) * y) * Real.exp (a * z))

/-- The killed integrand splits into half-line exponential pieces. -/
private theorem fellerWeight_split {a b : ℝ} {y : ℝ} (hy : 0 ≤ y) (z : ℝ) :
    twoSidedExpDensity a b z * (if 0 ≤ y + z then fellerWeight a b (y + z) else 0) =
      Set.indicator (Set.Ici 0) (fellerP a b y) z + Set.indicator (Set.Iio 0) (fellerQ a b y) z -
        Set.indicator (Set.Iio (-y)) (fellerQ a b y) z := by
  unfold twoSidedExpDensity
  by_cases hz : 0 ≤ z
  · have hyz : 0 ≤ y + z := by linarith
    have hz3 : z ∉ Set.Iio (0 : ℝ) := not_lt.mpr hz
    have hz4 : z ∉ Set.Iio (-y) := by
      simp only [Set.mem_Iio, not_lt]
      linarith
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr hz), Set.indicator_of_notMem hz3,
      Set.indicator_of_notMem hz4, add_zero, sub_zero, ite_eq_left hz, ite_eq_left hyz,
      fellerWeight, ite_eq_left hyz, fellerP]
    have hkey : Real.exp (-(a * z)) * Real.exp (-(b - a) * (y + z)) =
        Real.exp (-(b - a) * y) * Real.exp (-b * z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hneg : Real.exp (-(a * z)) = Real.exp (-a * z) := by rw [neg_mul]
    linear_combination (a * b / (a + b) * b / (b - a)) * hneg -
      (a * b / (a + b) * a / (b - a)) * hkey
  · have hz1 : z ∉ Set.Ici (0 : ℝ) := hz
    have hz3 : z ∈ Set.Iio (0 : ℝ) := not_le.mp hz
    by_cases hyz : 0 ≤ y + z
    · have hz4 : z ∉ Set.Iio (-y) := by
        simp only [Set.mem_Iio, not_lt]
        linarith
      rw [Set.indicator_of_notMem hz1, Set.indicator_of_mem hz3, Set.indicator_of_notMem hz4,
        zero_add, sub_zero, ite_eq_right hz, ite_eq_left hyz, fellerWeight, ite_eq_left hyz,
        fellerQ]
      have hkey : Real.exp (b * z) * Real.exp (-(b - a) * (y + z)) =
          Real.exp (-(b - a) * y) * Real.exp (a * z) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination -(a * b / (a + b) * a / (b - a)) * hkey
    · have hz4 : z ∈ Set.Iio (-y) := by
        simp only [Set.mem_Iio]
        linarith
      rw [Set.indicator_of_notMem hz1, Set.indicator_of_mem hz3, Set.indicator_of_mem hz4,
        ite_eq_right hyz, mul_zero, zero_add, sub_self]

/-- The killed integral of Feller's weight, computed piece by piece. -/
private theorem fellerWeight_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) {y : ℝ}
    (hy : 0 ≤ y) :
    Integrable (fun z => twoSidedExpDensity a b z *
      (if 0 ≤ y + z then fellerWeight a b (y + z) else 0)) ∧
    ∫ z, twoSidedExpDensity a b z * (if 0 ≤ y + z then fellerWeight a b (y + z) else 0) =
      fellerWeight a b y := by
  have hb : 0 < b := ha.trans hab
  have hκ : 0 < b - a := sub_pos.mpr hab
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hab0 : a + b ≠ 0 := (add_pos ha hb).ne'
  have hκ0 : b - a ≠ 0 := hκ.ne'
  have hP1 := integrableOn_Ici_exp (r := -a) (by linarith) 0
  have hP2 := integrableOn_Ici_exp (r := -b) (by linarith) 0
  have hQ1 (s : ℝ) := integrableOn_Iio_exp hb s
  have hQ2 (s : ℝ) := integrableOn_Iio_exp ha s
  have hP : IntegrableOn (fellerP a b y) (Set.Ici 0) :=
    ((hP1.const_mul b).sub (hP2.const_mul (a * Real.exp (-(b - a) * y)))).const_mul _
  have hQ (s : ℝ) : IntegrableOn (fellerQ a b y) (Set.Iio s) :=
    (((hQ1 s).const_mul b).sub ((hQ2 s).const_mul (a * Real.exp (-(b - a) * y)))).const_mul _
  have vP : ∫ z in Set.Ici 0, fellerP a b y z = a * b / (a + b) / (b - a) *
      (b * (-Real.exp (-a * 0) / -a) -
        a * Real.exp (-(b - a) * y) * (-Real.exp (-b * 0) / -b)) := by
    unfold fellerP
    rw [integral_const_mul, integral_sub (hP1.const_mul b)
      (hP2.const_mul (a * Real.exp (-(b - a) * y))), integral_const_mul, integral_const_mul,
      integral_Ici_exp (by linarith), integral_Ici_exp (by linarith)]
  have vQ (s : ℝ) : ∫ z in Set.Iio s, fellerQ a b y z = a * b / (a + b) / (b - a) *
      (b * (Real.exp (b * s) / b) - a * Real.exp (-(b - a) * y) * (Real.exp (a * s) / a)) := by
    unfold fellerQ
    rw [integral_const_mul, integral_sub ((hQ1 s).const_mul b)
      ((hQ2 s).const_mul (a * Real.exp (-(b - a) * y))), integral_const_mul, integral_const_mul,
      integral_Iio_exp hb, integral_Iio_exp ha]
  have i1 := hP.integrable_indicator measurableSet_Ici
  have i2 := (hQ 0).integrable_indicator measurableSet_Iio
  have i3 := (hQ (-y)).integrable_indicator measurableSet_Iio
  have hfun : (fun z => twoSidedExpDensity a b z *
      (if 0 ≤ y + z then fellerWeight a b (y + z) else 0)) =
      fun z => Set.indicator (Set.Ici 0) (fellerP a b y) z +
        Set.indicator (Set.Iio 0) (fellerQ a b y) z -
          Set.indicator (Set.Iio (-y)) (fellerQ a b y) z :=
    funext fun z => fellerWeight_split hy z
  refine ⟨hfun ▸ (i1.add i2).sub i3, ?_⟩
  rw [hfun, integral_sub (f := fun z => Set.indicator (Set.Ici 0) (fellerP a b y) z +
      Set.indicator (Set.Iio 0) (fellerQ a b y) z) (i1.add i2) i3, integral_add i1 i2,
    integral_indicator measurableSet_Ici, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Iio, vP, vQ, vQ]
  have hex : Real.exp (-(b - a) * y) * Real.exp (a * -y) = Real.exp (b * -y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [fellerWeight, ite_eq_left hy, ← hex]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp
  ring

private theorem fellerWeight_killedIntegral {a b : ℝ} (ha : 0 < a) (hab : a < b) {y : ℝ}
    (hy : 0 ≤ y) :
    (∫⁻ z, ENNReal.ofReal (if 0 ≤ y + z then fellerWeight a b (y + z) else 0)
      ∂volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u))) =
      ENNReal.ofReal (fellerWeight a b y) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨hint, hval⟩ := fellerWeight_integral ha hab hy
  have hD : Measurable (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)) :=
    (measurable_twoSidedExpDensity' a b).ennreal_ofReal
  have hg : Measurable (fun z => ENNReal.ofReal
      (if 0 ≤ y + z then fellerWeight a b (y + z) else 0)) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite
      (measurableSet_le measurable_const (measurable_const.add measurable_id))
      ((measurable_fellerWeight a b).comp (measurable_const.add measurable_id)) measurable_const)
  have hgnn (z : ℝ) : 0 ≤ (if 0 ≤ y + z then fellerWeight a b (y + z) else 0) := by
    split_ifs with h
    · exact zero_le_one.trans (fellerWeight_ge_one ha hab h)
    · exact le_rfl
  have hnn (z : ℝ) : 0 ≤ twoSidedExpDensity a b z *
      (if 0 ≤ y + z then fellerWeight a b (y + z) else 0) :=
    mul_nonneg (twoSidedExpDensity_nonneg' ha hb z) (hgnn z)
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hg, ← hval,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (twoSidedExpDensity_nonneg' ha hb z)]

/-- All five clauses for Feller's weight under the two-sided exponential law. -/
private theorem fellerWeight_isKilledHarmonic {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsKilledHarmonic (volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity a b u)))
      (fellerWeight a b) := by
  refine ⟨measurable_fellerWeight a b, fun y hy => ?_, fun y hy => ?_,
    fun y hy => fellerWeight_killedIntegral ha hab hy, fun L => ⟨b / (b - a), ?_⟩⟩
  · rw [fellerWeight, ite_eq_right (not_le.mpr hy)]
  · exact lt_of_lt_of_le one_pos (fellerWeight_ge_one ha hab hy)
  · rintro _ ⟨x, -, rfl⟩
    exact fellerWeight_le ha hab x

/-! ### The subcritical fixtures -/

private theorem narrow_hd3 : 2 ≤ 3 := by norm_num

private theorem narrow_hd2 : 2 ≤ 2 := le_rfl

private theorem narrow_hlam : (0 : ℝ) < 1 / 10 := by norm_num

private theorem narrow_hsub3 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) := by
  have hs : Real.sqrt 6 < 49 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr : sharedShiftCriticalRate ((3 : ℕ) : ℝ≥0∞) = 5 - 2 * Real.sqrt 6 := by
    unfold sharedShiftCriticalRate
    rw [ENNReal.toReal_natCast]
    norm_num
  rw [hr]
  linarith

private theorem narrow_hsub2 : (1 : ℝ) / 10 < sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) := by
  have hs : Real.sqrt 2 < 29 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr : sharedShiftCriticalRate ((2 : ℕ) : ℝ≥0∞) = 3 - 2 * Real.sqrt 2 := by
    unfold sharedShiftCriticalRate
    rw [ENNReal.toReal_natCast]
    norm_num
  rw [hr]
  linarith

/-- Unit intensity at `ρ₊`, from `exponentialIntensity_sharedShiftLaw_rhoPlus`. -/
private theorem subcritical_unit_rhoPlus {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) = 1 := by
  have hle : lam ≤ sharedShiftCriticalRate (offspringMean (Measure.dirac d)) := by
    rw [narrow_mean]
    exact hsub.le
  simpa only [sharedShiftSubcriticalDaryLaw, narrow_mean] using
    exponentialIntensity_sharedShiftLaw_rhoPlus (Measure.dirac d) (narrow_one_lt_mean hd) hlam hle

/-- Unit intensity at `ρ₋`, from the logarithmic intensity and `sharedShiftPsi_rhoMinus`. -/
private theorem subcritical_unit_rhoMinus {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    exponentialIntensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoMinus d lam) = 1 := by
  have hdR : 1 < ((d : ℕ) : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have h1 := sharedShiftRhoMinus_pos hdR hlam hsub
  have h2 := sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR hlam hsub
  have h3 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have ht : -lam < sharedShiftRhoMinus d lam ∧ sharedShiftRhoMinus d lam < 1 := by
    constructor <;> linarith
  have hm0 : 0 < offspringMean (Measure.dirac d) := by
    rw [narrow_mean]
    exact_mod_cast (show 0 < d by omega)
  have hmfin : offspringMean (Measure.dirac d) ≠ ⊤ := by
    rw [narrow_mean]
    exact ENNReal.natCast_ne_top d
  have h := exponentialIntensity_sharedShiftLaw_exp_eq_exp_psi (Measure.dirac d) hlam hm0 hmfin ht
  rw [narrow_mean, sharedShiftPsi_rhoMinus hdR hlam hsub, Real.exp_zero, ENNReal.ofReal_one] at h
  exact h

/-- The `ρ₊`-tilted step law is two-sided exponential with decays `1 - ρ₊ < λ + ρ₊`. -/
private theorem subcritical_step {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < 1 - sharedShiftRhoPlus d lam ∧
      1 - sharedShiftRhoPlus d lam < lam + sharedShiftRhoPlus d lam ∧
      tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (sharedShiftRhoPlus d lam) =
        volume.withDensity (fun u => ENNReal.ofReal (twoSidedExpDensity
          (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) u)) := by
  have hdR : 1 < ((d : ℕ) : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hp1 := sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have hpl := neg_lam_lt_sharedShiftRhoPlus hdR hlam hsub.le
  have hκnn : 0 ≤ 2 * sharedShiftRhoPlus d lam + lam - 1 := by
    have h : 2 * sharedShiftRhoPlus d lam + lam - 1 =
        Real.sqrt (lam ^ 2 - 2 * lam * (2 * ((d : ℕ) : ℝ≥0∞).toReal - 1) + 1) := by
      unfold sharedShiftRhoPlus
      ring
    rw [h]
    exact Real.sqrt_nonneg _
  have hκne : 2 * sharedShiftRhoPlus d lam + lam - 1 ≠ 0 := by
    intro h0
    have h1 := subcriticalDaryRenewalFunction_zero d hd lam hlam hsub
    unfold subcriticalDaryRenewalFunction at h1
    simp only [le_refl, ↓reduceIte] at h1
    rw [h0] at h1
    simp at h1
  refine ⟨by linarith, by
    have := lt_of_le_of_ne hκnn (Ne.symm hκne)
    linarith, ?_⟩
  exact tiltedStepLaw_sharedShiftLaw_eq (Measure.dirac d) hlam ⟨hpl, hp1⟩
    (subcritical_unit_rhoPlus hd hlam hsub)

/-- Obligation 1: all five `IsKilledHarmonic` clauses for N-A's Feller weight under the
`ρ₊`-tilted step law, computed from the two exponential tails. -/
private theorem subcritical_harmonic {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    IsKilledHarmonic
      (tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (sharedShiftRhoPlus d lam))
      (subcriticalDaryRenewalFunction d lam) := by
  obtain ⟨ha, hab, hstep⟩ := subcritical_step hd hlam hsub
  have hw : subcriticalDaryRenewalFunction d lam =
      fellerWeight (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) := by
    funext x
    unfold subcriticalDaryRenewalFunction fellerWeight
    split_ifs with hx
    · simp only
      rw [show lam + sharedShiftRhoPlus d lam - (1 - sharedShiftRhoPlus d lam) =
        2 * sharedShiftRhoPlus d lam + lam - 1 by ring]
      ring
    · rfl
  rw [hstep, hw]
  exact fellerWeight_isKilledHarmonic ha hab

/-- Obligation 2: `TiltedWalkCrossing` for the positive-drift `ρ₊` walk, from the strong law. -/
private theorem subcritical_crossing {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    TiltedWalkCrossing (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) (subcritical_unit_rhoPlus hd hlam hsub) := by
  obtain ⟨ha, hab, hstep⟩ := subcritical_step hd hlam hsub
  have hb : 0 < lam + sharedShiftRhoPlus d lam := ha.trans hab
  unfold TiltedWalkCrossing WalkCrossesAbove
  intro x L _
  let _ : IsProbabilityMeasure (tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _ (subcritical_unit_rhoPlus hd hlam hsub)
  obtain ⟨hint, hmean⟩ := twoSided_integrable_mean ha hb
  rw [← hstep] at hint hmean
  have hpos : 0 < ∫ z, z ∂tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoPlus d lam) := by
    rw [hmean]
    have hsq : (1 - sharedShiftRhoPlus d lam) ^ 2 < (lam + sharedShiftRhoPlus d lam) ^ 2 := by
      nlinarith
    have hlt : 1 / (lam + sharedShiftRhoPlus d lam) ^ 2 < 1 / (1 - sharedShiftRhoPlus d lam) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) hsq
    exact mul_pos (by positivity) (by linarith)
  exact crossing_of_pos_mean _ hint hpos x L

section SubcriticalFixtures

variable {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
include hd hlam hsub

/-- The positive law at `ρ₊`, with crossing discharged before every stopping interface. -/
example {x : ℝ} (hx : 0 ≤ x) :=
  exists_positiveMarkedFieldLaw _ _ (subcritical_unit_rhoPlus hd hlam hsub) _
    (subcritical_harmonic hd hlam hsub) hx

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  ae_positiveMarkedFieldLaw_crossing _ _ (subcritical_unit_rhoPlus hd hlam hsub) _
    (subcritical_harmonic hd hlam hsub) (subcritical_crossing hd hlam hsub) hx hxL

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  positiveMarkedFieldLaw_stopped_withDensity _ _ (subcritical_unit_rhoPlus hd hlam hsub) _
    (subcritical_harmonic hd hlam hsub) (subcritical_crossing hd hlam hsub) hx hxL

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :=
  positiveStopped_manyToOne_univ _ _ (subcritical_unit_rhoPlus hd hlam hsub) _
    (subcritical_harmonic hd hlam hsub) (subcritical_crossing hd hlam hsub) hx hxL F hF

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  positiveMarkedFieldLaw_stoppedOffSpine_independence _ _ (subcritical_unit_rhoPlus hd hlam hsub)
    _ (subcritical_harmonic hd hlam hsub) (subcritical_crossing hd hlam hsub) hx hxL

example {x : ℝ} (hx : 0 ≤ x) :=
  positiveMarkedFieldLaw_walkTransform _ _ (subcritical_unit_rhoPlus hd hlam hsub) _
    (subcritical_harmonic hd hlam hsub) hx

end SubcriticalFixtures

/-- The `(3, 1/10)` fixture: `ρ₊ = 1/2`, harmonicity and crossing. -/
example : IsKilledHarmonic
    (tiltedStepLaw (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3)
      (sharedShiftRhoPlus ((3 : ℕ) : ℝ≥0∞) (1 / 10)))
    (subcriticalDaryRenewalFunction 3 (1 / 10)) :=
  subcritical_harmonic narrow_hd3 narrow_hlam narrow_hsub3

example : TiltedWalkCrossing _ _ (subcritical_unit_rhoPlus narrow_hd3 narrow_hlam narrow_hsub3) :=
  subcritical_crossing narrow_hd3 narrow_hlam narrow_hsub3

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :=
  positiveMarkedFieldLaw_offSpine_independence _ _
    (subcritical_unit_rhoPlus narrow_hd3 narrow_hlam narrow_hsub3) _
    (subcritical_harmonic narrow_hd3 narrow_hlam narrow_hsub3)
    (subcritical_crossing narrow_hd3 narrow_hlam narrow_hsub3) hx hxL

/-- The `(2, 1/10)` fixture. -/
example := subcritical_harmonic narrow_hd2 narrow_hlam narrow_hsub2

example : TiltedWalkCrossing _ _ (subcritical_unit_rhoPlus narrow_hd2 narrow_hlam narrow_hsub2) :=
  subcritical_crossing narrow_hd2 narrow_hlam narrow_hsub2

example {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :=
  positiveMarkedFieldLaw_stopped_spine_selection _ _
    (subcritical_unit_rhoPlus narrow_hd2 narrow_hlam narrow_hsub2) _
    (subcritical_harmonic narrow_hd2 narrow_hlam narrow_hsub2)
    (subcritical_crossing narrow_hd2 narrow_hlam narrow_hsub2) hx hxL u A hA

/-- The renewal bridge at `ρ₊`. -/
example {x : ℝ} (hx : 0 ≤ x) : 0 < subcriticalDaryRenewalFunction 3 (1 / 10) x :=
  subcriticalDaryRenewalFunction_pos 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3 hx

example {x : ℝ} (hx : 0 ≤ x) :=
  stoppedRenewal_sharedShiftSubcriticalDaryLaw_eq 3 narrow_hd3 (1 / 10) narrow_hlam
    narrow_hsub3 hx

/-- At `ρ₋`, only the tilted generation clauses are exercised. -/
example (x : ℝ) (n : ℕ) :=
  tiltedMarkedFieldLaw_generation_withDensity
    (sharedShiftSubcriticalDaryLaw 3 narrow_hd3 (1 / 10) narrow_hlam narrow_hsub3) _
    (subcritical_unit_rhoMinus narrow_hd3 narrow_hlam narrow_hsub3) x n

example (x : ℝ) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :=
  tiltedMarkedFieldLaw_generation_spine_selection
    (sharedShiftSubcriticalDaryLaw 2 narrow_hd2 (1 / 10) narrow_hlam narrow_hsub2) _
    (subcritical_unit_rhoMinus narrow_hd2 narrow_hlam narrow_hsub2) x n u A hA

end BGWTest.PositiveSpinalChangeFixtures
