/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.OneLargeJump.CauchyMarkedSum
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Narrow consumer for Cauchy tails of marked sums with fixed weights. The standard Pareto law
`paretoMeasure 1 1` serves as the mark law; the checks cover the zero, singleton and pair
configurations (including the exact two-jump identity), a family of three configuration laws
(with a zero measure), measurability along a varying configuration, and the Laplace bridge for
the same three cases.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace BGWTest.CauchyMarkedSumNarrow

open BGW.Probability.OneLargeJump

noncomputable section

/-! ### The standard Pareto law -/

/-- The standard Pareto law on `[1, ∞)`, with tail `t⁻¹` for `t ≥ 1`. -/
private abbrev γP : Measure ℝ := paretoMeasure 1 1

private local instance : IsProbabilityMeasure γP :=
  isProbabilityMeasure_paretoMeasure one_pos one_pos

private lemma measurable_paretoPDF_one : Measurable (paretoPDF 1 1) :=
  ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 1)

private lemma paretoPDF_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    paretoPDF 1 1 x = ENNReal.ofReal (x ^ (-2 : ℝ)) := by
  rw [paretoPDF_of_le hx, Real.one_rpow, one_mul, one_mul]
  norm_num

private lemma gammaP_Iio_one : γP (Iio 1) = 0 := by
  rw [show γP = volume.withDensity (paretoPDF 1 1) from rfl,
    withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

private lemma gammaP_Iio_zero : γP (Iio 0) = 0 :=
  measure_mono_null (Iio_subset_Iio zero_le_one) gammaP_Iio_one

private lemma gammaP_Ioi {u : ℝ} (hu : 1 ≤ u) : γP (Ioi u) = ENNReal.ofReal u⁻¹ := by
  have hu0 : 0 < u := by linarith
  rw [show γP = volume.withDensity (paretoPDF 1 1) from rfl,
    withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun x (hx : u < x) => paretoPDF_one_of_le (hu.trans hx.le)),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hu0)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : u < x) =>
        Real.rpow_nonneg (hu0.le.trans hx.le) _),
    integral_Ioi_rpow_of_lt (by norm_num) hu0]
  norm_num [Real.rpow_neg_one]

private lemma gammaP_real_Ioi {u : ℝ} (hu : 1 ≤ u) : γP.real (Ioi u) = u⁻¹ := by
  rw [measureReal_def, gammaP_Ioi hu, ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith))]

private lemma gammaP_Ioi_one : γP (Ioi 1) = 1 := by
  rw [gammaP_Ioi le_rfl]
  simp

/-- The Pareto tail is exactly `t⁻¹`, so `t * γ (t, ∞) → 1`. -/
private lemma tendsto_gammaP_tail : Tendsto (fun t => t * γP.real (Ioi t)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [gammaP_real_Ioi ht, mul_inv_cancel₀ (by linarith)]

/-! ### Two unit weights: the exact two-jump identity -/

/-- Two coordinates of weight one. -/
private def y₂ : Fin 2 → ℝ := fun _ => 1

private lemma weightedMarkSum_y₂ (g : Fin 2 → ℝ) :
    weightedMarkSum y₂ g = ENNReal.ofReal (g 0) + ENNReal.ofReal (g 1) := by
  simp [weightedMarkSum, y₂, tsum_fintype, Fin.sum_univ_two]

/-- The strict two-mark exceedance set. -/
private def B (t : ℝ) : Set (ℝ × ℝ) :=
  {p | ENNReal.ofReal t < ENNReal.ofReal p.1 + ENNReal.ofReal p.2}

private lemma measurableSet_B (t : ℝ) : MeasurableSet (B t) :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma weightedMarkTail_y₂ (t : ℝ) :
    weightedMarkTail γP y₂ t = (γP.prod γP).real (B t) := by
  have h := (measurePreserving_piFinTwo (fun _ : Fin 2 => γP)).measureReal_preimage
    (measurableSet_B t).nullMeasurableSet
  rw [weightedMarkTail, Measure.infinitePi_eq_pi]
  convert h using 2
  ext g
  simp [weightedMarkSum_y₂, B, MeasurableEquiv.piFinTwo]

private lemma slice_B_of_le {t x : ℝ} (ht : 2 < t) (hx1 : 1 ≤ x) (hxt : x ≤ t - 1) :
    Prod.mk x ⁻¹' B t = Ioi (t - x) := by
  ext z
  simp only [mem_preimage, B, mem_ofPred_eq, mem_Ioi]
  constructor
  · intro h
    by_contra hz
    push Not at hz
    have : ENNReal.ofReal x + ENNReal.ofReal z ≤ ENNReal.ofReal t := by
      calc ENNReal.ofReal x + ENNReal.ofReal z ≤ ENNReal.ofReal x + ENNReal.ofReal (t - x) :=
            add_le_add le_rfl (ENNReal.ofReal_le_ofReal hz)
        _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            ring_nf
    exact absurd h (not_lt.2 this)
  · intro hz
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith

private lemma slice_B_of_lt {t x : ℝ} (ht : 2 < t) (hxt : t - 1 < x) :
    γP (Prod.mk x ⁻¹' B t) = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [← gammaP_Ioi_one]
  refine measure_mono fun z (hz : 1 < z) => ?_
  simp only [mem_preimage, B, mem_ofPred_eq]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  linarith

/-- An antiderivative of `x ↦ 1 / (x ^ 2 (t - x))` on `[1, t - 1]`. -/
private def F (t x : ℝ) : ℝ := (-1 / t) * x⁻¹ + Real.log x / t ^ 2 - Real.log (t - x) / t ^ 2

private lemma hasDerivAt_F {t x : ℝ} (hx : 0 < x) (htx : 0 < t - x) (ht : 0 < t) :
    HasDerivAt (F t) ((x ^ 2)⁻¹ * (t - x)⁻¹) x := by
  have h1 := (hasDerivAt_inv hx.ne').const_mul (-1 / t)
  have h2 := (Real.hasDerivAt_log hx.ne').div_const (t ^ 2)
  have h3 := (((hasDerivAt_id' x).const_sub t).log htx.ne').div_const (t ^ 2)
  have := (h1.add h2).sub h3
  have hx' := hx.ne'
  have htx' := htx.ne'
  have ht' := ht.ne'
  convert this using 1
  · funext y
    simp only [F, Pi.add_apply, Pi.sub_apply]
  · field_simp
    ring

private lemma integral_two_jump {t : ℝ} (ht : 2 < t) :
    ∫ x in (1 : ℝ)..(t - 1), (x ^ 2)⁻¹ * (t - x)⁻¹ =
      -1 / (t * (t - 1)) + 1 / t + 2 * Real.log (t - 1) / t ^ 2 := by
  have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹ * (t - x)⁻¹) (uIcc 1 (t - 1)) := by
    rw [uIcc_of_le (by linarith)]
    refine ContinuousOn.mul ?_ ?_
    · exact (continuousOn_pow 2).inv₀ fun x hx =>
        (pow_pos (show (0 : ℝ) < x by linarith [hx.1]) 2).ne'
    · exact (by fun_prop : Continuous fun x : ℝ => t - x).continuousOn.inv₀ fun x hx =>
        (show (0 : ℝ) < t - x by linarith [hx.2]).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F t) (fun x hx => ?_)
    hcont.intervalIntegrable]
  · simp only [F, Real.log_one, inv_one, sub_sub_cancel]
    field_simp
    ring
  · rw [uIcc_of_le (by linarith)] at hx
    exact hasDerivAt_F (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)

private lemma prod_B {t : ℝ} (ht : 2 < t) :
    (γP.prod γP) (B t) = ENNReal.ofReal (2 / t + 2 * Real.log (t - 1) / t ^ 2) := by
  have hs : Measurable fun x => γP (Prod.mk x ⁻¹' B t) :=
    measurable_measure_prodMk_left (measurableSet_B t)
  rw [Measure.prod_apply (measurableSet_B t)]
  rw [show ∫⁻ x, γP (Prod.mk x ⁻¹' B t) ∂γP =
      ∫⁻ x, (paretoPDF 1 1 * fun x => γP (Prod.mk x ⁻¹' B t)) x from
    lintegral_withDensity_eq_lintegral_mul volume measurable_paretoPDF_one hs]
  rw [← lintegral_add_compl _ measurableSet_Ici, compl_Ici]
  have hzero : ∫⁻ x in Iio 1, (paretoPDF 1 1 * fun x => γP (Prod.mk x ⁻¹' B t)) x = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)
      (fun x (hx : x < 1) => by simp [paretoPDF_of_lt hx]), lintegral_zero]
  rw [hzero, add_zero, ← Icc_union_Ioi_eq_Ici (by linarith : (1 : ℝ) ≤ t - 1),
    lintegral_union measurableSet_Ioi
      (Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx')]
  have hright : ∫⁻ x in Ioi (t - 1), (paretoPDF 1 1 * fun x => γP (Prod.mk x ⁻¹' B t)) x =
      ENNReal.ofReal (t - 1)⁻¹ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := paretoPDF 1 1)
      (fun x (hx : t - 1 < x) => by simp [slice_B_of_lt ht hx]),
      ← withDensity_apply _ measurableSet_Ioi]
    exact gammaP_Ioi (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹ * (t - x)⁻¹) (Icc 1 (t - 1)) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (continuousOn_pow 2).inv₀ fun x hx =>
        (pow_pos (show (0 : ℝ) < x by linarith [hx.1]) 2).ne'
    · exact (by fun_prop : Continuous fun x : ℝ => t - x).continuousOn.inv₀ fun x hx =>
        (show (0 : ℝ) < t - x by linarith [hx.2]).ne'
  have hleft : ∫⁻ x in Icc 1 (t - 1), (paretoPDF 1 1 * fun x => γP (Prod.mk x ⁻¹' B t)) x =
      ENNReal.ofReal (-1 / (t * (t - 1)) + 1 / t + 2 * Real.log (t - 1) / t ^ 2) := by
    rw [setLIntegral_congr_fun measurableSet_Icc
      (g := fun x => ENNReal.ofReal ((x ^ 2)⁻¹ * (t - x)⁻¹)) (fun x hx => ?_)]
    · rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
          have : 0 < x := by linarith [hx.1]
          have : 0 < t - x := by linarith [hx.2]
          positivity),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        integral_two_jump ht]
    · have hx0 : 0 < x := by linarith [hx.1]
      simp only [Pi.mul_apply]
      rw [paretoPDF_one_of_le hx.1, slice_B_of_le ht hx.1 hx.2, gammaP_Ioi (by linarith [hx.2]),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le]
      norm_num
  have ht1 : t - 1 ≠ 0 := (show (0 : ℝ) < t - 1 by linarith).ne'
  have ht0 : t ≠ 0 := (show (0 : ℝ) < t by linarith).ne'
  rw [hleft, hright, ← ENNReal.ofReal_add _ (inv_nonneg.2 (by linarith))]
  · congr 1
    field_simp
    ring
  · have : 0 < Real.log (t - 1) := Real.log_pos (by linarith)
    have h1 : -1 / (t * (t - 1)) + 1 / t = (t - 2) / (t * (t - 1)) := by
      field_simp
      ring
    rw [h1]
    have : 0 ≤ t - 2 := by linarith
    have : 0 < t - 1 := by linarith
    positivity

/-- The exact two-jump formula for two unit weights. -/
private lemma weightedMarkTail_y₂_eq {t : ℝ} (ht : 2 < t) :
    weightedMarkTail γP y₂ t = 2 / t + 2 * Real.log (t - 1) / t ^ 2 := by
  rw [weightedMarkTail_y₂, measureReal_def, prod_B ht, ENNReal.toReal_ofReal]
  have : 0 < Real.log (t - 1) := Real.log_pos (by linarith)
  have : 0 < t := by linarith
  positivity

/-- At threshold `2`, both marks exceed one almost surely, so `P (S > 2) = 1`. -/
example : weightedMarkTail γP y₂ 2 = 1 := by
  rw [weightedMarkTail_y₂]
  refine le_antisymm measureReal_le_one ?_
  have hsub : Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ) ⊆ B 2 := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    simp only [mem_Ioi] at hx hz
    simp only [B, mem_ofPred_eq]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  calc (1 : ℝ) = (γP.prod γP).real (Ioi 1 ×ˢ Ioi 1) := by
        rw [measureReal_def, Measure.prod_prod, gammaP_Ioi_one, one_mul, ENNReal.toReal_one]
    _ ≤ _ := measureReal_mono hsub

/-- For every `t > 2`, `t * P (S > t) - 2 = 2 log (t - 1) / t`, which is strictly positive. -/
example {t : ℝ} (ht : 2 < t) :
    t * weightedMarkTail γP y₂ t - 2 = 2 * Real.log (t - 1) / t ∧
      0 < 2 * Real.log (t - 1) / t := by
  have ht0 : 0 < t := by linarith
  refine ⟨?_, by have := Real.log_pos (by linarith : 1 < t - 1); positivity⟩
  rw [weightedMarkTail_y₂_eq ht]
  field_simp
  ring

/-! ### Configurations on two coordinates and the one-law limits -/

/-- One coordinate of weight one, the other of weight zero. -/
private def y₁ : Fin 2 → ℝ := ![1, 0]

private lemma unitWeights_y₁ : UnitWeights y₁ :=
  ⟨Set.toFinite _, fun i hi => by fin_cases i <;> simp_all [y₁]⟩

private lemma unitWeights_y₂ : UnitWeights y₂ := ⟨Set.toFinite _, fun _ _ => le_rfl⟩

private lemma unitWeights_zero : UnitWeights (0 : Fin 2 → ℝ) :=
  ⟨Set.toFinite _, fun _ hi => absurd rfl hi⟩

private lemma tsum_y₁ : ∑' i, y₁ i = 1 := by
  simp [y₁, tsum_fintype, Fin.sum_univ_two]

private lemma tsum_y₂ : ∑' i, y₂ i = 2 := by
  simp [y₂, tsum_fintype]

/-- The public one-law theorem applied to a Dirac configuration law. -/
private lemma tendsto_of_dirac {y : Fin 2 → ℝ} (hy : UnitWeights y) :
    Tendsto (fun t => t * weightedMarkTail γP y t) atTop (𝓝 (∑' i, y i)) := by
  have hlog : Tendsto (fun t => t * (Measure.dirac y).real
      {z : Fin 2 → ℝ | t < (∑' i, z i) * (1 + Real.log (1 + ∑' i, z i))}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i)))]
      with t ht
    rw [measureReal_def, Measure.dirac_apply, indicator_of_notMem (show y ∉ {z : Fin 2 → ℝ |
      t < (∑' i, z i) * (1 + Real.log (1 + ∑' i, z i))} from not_lt.2 ht.le)]
    simp
  have h := tendsto_mul_integral_weightedMarkTail γP gammaP_Iio_zero tendsto_gammaP_tail
    (ν := Measure.dirac y) (by rw [ae_dirac_eq]; exact hy) (integrable_dirac (by simp)) hlog
  simpa only [integral_dirac, one_mul] using h

/-- One unit weight: the marked tail is the Pareto tail. -/
private lemma weightedMarkTail_y₁ {t : ℝ} (ht : 0 ≤ t) :
    weightedMarkTail γP y₁ t = γP.real (Ioi t) := by
  have h := (measurePreserving_eval_infinitePi (fun _ : Fin 2 => γP) 0).measureReal_preimage
    (measurableSet_Ioi (a := t)).nullMeasurableSet
  rw [← h, weightedMarkTail]
  congr 1
  ext g
  simp [weightedMarkSum, y₁, tsum_fintype, Fin.sum_univ_two,
    ENNReal.ofReal_lt_ofReal_iff']
  intro h'
  exact ht.trans_lt h'

/-- One unit weight: for `t ≥ 1`, the marked tail is `t⁻¹` and its product with `t` is `1`;
the public one-law theorem gives the limit `1`. -/
example {t : ℝ} (ht : 1 ≤ t) :
    weightedMarkTail γP y₁ t = t⁻¹ ∧ t * weightedMarkTail γP y₁ t = 1 := by
  rw [weightedMarkTail_y₁ (by linarith), gammaP_real_Ioi ht]
  exact ⟨rfl, mul_inv_cancel₀ (by linarith)⟩

example : Tendsto (fun t => t * weightedMarkTail γP y₁ t) atTop (𝓝 1) := by
  simpa only [tsum_y₁] using tendsto_of_dirac unitWeights_y₁

/-- Two unit weights: the weighted sum is the sum of the two converted marks, and the public
one-law limit is `2`. -/
example (g : Fin 2 → ℝ) :
    weightedMarkSum y₂ g = ENNReal.ofReal (g 0) + ENNReal.ofReal (g 1) :=
  weightedMarkSum_y₂ g

example : Tendsto (fun t => t * weightedMarkTail γP y₂ t) atTop (𝓝 2) := by
  simpa only [tsum_y₂] using tendsto_of_dirac unitWeights_y₂

/-! ### The zero configuration -/

example {ι : Type*} [Countable ι] (g : ι → ℝ) : weightedMarkSum (0 : ι → ℝ) g = 0 := by
  simp [weightedMarkSum]

example {ι : Type*} [Countable ι] (s : ℝ) : weightedMarkTail γP (0 : ι → ℝ) s = 0 := by
  simp [weightedMarkTail, weightedMarkSum]

/-- The one-law limit for the zero configuration has zero right-hand side. -/
example : Tendsto (fun t => t * weightedMarkTail γP (0 : Fin 2 → ℝ) t) atTop (𝓝 0) := by
  simpa using tendsto_of_dirac unitWeights_zero

/-- The uniform-family bound for the zero configuration has zero centring term. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, |t * weightedMarkTail γP (0 : Fin 2 → ℝ) t - 1 * 0| ≤ ε := by
  have h := eventually_abs_mul_integral_weightedMarkTail_sub_le γP gammaP_Iio_zero
    tendsto_gammaP_tail (fun _ : Unit => Measure.dirac (0 : Fin 2 → ℝ))
    (fun _ => by rw [ae_dirac_eq]; exact unitWeights_zero)
    (fun δ _ => ⟨1, fun _ => by
      rw [setLIntegral_measure_zero]
      · exact zero_le
      · rw [Measure.dirac_apply, indicator_of_notMem (by simp)]⟩) hε
  filter_upwards [h] with t ht
  simpa [integral_dirac] using ht ()

/-- For the Dirac zero configuration, the absolute error in (E) is zero at every `t`. -/
example (t : ℝ) :
    |t * ∫ y, weightedMarkTail γP y t ∂(Measure.dirac (0 : Fin 2 → ℝ)) -
        1 * ∫ y, ∑' i, y i ∂(Measure.dirac (0 : Fin 2 → ℝ))| = 0 := by
  rw [integral_dirac, integral_dirac]
  have hzero : weightedMarkTail γP (0 : Fin 2 → ℝ) t = 0 := by
    simp [weightedMarkTail, weightedMarkSum]
  rw [hzero]
  simp

/-! ### A family of three configuration laws, with a zero measure -/

/-- The singleton law, twice the pair law, and the zero measure. -/
private def νfam (j : Fin 3) : Measure (Fin 2 → ℝ) :=
  if j = 0 then Measure.dirac y₁ else if j = 1 then (2 : ℝ≥0∞) • Measure.dirac y₂ else 0

private lemma νfam_zero : νfam 0 = Measure.dirac y₁ := by simp [νfam]

private lemma νfam_one : νfam 1 = (2 : ℝ≥0∞) • Measure.dirac y₂ := by simp [νfam]

private lemma νfam_two : νfam 2 = 0 := by simp [νfam]

private local instance (j : Fin 3) : IsFiniteMeasure (νfam j) := by
  fin_cases j
  · show IsFiniteMeasure (νfam 0)
    rw [νfam_zero]
    infer_instance
  · show IsFiniteMeasure (νfam 1)
    rw [νfam_one]
    constructor
    simp
  · show IsFiniteMeasure (νfam 2)
    rw [νfam_two]
    infer_instance

/-- For every `ε > 0`, the public uniform-family bound applies at once to the three laws with
the common cutoff `K = 2`; the eventual absolute errors are at most `ε`, `2 ε` and `0`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, |t * weightedMarkTail γP y₁ t - 1| ≤ ε ∧
      |t * (2 * weightedMarkTail γP y₂ t) - 2 * 2| ≤ 2 * ε ∧
      |t * ∫ y, weightedMarkTail γP y t ∂(0 : Measure (Fin 2 → ℝ)) -
          1 * ∫ y, ∑' i, y i ∂(0 : Measure (Fin 2 → ℝ))| ≤ 0 := by
  have hadm : ∀ j, ∀ᵐ y ∂νfam j, UnitWeights y := by
    intro j
    fin_cases j
    · show ∀ᵐ y ∂νfam 0, UnitWeights y
      rw [νfam_zero, ae_dirac_eq]
      exact unitWeights_y₁
    · show ∀ᵐ y ∂νfam 1, UnitWeights y
      rw [νfam_one]
      refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]
      exact unitWeights_y₂
    · show ∀ᵐ y ∂νfam 2, UnitWeights y
      rw [νfam_two]
      simp
  have hui : ∀ δ > 0, ∃ K, ∀ j, ∫⁻ y in {y | K < ∑' i, y i},
      ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂νfam j ≤
        ENNReal.ofReal δ * νfam j univ := by
    intro δ _
    refine ⟨2, fun j => ?_⟩
    rw [setLIntegral_measure_zero]
    · exact zero_le
    · fin_cases j
      · show νfam 0 {y | 2 < ∑' i, y i} = 0
        rw [νfam_zero, Measure.dirac_apply, indicator_of_notMem]
        rw [mem_ofPred_eq, tsum_y₁]
        norm_num
      · show νfam 1 {y | 2 < ∑' i, y i} = 0
        rw [νfam_one, Measure.smul_apply, Measure.dirac_apply, indicator_of_notMem]
        · simp
        · rw [mem_ofPred_eq, tsum_y₂]
          norm_num
      · show νfam 2 {y | 2 < ∑' i, y i} = 0
        rw [νfam_two]
        rfl
  have h := eventually_abs_mul_integral_weightedMarkTail_sub_le γP gammaP_Iio_zero
    tendsto_gammaP_tail νfam hadm hui hε
  filter_upwards [h] with t ht
  refine ⟨?_, ?_, ?_⟩
  · have := ht 0
    rw [νfam_zero, integral_dirac, integral_dirac, tsum_y₁, measure_univ, ENNReal.toReal_one,
      mul_one, mul_one] at this
    exact this
  · have := ht 1
    have e1 : ∫ y, weightedMarkTail γP y t ∂νfam 1 = 2 * weightedMarkTail γP y₂ t := by
      rw [νfam_one, integral_smul_measure, integral_dirac]
      norm_num
    have e2 : ∫ y, ∑' i, y i ∂νfam 1 = 2 * 2 := by
      rw [νfam_one, integral_smul_measure, integral_dirac, tsum_y₂]
      norm_num
    have e3 : (νfam 1 univ).toReal = 2 := by
      rw [νfam_one, Measure.smul_apply, measure_univ]
      norm_num
    rw [e1, e2, e3, one_mul, mul_comm ε] at this
    exact this
  · have := ht 2
    rw [νfam_two, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, mul_zero] at this
    exact this

/-! ### Measurability in the configuration -/

example (s : ℝ) : Measurable (fun _ : ℝ => weightedMarkTail γP (0 : Fin 2 → ℝ) s) :=
  (measurable_weightedMarkTail γP s).comp measurable_const

example (s : ℝ) : Measurable (fun _ : ℝ => weightedMarkTail γP y₁ s) :=
  (measurable_weightedMarkTail γP s).comp measurable_const

example (s : ℝ) : Measurable (fun _ : ℝ => weightedMarkTail γP y₂ s) :=
  (measurable_weightedMarkTail γP s).comp measurable_const

/-- A varying configuration `x ↦ (x, 1)`. -/
example (s : ℝ) : Measurable (fun x : ℝ => weightedMarkTail γP (![x, 1] : Fin 2 → ℝ) s) :=
  (measurable_weightedMarkTail γP s).comp (measurable_pi_iff.2 fun i => by
    fin_cases i
    · exact measurable_id
    · exact measurable_const)

/-! ### The Laplace bridge for the zero, singleton and pair configurations -/

private lemma ae_nonneg_gammaP : ∀ᵐ x ∂γP, 0 ≤ x := by
  refine ae_iff.2 ?_
  have : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    simp [not_le]
  rw [this]
  exact gammaP_Iio_zero

/-- The Laplace transform of a positive-part Pareto mark. -/
private lemma lintegral_exp_max {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(r * max x 0))) ∂γP =
      ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) := by
  have hbound : ∀ᵐ x ∂γP, ‖Real.exp (-(r * 1 * x))‖ ≤ 1 := by
    filter_upwards [ae_nonneg_gammaP] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (by fun_prop) 1 hbound)
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nonneg_gammaP] with x hx
  rw [max_eq_left hx, mul_one]

private lemma ofReal_laplace_le_one {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) ≤ 1 := by
  rw [← lintegral_exp_max hr]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-(r * max x 0))) ∂γP ≤ ∫⁻ _, 1 ∂γP :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.2
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr (le_max_right _ _))))
    _ = 1 := by simp

private lemma laplace_zero_weight (r : ℝ) :
    ENNReal.ofReal (∫ x, Real.exp (-(r * 0 * x)) ∂γP) = 1 := by
  simp

/-- On two coordinates, the infimum of finite products of factors at most one is the full
product. -/
private lemma iInf_prod_fin_two (φ : Fin 2 → ℝ≥0∞) (h1 : ∀ i, φ i ≤ 1) :
    ⨅ F : Finset (Fin 2), ∏ i ∈ F, φ i = φ 0 * φ 1 := by
  classical
  refine le_antisymm ((iInf_le _ Finset.univ).trans_eq (Fin.prod_univ_two φ))
    (le_iInf fun F => ?_)
  rw [← Fin.prod_univ_two, ← Finset.prod_sdiff (Finset.subset_univ F)]
  exact mul_le_of_le_one_left' (Finset.prod_le_one fun i _ => h1 i)

/-- The zero configuration with `S = 0`. -/
example (s : ℝ) :
    γP {_ω : ℝ | ENNReal.ofReal s < (0 : ℝ≥0∞)} =
      ∫⁻ _, ENNReal.ofReal (weightedMarkTail γP (0 : Fin 2 → ℝ) s) ∂γP := by
  refine measure_lt_eq_lintegral_weightedMarkTail_of_laplace (P := γP) (S := fun _ => 0)
    (Y := fun _ => 0) γP
    gammaP_Iio_zero measurable_const (ae_of_all _ fun _ => ENNReal.zero_ne_top)
    measurable_const (ae_of_all _ fun _ => unitWeights_zero) (fun r _ => ?_) s
  simp

/-- One unit weight with `Ω = ℝ`, `P = γ` and `S = ofReal`. -/
example (s : ℝ) :
    γP {ω | ENNReal.ofReal s < ENNReal.ofReal ω} =
      ∫⁻ _, ENNReal.ofReal (weightedMarkTail γP y₁ s) ∂γP := by
  refine measure_lt_eq_lintegral_weightedMarkTail_of_laplace (P := γP)
    (S := fun ω => ENNReal.ofReal ω) (Y := fun _ => y₁) γP gammaP_Iio_zero ENNReal.measurable_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top) measurable_const
    (ae_of_all _ fun _ => unitWeights_y₁) (fun r hr => ?_) s
  -- the coordinate sum `S = ofReal Γ₀` and its Laplace transform
  have hS : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(r * (ENNReal.ofReal ω).toReal))) ∂γP =
      ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) := by
    simp only [ENNReal.toReal_ofReal']
    exact lintegral_exp_max hr.le
  -- the finite-product side
  have hprod : ⨅ F : Finset (Fin 2), ∏ i ∈ F,
      ENNReal.ofReal (∫ g, Real.exp (-(r * y₁ i * g)) ∂γP) =
        ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) := by
    rw [iInf_prod_fin_two]
    · simp only [y₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [laplace_zero_weight, mul_one]
    · intro i
      fin_cases i
      · simpa [y₁] using ofReal_laplace_le_one hr.le
      · simp [y₁]
  rw [hS, lintegral_const, hprod, measure_univ]
  exact (mul_one _).symm

/-- Two unit weights with `Ω = ℝ × ℝ`, `P = γ ⊗ γ` and `S = ofReal g₀ + ofReal g₁`. -/
example (s : ℝ) :
    (γP.prod γP) {p : ℝ × ℝ | ENNReal.ofReal s < ENNReal.ofReal p.1 + ENNReal.ofReal p.2} =
      ∫⁻ _, ENNReal.ofReal (weightedMarkTail γP y₂ s) ∂(γP.prod γP) := by
  refine measure_lt_eq_lintegral_weightedMarkTail_of_laplace (P := γP.prod γP)
    (S := fun p => ENNReal.ofReal p.1 + ENNReal.ofReal p.2) (Y := fun _ => y₂) γP
    gammaP_Iio_zero (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    measurable_const (ae_of_all _ fun _ => unitWeights_y₂) (fun r hr => ?_) s
  -- the coordinate sum `S = ofReal Γ₀ + ofReal Γ₁` and its Laplace transform
  have hpt : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (Real.exp (-(r * (ENNReal.ofReal p.1 + ENNReal.ofReal p.2).toReal))) =
        ENNReal.ofReal (Real.exp (-(r * max p.1 0))) *
          ENNReal.ofReal (Real.exp (-(r * max p.2 0))) := by
    intro p
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    ring_nf
  have hS : ∫⁻ p, ENNReal.ofReal
      (Real.exp (-(r * (ENNReal.ofReal p.1 + ENNReal.ofReal p.2).toReal))) ∂(γP.prod γP) =
        ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) *
          ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) := by
    rw [lintegral_congr hpt,
      lintegral_prod_mul (f := fun x => ENNReal.ofReal (Real.exp (-(r * max x 0))))
        (g := fun x => ENNReal.ofReal (Real.exp (-(r * max x 0)))) (by fun_prop) (by fun_prop),
      lintegral_exp_max hr.le]
  -- the finite-product side
  have hprod : ⨅ F : Finset (Fin 2), ∏ i ∈ F,
      ENNReal.ofReal (∫ g, Real.exp (-(r * y₂ i * g)) ∂γP) =
        ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) *
          ENNReal.ofReal (∫ x, Real.exp (-(r * 1 * x)) ∂γP) :=
    iInf_prod_fin_two _ fun _ => ofReal_laplace_le_one hr.le
  rw [hS, lintegral_const, hprod, measure_univ]
  exact (mul_one _).symm

end

end BGWTest.CauchyMarkedSumNarrow
