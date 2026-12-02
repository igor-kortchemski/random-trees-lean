/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialResidual
public import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Independent exponential sums

This module computes exponential moments and finite Laplace transforms of independent
exponential clocks, and proves the nonexplosion criterion for a countable clock family.
-/

@[expose] public section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-- The exponential moment on its finite domain, in nonnegative integral form. -/
theorem lintegral_exp_mul_expMeasure {r c : ℝ} (hr : 0 < r) (hc : c < r) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (c * t)) ∂expMeasure r =
      ENNReal.ofReal (r / (r - c)) := by
  have hd : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  change (∫⁻ t, ENNReal.ofReal (Real.exp (c * t)) ∂volume.withDensity (exponentialPDF r)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume hd (by fun_prop)]
  have he : (exponentialPDF r * fun t => ENNReal.ofReal (Real.exp (c * t))) =
      (Set.Ici (0 : ℝ)).indicator
        (fun t => ENNReal.ofReal (r * Real.exp ((c - r) * t))) := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [Pi.mul_apply, exponentialPDF_of_nonneg ht,
        Set.indicator_of_mem (show t ∈ Set.Ici 0 from ht), ← ENNReal.ofReal_mul
          (mul_nonneg hr.le (Real.exp_pos _).le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge ht), zero_mul,
        Set.indicator_of_notMem (show t ∉ Set.Ici 0 from ht)]
  rw [he, lintegral_indicator measurableSet_Ici]
  have hi : IntegrableOn (fun t : ℝ => r * Real.exp ((c - r) * t)) (Set.Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (sub_neg.mpr hc) 0)).const_mul r
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun t => mul_nonneg hr.le (Real.exp_pos _).le)]
  congr 1
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (sub_neg.mpr hc)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [ne_of_lt (sub_neg.mpr hc), ne_of_gt (sub_pos.mpr hc)]
  ring

/-- Exponential moments are integrable on their finite domain, with the usual value. -/
theorem integral_exp_mul_expMeasure {r c : ℝ} (hr : 0 < r) (hc : c < r) :
    Integrable (fun t : ℝ => Real.exp (c * t)) (expMeasure r) ∧
      (∫ t, Real.exp (c * t) ∂expMeasure r) = r / (r - c) := by
  have hi : Integrable (fun t : ℝ => Real.exp (c * t)) (expMeasure r) := by
    refine ⟨(by fun_prop : Measurable fun t : ℝ => Real.exp (c * t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      lintegral_exp_mul_expMeasure hr hc]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  have he := lintegral_exp_mul_expMeasure hr hc
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at he
  have ht := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (div_nonneg hr.le (sub_pos.mpr hc).le)] using ht

/-- The Laplace integral of a positive-rate exponential law has value `r / (r + 1)`. It is the
`c = -1` specialization of `lintegral_exp_mul_expMeasure`. -/
theorem lintegral_exp_neg_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂expMeasure r =
      ENNReal.ofReal (r / (r + 1)) := by
  simpa using lintegral_exp_mul_expMeasure hr (show (-1 : ℝ) < r by linarith)

/-- The finite Laplace transform of independent exponential clocks factors over `s : Finset ι`.
Only measurability and marginal laws at indices in `s` are needed; independence remains global.
For `s = ∅`, the transform and empty product are both `1`. -/
theorem lintegral_exp_neg_sum_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ι → Ω → ℝ) (q : ι → ℝ) (s : Finset ι)
    (hE : ∀ i ∈ s, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i ∈ s, P.map (E i) = expMeasure (q i))
    (hq : ∀ i ∈ s, 0 < q i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i ∈ s, E i ω))) ∂P =
      ∏ i ∈ s, ENNReal.ofReal (q i / (q i + 1)) := by
  let X : s → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (-E i ω))
  have hXm : ∀ i, Measurable (X i) := fun i => by
    exact (Real.measurable_exp.comp (hE i.1 i.2).neg).ennreal_ofReal
  have hXi : iIndepFun X P := by
    exact (hind.precomp Subtype.val_injective).comp
      (fun _ x => ENNReal.ofReal (Real.exp (-x)))
      (fun _ => (Real.measurable_exp.comp measurable_neg).ennreal_ofReal)
  have hterm (i : s) :
      ∫⁻ ω, X i ω ∂P = ENNReal.ofReal (q i / (q i + 1)) := by
    change (∫⁻ ω, ENNReal.ofReal (Real.exp (-E i ω)) ∂P) = _
    rw [← lintegral_map
      (f := fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) (by fun_prop) (hE i.1 i.2),
      hlaw i.1 i.2, lintegral_exp_neg_expMeasure (hq i.1 i.2)]
  calc
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i ∈ s, E i ω))) ∂P) =
        ∫⁻ ω, ∏ i : s, X i ω ∂P := by
      apply lintegral_congr
      intro ω
      change ENNReal.ofReal (Real.exp (-(∑ i ∈ s, E i ω))) =
        ∏ i : s, ENNReal.ofReal (Real.exp (-E i ω))
      rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
        (f := fun i : s => Real.exp (-E i ω))
        (fun i _ => (Real.exp_pos (-E i ω)).le), ← Real.exp_sum,
        ← Finset.sum_neg_distrib]
      exact congrArg ENNReal.ofReal
          (congrArg Real.exp (Finset.sum_attach s (fun i => -E i ω)).symm)
    _ = ∏ i : s, ∫⁻ ω, X i ω ∂P :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hXi hXm
    _ = ∏ i : s, ENNReal.ofReal (q i / (q i + 1)) :=
      Finset.prod_congr rfl fun i _ => hterm i
    _ = ∏ i ∈ s, ENNReal.ofReal (q i / (q i + 1)) := by
      exact Finset.prod_attach s (fun i => ENNReal.ofReal (q i / (q i + 1)))

/-- The exponential law has the zero junk value at every nonpositive rate. -/
theorem expMeasure_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    expMeasure r = 0 := by
  have hpdf : exponentialPDF r = 0 := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx]
      exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hr (Real.exp_pos _).le)
    · exact exponentialPDF_of_neg (lt_of_not_ge hx)
  change volume.withDensity (exponentialPDF r) = 0
  rw [hpdf]
  simp

/-- A countable family with exponential marginal laws is simultaneously strictly positive almost
everywhere. Only measurability and the marginal map equalities are needed; no independence or
probability-measure instance is assumed. A nonpositive rate forces the zero measure by its marginal
law; otherwise the exponential tail gives strict positivity. -/
theorem ae_forall_pos_of_exponential
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (E : ι → Ω → ℝ) (q : ι → ℝ)
    (hE : ∀ i, Measurable (E i))
    (hlaw : ∀ i, P.map (E i) = expMeasure (q i)) :
    ∀ᵐ ω ∂P, ∀ i, 0 < E i ω := by
  rw [ae_all_iff]
  intro i
  rw [← ae_map_iff (hE i).aemeasurable measurableSet_Ioi, hlaw i]
  by_cases hq : 0 < q i
  · have htail : expMeasure (q i) (Set.Ioi 0) = 1 := by
      simpa using expMeasure_Ioi_of_nonneg hq (le_refl 0)
    let _ := isProbabilityMeasure_expMeasure hq
    exact mem_ae_iff_prob_eq_one measurableSet_Ioi |>.mpr htail
  · rw [expMeasure_eq_zero_of_nonpos (le_of_not_gt hq)]
    simp

/-- Independent positive-rate exponential clocks have almost-surely unbounded partial sums when
the inverses of their rates are not summable. This is the nonexplosion comparison direction, not
an assertion for an arbitrary finite or stopped clock family. -/
theorem ae_tendsto_sum_atTop_of_iIndepFun_exponential
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℕ → Ω → ℝ) (q : ℕ → ℝ)
    (hE : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure (q i))
    (hq : ∀ i, 0 < q i) (hsum : ¬Summable (fun i => (q i)⁻¹)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, E i ω) atTop atTop := by
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 ≤ E i ω := by
    filter_upwards [ae_forall_pos_of_exponential P E q hE hlaw] with ω hω
    exact fun i => (hω i).le
  have hfactor (i : ℕ) : q i / (q i + 1) ≤ Real.exp (-(q i + 1)⁻¹) := by
    have h := Real.add_one_le_exp (-(q i + 1)⁻¹)
    convert h using 1
    field_simp [ne_of_gt (add_pos (hq i) zero_lt_one)] ; ring
  have hnot : ¬Summable (fun i => (q i + 1)⁻¹) := by
    intro hs
    apply hsum
    apply Summable.of_norm_bounded_eventually_nat (hs.mul_left 2)
    have ht : Tendsto (fun i => (q i + 1)⁻¹) atTop (𝓝 0) :=
      hs.tendsto_atTop_zero
    have he := (tendsto_order.1 ht).2 (1 / 2 : ℝ) (by norm_num)
    filter_upwards [he] with i hi
    have hi' : (q i + 1)⁻¹ < (2 : ℝ)⁻¹ := by
      norm_num at hi ⊢
      exact hi
    have hq1 : 1 < q i := by
      have hlt := (inv_lt_inv₀ (add_pos (hq i) zero_lt_one) (by norm_num)).mp hi'
      linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hq i).le)]
    calc
      (q i)⁻¹ = 2 * (2 * q i)⁻¹ := by field_simp [ne_of_gt (hq i)]
      _ ≤ 2 * (q i + 1)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact inv_anti₀ (add_pos (hq i) zero_lt_one) (by linarith)
  have hprod (n : ℕ) :
      (∏ i ∈ Finset.range n, ENNReal.ofReal (q i / (q i + 1))) ≤
        ENNReal.ofReal (Real.exp (-(∑ i ∈ Finset.range n, (q i + 1)⁻¹))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      div_nonneg (hq i).le (add_pos (hq i) zero_lt_one).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun i _ => div_nonneg (hq i).le (add_pos (hq i) zero_lt_one).le)
      (fun i _ => hfactor i)
  have hinv_tendsto : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (q i + 1)⁻¹) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i =>
      (inv_pos.mpr (add_pos (hq i) zero_lt_one)).le).mp hnot
  have hexp_tendsto : Tendsto
      (fun n : ℕ => ENNReal.ofReal
        (Real.exp (-(∑ i ∈ Finset.range n, (q i + 1)⁻¹)))) atTop (𝓝 0) := by
    have he := ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv_tendsto)
    simpa using he
  have hprod_tendsto : Tendsto
      (fun n : ℕ => ∏ i ∈ Finset.range n, ENNReal.ofReal (q i / (q i + 1)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall hprod
  have hSm (n : ℕ) : Measurable (fun ω => ∑ i ∈ Finset.range n, E i ω) := by
    fun_prop
  have hmarkov (B : ℝ) (n : ℕ) :
      P {ω | (∑ i ∈ Finset.range n, E i ω) ≤ B} ≤
        ENNReal.ofReal (Real.exp B) *
          ∏ i ∈ Finset.range n, ENNReal.ofReal (q i / (q i + 1)) := by
    calc
      P {ω | (∑ i ∈ Finset.range n, E i ω) ≤ B} ≤
          ∫⁻ ω, ENNReal.ofReal
            (Real.exp (B - ∑ i ∈ Finset.range n, E i ω)) ∂P := by
        apply meas_le_lintegral₀ (by fun_prop)
        intro ω hω
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr hω)
      _ = ENNReal.ofReal (Real.exp B) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i ∈ Finset.range n, E i ω))) ∂P := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        apply lintegral_congr
        intro ω
        rw [← ENNReal.ofReal_mul (Real.exp_pos B).le]
        congr 1
        rw [← Real.exp_add]
        congr 1
      _ = _ := by rw [lintegral_exp_neg_sum_of_iIndepFun P E q (Finset.range n)
        (fun i _ => hE i) hind (fun i _ => hlaw i) (fun i _ => hq i)]
  have hmeasure_tendsto (B : ℝ) : Tendsto
      (fun n : ℕ => P {ω | (∑ i ∈ Finset.range n, E i ω) ≤ B}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp B) *
        ∏ i ∈ Finset.range n, ENNReal.ofReal (q i / (q i + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hprod_tendsto
        (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall (hmarkov B)
  have hcross_real (B : ℝ) : ∀ᵐ ω ∂P, ∃ n, B < ∑ i ∈ Finset.range n, E i ω := by
    have hzero : P {ω | ∀ n, (∑ i ∈ Finset.range n, E i ω) ≤ B} = 0 := by
      apply le_antisymm _ bot_le
      apply ge_of_tendsto (hmeasure_tendsto B)
      exact Eventually.of_forall fun n => measure_mono fun ω hω => hω n
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ω hω
    change ¬∀ n, (∑ i ∈ Finset.range n, E i ω) ≤ B at hω
    obtain ⟨n, hn⟩ := not_forall.mp hω
    exact ⟨n, lt_of_not_ge hn⟩
  have hcross (B : ℕ) :
      ∀ᵐ ω ∂P, ∃ n, (B : ℝ) ≤ ∑ i ∈ Finset.range n, E i ω := by
    filter_upwards [hcross_real B] with ω hω
    obtain ⟨n, hn⟩ := hω
    exact ⟨n, hn.le⟩
  filter_upwards [ae_all_iff.mpr hcross, hpos] with ω hcrossω hposω
  apply (tendsto_atTop_atTop_iff_of_monotone ?_).mpr
  · intro B
    obtain ⟨N, hN⟩ := exists_nat_ge B
    obtain ⟨n, hn⟩ := hcrossω N
    exact ⟨n, hN.trans hn⟩
  · intro m n hmn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      (fun i _ _ => hposω i)

end BGW.Probability
