/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.CauchyMarkedSumAuxBasic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Marked sums with fixed weights: domination by `W (1 + log (1 + W))`

Implementation helpers for `BGW.Probability.OneLargeJump.CauchyMarkedSum`. A Cauchy-type tail
`γ (u, ∞) ≤ C / u` gives the truncated moments `E [Γ⁺ ∧ c] ≤ 2 C log (1 + c)` and
`E [(Γ⁺ ∧ c) ^ 2] ≤ 2 C c` by the layer-cake formula. Chebyshev's inequality for the capped sum
`∑ y i (Γ⁺ i ∧ t / y i)` then bounds `t * P (S > t)` by a multiple of the total weight `W` when
`W (1 + log (1 + W))` is small compared with `t`, and by a multiple of
`W (1 + log (1 + W))` for every `t > 0`.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.CauchyMarkedSumAux

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

variable {ι : Type*} {γ : Measure ℝ} [IsProbabilityMeasure γ] {C : ℝ}

omit [IsProbabilityMeasure γ] in
/-- For `t > 0`, the truncated positive part exceeds `t` only inside the tail event `(t, ∞)`,
and never once `t ≥ c`. -/
theorem measure_lt_trunc_le (c : ℝ) {t : ℝ} (ht : 0 < t) :
    γ {x | t < min (max x 0) c} ≤ (Ioc 0 c).indicator (fun u => γ (Ioi u)) t := by
  by_cases htc : t ≤ c
  · rw [indicator_of_mem (show t ∈ Ioc 0 c from ⟨ht, htc⟩)]
    refine measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq, lt_min_iff, lt_max_iff] at hx
    rcases hx.1 with h | h
    · exact h
    · exact absurd (ht.trans h) (lt_irrefl 0)
  · have : {x : ℝ | t < min (max x 0) c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (min_le_right _ _).trans (not_le.1 htc).le
    rw [this, measure_empty]
    exact zero_le

/-- The truncated first moment `E [Γ⁺ ∧ c] ≤ 2 C log (1 + c)`. -/
theorem integral_trunc_le (hC1 : 1 ≤ C) (hC : ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ C / u)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, min (max x 0) c ∂γ ≤ 2 * C * Real.log (1 + c) := by
  have hmeas : Measurable (fun x : ℝ => min (max x 0) c) := by fun_prop
  have hnn : 0 ≤ᵐ[γ] (fun x => min (max x 0) c) :=
    ae_of_all _ fun x => le_min (le_max_right _ _) hc
  have hlog0 : 0 ≤ 2 * C * Real.log (1 + c) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt γ hnn hmeas.aemeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hlog0 ?_
  -- the integrand on `(0, c]`
  have hcont : ContinuousOn (fun u : ℝ => 2 * C / (1 + u)) (uIcc 0 c) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun u hu => ?_
    rw [uIcc_of_le hc] at hu
    linarith [hu.1]
  have hII : IntervalIntegrable (fun u : ℝ => 2 * C / (1 + u)) volume 0 c :=
    hcont.intervalIntegrable
  have hFTC : ∫ u in (0 : ℝ)..c, 2 * C / (1 + u) = 2 * C * Real.log (1 + c) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => 2 * C * Real.log (1 + u)) (fun u hu => ?_) hII]
    · simp
    · rw [uIcc_of_le hc] at hu
      have h1 : (1 + u) ≠ 0 := by linarith [hu.1]
      have := (((hasDerivAt_id' u).const_add 1).log h1).const_mul (2 * C)
      convert this using 1
      rw [mul_one_div]
  have hint : ∫⁻ u in Ioc 0 c, ENNReal.ofReal (2 * C / (1 + u)) =
      ENNReal.ofReal (2 * C * Real.log (1 + c)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).1 hII)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        div_nonneg (by linarith) (by linarith [hu.1])),
      ← intervalIntegral.integral_of_le hc, hFTC]
  rw [← hint, ← lintegral_indicator measurableSet_Ioc]
  calc ∫⁻ u in Ioi 0, γ {x | u < min (max x 0) c} ≤
        ∫⁻ u in Ioi 0, (Ioc 0 c).indicator (fun u => ENNReal.ofReal (2 * C / (1 + u))) u := by
        refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
        refine (measure_lt_trunc_le c hu).trans ?_
        by_cases huc : u ∈ Ioc 0 c
        · rw [indicator_of_mem huc, indicator_of_mem huc, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (tail_le_two_mul_div hC1 hC hu)
        · simp [indicator_of_notMem huc]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The truncated second moment `E [(Γ⁺ ∧ c) ^ 2] ≤ 2 C c`. -/
theorem integral_trunc_sq_le (hC : ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ C / u) (hC0 : 0 ≤ C)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, (min (max x 0) c) ^ 2 ∂γ ≤ 2 * C * c := by
  have hmeas : Measurable (fun x : ℝ => min (max x 0) c) := by fun_prop
  have hnn : 0 ≤ᵐ[γ] (fun x => min (max x 0) c) :=
    ae_of_all _ fun x => le_min (le_max_right _ _) hc
  have hsq : ∀ b : ℝ, ∫ u in (0 : ℝ)..b, 2 * u = b ^ 2 := fun b => by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul γ hnn hmeas.aemeasurable
    (g := fun u => 2 * u) (fun u _ => (continuous_const.mul continuous_id).intervalIntegrable _ _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      mul_nonneg zero_le_two (le_of_lt hu))
  simp only [hsq] at hlayer
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    (hmeas.pow_const 2).aestronglyMeasurable, hlayer]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ u in Ioi 0, γ {x | u < min (max x 0) c} * ENNReal.ofReal (2 * u) ≤
        ∫⁻ u in Ioi 0, (Ioc 0 c).indicator (fun _ => ENNReal.ofReal (2 * C)) u := by
        refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 < u := hu
        refine (mul_le_mul_left (measure_lt_trunc_le c hu0) _).trans ?_
        by_cases huc : u ∈ Ioc 0 c
        · rw [indicator_of_mem huc, indicator_of_mem huc, ← ofReal_measureReal,
            ← ENNReal.ofReal_mul measureReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          calc γ.real (Ioi u) * (2 * u) ≤ C / u * (2 * u) :=
                mul_le_mul_of_nonneg_right (hC u hu0) (by linarith)
            _ = 2 * C := by field_simp
        · simp [indicator_of_notMem huc]
    _ ≤ ∫⁻ u, (Ioc 0 c).indicator (fun _ => ENNReal.ofReal (2 * C)) u :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * C * c) := by
        rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
          sub_zero, ← ENNReal.ofReal_mul (by linarith)]

/-- Integrals of functions of one coordinate of the infinite product. -/
theorem integral_comp_coord (i : ι) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ g, f (g i) ∂(Measure.infinitePi fun _ : ι => γ) = ∫ x, f x ∂γ := by
  have h := integral_map (μ := Measure.infinitePi fun _ : ι => γ)
    (measurable_pi_apply i).aemeasurable (f := f) hf.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h
  exact h.symm

/-- Chebyshev's inequality for the capped sum: if its mean is at most `t / 2`, then
`t * P (S > t) ≤ 9 C W`. -/
theorem mul_measureReal_le_of_good (hC1 : 1 ≤ C)
    (hC : ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ C / u) (F : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ F, 1 ≤ y i) {t : ℝ} (ht : 0 < t)
    (hgood : 2 * C * (∑ i ∈ F, y i) * Real.log (1 + t) ≤ t / 2) :
    t * (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} ≤
      9 * C * ∑ i ∈ F, y i := by
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  have hy0 : ∀ i ∈ F, 0 < y i := fun i hi => by linarith [hy i hi]
  set W := ∑ i ∈ F, y i with hWdef
  let Zi : ι → (ι → ℝ) → ℝ := fun i g => y i * min (max (g i) 0) (t / y i)
  let Z : (ι → ℝ) → ℝ := fun g => ∑ i ∈ F, Zi i g
  have hZfun : Z = ∑ i ∈ F, Zi i := (Finset.sum_fn F Zi).symm
  have hZi_meas : ∀ i, Measurable (Zi i) := fun i => by fun_prop
  have hZ_meas : Measurable Z := by fun_prop
  have hZi_bound : ∀ i ∈ F, ∀ g, ‖Zi i g‖ ≤ t := by
    intro i hi g
    have h0 : 0 ≤ min (max (g i) 0) (t / y i) := le_min (le_max_right _ _) (by
      have := hy0 i hi; positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hy0 i hi).le h0)]
    calc y i * min (max (g i) 0) (t / y i) ≤ y i * (t / y i) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hy0 i hi).le
      _ = t := by field_simp [(hy0 i hi).ne']
  have hZi_memLp : ∀ i ∈ F, MemLp (Zi i) 2 μ := fun i hi =>
    MemLp.of_bound (hZi_meas i).aestronglyMeasurable t (ae_of_all _ (hZi_bound i hi))
  have hZ_memLp : MemLp Z 2 μ := by
    rw [hZfun]
    exact memLp_finsetSum' F hZi_memLp
  -- the event inclusion
  have hsub : {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0} ⊆
      (⋃ i ∈ F, {g : ι → ℝ | t < y i * max (g i) 0}) ∪ {g | t < Z g} := by
    intro g hg
    by_cases h : ∃ i ∈ F, t < y i * max (g i) 0
    · obtain ⟨i, hi, h⟩ := h
      exact Or.inl (mem_iUnion₂.2 ⟨i, hi, h⟩)
    · right
      push Not at h
      have hZS : Z g = ∑ i ∈ F, y i * max (g i) 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have : max (g i) 0 ≤ t / y i := by
          rw [le_div_iff₀ (hy0 i hi), mul_comm]
          exact h i hi
        simp only [Zi, min_eq_left this]
      simp only [mem_ofPred_eq] at hg ⊢
      rw [hZS]
      exact hg
  -- the single large jumps
  have hU : μ.real (⋃ i ∈ F, {g : ι → ℝ | t < y i * max (g i) 0}) ≤ C * W / t := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [hWdef, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [measureReal_lt_mul_max γ ht.le (hy0 i hi) i]
    calc γ.real (Ioi (t / y i)) ≤ C / (t / y i) := hC _ (div_pos ht (hy0 i hi))
      _ = C * y i / t := by field_simp
  -- the mean of the capped sum
  have hEZi : ∀ i ∈ F, ∫ g, Zi i g ∂μ = y i * ∫ x, min (max x 0) (t / y i) ∂γ := by
    intro i hi
    simp only [Zi]
    rw [integral_const_mul]
    congr 1
    exact integral_comp_coord i (f := fun x => min (max x 0) (t / y i)) (by fun_prop)
  have hEZ : ∫ g, Z g ∂μ ≤ t / 2 := by
    calc ∫ g, Z g ∂μ = ∑ i ∈ F, ∫ g, Zi i g ∂μ :=
          integral_finsetSum F fun i hi => (hZi_memLp i hi).integrable one_le_two
      _ = ∑ i ∈ F, y i * ∫ x, min (max x 0) (t / y i) ∂γ := Finset.sum_congr rfl hEZi
      _ ≤ ∑ i ∈ F, y i * (2 * C * Real.log (1 + t)) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hy0 i hi).le
          refine (integral_trunc_le hC1 hC (div_pos ht (hy0 i hi)).le).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          refine Real.log_le_log (by have := hy0 i hi; positivity) ?_
          have : t / y i ≤ t := div_le_self ht.le (hy i hi)
          linarith
      _ = 2 * C * W * Real.log (1 + t) := by rw [hWdef, ← Finset.sum_mul]; ring
      _ ≤ t / 2 := hgood
  -- the variance of the capped sum
  have hVar : variance Z μ ≤ 2 * C * t * W := by
    have hpair : Set.Pairwise (F : Set ι) fun i j => Zi i ⟂ᵢ[μ] Zi j := by
      intro i _ j _ hij
      have hX : ∀ i, Measurable (fun x : ℝ => y i * min (max x 0) (t / y i)) := fun i => by
        fun_prop
      exact (iIndepFun_infinitePi (P := fun _ : ι => γ)
        (X := fun i (x : ℝ) => y i * min (max x 0) (t / y i)) hX).indepFun hij
    rw [hZfun, IndepFun.variance_sum hZi_memLp hpair, hWdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    refine (variance_le_expectation_sq (hZi_meas i).aestronglyMeasurable).trans ?_
    have hsq : ∫ g, (Zi i ^ 2) g ∂μ = y i ^ 2 * ∫ x, (min (max x 0) (t / y i)) ^ 2 ∂γ := by
      simp only [Pi.pow_apply, Zi, mul_pow]
      rw [integral_const_mul]
      congr 1
      exact integral_comp_coord i (f := fun x => (min (max x 0) (t / y i)) ^ 2) (by fun_prop)
    rw [hsq]
    calc y i ^ 2 * ∫ x, (min (max x 0) (t / y i)) ^ 2 ∂γ ≤ y i ^ 2 * (2 * C * (t / y i)) :=
          mul_le_mul_of_nonneg_left (integral_trunc_sq_le hC (by linarith)
            (div_pos ht (hy0 i hi)).le) (sq_nonneg _)
      _ = 2 * C * t * y i := by field_simp [(hy0 i hi).ne']
  -- Chebyshev
  have hcheb : μ.real {g | t < Z g} ≤ 8 * C * W / t := by
    have hsub2 : {g | t < Z g} ⊆ {g | t / 2 ≤ |Z g - ∫ g, Z g ∂μ|} := by
      intro g hg
      simp only [mem_ofPred_eq] at hg ⊢
      rw [le_abs]
      left
      linarith
    have h := meas_ge_le_variance_div_sq hZ_memLp (half_pos ht)
    have hv : variance Z μ / (t / 2) ^ 2 ≤ 8 * C * W / t := by
      rw [div_le_div_iff₀ (by positivity) ht]
      nlinarith
    refine (measureReal_mono hsub2).trans ?_
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by
      have : 0 ≤ W := Finset.sum_nonneg fun i hi => (hy0 i hi).le
      have : 0 ≤ C := by linarith
      positivity) (h.trans (ENNReal.ofReal_le_ofReal hv))
  have htot : μ.real {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0} ≤ 9 * C * W / t := by
    calc _ ≤ μ.real ((⋃ i ∈ F, {g : ι → ℝ | t < y i * max (g i) 0}) ∪ {g | t < Z g}) :=
          measureReal_mono hsub
      _ ≤ μ.real (⋃ i ∈ F, {g : ι → ℝ | t < y i * max (g i) 0}) + μ.real {g | t < Z g} :=
          measureReal_union_le _ _
      _ ≤ C * W / t + 8 * C * W / t := add_le_add hU hcheb
      _ = 9 * C * W / t := by ring
  calc t * μ.real {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0} ≤ t * (9 * C * W / t) :=
        mul_le_mul_of_nonneg_left htot ht.le
    _ = 9 * C * W := by field_simp

/-- The elementary bound `log (1 + x) ≤ 2 √x`. -/
theorem log_one_add_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hs := Real.sqrt_nonneg x
  have h1 : Real.sqrt x + 1 ≤ Real.exp (Real.sqrt x) := Real.add_one_le_exp _
  have h2 : (Real.sqrt x + 1) ^ 2 ≤ Real.exp (Real.sqrt x) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : Real.exp (2 * Real.sqrt x) = Real.exp (Real.sqrt x) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [h3]
  nlinarith [Real.sq_sqrt hx]

/-- If `256 C ^ 2 ≤ t / W`, then `2 C W log (1 + t / W) ≤ t / 4`. -/
theorem two_mul_log_le_quarter {W t : ℝ} (hC1 : 1 ≤ C) (hW : 0 < W)
    (hx : 256 * C ^ 2 ≤ t / W) : 2 * C * W * Real.log (1 + t / W) ≤ t / 4 := by
  have hx0 : 0 ≤ t / W := le_trans (by positivity) hx
  have hsq : 16 * C ≤ Real.sqrt (t / W) := by
    rw [Real.le_sqrt (by linarith) hx0]
    nlinarith
  have hlog := log_one_add_le_two_mul_sqrt hx0
  have hs0 := Real.sqrt_nonneg (t / W)
  have hss := Real.sq_sqrt hx0
  have h1 : 2 * C * Real.log (1 + t / W) ≤ t / W / 4 := by
    calc 2 * C * Real.log (1 + t / W) ≤ 2 * C * (2 * Real.sqrt (t / W)) :=
          mul_le_mul_of_nonneg_left hlog (by linarith)
      _ ≤ t / W / 4 := by nlinarith
  calc 2 * C * W * Real.log (1 + t / W) = W * (2 * C * Real.log (1 + t / W)) := by ring
    _ ≤ W * (t / W / 4) := mul_le_mul_of_nonneg_left h1 hW.le
    _ = t / 4 := by field_simp

/-- The splitting `log (1 + t) ≤ log (1 + W) + log (1 + t / W)` for `W > 0`, `t ≥ 0`. -/
theorem log_one_add_le_add {W t : ℝ} (hW : 0 < W) (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ Real.log (1 + W) + Real.log (1 + t / W) := by
  have h1 : 0 < 1 + t / W := by positivity
  rw [← Real.log_mul (by linarith) h1.ne']
  refine Real.log_le_log (by linarith) ?_
  have : (1 + W) * (1 + t / W) = 1 + t / W + W + t := by field_simp; ring
  rw [this]
  have : 0 ≤ t / W := by positivity
  linarith

/-- Domination of the scaled marked-sum tail: globally by a multiple of
`W (1 + log (1 + W))`, and by a multiple of `W` once `W (1 + log (1 + W)) ≤ c t`. -/
theorem exists_domination (γ : Measure ℝ) [IsProbabilityMeasure γ] {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) :
    ∃ C₁ c : ℝ, 0 < C₁ ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ (F : Finset ι) (y : ι → ℝ),
      (∀ i ∈ F, 1 ≤ y i) →
      t * (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} ≤
          C₁ * ((∑ i ∈ F, y i) * (1 + Real.log (1 + ∑ i ∈ F, y i))) ∧
        ((∑ i ∈ F, y i) * (1 + Real.log (1 + ∑ i ∈ F, y i)) ≤ c * t →
          t * (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} ≤
            C₁ * ∑ i ∈ F, y i) := by
  obtain ⟨C, hC1, hC⟩ := exists_tail_le γ htail
  refine ⟨256 * C ^ 2, 1 / (256 * C ^ 2), by positivity, by positivity, ?_⟩
  intro t ht F y hy
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  set W := ∑ i ∈ F, y i with hWdef
  set P := μ.real {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0} with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hP1 : P ≤ 1 := measureReal_le_one
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i hi => by linarith [hy i hi]
  have hlogW : 0 ≤ Real.log (1 + W) := Real.log_nonneg (by linarith)
  have hWH : W ≤ W * (1 + Real.log (1 + W)) := by nlinarith
  have hC2 : 9 * C ≤ 256 * C ^ 2 := by nlinarith
  rcases F.eq_empty_or_nonempty with hF | hF
  · have hempty : {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0} = ∅ := by
      ext g
      simp [hF, ht.le]
    have : P = 0 := by rw [hP, hempty, measureReal_empty]
    rw [this, mul_zero]
    exact ⟨by positivity, fun _ => by positivity⟩
  obtain ⟨i₀, hi₀⟩ := hF
  have hW1 : 1 ≤ W := (hy i₀ hi₀).trans (Finset.single_le_sum
    (fun j hj => by linarith [hy j hj]) hi₀)
  have hWpos : 0 < W := by linarith
  have hsplit := log_one_add_le_add hWpos ht.le
  have hgood := mul_measureReal_le_of_good hC1 hC F y hy ht
  rw [← hWdef] at hgood
  have htP : t * P ≤ t := by nlinarith
  constructor
  · by_cases G : 2 * C * W * Real.log (1 + t) ≤ t / 2
    · calc t * P ≤ 9 * C * W := hgood G
        _ ≤ 256 * C ^ 2 * W := mul_le_mul_of_nonneg_right hC2 hW0
        _ ≤ _ := mul_le_mul_of_nonneg_left hWH (by positivity)
    · push Not at G
      have hG2 : t / 2 < 2 * C * W * Real.log (1 + W) + 2 * C * W * Real.log (1 + t / W) := by
        have : 2 * C * W * Real.log (1 + t) ≤
            2 * C * W * (Real.log (1 + W) + Real.log (1 + t / W)) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
        linarith
      refine htP.trans ?_
      by_cases hx : 256 * C ^ 2 ≤ t / W
      · have h4 := two_mul_log_le_quarter hC1 hWpos hx
        have h5 : 2 * C * W * Real.log (1 + W) ≤ 2 * C * (W * (1 + Real.log (1 + W))) := by
          nlinarith
        nlinarith
      · push Not at hx
        rw [div_lt_iff₀ hWpos] at hx
        nlinarith
  · intro hH
    have hWc : W ≤ 1 / (256 * C ^ 2) * t := hWH.trans hH
    have hx : 256 * C ^ 2 ≤ t / W := by
      rw [le_div_iff₀ hWpos]
      have := mul_le_mul_of_nonneg_left hWc (by positivity : (0 : ℝ) ≤ 256 * C ^ 2)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      linarith
    have h4 := two_mul_log_le_quarter hC1 hWpos hx
    have h5 : 2 * C * W * Real.log (1 + W) ≤ t / 4 := by
      have h6 : 2 * C * W * Real.log (1 + W) ≤ 2 * C * (W * (1 + Real.log (1 + W))) := by
        nlinarith
      have h7 : 2 * C * (W * (1 + Real.log (1 + W))) ≤ 2 * C * (1 / (256 * C ^ 2) * t) :=
        mul_le_mul_of_nonneg_left hH (by linarith)
      have h8 : 2 * C * (1 / (256 * C ^ 2) * t) ≤ t / 4 := by
        rw [show 2 * C * (1 / (256 * C ^ 2) * t) = t / (128 * C) by field_simp; ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hG : 2 * C * W * Real.log (1 + t) ≤ t / 2 := by
      have : 2 * C * W * Real.log (1 + t) ≤
          2 * C * W * (Real.log (1 + W) + Real.log (1 + t / W)) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
      linarith
    calc t * P ≤ 9 * C * W := hgood hG
      _ ≤ 256 * C ^ 2 * W := mul_le_mul_of_nonneg_right hC2 hW0

end

end BGW.Probability.OneLargeJump.CauchyMarkedSumAux
