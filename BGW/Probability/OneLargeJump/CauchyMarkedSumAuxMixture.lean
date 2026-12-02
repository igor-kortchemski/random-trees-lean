/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.CauchyMarkedSumAuxUniform
public import BGW.Probability.OneLargeJump.CauchyMarkedSumAuxDomination
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Marked sums with fixed weights: Cauchy mixture limits

Implementation helpers for `BGW.Probability.OneLargeJump.CauchyMarkedSum`. For finitely
supported weight configurations with nonzero weights at least one, the fixed-configuration
limit, its uniformity on bounded total weight and the domination by `W (1 + log (1 + W))` are
restated for the marked tail. Dominated convergence on `{W (1 + log (1 + W)) ≤ c t}` and the
log-tail hypothesis off it give the one-law mixture limit; a split at a large total weight
gives the simultaneous error bound for a family of laws.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.CauchyMarkedSumAux

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

noncomputable section

variable {ι : Type*}

/-- A finitely supported configuration with nonzero weights at least one has a finset carrying
its support, and its real total weight is the finite sum there. -/
theorem exists_finset_of_unit {y : ι → ℝ}
    (hy : (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) :
    ∃ F : Finset ι, (∀ i ∉ F, y i = 0) ∧ (∀ i ∈ F, 1 ≤ y i) ∧ ∑' i, y i = ∑ i ∈ F, y i := by
  refine ⟨hy.1.toFinset, fun i hi => ?_, fun i hi => hy.2 i (by simpa using hi), ?_⟩
  · simpa using hi
  · exact tsum_eq_sum fun i hi => by simpa using hi

/-- The total weight of an admissible configuration is nonnegative. -/
theorem tsum_nonneg_of_unit {y : ι → ℝ}
    (hy : (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) : 0 ≤ ∑' i, y i := by
  obtain ⟨F, _, hF1, hsum⟩ := exists_finset_of_unit hy
  rw [hsum]
  exact Finset.sum_nonneg fun i hi => by linarith [hF1 i hi]

/-- The total weight is at most `W (1 + log (1 + W))` for an admissible configuration. -/
theorem tsum_le_mul_log_of_unit {y : ι → ℝ}
    (hy : (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) :
    ∑' i, y i ≤ (∑' i, y i) * (1 + Real.log (1 + ∑' i, y i)) := by
  have h0 := tsum_nonneg_of_unit hy
  have : 0 ≤ Real.log (1 + ∑' i, y i) := Real.log_nonneg (by linarith)
  nlinarith

/-- Measurability of the marked tail in the weight configuration. -/
theorem measurable_markTail [Countable ι] (γ : Measure ℝ) [IsProbabilityMeasure γ] (s : ℝ) :
    Measurable (fun y : ι → ℝ => markTail γ y s) := by
  have hE : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) |
      ENNReal.ofReal s < ∑' i, ENNReal.ofReal (p.1 i) * ENNReal.ofReal (p.2 i)} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (measurable_measure_prodMk_left (ν := Measure.infinitePi fun _ : ι => γ) hE).ennreal_toReal

variable (γ : Measure ℝ) [IsProbabilityMeasure γ] {a : ℝ}

/-- The fixed-configuration Cauchy limit for the marked tail. -/
theorem tendsto_markTail_of_unit
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) {y : ι → ℝ}
    (hy : (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) :
    Tendsto (fun t => t * markTail γ y t) atTop (𝓝 (a * ∑' i, y i)) := by
  obtain ⟨F, hF0, hF1, hsum⟩ := exists_finset_of_unit hy
  rw [hsum]
  refine (tendsto_mul_measureReal_sum γ htail F y hF1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [markTail_eq γ y F hF0 (fun i hi => by linarith [hF1 i hi]) ht]

/-- Uniform fixed-configuration convergence of the marked tail on bounded total weight. -/
theorem exists_abs_sub_le_of_unit
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, ∀ y : ι → ℝ,
      ((Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) → ∑' i, y i ≤ K →
      |t * markTail γ y t - a * ∑' i, y i| ≤ δ := by
  obtain ⟨t₀, ht₀, h⟩ := exists_abs_sub_le_uniform (ι := ι) γ htail K hδ
  refine ⟨t₀, ht₀, fun t ht y hy hW => ?_⟩
  obtain ⟨F, hF0, hF1, hsum⟩ := exists_finset_of_unit hy
  rw [hsum] at hW ⊢
  rw [markTail_eq γ y F hF0 (fun i hi => by linarith [hF1 i hi]) (ht₀.le.trans ht)]
  exact h t ht F y hF1 hW

/-- Domination of the scaled marked tail for admissible configurations. -/
theorem exists_domination_of_unit
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) :
    ∃ C₁ c : ℝ, 0 < C₁ ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ y : ι → ℝ,
      ((Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) →
      t * markTail γ y t ≤ C₁ * ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∧
        ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i)) ≤ c * t →
          t * markTail γ y t ≤ C₁ * ∑' i, y i) := by
  obtain ⟨C₁, c, hC₁, hc, h⟩ := exists_domination (ι := ι) γ htail
  refine ⟨C₁, c, hC₁, hc, fun t ht y hy => ?_⟩
  obtain ⟨F, hF0, hF1, hsum⟩ := exists_finset_of_unit hy
  rw [hsum, markTail_eq γ y F hF0 (fun i hi => by linarith [hF1 i hi]) ht.le]
  exact h t ht F y hF1

/-- The one-law Cauchy mixture limit for the marked tail, under the first-moment and log-tail
hypotheses. -/
theorem tendsto_mul_integral_markTail [Countable ι]
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a))
    {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hadm : ∀ᵐ y ∂ν, (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i)
    (hW : Integrable (fun y => ∑' i, y i) ν)
    (hlog : Tendsto
      (fun t => t * ν.real {y | t < (∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))})
      atTop (𝓝 0)) :
    Tendsto (fun t => t * ∫ y, markTail γ y t ∂ν) atTop
      (𝓝 (a * ∫ y, ∑' i, y i ∂ν)) := by
  obtain ⟨C₁, c, hC₁, hc, hdom⟩ := exists_domination_of_unit (ι := ι) γ htail
  let H : (ι → ℝ) → ℝ := fun y => (∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))
  have hHm : Measurable H := (by fun_prop : Measurable
    (fun y : ι → ℝ => (∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))))
  have hφm : ∀ t, Measurable (fun y : ι → ℝ => markTail γ y t) := measurable_markTail γ
  have hS : ∀ t, MeasurableSet {y | H y ≤ c * t} := fun t =>
    measurableSet_le hHm measurable_const
  have hint : ∀ t, Integrable (fun y => t * markTail γ y t) ν := fun t =>
    Integrable.of_bound ((hφm t).const_mul t).aestronglyMeasurable |t|
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (markTail_nonneg γ y t)]
        exact mul_le_of_le_one_right (abs_nonneg t) (markTail_le_one γ y t))
  let f : ℝ → (ι → ℝ) → ℝ := fun t => {y | H y ≤ c * t}.indicator (fun y => t * markTail γ y t)
  let g : ℝ → (ι → ℝ) → ℝ := fun t =>
    {y | H y ≤ c * t}ᶜ.indicator (fun y => t * markTail γ y t)
  have hsplit : ∀ t, ∫ y, f t y ∂ν + ∫ y, g t y ∂ν = t * ∫ y, markTail γ y t ∂ν := by
    intro t
    rw [← integral_add ((hint t).indicator (hS t)) ((hint t).indicator (hS t).compl),
      ← integral_const_mul]
    congr 1
    funext y
    exact congrFun (Set.indicator_self_add_compl _ _) y
  have hf : Tendsto (fun t => ∫ y, f t y ∂ν) atTop (𝓝 (∫ y, a * ∑' i, y i ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => C₁ * ∑' i, y i)
      (Eventually.of_forall fun t =>
        (((hφm t).const_mul t).indicator (hS t)).aestronglyMeasurable) ?_ (hW.const_mul C₁) ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      filter_upwards [hadm] with y hy
      simp only [f]
      by_cases hyS : y ∈ {y | H y ≤ c * t}
      · rw [indicator_of_mem hyS, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg ht.le (markTail_nonneg γ y t))]
        exact (hdom t ht y hy).2 hyS
      · rw [indicator_of_notMem hyS, norm_zero]
        exact mul_nonneg hC₁.le (tsum_nonneg_of_unit hy)
    · filter_upwards [hadm] with y hy
      refine (tendsto_markTail_of_unit γ htail hy).congr' ?_
      filter_upwards [eventually_ge_atTop (H y / c)] with t ht
      simp only [f]
      rw [indicator_of_mem]
      show H y ≤ c * t
      rwa [div_le_iff₀' hc] at ht
  have hg : Tendsto (fun t => ∫ y, g t y ∂ν) atTop (𝓝 0) := by
    have hlog' : Tendsto (fun t => c⁻¹ * ((c * t) * ν.real {y | c * t < H y})) atTop (𝓝 0) := by
      have := (hlog.comp (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog' ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact integral_nonneg fun y =>
        indicator_nonneg (fun y _ => mul_nonneg ht (markTail_nonneg γ y t)) y
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have hcompl : {y | H y ≤ c * t}ᶜ = {y | c * t < H y} := by
        ext y
        simp [not_le]
      have hmeas : MeasurableSet {y | c * t < H y} := measurableSet_lt measurable_const hHm
      have heq : c⁻¹ * ((c * t) * ν.real {y | c * t < H y}) =
          ∫ y, {y | c * t < H y}.indicator (fun _ => t) y ∂ν := by
        rw [integral_indicator_const _ hmeas, smul_eq_mul]
        field_simp
      rw [heq]
      refine integral_mono ((hint t).indicator (hS t).compl)
        ((integrable_const t).indicator hmeas) fun y => ?_
      simp only [g, hcompl]
      by_cases hy : y ∈ {y | c * t < H y}
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        exact mul_le_of_le_one_right ht.le (markTail_le_one γ y t)
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  have hlim := hf.add hg
  rw [add_zero, integral_const_mul] at hlim
  exact hlim.congr hsplit

/-- Integrability of the total weight from the uniform log-weight tail bound. -/
theorem integrable_tsum_of_lintegral_le [Countable ι] {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hadm : ∀ᵐ y ∂ν, (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) {K B : ℝ}
    (hK : ∫⁻ y in {y | K < ∑' i, y i},
        ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂ν ≤
      ENNReal.ofReal B * ν univ) :
    Integrable (fun y => ∑' i, y i) ν := by
  have hWm : Measurable (fun y : ι → ℝ => ∑' i, y i) := by fun_prop
  have hHm : Measurable
      (fun y : ι → ℝ => (∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) := by fun_prop
  have hset : MeasurableSet {y : ι → ℝ | K < ∑' i, y i} := measurableSet_lt measurable_const hWm
  refine ⟨hWm.aestronglyMeasurable, ?_⟩
  change ∫⁻ y, ‖∑' i, y i‖ₑ ∂ν < ⊤
  calc ∫⁻ y, ‖∑' i, y i‖ₑ ∂ν ≤ ∫⁻ y, (ENNReal.ofReal (max K 0) +
        {y | K < ∑' i, y i}.indicator
          (fun y => ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i)))) y) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hadm] with y hy
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg_of_unit hy)]
        by_cases hyK : y ∈ {y | K < ∑' i, y i}
        · rw [indicator_of_mem hyK]
          exact le_add_left (ENNReal.ofReal_le_ofReal (tsum_le_mul_log_of_unit hy))
        · rw [indicator_of_notMem hyK, add_zero]
          exact ENNReal.ofReal_le_ofReal ((not_lt.1 hyK).trans (le_max_left _ _))
    _ = ENNReal.ofReal (max K 0) * ν univ + ∫⁻ y in {y | K < ∑' i, y i},
          ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator hset]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨by finiteness, lt_of_le_of_lt hK (by finiteness)⟩

/-- A simultaneous Cauchy mixture error bound for a family of finite laws with uniformly
integrable log-weight tails. -/
theorem eventually_abs_mul_integral_markTail_sub_le [Countable ι]
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) {J : Type*}
    (ν : J → Measure (ι → ℝ)) [∀ j, IsFiniteMeasure (ν j)]
    (hadm : ∀ j, ∀ᵐ y ∂ν j, (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i)
    (hui : ∀ δ > 0, ∃ K, ∀ j, ∫⁻ y in {y | K < ∑' i, y i},
        ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂ν j ≤
      ENNReal.ofReal δ * ν j univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ j,
      |t * ∫ y, markTail γ y t ∂ν j - a * ∫ y, ∑' i, y i ∂ν j| ≤
        ε * (ν j univ).toReal := by
  obtain ⟨C₁, c, hC₁, -, hdom⟩ := exists_domination_of_unit (ι := ι) γ htail
  have ha := nonneg_of_tendsto_tail γ htail
  set δ := ε / (2 * (C₁ + a + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hCδ : (C₁ + a) * δ ≤ ε / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨K, hK⟩ := hui δ hδ0
  obtain ⟨K₁, hK₁⟩ := hui 1 one_pos
  set K' := max K 1 with hK'
  obtain ⟨t₀, ht₀, hunif⟩ := exists_abs_sub_le_of_unit (ι := ι) γ htail K' (half_pos hε)
  have hWm : Measurable (fun y : ι → ℝ => ∑' i, y i) := by fun_prop
  have hHm : Measurable
      (fun y : ι → ℝ => (∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) := by fun_prop
  have hset : MeasurableSet {y : ι → ℝ | K' < ∑' i, y i} := measurableSet_lt measurable_const hWm
  filter_upwards [eventually_ge_atTop t₀] with t ht j
  have ht0 : 0 < t := ht₀.trans_le ht
  have hWint : Integrable (fun y => ∑' i, y i) (ν j) :=
    integrable_tsum_of_lintegral_le (hadm j) (hK₁ j)
  have hφint : Integrable (fun y => t * markTail γ y t) (ν j) :=
    Integrable.of_bound (((measurable_markTail γ t).const_mul t).aestronglyMeasurable) t
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le (markTail_nonneg γ y t))]
        exact mul_le_of_le_one_right ht0.le (markTail_le_one γ y t))
  have hpt : ∀ᵐ y ∂ν j, ENNReal.ofReal |t * markTail γ y t - a * ∑' i, y i| ≤
      ENNReal.ofReal (ε / 2) + {y | K' < ∑' i, y i}.indicator (fun y => ENNReal.ofReal (C₁ + a) *
        ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i)))) y := by
    filter_upwards [hadm j] with y hy
    by_cases hyK : y ∈ {y | K' < ∑' i, y i}
    · rw [indicator_of_mem hyK, ← ENNReal.ofReal_mul (by linarith)]
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      have h1 := (hdom t ht0 y hy).1
      have h2 := tsum_le_mul_log_of_unit hy
      have h3 := mul_nonneg ht0.le (markTail_nonneg γ y t)
      have h4 := mul_nonneg ha (tsum_nonneg_of_unit hy)
      rw [abs_le]
      constructor <;> nlinarith
    · rw [indicator_of_notMem hyK, add_zero]
      exact ENNReal.ofReal_le_ofReal (hunif t ht y hy (not_lt.1 hyK))
  have hlint : ∫⁻ y, ENNReal.ofReal |t * markTail γ y t - a * ∑' i, y i| ∂ν j ≤
      ENNReal.ofReal ε * ν j univ := by
    calc _ ≤ ∫⁻ y, (ENNReal.ofReal (ε / 2) + {y | K' < ∑' i, y i}.indicator
          (fun y => ENNReal.ofReal (C₁ + a) *
            ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i)))) y) ∂ν j :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (ε / 2) * ν j univ + ENNReal.ofReal (C₁ + a) *
          ∫⁻ y in {y | K' < ∑' i, y i},
            ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂ν j := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator hset,
            lintegral_const_mul _ hHm.ennreal_ofReal]
      _ ≤ ENNReal.ofReal (ε / 2) * ν j univ + ENNReal.ofReal (C₁ + a) *
          (ENNReal.ofReal δ * ν j univ) := by
          gcongr
          refine (lintegral_mono_set (show {y : ι → ℝ | K' < ∑' i, y i} ⊆
            {y | K < ∑' i, y i} from fun y (hy : K' < ∑' i, y i) =>
              show K < ∑' i, y i from lt_of_le_of_lt (le_max_left _ _) hy)).trans (hK j)
      _ = ENNReal.ofReal (ε / 2 + (C₁ + a) * δ) * ν j univ := by
          rw [ENNReal.ofReal_add (p := ε / 2) (by positivity) (mul_nonneg (by linarith) hδ0.le),
            ENNReal.ofReal_mul (p := C₁ + a) (by linarith), add_mul, mul_assoc]
      _ ≤ ENNReal.ofReal ε * ν j univ := by
          gcongr
          linarith
  calc |t * ∫ y, markTail γ y t ∂ν j - a * ∫ y, ∑' i, y i ∂ν j|
      = |∫ y, (t * markTail γ y t - a * ∑' i, y i) ∂ν j| := by
        rw [integral_sub hφint (hWint.const_mul a), integral_const_mul, integral_const_mul]
    _ ≤ ∫ y, |t * markTail γ y t - a * ∑' i, y i| ∂ν j := abs_integral_le_integral_abs
    _ = (∫⁻ y, ENNReal.ofReal |t * markTail γ y t - a * ∑' i, y i| ∂ν j).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => abs_nonneg _)
          ((hφint.sub (hWint.const_mul a)).aestronglyMeasurable.norm)
    _ ≤ (ENNReal.ofReal ε * ν j univ).toReal := ENNReal.toReal_mono (by finiteness) hlint
    _ = ε * (ν j univ).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]

end

end BGW.Probability.OneLargeJump.CauchyMarkedSumAux
