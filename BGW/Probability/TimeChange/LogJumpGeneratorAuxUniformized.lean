/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Uniformization
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxTruncated
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxContinuity
import BGW.Probability.TimeChange.LogJumpGeneratorAuxContinuityWith
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernel
import Mathlib.MeasureTheory.Function.Floor

/-!
# Bounded-rate uniformization of the [BertoinKortchemski2016] truncated generator

A positive global rate cap pads destination jumps with Dirac self-loops. The padded kernel is
Feller and its bounded jump generator is the truncated interpolated generator.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty
open scoped BoundedContinuousFunction

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private theorem measurable_nat_case_u {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (g : α → ℕ) (v : ℕ → α → β) (hg : Measurable g)
    (hv : ∀ j, Measurable (v j)) : Measurable (fun x => v (g x) x) := by
  intro s hs
  have heq : (fun x => v (g x) x) ⁻¹' s = ⋃ j, (g ⁻¹' {j}) ∩ (v j ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g x, rfl, h⟩, fun ⟨j, hj, hjx⟩ => hj ▸ hjx⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j => (hg (measurableSet_singleton j)).inter (hv j hs)

private theorem measurable_smul_measure_u {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {w : α → ℝ≥0∞} {μ : α → Measure β}
    (hw : Measurable w) (hμ : Measurable μ) : Measurable (fun x => w x • μ x) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp hμ)

private theorem measurable_translate_real (ν : Measure ℝ) [SFinite ν] :
    Measurable (fun x : ℝ => ν.map (fun y => x + y)) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  let κ : Kernel ℝ ℝ := Kernel.const ℝ ν
  have heq : (fun x : ℝ => ν.map (fun y => x + y) s) =
      fun x => ∫⁻ y, s.indicator (fun _ => 1) (x + y) ∂κ x := by
    funext x
    rw [Measure.map_apply (by fun_prop) hs]
    have hpre : MeasurableSet ((fun y => x + y) ⁻¹' s) :=
      (by fun_prop : Measurable (fun y : ℝ => x + y)) hs
    have hind : (fun y => s.indicator (fun _ => (1 : ℝ≥0∞)) (x + y)) =
        ((fun y => x + y) ⁻¹' s).indicator (fun _ => 1) := by
      funext y
      simp only [Set.indicator, Set.mem_preimage]
      rfl
    rw [hind, ← setLIntegral_one, ← lintegral_indicator hpre]
    rfl
  rw [heq]
  apply Measurable.lintegral_kernel_prod_right (κ := κ)
  exact (Measurable.indicator measurable_const hs).comp (by fun_prop)

private noncomputable def destinationJumpMeasure (data : LogJumpGeneratorData)
    (n : ℕ) (x : ℝ) : Measure ℝ :=
  (truncatedJumpKernel data n x).map (fun y => x + y)

private theorem measurable_truncatedIncrement (data : LogJumpGeneratorData)
    (n : ℕ) : Measurable (truncatedJumpKernel data n) := by
  have hfloor : Measurable (interpFloor n) :=
    (by fun_prop : Measurable (fun x : ℝ => (n : ℝ) * Real.exp x)).nat_floor
  have hfrac : Measurable (interpFraction n) := by
    apply Measurable.sub (by fun_prop)
    exact (by fun_prop : Measurable (fun j : ℕ => (j : ℝ))).comp hfloor
  have hμ₀ : Measurable (fun x => logRatioJumpLaw data.P (interpFloor n x)) :=
    measurable_nat_case_u (interpFloor n) (fun j _ => logRatioJumpLaw data.P j) hfloor
      (fun _ => measurable_const)
  have hμ₁ : Measurable (fun x => logRatioJumpLaw data.P (interpFloor n x + 1)) :=
    measurable_nat_case_u (fun x => interpFloor n x + 1)
      (fun j _ => logRatioJumpLaw data.P j) (hfloor.add_const 1) (fun _ => measurable_const)
  have ha₀ : Measurable (fun x => if interpFloor n x ≤ n ^ 2 then
      data.a (interpFloor n x) else 0) :=
    measurable_nat_case_u (interpFloor n)
      (fun j _ => if j ≤ n ^ 2 then data.a j else 0) hfloor (fun _ => measurable_const)
  have ha₁ : Measurable (fun x => if interpFloor n x + 1 ≤ n ^ 2 then
      data.a (interpFloor n x + 1) else 0) :=
    measurable_nat_case_u (fun x => interpFloor n x + 1)
      (fun j _ => if j ≤ n ^ 2 then data.a j else 0) (hfloor.add_const 1)
      (fun _ => measurable_const)
  have hw₀ : Measurable (fun x => ENNReal.ofReal ((1 - interpFraction n x) *
      if interpFloor n x ≤ n ^ 2 then data.a (interpFloor n x) else 0)) :=
    ((measurable_const.sub hfrac).mul ha₀).ennreal_ofReal
  have hw₁ : Measurable (fun x => ENNReal.ofReal (interpFraction n x *
      if interpFloor n x + 1 ≤ n ^ 2 then data.a (interpFloor n x + 1) else 0)) :=
    (hfrac.mul ha₁).ennreal_ofReal
  exact (measurable_smul_measure_u hw₀ hμ₀).add (measurable_smul_measure_u hw₁ hμ₁)

private theorem measurable_destinationJumpMeasure (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) : Measurable (destinationJumpMeasure data n) := by
  have hfinite (j : ℕ) : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  have heq : destinationJumpMeasure data n = fun x =>
      ENNReal.ofReal ((1 - interpFraction n x) *
        if interpFloor n x ≤ n ^ 2 then data.a (interpFloor n x) else 0) •
        (logRatioJumpLaw data.P (interpFloor n x)).map (fun y => x + y) +
      ENNReal.ofReal (interpFraction n x *
        if interpFloor n x + 1 ≤ n ^ 2 then data.a (interpFloor n x + 1) else 0) •
        (logRatioJumpLaw data.P (interpFloor n x + 1)).map (fun y => x + y) := by
    funext x
    have hF : Measurable (fun y : ℝ => x + y) := by fun_prop
    simp only [destinationJumpMeasure, truncatedJumpKernel, Measure.map_add _ _ hF,
      Measure.map_smul _ hF.aemeasurable]
  rw [heq]
  have hfloor : Measurable (interpFloor n) :=
    (by fun_prop : Measurable (fun x : ℝ => (n : ℝ) * Real.exp x)).nat_floor
  have hfrac : Measurable (interpFraction n) := by
    apply Measurable.sub (by fun_prop)
    exact (by fun_prop : Measurable (fun j : ℕ => (j : ℝ))).comp hfloor
  apply measurable_nat_case_u (interpFloor n)
    (fun j x => ENNReal.ofReal ((1 - interpFraction n x) *
      if j ≤ n ^ 2 then data.a j else 0) • (logRatioJumpLaw data.P j).map (fun y => x + y) +
      ENNReal.ofReal (interpFraction n x *
        if j + 1 ≤ n ^ 2 then data.a (j + 1) else 0) •
        (logRatioJumpLaw data.P (j + 1)).map (fun y => x + y)) hfloor
  intro j
  let _ := hfinite j
  let _ := hfinite (j + 1)
  have hw₀ : Measurable (fun x => ENNReal.ofReal ((1 - interpFraction n x) *
      if j ≤ n ^ 2 then data.a j else 0)) :=
    ((measurable_const.sub hfrac).mul measurable_const).ennreal_ofReal
  have hw₁ : Measurable (fun x => ENNReal.ofReal (interpFraction n x *
      if j + 1 ≤ n ^ 2 then data.a (j + 1) else 0)) :=
    (hfrac.mul measurable_const).ennreal_ofReal
  exact (measurable_smul_measure_u hw₀ (measurable_translate_real (logRatioJumpLaw data.P j))).add
    (measurable_smul_measure_u hw₁ (measurable_translate_real (logRatioJumpLaw data.P (j + 1))))

private noncomputable def paddedJumpKernel (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) (C : ℝ≥0∞) : Kernel ℝ ℝ where
  toFun x := (1 - C⁻¹ * truncatedJumpKernel data n x univ) • Measure.dirac x +
    C⁻¹ • destinationJumpMeasure data n x
  measurable' := by
    have hq : Measurable (fun x => truncatedJumpKernel data n x univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp (measurable_truncatedIncrement data n)
    have hself : Measurable (fun x => 1 - C⁻¹ * truncatedJumpKernel data n x univ) :=
      measurable_const.sub (measurable_const.mul hq)
    exact (measurable_smul_measure_u hself Measure.measurable_dirac).add
      (measurable_smul_measure_u measurable_const (measurable_destinationJumpMeasure data n))

@[simp] private theorem paddedJumpKernel_apply (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) (C : ℝ≥0∞) (x : ℝ) : paddedJumpKernel data n C x =
      (1 - C⁻¹ * truncatedJumpKernel data n x univ) • Measure.dirac x +
        C⁻¹ • destinationJumpMeasure data n x := rfl

private theorem destinationJumpMeasure_univ (data : LogJumpGeneratorData)
    (n : ℕ) (x : ℝ) : destinationJumpMeasure data n x univ =
      truncatedJumpKernel data n x univ := by
  rw [destinationJumpMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

private theorem isMarkovKernel_paddedJumpKernel (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ x, truncatedJumpKernel data n x univ ≤ C) :
    IsMarkovKernel (paddedJumpKernel data n C) := by
  constructor
  intro x
  constructor
  rw [paddedJumpKernel_apply]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    destinationJumpMeasure_univ, mul_one]
  have hle : C⁻¹ * truncatedJumpKernel data n x univ ≤ 1 := by
    calc
      C⁻¹ * truncatedJumpKernel data n x univ ≤ C⁻¹ * C := by
        gcongr
        exact hq x
      _ = 1 := ENNReal.inv_mul_cancel hC0 hCtop
  exact tsub_add_cancel_of_le hle

private theorem fraction_nonneg_u (n : ℕ) (x : ℝ) : 0 ≤ interpFraction n x := by
  have hx : 0 ≤ (n : ℝ) * Real.exp x := by positivity
  exact Nat.zero_le_self_sub_floor hx

private theorem fraction_le_one_u (n : ℕ) (x : ℝ) : interpFraction n x ≤ 1 :=
  (Nat.self_sub_floor_lt_one ((n : ℝ) * Real.exp x)).le

private theorem continuous_smear_finite (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : C₀(ℝ, ℝ)) : Continuous (fun x => ∫ y, f (x + y) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [] with z
    exact (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · refine ⟨‖f‖, ?_⟩
    filter_upwards [] with z
    exact Eventually.of_forall fun y => f.toBCF.norm_coe_le_norm (z + y)
  · filter_upwards [] with y
    exact (f.continuous.tendsto (x + y)).comp
      ((continuous_id.add continuous_const).tendsto x)

private theorem zeroAtInfty_smear_finite (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : C₀(ℝ, ℝ)) : Tendsto (fun x => ∫ y, f (x + y) ∂μ) (cocompact ℝ) (𝓝 0) := by
  have hdc (l : Filter ℝ) [l.IsCountablyGenerated]
      (hf : Tendsto f l (𝓝 0)) (hs : ∀ y, Tendsto (fun x => x + y) l l) :
      Tendsto (fun x => ∫ y, f (x + y) ∂μ) l (𝓝 0) := by
    have hlim : Tendsto (fun x => ∫ y, f (x + y) ∂μ) l
        (𝓝 (∫ _y, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_norm_le_const
      · filter_upwards [] with z
        exact (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      · refine ⟨‖f‖, ?_⟩
        filter_upwards [] with z
        exact Eventually.of_forall fun y => f.toBCF.norm_coe_le_norm (z + y)
      · filter_upwards [] with y
        exact hf.comp (hs y)
    simpa using hlim
  rw [cocompact_eq_atBot_atTop]
  have hf : Tendsto f (atBot ⊔ atTop) (𝓝 0) := by
    rw [← cocompact_eq_atBot_atTop]
    exact zero_at_infty f
  apply Tendsto.sup
  · exact hdc atBot (hf.mono_left le_sup_left) fun y =>
      tendsto_atBot_add_const_right _ y tendsto_id
  · exact hdc atTop (hf.mono_left le_sup_right) fun y =>
      tendsto_atTop_add_const_right _ y tendsto_id

private noncomputable def smearC0 (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) :=
  ⟨⟨fun x => ∫ y, f (x + y) ∂μ, continuous_smear_finite μ f⟩,
    zeroAtInfty_smear_finite μ f⟩

private theorem tendsto_bounded_mul {l : Filter ℝ} {w : ℝ → ℝ} {C : ℝ}
    {g : C₀(ℝ, ℝ)} (hg : Tendsto g l (𝓝 0)) (hw : ∀ x, ‖w x‖ ≤ C) :
    Tendsto (fun x => w x * g x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine squeeze_zero (g := fun x => C * ‖g x‖) (fun _ => norm_nonneg _)
    (fun x => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)
  · simpa using hg.norm.const_mul C

private noncomputable def weight_zero (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) : ℝ :=
  (ENNReal.ofReal ((1 - interpFraction n x) *
    if interpFloor n x ≤ n ^ 2 then data.a (interpFloor n x) else 0)).toReal

private noncomputable def weight_one (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) : ℝ :=
  (ENNReal.ofReal (interpFraction n x *
    if interpFloor n x + 1 ≤ n ^ 2 then data.a (interpFloor n x + 1) else 0)).toReal

private theorem weight_zero_eq (data : LogJumpGeneratorData) (hdata : data.Valid) (n : ℕ) (x : ℝ) :
    weight_zero data n x = (1 - interpFraction n x) *
      if interpFloor n x ≤ n ^ 2 then data.a (interpFloor n x) else 0 := by
  rw [weight_zero, ENNReal.toReal_ofReal]
  exact mul_nonneg (sub_nonneg.2 (fraction_le_one_u n x))
    (by split_ifs; exact hdata.2.2.1 _; positivity)

private theorem weight_one_eq (data : LogJumpGeneratorData) (hdata : data.Valid) (n : ℕ) (x : ℝ) :
    weight_one data n x = interpFraction n x *
      if interpFloor n x + 1 ≤ n ^ 2 then data.a (interpFloor n x + 1) else 0 := by
  rw [weight_one, ENNReal.toReal_ofReal]
  exact mul_nonneg (fraction_nonneg_u n x) (by split_ifs; exact hdata.2.2.1 _; positivity)


private noncomputable def cutoffRateBound (data : LogJumpGeneratorData) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n ^ 2 + 2), |data.a j|

private theorem cutoffRateBound_nonneg (data : LogJumpGeneratorData) (n : ℕ) :
    0 ≤ cutoffRateBound data n := by
  unfold cutoffRateBound
  positivity

private theorem rate_le_cutoffBound (data : LogJumpGeneratorData) (n : ℕ) {j : ℕ}
    (hj : j < n ^ 2 + 2) : |data.a j| ≤ cutoffRateBound data n := by
  unfold cutoffRateBound
  exact Finset.single_le_sum (fun i _ => abs_nonneg (data.a i)) (Finset.mem_range.2 hj)

private theorem weight_zero_bound (data : LogJumpGeneratorData) (hdata : data.Valid)
    (n : ℕ) (x : ℝ) : ‖weight_zero data n x‖ ≤ cutoffRateBound data n := by
  rw [weight_zero_eq data hdata, Real.norm_eq_abs]
  by_cases hj : interpFloor n x ≤ n ^ 2
  · simp only [hj, ite_true]
    have hf := fraction_le_one_u n x
    have ha := hdata.2.2.1 (interpFloor n x)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hf) ha)]
    calc
      (1 - interpFraction n x) * data.a (interpFloor n x) ≤ 1 * data.a (interpFloor n x) :=
        mul_le_mul_of_nonneg_right (by linarith [fraction_nonneg_u n x]) ha
      _ = |data.a (interpFloor n x)| := by rw [one_mul, abs_of_nonneg ha]
      _ ≤ cutoffRateBound data n := rate_le_cutoffBound data n (by omega)
  · simp [hj, cutoffRateBound_nonneg]

private theorem weight_one_bound (data : LogJumpGeneratorData) (hdata : data.Valid)
    (n : ℕ) (x : ℝ) : ‖weight_one data n x‖ ≤ cutoffRateBound data n := by
  rw [weight_one_eq data hdata, Real.norm_eq_abs]
  by_cases hj : interpFloor n x + 1 ≤ n ^ 2
  · simp only [hj, ite_true]
    have hf₀ := fraction_nonneg_u n x
    have hf₁ := fraction_le_one_u n x
    have ha := hdata.2.2.1 (interpFloor n x + 1)
    rw [abs_of_nonneg (mul_nonneg hf₀ ha)]
    calc
      interpFraction n x * data.a (interpFloor n x + 1) ≤ 1 * data.a (interpFloor n x + 1) :=
        mul_le_mul_of_nonneg_right hf₁ ha
      _ = |data.a (interpFloor n x + 1)| := by rw [one_mul, abs_of_nonneg ha]
      _ ≤ cutoffRateBound data n := rate_le_cutoffBound data n (by omega)
  · simp [hj, cutoffRateBound_nonneg]

/-- The interpolated destination integrals have a `C₀` representative. -/
private theorem exists_interpolatedSmearC0 (data : LogJumpGeneratorData) (hdata : data.Valid)
    (n : ℕ) (f : C₀(ℝ, ℝ)) : ∃ F : C₀(ℝ, ℝ), ∀ x,
      F x = weight_zero data n x * (∫ y, f (x + y) ∂logRatioJumpLaw data.P (interpFloor n x)) +
        weight_one data n x * (∫ y, f (x + y) ∂logRatioJumpLaw data.P (interpFloor n x + 1)) := by
  let _ : IsMarkovKernel data.P := hdata.1
  have hfinite (j : ℕ) : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  let g : ℕ → C₀(ℝ, ℝ) := fun j => @smearC0 (logRatioJumpLaw data.P j) (hfinite j) f
  let v : ℕ → ℝ := fun j => if j ≤ n ^ 2 then data.a j else 0
  let u : ℝ → ℝ := fun x => (n : ℝ) * Real.exp x
  have hcont : Continuous (fun x => weight_zero data n x * g (interpFloor n x) x +
      weight_one data n x * g (interpFloor n x + 1) x) := by
    have h := continuous_interpolatedWith_comp v (fun j x => g j x)
      (fun j => (g j).continuous) u (by fun_prop)
    dsimp [u, v, weight_zero, weight_one, interpFloor, interpFraction]
    exact h
  have hzero : Tendsto (fun x => weight_zero data n x * g (interpFloor n x) x +
      weight_one data n x * g (interpFloor n x + 1) x) (cocompact ℝ) (𝓝 0) := by
    have hfloorBot : ∀ᶠ x in atBot, interpFloor n x = 0 := by
      by_cases hn : n = 0
      · exact Eventually.of_forall fun x => by simp [interpFloor, hn]
      · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hu : Tendsto (fun x : ℝ => (n : ℝ) * Real.exp x) atBot (𝓝 0) := by
          simpa using Real.tendsto_exp_atBot.const_mul (n : ℝ)
        filter_upwards [hu.eventually (Iio_mem_nhds zero_lt_one)] with x hx
        exact Nat.floor_eq_zero.2 hx
    have hbot : Tendsto (fun x => weight_zero data n x * g (interpFloor n x) x +
        weight_one data n x * g (interpFloor n x + 1) x) atBot (𝓝 0) := by
      have hg₀ : Tendsto (g 0) atBot (𝓝 0) := by
        have hg : Tendsto (g 0) (atBot ⊔ atTop) (𝓝 0) := by
          rw [← cocompact_eq_atBot_atTop]
          exact zero_at_infty (g 0)
        exact hg.mono_left le_sup_left
      have hg₁ : Tendsto (g 1) atBot (𝓝 0) := by
        have hg : Tendsto (g 1) (atBot ⊔ atTop) (𝓝 0) := by
          rw [← cocompact_eq_atBot_atTop]
          exact zero_at_infty (g 1)
        exact hg.mono_left le_sup_left
      have hzero₀ := tendsto_bounded_mul hg₀ (weight_zero_bound data hdata n)
      have hzero₁ := tendsto_bounded_mul hg₁ (weight_one_bound data hdata n)
      have heq : (fun x => weight_zero data n x * g (interpFloor n x) x +
          weight_one data n x * g (interpFloor n x + 1) x) =ᶠ[atBot]
          fun x => weight_zero data n x * g 0 x + weight_one data n x * g 1 x := by
        filter_upwards [hfloorBot] with x hx
        simp [hx]
      simpa only [add_zero] using (hzero₀.add hzero₁).congr' heq.symm
    have htop : Tendsto (fun x => weight_zero data n x * g (interpFloor n x) x +
        weight_one data n x * g (interpFloor n x + 1) x) atTop (𝓝 0) := by
      by_cases hn : n = 0
      · have hg₀ : Tendsto (g 0) atTop (𝓝 0) := by
          have hg : Tendsto (g 0) (atBot ⊔ atTop) (𝓝 0) := by
            rw [← cocompact_eq_atBot_atTop]
            exact zero_at_infty (g 0)
          exact hg.mono_left le_sup_right
        have hg₁ : Tendsto (g 1) atTop (𝓝 0) := by
          have hg : Tendsto (g 1) (atBot ⊔ atTop) (𝓝 0) := by
            rw [← cocompact_eq_atBot_atTop]
            exact zero_at_infty (g 1)
          exact hg.mono_left le_sup_right
        have hzero₀ := tendsto_bounded_mul hg₀ (weight_zero_bound data hdata n)
        have hzero₁ := tendsto_bounded_mul hg₁ (weight_one_bound data hdata n)
        have heq : (fun x => weight_zero data n x * g (interpFloor n x) x +
            weight_one data n x * g (interpFloor n x + 1) x) =ᶠ[atTop]
            fun x => weight_zero data n x * g 0 x + weight_one data n x * g 1 x := by
          exact Eventually.of_forall fun x => by simp [interpFloor, hn]
        simpa only [add_zero] using (hzero₀.add hzero₁).congr' heq.symm
      · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hu : Tendsto (fun x : ℝ => (n : ℝ) * Real.exp x) atTop atTop := by
          exact (tendsto_const_mul_atTop_of_pos hnpos).2 Real.tendsto_exp_atTop
        have hfloor : Tendsto (interpFloor n) atTop atTop :=
          tendsto_nat_floor_atTop.comp hu
        have hcut : ∀ᶠ x in atTop, n ^ 2 < interpFloor n x :=
          hfloor.eventually (eventually_gt_atTop (n ^ 2))
        have heq : (fun x => weight_zero data n x * g (interpFloor n x) x +
            weight_one data n x * g (interpFloor n x + 1) x) =ᶠ[atTop] fun _ => 0 := by
          filter_upwards [hcut] with x hx
          have hx₀ : ¬interpFloor n x ≤ n ^ 2 := by omega
          have hx₁ : ¬interpFloor n x + 1 ≤ n ^ 2 := by omega
          simp [weight_zero, weight_one, hx₀, hx₁]
        exact tendsto_const_nhds.congr' heq.symm
    rw [cocompact_eq_atBot_atTop]
    exact hbot.sup htop
  let F : C₀(ℝ, ℝ) := ⟨⟨_, hcont⟩, hzero⟩
  exact ⟨F, fun _ => rfl⟩


private theorem integral_destinationJumpMeasure (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) (f : C₀(ℝ, ℝ)) (x : ℝ)
    (F : C₀(ℝ, ℝ))
    (hF : ∀ x, F x = weight_zero data n x *
        (∫ y, f (x + y) ∂logRatioJumpLaw data.P (interpFloor n x)) +
        weight_one data n x * (∫ y, f (x + y) ∂logRatioJumpLaw data.P (interpFloor n x + 1))) :
    (∫ y, f y ∂destinationJumpMeasure data n x) = F x := by
  have hfinite (j : ℕ) : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  have hI (j : ℕ) : Integrable (fun y => f (x + y)) (logRatioJumpLaw data.P j) := by
    let shifted : ℝ →ᵇ ℝ := f.toBCF.compContinuous
      ⟨fun y => x + y, continuous_const.add continuous_id⟩
    exact shifted.integrable _
  have hmap : Measurable (fun y : ℝ => x + y) := by fun_prop
  have hIm (j : ℕ) : Integrable (fun y => f y) ((logRatioJumpLaw data.P j).map (fun y => x + y)) := by
    apply (integrable_map_measure f.continuous.aestronglyMeasurable hmap.aemeasurable).2
    change Integrable (fun y => f (x + y)) (logRatioJumpLaw data.P j)
    exact hI j
  rw [destinationJumpMeasure, truncatedJumpKernel, Measure.map_add _ _ hmap,
    Measure.map_smul _ hmap.aemeasurable, Measure.map_smul _ hmap.aemeasurable,
    integral_add_measure ((hIm (interpFloor n x)).smul_measure ENNReal.ofReal_ne_top)
      ((hIm (interpFloor n x + 1)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  have hmapInt (j : ℕ) : (∫ y, f y ∂(logRatioJumpLaw data.P j).map (fun y => x + y)) =
      ∫ y, f (x + y) ∂logRatioJumpLaw data.P j :=
    integral_map hmap.aemeasurable f.continuous.aestronglyMeasurable
  rw [hmapInt (interpFloor n x), hmapInt (interpFloor n x + 1)]
  exact (hF x).symm

private theorem continuous_truncatedRate_toReal (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) :
    Continuous (fun x => (truncatedJumpKernel data n x univ).toReal) := by
  let one : C(ℝ, ℝ) := 1
  have hb : Bornology.IsBounded (Set.range one) := by
    have heq : Set.range one = {1} := by ext y; simp [one]
    rw [heq]
    exact Bornology.isBounded_singleton
  have h := truncatedJumpKernel_continuous data n one hb
  simpa only [one, ContinuousMap.one_apply, integral_const, smul_eq_mul, measureReal_def,
    one_mul, mul_one] using h


private theorem integral_paddedJumpKernel (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ x, truncatedJumpKernel data n x univ ≤ C) (f : C₀(ℝ, ℝ)) :
    ∃ G : C₀(ℝ, ℝ), ∀ x, G x = ∫ y, f y ∂paddedJumpKernel data n C x := by
  obtain ⟨F, hF⟩ := exists_interpolatedSmearC0 data hdata n f
  let rate : ℝ → ℝ≥0∞ := fun x => truncatedJumpKernel data n x univ
  let selfWeight : ℝ → ℝ := fun x => 1 - C.toReal⁻¹ * (rate x).toReal
  have hCreal : C.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hC0, hCtop⟩
  have hqratio (x : ℝ) : C⁻¹ * rate x ≤ 1 := by
    calc
      C⁻¹ * rate x ≤ C⁻¹ * C := by gcongr; exact hq x
      _ = 1 := ENNReal.inv_mul_cancel hC0 hCtop
  have hqratio_real (x : ℝ) : C.toReal⁻¹ * (rate x).toReal ≤ 1 := by
    have hle : (rate x).toReal ≤ C.toReal := ENNReal.toReal_mono hCtop (hq x)
    calc
      C.toReal⁻¹ * (rate x).toReal ≤ C.toReal⁻¹ * C.toReal := by
        gcongr
      _ = 1 := inv_mul_cancel₀ hCreal
  have hself_nonneg (x : ℝ) : 0 ≤ selfWeight x := sub_nonneg.2 (hqratio_real x)
  have hself_le (x : ℝ) : selfWeight x ≤ 1 := by
    have hnonneg : 0 ≤ C.toReal⁻¹ * (rate x).toReal :=
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    dsimp [selfWeight]
    linarith
  have hself_cont : Continuous selfWeight :=
    continuous_const.sub (continuous_const.mul (continuous_truncatedRate_toReal data n))
  have hself_zero : Tendsto (fun x => selfWeight x * f x) (cocompact ℝ) (𝓝 0) := by
    apply tendsto_bounded_mul (zero_at_infty f)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hself_nonneg x)]
    exact hself_le x
  let self : C₀(ℝ, ℝ) := ⟨⟨fun x => selfWeight x * f x,
    hself_cont.mul f.continuous⟩, hself_zero⟩
  refine ⟨self + C.toReal⁻¹ • F, fun x => ?_⟩
  have hdest : (∫ y, f y ∂destinationJumpMeasure data n x) = F x :=
    integral_destinationJumpMeasure data n f x F hF
  have hfiniteDest : IsFiniteMeasure (destinationJumpMeasure data n x) := by
    constructor
    rw [destinationJumpMeasure_univ]
    exact (hq x).trans_lt (lt_top_iff_ne_top.2 hCtop)
  let _ := hfiniteDest
  have hIfDest : Integrable (fun y => f y) (destinationJumpMeasure data n x) :=
    f.toBCF.integrable _
  rw [paddedJumpKernel_apply, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (ENNReal.sub_ne_top ENNReal.one_ne_top))
      (hIfDest.smul_measure (ENNReal.inv_ne_top.2 hC0)),
    integral_smul_measure, integral_smul_measure, integral_dirac, hdest]
  have hselfReal : (1 - C⁻¹ * rate x).toReal = selfWeight x := by
    rw [ENNReal.toReal_sub_of_le (hqratio x) ENNReal.one_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    rfl
  rw [hselfReal, ENNReal.toReal_inv]
  rfl

/-- The padded destination kernel preserves `C₀`. -/
private theorem paddedKernel_preservesC0 (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ x, truncatedJumpKernel data n x univ ≤ C) :
    KernelPreservesC0 (paddedJumpKernel data n C) := by
  intro f
  exact integral_paddedJumpKernel data hdata n hC0 hCtop hq f

private theorem paddedGenerator_formula (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ x, truncatedJumpKernel data n x univ ≤ C) (f : C₀(ℝ, ℝ)) (x : ℝ) :
    C.toReal * ((∫ y, f y ∂paddedJumpKernel data n C x) - f x) =
      truncatedGenerator data n f x := by
  obtain ⟨F, hF⟩ := exists_interpolatedSmearC0 data hdata n f
  let rate : ℝ → ℝ≥0∞ := fun x => truncatedJumpKernel data n x univ
  let selfWeight : ℝ → ℝ := fun x => 1 - C.toReal⁻¹ * (rate x).toReal
  have hCreal : C.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hC0, hCtop⟩
  have hqratio (x : ℝ) : C⁻¹ * rate x ≤ 1 := by
    calc
      C⁻¹ * rate x ≤ C⁻¹ * C := by gcongr; exact hq x
      _ = 1 := ENNReal.inv_mul_cancel hC0 hCtop
  have hdest : (∫ y, f y ∂destinationJumpMeasure data n x) = F x :=
    integral_destinationJumpMeasure data n f x F hF
  have hdest_shift : (∫ y, f (x + y) ∂truncatedJumpKernel data n x) = F x := by
    have hmapInt : (∫ y, f y ∂destinationJumpMeasure data n x) =
        ∫ y, f (x + y) ∂truncatedJumpKernel data n x := by
      unfold destinationJumpMeasure
      exact integral_map (by fun_prop : Measurable (fun y : ℝ => x + y)).aemeasurable
        f.continuous.aestronglyMeasurable
    exact hmapInt.symm.trans hdest
  have hfiniteDest : IsFiniteMeasure (destinationJumpMeasure data n x) := by
    constructor
    rw [destinationJumpMeasure_univ]
    exact (hq x).trans_lt (lt_top_iff_ne_top.2 hCtop)
  let _ := hfiniteDest
  have hIfDest : Integrable (fun y => f y) (destinationJumpMeasure data n x) :=
    f.toBCF.integrable _
  have hselfReal : (1 - C⁻¹ * rate x).toReal = selfWeight x := by
    rw [ENNReal.toReal_sub_of_le (hqratio x) ENNReal.one_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    rfl
  rw [paddedJumpKernel_apply, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (ENNReal.sub_ne_top ENNReal.one_ne_top))
      (hIfDest.smul_measure (ENNReal.inv_ne_top.2 hC0)),
    integral_smul_measure, integral_smul_measure, integral_dirac, hdest, hselfReal,
    ENNReal.toReal_inv]
  have hfinite : IsFiniteMeasure (truncatedJumpKernel data n x) := by
    constructor
    exact (hq x).trans_lt (lt_top_iff_ne_top.2 hCtop)
  let _ := hfinite
  have hshift : Integrable (fun y => f (x + y)) (truncatedJumpKernel data n x) := by
    let shifted : ℝ →ᵇ ℝ := f.toBCF.compContinuous
      ⟨fun y => x + y, continuous_const.add continuous_id⟩
    exact shifted.integrable _
  rw [truncatedGenerator, integral_sub hshift (integrable_const (f x)), integral_const]
  change C.toReal * (selfWeight x * f x + C.toReal⁻¹ * F x - f x) =
    (∫ y, f (x + y) ∂truncatedJumpKernel data n x) - (rate x).toReal * f x
  rw [hdest_shift]
  dsimp [selfWeight, rate]
  field_simp [hCreal]
  ring

/-- Uniformization supplies every fixed-horizon [BertoinKortchemski2016] truncated Feller model. -/
theorem exists_truncatedFellerModel_uniformized (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (T : ℝ≥0) : Nonempty (TruncatedFellerModel data n T) := by
  let _ : IsMarkovKernel data.P := hdata.1
  obtain ⟨B, hBtop, hB⟩ := truncatedJumpKernel_bounded data n
  let C : ℝ≥0∞ := B + 1
  have hC0 : C ≠ 0 := by simp [C]
  have hCtop : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hBtop, ENNReal.one_ne_top⟩
  have hq : ∀ x, truncatedJumpKernel data n x univ ≤ C := by
    intro x
    exact (hB x).trans (le_add_of_nonneg_right bot_le)
  let _ : IsMarkovKernel (paddedJumpKernel data n C) :=
    isMarkovKernel_paddedJumpKernel data n hC0 hCtop hq
  obtain ⟨S, A, hcore, hA, hpath⟩ := exists_uniformized_feller_model
    (paddedJumpKernel data n C) C.toNNReal (paddedKernel_preservesC0 data hdata n hC0 hCtop hq)
  obtain ⟨P, hP⟩ := hpath T
  exact ⟨{
    semigroup := S
    path := P
    generator := A
    core := { semigroup_derivative := fun f _ => hcore.semigroup_derivative f Submodule.mem_top }
    generator_eq := by
      intro f hf x
      rw [hA f x]
      simpa only [ENNReal.coe_toNNReal_eq_toReal] using
        paddedGenerator_formula data hdata n hC0 hCtop hq f x }⟩


end LogJumpApproximation
end BGW.Probability.TimeChange
