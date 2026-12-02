/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxProcessBase
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Measurable normalized jump kernel for the [BertoinKortchemski2016] cemetery process

Discrete interpolation indices are handled by measurable countable cases. Destination jumps are
shown measurable through indicator lintegrals, so no uniform global rate bound is required.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private theorem measurable_nat_case {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (g : α → ℕ) (v : ℕ → α → β) (hg : Measurable g)
    (hv : ∀ j, Measurable (v j)) : Measurable (fun x => v (g x) x) := by
  intro s hs
  have heq : (fun x => v (g x) x) ⁻¹' s = ⋃ j, (g ⁻¹' {j}) ∩ (v j ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g x, rfl, h⟩, fun ⟨j, hj, hjx⟩ => hj ▸ hjx⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j => (hg (measurableSet_singleton j)).inter (hv j hs)

private theorem measurable_smul_measure' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {w : α → ℝ≥0∞} {μ : α → Measure β}
    (hw : Measurable w) (hμ : Measurable μ) : Measurable (fun x => w x • μ x) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp hμ)

private theorem measurable_interpFloor (n : ℕ) : Measurable (interpFloor n) :=
  (by fun_prop : Measurable (fun x : ℝ => (n : ℝ) * Real.exp x)).nat_floor

private theorem measurable_interpFraction (n : ℕ) : Measurable (interpFraction n) := by
  apply Measurable.sub (by fun_prop)
  exact (by fun_prop : Measurable (fun j : ℕ => (j : ℝ))).comp (measurable_interpFloor n)

/-- The interpolated increment measures form a measurable family. -/
theorem measurable_interpJumpMeasure (data : LogJumpGeneratorData) (n : ℕ) :
    Measurable (interpJumpMeasure data n) := by
  have hfloor := measurable_interpFloor n
  have hfrac := measurable_interpFraction n
  have hjump (j : ℕ) : Measurable (fun x : ℝ => logRatioJumpLaw data.P j) := measurable_const
  have hμ₀ : Measurable (fun x => logRatioJumpLaw data.P (interpFloor n x)) :=
    measurable_nat_case (interpFloor n) (fun j _ => logRatioJumpLaw data.P j) hfloor hjump
  have hμ₁ : Measurable (fun x => logRatioJumpLaw data.P (interpFloor n x + 1)) := by
    apply measurable_nat_case (fun x => interpFloor n x + 1)
      (fun j _ => logRatioJumpLaw data.P j) (hfloor.add_const 1)
    exact hjump
  have ha : Measurable (fun x => data.a (interpFloor n x)) :=
    measurable_nat_case (interpFloor n) (fun j _ => data.a j) hfloor
      (fun _ => measurable_const)
  have ha₁ : Measurable (fun x => data.a (interpFloor n x + 1)) := by
    apply measurable_nat_case (fun x => interpFloor n x + 1)
      (fun j _ => data.a j) (hfloor.add_const 1)
    exact fun _ => measurable_const
  have hw₀ : Measurable (fun x => ENNReal.ofReal
      ((1 - interpFraction n x) * data.a (interpFloor n x))) :=
    ((measurable_const.sub hfrac).mul ha).ennreal_ofReal
  have hw₁ : Measurable (fun x => ENNReal.ofReal
      (interpFraction n x * data.a (interpFloor n x + 1))) :=
    (hfrac.mul ha₁).ennreal_ofReal
  exact (measurable_smul_measure' hw₀ hμ₀).add (measurable_smul_measure' hw₁ hμ₁)

private theorem measurable_translate_to_top (ν : Measure ℝ) [SFinite ν] :
    Measurable (fun x : ℝ => ν.map (fun y => ((x + y : ℝ) : WithTop ℝ))) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  let κ : Kernel ℝ ℝ := Kernel.const ℝ ν
  have heq : (fun x : ℝ => ν.map (fun y => ((x + y : ℝ) : WithTop ℝ)) s) =
      fun x => ∫⁻ y, s.indicator (fun _ => 1) ((x + y : ℝ) : WithTop ℝ) ∂κ x := by
    funext x
    rw [Measure.map_apply (by fun_prop) hs]
    have hpre : MeasurableSet ((fun y => ((x + y : ℝ) : WithTop ℝ)) ⁻¹' s) :=
      (by fun_prop : Measurable (fun y : ℝ => ((x + y : ℝ) : WithTop ℝ))) hs
    have hind : (fun y => s.indicator (fun _ => (1 : ℝ≥0∞))
        ((x + y : ℝ) : WithTop ℝ)) =
        ((fun y => ((x + y : ℝ) : WithTop ℝ)) ⁻¹' s).indicator (fun _ => 1) := by
      funext y
      simp only [Set.indicator, Set.mem_preimage]
      rfl
    rw [hind, ← setLIntegral_one, ← lintegral_indicator hpre]
    rfl
  rw [heq]
  apply Measurable.lintegral_kernel_prod_right (κ := κ)
  exact (Measurable.indicator measurable_const hs).comp (by fun_prop)

private theorem measurable_interpDestination (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) :
    Measurable (fun x : ℝ => (interpJumpMeasure data n x).map
      (fun y => ((x + y : ℝ) : WithTop ℝ))) := by
  have hfloor := measurable_interpFloor n
  have hfrac := measurable_interpFraction n
  have hfinite (j : ℕ) : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  have heq : (fun x : ℝ => (interpJumpMeasure data n x).map
      (fun y => ((x + y : ℝ) : WithTop ℝ))) = fun x =>
      ENNReal.ofReal ((1 - interpFraction n x) * data.a (interpFloor n x)) •
        (logRatioJumpLaw data.P (interpFloor n x)).map (fun y => ((x + y : ℝ) : WithTop ℝ)) +
      ENNReal.ofReal (interpFraction n x * data.a (interpFloor n x + 1)) •
        (logRatioJumpLaw data.P (interpFloor n x + 1)).map
          (fun y => ((x + y : ℝ) : WithTop ℝ)) := by
    funext x
    have hF : Measurable (fun y => ((x + y : ℝ) : WithTop ℝ)) := by fun_prop
    rw [interpJumpMeasure, Measure.map_add _ _ hF,
      Measure.map_smul _ hF.aemeasurable, Measure.map_smul _ hF.aemeasurable]
  rw [heq]
  apply measurable_nat_case (interpFloor n)
    (fun j x => (ENNReal.ofReal ((1 - interpFraction n x) * data.a j) •
      (logRatioJumpLaw data.P j).map (fun y => ((x + y : ℝ) : WithTop ℝ)) +
      ENNReal.ofReal (interpFraction n x * data.a (j + 1)) •
      (logRatioJumpLaw data.P (j + 1)).map (fun y => ((x + y : ℝ) : WithTop ℝ)))) hfloor
  intro j
  let _ := hfinite j
  let _ := hfinite (j + 1)
  have hw₀ : Measurable (fun x => ENNReal.ofReal
      ((1 - interpFraction n x) * data.a j)) :=
    ((measurable_const.sub hfrac).mul measurable_const).ennreal_ofReal
  have hw₁ : Measurable (fun x => ENNReal.ofReal
      (interpFraction n x * data.a (j + 1))) :=
    (hfrac.mul measurable_const).ennreal_ofReal
  have hmap₀ : Measurable (fun x : ℝ =>
      (logRatioJumpLaw data.P j).map (fun y => ((x + y : ℝ) : WithTop ℝ))) := by
    have heq : (fun x : ℝ => (logRatioJumpLaw data.P j).map
        (fun y => ((x + y : ℝ) : WithTop ℝ))) = fun x =>
      (logRatioJumpLaw data.P j).map (fun y => ((x + y : ℝ) : WithTop ℝ)) := rfl
    exact measurable_translate_to_top (logRatioJumpLaw data.P j)
  have hmap₁ : Measurable (fun x : ℝ =>
      (logRatioJumpLaw data.P (j + 1)).map (fun y => ((x + y : ℝ) : WithTop ℝ))) :=
    measurable_translate_to_top (logRatioJumpLaw data.P (j + 1))
  exact (measurable_smul_measure' hw₀ hmap₀).add (measurable_smul_measure' hw₁ hmap₁)

/-- The cemetery-valued jump measures form a measurable family. -/
theorem measurable_cemeteryJumpMeasure (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) :
    Measurable (cemeteryJumpMeasure data n) := by
  let μ := interpJumpMeasure data n
  have hμ : Measurable μ := measurable_interpJumpMeasure data n
  have hreal : Measurable (fun x : ℝ => (μ x).map
      (fun y => ((x + y : ℝ) : WithTop ℝ))) := measurable_interpDestination data n
  have heq : cemeteryJumpMeasure data n =
      ({⊤} : Set (WithTop ℝ)).piecewise (fun _ => 0)
        (fun z => (μ (z.untopD 0)).map
          (fun y => ((z.untopD 0 + y : ℝ) : WithTop ℝ))) := by
    funext z
    induction z using WithTop.recTopCoe with
    | top => simp [cemeteryJumpMeasure]
    | coe x => rfl
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton ⊤)
    (hreal.comp (WithTop.measurable_untopD 0))

/-- The total cemetery jump rate is measurable. -/
theorem measurable_cemeteryRate (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) :
    Measurable (cemeteryRate data n) := by
  exact (Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_cemeteryJumpMeasure data n)

theorem cemeteryRate_coe (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) :
    cemeteryRate data n (x : WithTop ℝ) = interpJumpMeasure data n x univ := by
  rw [cemeteryRate, cemeteryJumpMeasure]
  exact Measure.map_apply (by fun_prop) MeasurableSet.univ

private theorem cemeteryJump_coe_top (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) :
    cemeteryJumpMeasure data n (x : WithTop ℝ) {⊤} = 0 := by
  rw [cemeteryJumpMeasure]
  change (interpJumpMeasure data n x).map (fun y => ((x + y : ℝ) : WithTop ℝ)) {⊤} = 0
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton ⊤)]
  have hempty : (fun y => ((x + y : ℝ) : WithTop ℝ)) ⁻¹' {⊤} = ∅ := by
    ext y
    simp
  rw [hempty, measure_empty]

private theorem cemeteryRate_top (data : LogJumpGeneratorData) (n : ℕ) :
    cemeteryRate data n ⊤ = 0 := by
  rfl

/-- The normalized [BertoinKortchemski2016] jump kernel, with a Dirac row at zero total rate. -/
noncomputable def normalizedCemeteryKernel (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) :
    Kernel (WithTop ℝ) (WithTop ℝ) where
  toFun z := if cemeteryRate data n z = 0 then Measure.dirac z
    else (cemeteryRate data n z)⁻¹ • cemeteryJumpMeasure data n z
  measurable' := by
    apply Measurable.ite ((measurable_cemeteryRate data n) (measurableSet_singleton 0))
    · exact Measure.measurable_dirac
    · exact measurable_smul_measure' (measurable_cemeteryRate data n).inv
        (measurable_cemeteryJumpMeasure data n)

@[simp] theorem normalizedCemeteryKernel_apply (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) (z : WithTop ℝ) : normalizedCemeteryKernel data n z =
      if cemeteryRate data n z = 0 then Measure.dirac z
      else (cemeteryRate data n z)⁻¹ • cemeteryJumpMeasure data n z := rfl

theorem cemeteryRate_ne_top_of_le {data : LogJumpGeneratorData} {n : ℕ}
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → cemeteryRate data n z ≤ C)
    {z : WithTop ℝ} (hz : cemeteryRate data n z ≠ 0) :
    cemeteryRate data n z ≠ ⊤ := by
  induction z using WithTop.recTopCoe with
  | top => exact (hz (cemeteryRate_top data n)).elim
  | coe x =>
      obtain ⟨C, hC⟩ := hbounded x
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x le_rfl)

/-- Zero rates have Dirac mass one; nonzero finite rates normalize the jump row. -/
theorem isMarkovKernel_normalizedCemeteryKernel (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b →
      cemeteryRate data n z ≤ C) :
    IsMarkovKernel (normalizedCemeteryKernel data n) := by
  constructor
  intro z
  constructor
  rw [normalizedCemeteryKernel_apply]
  by_cases hz : cemeteryRate data n z = 0
  · simp [hz]
  · rw [ite_eq_right hz, Measure.smul_apply]
    change (cemeteryRate data n z)⁻¹ * cemeteryRate data n z = 1
    exact ENNReal.inv_mul_cancel hz (cemeteryRate_ne_top_of_le hbounded hz)

/-- At a finite state the normalized chain never jumps directly to cemetery. The bounded-rate
hypothesis is retained explicitly; under the Markov premise `bounded_cemeteryRate` supplies
it. -/
@[nolint unusedArguments]
theorem normalizedCemeteryKernel_coe_top (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) (_hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b →
      cemeteryRate data n z ≤ C) (x : ℝ) :
    normalizedCemeteryKernel data n (x : WithTop ℝ) {⊤} = 0 := by
  rw [normalizedCemeteryKernel_apply]
  by_cases hz : cemeteryRate data n (x : WithTop ℝ) = 0
  · simp [hz]
  · rw [ite_eq_right hz, Measure.smul_apply, cemeteryJump_coe_top]
    simp

private theorem fraction_nonneg (n : ℕ) (x : ℝ) : 0 ≤ interpFraction n x := by
  have hx : 0 ≤ (n : ℝ) * Real.exp x := by positivity
  exact Nat.zero_le_self_sub_floor hx

private theorem fraction_le_one (n : ℕ) (x : ℝ) : interpFraction n x ≤ 1 :=
  (Nat.self_sub_floor_lt_one ((n : ℝ) * Real.exp x)).le

private theorem ofReal_weight_le {w a : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    ENNReal.ofReal (w * a) ≤ ENNReal.ofReal |a| := by
  apply ENNReal.ofReal_le_ofReal
  calc
    w * a ≤ |w * a| := le_abs_self _
    _ = |w| * |a| := abs_mul _ _
    _ = w * |a| := by rw [abs_of_nonneg hw₀]
    _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right hw₁ (abs_nonneg a)
    _ = |a| := one_mul _

private theorem jumpLaw_univ_le_one (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (j : ℕ) : logRatioJumpLaw data.P j univ ≤ 1 := by
  classical
  by_cases hj : j = 0
  · simp [logRatioJumpLaw, hj]
  · simp only [logRatioJumpLaw, hj, ↓reduceIte]
    rw [Measure.map_apply measurable_from_nat MeasurableSet.univ]
    simp

private theorem floor_mono {n : ℕ} {x b : ℝ} (hx : x ≤ b) :
    interpFloor n x ≤ interpFloor n b := by
  apply Nat.floor_le_floor
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (Nat.cast_nonneg n)

private theorem rate_le_two_sum (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) (x : ℝ) : cemeteryRate data n (x : WithTop ℝ) ≤
      (∑ j ∈ Finset.range (interpFloor n x + 2), ENNReal.ofReal |data.a j|) +
        ∑ j ∈ Finset.range (interpFloor n x + 2), ENNReal.ofReal |data.a j| := by
  let B := ∑ j ∈ Finset.range (interpFloor n x + 2), ENNReal.ofReal |data.a j|
  have hmem {j : ℕ} (hj : j < interpFloor n x + 2) : ENNReal.ofReal |data.a j| ≤ B := by
    dsimp [B]
    exact Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j => ENNReal.ofReal |data.a j|) (Finset.mem_range.2 hj)
  rw [cemeteryRate_coe]
  simp only [interpJumpMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  apply add_le_add
  · calc
      _ ≤ _ * 1 := by gcongr; exact jumpLaw_univ_le_one data _
      _ ≤ B := by
        simpa only [mul_one] using
          (ofReal_weight_le (sub_nonneg.2 (fraction_le_one n x))
            (by linarith [fraction_nonneg n x])).trans (hmem (by omega))
  · calc
      _ ≤ _ * 1 := by gcongr; exact jumpLaw_univ_le_one data _
      _ ≤ B := by
        simpa only [mul_one] using
          (ofReal_weight_le (fraction_nonneg n x) (fraction_le_one n x)).trans
            (hmem (by omega))

/-- The rate is finite and bounded on every lower half-line. -/
theorem bounded_cemeteryRate (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b →
      cemeteryRate data n z ≤ C := by
  intro b
  let B := (∑ j ∈ Finset.range (interpFloor n b + 2), ENNReal.ofReal |data.a j|) +
    ∑ j ∈ Finset.range (interpFloor n b + 2), ENNReal.ofReal |data.a j|
  have hB : B ≠ ⊤ := by
    apply ENNReal.add_ne_top.2
    constructor <;> apply ENNReal.sum_ne_top.2 <;> intro j hj
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  refine ⟨B.toNNReal, fun z hz => ?_⟩
  rw [ENNReal.coe_toNNReal hB]
  apply (rate_le_two_sum data n z).trans
  dsimp [B]
  have hfloor : interpFloor n z ≤ interpFloor n b := floor_mono hz
  have hrange : Finset.range (interpFloor n z + 2) ⊆
      Finset.range (interpFloor n b + 2) :=
    Finset.range_mono (Nat.add_le_add_right hfloor 2)
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg hrange (by intros; positivity))
    (Finset.sum_le_sum_of_subset_of_nonneg hrange (by intros; positivity))

end LogJumpApproximation
end BGW.Probability.TimeChange
