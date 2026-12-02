/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxSample
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExhaustion
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxThreshold
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExit
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Exponential mass of the common reverse-spine sample -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

private theorem tsum_option_add (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {α : Type*} (g : Option α → ℝ≥0∞) :
    ∑' u, g u = g none + ∑' u : α, g (some u) := by
  let e : α ≃ ↥(({none} : Set (Option α))ᶜ) :=
    ⟨fun u => ⟨some u, by simp⟩,
      fun u => u.val.get (by
        have h : u.val ≠ none := u.property
        cases hu : u.val <;> simp_all),
      fun u => rfl,
      fun u => by
        obtain ⟨_ | u, h⟩ := u
        · exact (h rfl).elim
        · rfl⟩
  rw [← ENNReal.summable.tsum_add_tsum_compl
    (s := ({none} : Set (Option α))) ENNReal.summable]
  have hs : (∑' u : ({none} : Set (Option α)), g u.val) = g none := by
    rw [tsum_eq_single ⟨none, rfl⟩]
    intro u hu
    exact (hu (Subtype.ext u.property)).elim
  rw [hs]
  exact congrArg (g none + ·) (e.tsum_eq (fun u => g u.val)).symm

private theorem lintegral_spineMeasure_atoms (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (κ :
  Option ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂spineMeasure _d₀ _hd₀ κ q) = ∑' u : ReverseSpineAtom,
      if reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u ∧
          (∀ c, κ = some c → reverseSpineGood _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1
            q.2.2 c u)
      then g (reverseSpineOvershoot _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u)
        else
        0 := by
  rw [spineMeasure, reverseSpineMeasure, lintegral_sum_measure]
  apply tsum_congr
  intro u
  split_ifs
  · exact lintegral_dirac' _ hg
  · exact lintegral_zero_measure _

private theorem lintegral_nonkilledExitMeasure_address (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ)
    (a : ℝ) (ω : ReproductionField) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂nonkilledExitMeasure _d₀ _hd₀ κ a ω) =
      ∑' u : Address, if Present (tree ω) u ∧ nonkilledExitWeight _d₀ _hd₀ κ a ω u then
        g (position a ω u - 1) else 0 := by
  rw [lintegral_nonkilledExitMeasure _d₀ _hd₀ κ a ω g hg]
  let F (n : ℕ) (u : Address) :=
    if u ∈ (generation (tree ω) n).filter (nonkilledExitWeight _d₀ _hd₀ κ a ω) then
      g (position a ω u - 1) else 0
  have hsum : (∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter
      (nonkilledExitWeight _d₀ _hd₀ κ a ω), g (position a ω u - 1)) = ∑' n, ∑' u, F n u := by
    refine tsum_congr fun n => ?_
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro u
    simp only [F, Set.indicator_apply, Finset.mem_coe]
  rw [hsum, ENNReal.tsum_comm]
  apply tsum_congr
  intro u
  rw [tsum_eq_single u.length]
  · simp [F, mem_generation]
  · intro n hn
    simp [F, mem_generation, Ne.symm hn]

private theorem lintegral_spineMeasure_none (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (g :
  ℝ →
  ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ y, g y ∂spineMeasure _d₀ _hd₀ none q) =
      g (reverseSpineTime _d₀ _hd₀ q.1) +
      ∑' kj : ℕ × ℕ, if reverseSpineSiblingActive _d₀ _hd₀ q.2.1 kj then
        ∫⁻ y, g y ∂nonkilledHighBarrierOvershootMeasure 1
          (reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj) (q.2.2
            kj)
      else 0 := by
  rw [lintegral_spineMeasure_atoms _d₀ _hd₀ q none g hg, tsum_option_add _d₀ _hd₀,
    ENNReal.tsum_prod']
  simp only [reverseSpineExit, reverseSpineOvershoot, reduceCtorEq, false_implies,
    implies_true,
    and_true, ite_true]
  congr 1
  apply tsum_congr
  intro kj
  by_cases hj : reverseSpineSiblingActive _d₀ _hd₀ q.2.1 kj
  · have he := lintegral_nonkilledExitMeasure_address _d₀ _hd₀ none
      (reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj) (q.2.2 kj)
        g hg
    rw [nonkilledExitMeasure] at he
    rw [ite_eq_left hj, he]
    apply tsum_congr
    intro u
    by_cases h : Present (tree (q.2.2 kj)) u ∧
        nonkilledExitAt _d₀ _hd₀ (reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1)
          q.1.2
          q.2.1 kj)
          (q.2.2 kj) u <;> simp [hj, nonkilledExitWeight, h]
  · simp [hj]

private theorem spineMeasure_expMass_ne_top (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData)
    (h : reverseSpineSiblingExpMass _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 ≠ ⊤)
      :
    (∫⁻ y, ENNReal.ofReal (spineExp _d₀ _hd₀ y) ∂spineMeasure _d₀ _hd₀ none q) ≠ ⊤ := by
  rw [lintegral_spineMeasure_none _d₀ _hd₀ q _ (measurable_spineExp _d₀ _hd₀).ennreal_ofReal]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, h⟩

private theorem spineMeasure_univ_le_expMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData)
    (hT : 0 < reverseSpineTime _d₀ _hd₀ q.1) :
    spineMeasure _d₀ _hd₀ none q Set.univ ≤
      ∫⁻ y, ENNReal.ofReal (spineExp _d₀ _hd₀ y) ∂spineMeasure _d₀ _hd₀ none q := by
  let μ := spineMeasure _d₀ _hd₀ none q
  have h := reverseSpineMeasure_Iic_zero _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) hT
    q.1.2 q.2.1 q.2.2 none
  have hs : ∀ᵐ y ∂μ, 0 ≤ y :=
    (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hy => le_of_lt (lt_of_not_ge hy)
  rw [← lintegral_one]
  apply lintegral_mono_ae
  filter_upwards [hs] with y hy
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.one_le_exp
  exact mul_nonneg ((criticalDaryLaw_isCriticalLaw _d₀ _hd₀).params.rho_pos).le hy

private theorem spineSample_fullMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (hT : 0 <
  reverseSpineTime _d₀ _hd₀ q.1)
    (h : reverseSpineSiblingExpMass _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 ≠ ⊤)
      :
    IsFiniteMeasure (spineSample _d₀ _hd₀ q).1.1 ∧ 1 ≤ (spineSample _d₀ _hd₀ q).2 ∧
      Integrable (spineExp _d₀ _hd₀) (spineSample _d₀ _hd₀ q).1.1 ∧
      (spineSample _d₀ _hd₀ q).2 = ∫ y, spineExp _d₀ _hd₀ y ∂(spineSample _d₀ _hd₀ q).1.1 := by
  let μ := spineMeasure _d₀ _hd₀ none q
  have hf := spineMeasure_expMass_ne_top _d₀ _hd₀ q h
  have hμ : IsFiniteMeasure μ :=
    ⟨lt_of_le_of_lt (spineMeasure_univ_le_expMass _d₀ _hd₀ q hT) hf.lt_top⟩
  have hnorm : ∀ᵐ y ∂μ, 0 ≤ spineExp _d₀ _hd₀ y :=
    Eventually.of_forall fun y => Real.exp_nonneg _
  have hI : Integrable (spineExp _d₀ _hd₀) μ :=
    ⟨(measurable_spineExp _d₀ _hd₀).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnorm).mpr hf.lt_top⟩
  refine ⟨hμ, ?_, hI, ?_⟩
  · dsimp only [spineSample]
    rw [← ENNReal.toReal_one]
    apply ENNReal.toReal_mono hf
    rw [lintegral_spineMeasure_none _d₀ _hd₀ q _ (measurable_spineExp _d₀ _hd₀).ennreal_ofReal]
    refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg ((criticalDaryLaw_isCriticalLaw _d₀ _hd₀).params.rho_pos).le hT.le))
  · change (∫⁻ y, ENNReal.ofReal (spineExp _d₀ _hd₀ y) ∂μ).toReal = ∫ y, spineExp _d₀ _hd₀ y ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnorm,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnorm)]

private theorem spineSample_source_properties (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData)
    (hT : 0 < reverseSpineTime _d₀ _hd₀ q.1)
    (hB : BddAbove (Set.range (markedThreshold _d₀ _hd₀ q)))
    (hfin : reverseSpineSiblingExpMass _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 ≠
      ⊤) :
    let p := spineSample _d₀ _hd₀ q
    p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧
      (∀ A : Set ℝ, MeasurableSet A →
        (∃ n : ℕ, p.1.1 A = (n : ℝ≥0∞)) ∨ p.1.1 A = ⊤) ∧
      (∀ c : ℝ, 1 ≤ c →
        p.1.2.1 c (Set.Iic 0) = 0 ∧
        (∀ A : Set ℝ, MeasurableSet A →
          (∃ n : ℕ, p.1.2.1 c A = (n : ℝ≥0∞)) ∨ p.1.2.1 c A = ⊤) ∧
        p.1.2.1 c ≤ p.1.1) ∧
      (∀ A : Set ℝ, MeasurableSet A →
        Tendsto (fun c : ℝ => p.1.2.1 c A) atTop (𝓝 (p.1.1 A))) ∧
      0 < p.2 ∧ Integrable (spineExp _d₀ _hd₀) p.1.1 ∧ p.2 = ∫ y, spineExp _d₀ _hd₀ y ∂p.1.1 := by
  obtain ⟨hμ, hMass, hI, hEq⟩ := spineSample_fullMass _d₀ _hd₀ q hT hfin
  let _ := hμ
  refine ⟨reverseSpineMeasure_Iic_zero _d₀ _hd₀ _ hT _ _ _ none, inferInstance,
    fun _ hA => reverseSpineMeasure_count _d₀ _hd₀ _ _ _ _ none hA, ?_, ?_,
    zero_lt_one.trans_le hMass, hI, hEq⟩
  · intro c hc
    change spineMeasure _d₀ _hd₀ (some (max 1 c)) q (Set.Iic 0) = 0 ∧ _ ∧ _
    simp only [spineSample, max_eq_right hc]
    exact ⟨reverseSpineMeasure_Iic_zero _d₀ _hd₀ _ hT _ _ _ (some c),
      fun _ hA => reverseSpineMeasure_count _d₀ _hd₀ _ _ _ _ (some c) hA,
      reverseSpineMeasure_good_le _d₀ _hd₀ _ _ _ _ c⟩
  · intro A hA
    refine (tendsto_reverseSpineMeasure_good _d₀ _hd₀ _ _ _ _ hB hA).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
    simp [spineSample, spineMeasure, max_eq_right hc]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
