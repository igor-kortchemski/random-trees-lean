/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.FiniteGeneration
public import BGW.StableTrees.Survival

/-!
# Auxiliary normalized-generation identities

Private measure and generating-function conversions for the survived-generation interfaces.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open BGW BGW.LocallyFinite
open BGW.StableTrees BGW.StableTrees.Survival
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.SurvivedGenerationTailAux

private theorem ordinary_generation_pgf (μ : PMF ℕ) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ.toMeasure) =
      ((BGW.offspringGF μ.toMeasure)^[n] (ENNReal.ofReal s)).toReal := by
  have hm : Measurable (fun T : Tree => s ^ BGW.LocallyFinite.generationSize T n) :=
    (measurable_of_countable _).comp (measurable_generationSize n)
  have hb : ∀ T : Tree, ‖s ^ BGW.LocallyFinite.generationSize T n‖ ≤ (1 : ℝ) := by
    intro T
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 _)]
    exact pow_le_one₀ hs0 hs1
  have hi : Integrable (fun T : Tree => s ^ BGW.LocallyFinite.generationSize T n)
      (bienaymeLaw μ.toMeasure) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  have hreal := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => pow_nonneg hs0 _)
  simp_rw [ENNReal.ofReal_pow hs0] at hreal
  rw [lintegral_pow_generationSize] at hreal
  calc
    _ = (ENNReal.ofReal (∫ T, s ^ BGW.LocallyFinite.generationSize T n
        ∂bienaymeLaw μ.toMeasure)).toReal :=
      (ENNReal.toReal_ofReal (integral_nonneg fun _ => pow_nonneg hs0 _)).symm
    _ = _ := by rw [hreal]

private theorem cond_generation_laplace_eq_pgf (μ : PMF ℕ) (n : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) (hp : 0 < survivalProb μ n) :
    (∫ T, Real.exp (-lam * (survivalProb μ n *
        (BGW.LocallyFinite.generationSize T n : ℝ)))
        ∂((bienaymeLaw μ.toMeasure)[|BGW.LocallyFinite.survivalEvent n])) =
      (((BGW.offspringGF μ.toMeasure)^[n]
          (ENNReal.ofReal (Real.exp (-lam * survivalProb μ n)))).toReal -
        (1 - survivalProb μ n)) / survivalProb μ n := by
  have hp0 : 0 ≤ survivalProb μ n := hp.le
  have hs0 : 0 ≤ Real.exp (-lam * survivalProb μ n) := (Real.exp_pos _).le
  have hs1 : Real.exp (-lam * survivalProb μ n) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hp0
  have hpG := ordinary_generation_pgf μ n (s := Real.exp (-lam * survivalProb μ n)) hs0 hs1
  rw [show ((bienaymeLaw μ.toMeasure)[|BGW.LocallyFinite.survivalEvent n]) =
    (bienaymeLaw μ.toMeasure (BGW.LocallyFinite.survivalEvent n))⁻¹ •
      (bienaymeLaw μ.toMeasure).restrict (BGW.LocallyFinite.survivalEvent n) from rfl]
  rw [integral_smul_measure, smul_eq_mul]
  have hE : MeasurableSet (BGW.LocallyFinite.survivalEvent n) :=
    BGW.LocallyFinite.measurableSet_survivalEvent n
  have hm : Measurable (fun T : Tree =>
      Real.exp (-lam * (survivalProb μ n *
        (BGW.LocallyFinite.generationSize T n : ℝ)))) := by
    exact (measurable_const.mul (measurable_const.mul
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_generationSize n)))).exp
  have hb : ∀ T : Tree, ‖Real.exp (-lam * (survivalProb μ n *
      (BGW.LocallyFinite.generationSize T n : ℝ)))‖ ≤ (1 : ℝ) := by
    intro T
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
      (mul_nonneg hp0 (Nat.cast_nonneg _))
  have hi : Integrable (fun T : Tree =>
      Real.exp (-lam * (survivalProb μ n *
        (BGW.LocallyFinite.generationSize T n : ℝ)))) (bienaymeLaw μ.toMeasure) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  have hsurv : (∫ T in BGW.LocallyFinite.survivalEvent n,
      Real.exp (-lam * (survivalProb μ n *
        (BGW.LocallyFinite.generationSize T n : ℝ))) ∂bienaymeLaw μ.toMeasure) =
      (∫ T, (Real.exp (-lam * survivalProb μ n)) ^ BGW.LocallyFinite.generationSize T n
        ∂bienaymeLaw μ.toMeasure) - (1 - survivalProb μ n) := by
    have hext : (∫ T in (BGW.LocallyFinite.survivalEvent n)ᶜ,
        Real.exp (-lam * (survivalProb μ n *
          (BGW.LocallyFinite.generationSize T n : ℝ))) ∂bienaymeLaw μ.toMeasure) =
        1 - survivalProb μ n := by
      rw [BGW.LocallyFinite.survivalEvent_eq_compl_extinctBy, compl_compl]
      calc
        _ = ∫ _T in BGW.LocallyFinite.extinctBy n, (1 : ℝ) ∂bienaymeLaw μ.toMeasure := by
          apply setIntegral_congr_fun (BGW.LocallyFinite.measurableSet_extinctBy n)
          intro T hT
          have hz := (BGW.LocallyFinite.generationSize_eq_zero_iff T n).mpr hT
          simp [hz]
        _ = (bienaymeLaw μ.toMeasure).real (BGW.LocallyFinite.extinctBy n) := by
          simp [measureReal_def]
        _ = 1 - survivalProb μ n := by
          have hpEq := probReal_compl_eq_one_sub
            (μ := bienaymeLaw μ.toMeasure) (BGW.LocallyFinite.measurableSet_extinctBy n)
          rw [survivalProb]
          linarith [hpEq]
    have hpow (T : Tree) :
        (Real.exp (-lam * survivalProb μ n)) ^ BGW.LocallyFinite.generationSize T n =
          Real.exp (-lam * (survivalProb μ n *
            (BGW.LocallyFinite.generationSize T n : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow]
    have hadd := integral_add_compl hE hi
    linarith
  have hmass : bienaymeLaw μ.toMeasure (BGW.LocallyFinite.survivalEvent n) =
      ENNReal.ofReal (survivalProb μ n) := by
    rw [BGW.LocallyFinite.survivalEvent_eq_compl_extinctBy]
    change _ = ENNReal.ofReal ((bienaymeLaw μ.toMeasure) (BGW.LocallyFinite.extinctBy n)ᶜ).toReal
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hsurv, hmass, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0]
  rw [hpG, div_eq_mul_inv, mul_comm]

end BGW.Spine.SurvivedGenerationTailAux
