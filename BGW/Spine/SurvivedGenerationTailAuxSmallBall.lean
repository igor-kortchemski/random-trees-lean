/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.SurvivedGenerationTailAux

/-!
# Auxiliary Laplace-to-small-ball conversion

Private positivity and truncation arguments for normalized Kesten generations.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open BGW BGW.LocallyFinite
open BGW.StableTrees BGW.StableTrees.Survival
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.SurvivedGenerationTailSmallBall

private theorem treeLaw_generation_size_ne_zero_ae (μ : PMF ℕ)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (g : ℕ) :
    ∀ᵐ T ∂treeLaw μ.toMeasure hm0 hmfin,
      BGW.LocallyFinite.generationSize T g ≠ 0 := by
  let z : PlaneTree → ℝ≥0∞ := fun t => if t.generationSize g = 0 then 1 else 0
  have hdensity := lintegral_truncate μ.toMeasure hm0 hmfin g z
  have hright : (∫⁻ T, (BGW.LocallyFinite.generationSize T g : ℝ≥0∞) *
      z (truncate g T) ∂bienaymeLaw μ.toMeasure) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with T
    by_cases hz : BGW.LocallyFinite.generationSize T g = 0
    · simp [hz]
    · simp [z, hz, generationSize_truncate T (le_refl g)]
  rw [hright] at hdensity
  have hzero : (∫⁻ T, z (truncate g T) ∂treeLaw μ.toMeasure hm0 hmfin) = 0 :=
    (mul_eq_zero.mp hdensity).resolve_left (pow_ne_zero _ hm0)
  have hE : MeasurableSet {T : Tree | BGW.LocallyFinite.generationSize T g = 0} :=
    measurable_generationSize g (measurableSet_singleton 0)
  have heq : (fun T : Tree => z (truncate g T)) =
      {T : Tree | BGW.LocallyFinite.generationSize T g = 0}.indicator (fun _ => 1) := by
    funext T
    by_cases hT : BGW.LocallyFinite.generationSize T g = 0
    · simp [z, hT, Set.indicator, generationSize_truncate T (le_refl g)]
    · simp [z, hT, Set.indicator, generationSize_truncate T (le_refl g)]
  rw [heq, lintegral_indicator hE] at hzero
  have hmeasure : treeLaw μ.toMeasure hm0 hmfin
      {T : Tree | BGW.LocallyFinite.generationSize T g = 0} = 0 := by
    simpa using hzero
  exact ae_iff.2 (by simpa only [Set.mem_ofPred_eq, not_not] using hmeasure)

private theorem smallBall_of_decay {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {β : ℝ} (hβ0 : 0 < β)
    (hdecay : ∃ C lam₀ : ℝ, 0 < C ∧ 0 < lam₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ lam : ℝ, lam₀ ≤ lam → lam ≤ (survivalProb μ n)⁻¹ →
        (∫ T, Real.exp (-lam * (survivalProb μ n *
          (BGW.LocallyFinite.generationSize T n : ℝ)))
          ∂treeLaw μ.toMeasure hm0 hmfin) ≤ C / lam ^ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      (treeLaw μ.toMeasure hm0 hmfin).real
        {T | survivalProb μ n * (BGW.LocallyFinite.generationSize T n : ℝ) ≤ x} ≤
          C * x ^ β := by
  obtain ⟨B, lam₀, hB, hlam₀, N, hdecay⟩ := hdecay
  let F := ∑ n ∈ Finset.range N, (survivalProb μ n) ^ (-β)
  let C := Real.exp 1 * B + lam₀ ^ β + F
  have hF : 0 ≤ F := Finset.sum_nonneg fun n _ => Real.rpow_nonneg
    (survivalProb_mem_Icc μ n).1 _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n hn x hx => ?_⟩
  let p := survivalProb μ n
  let Y : Tree → ℝ := fun T => p * (BGW.LocallyFinite.generationSize T n : ℝ)
  let ν := treeLaw μ.toMeasure hm0 hmfin
  let A : Set Tree := {T | Y T ≤ x}
  have hp : 0 < p := survivalProb_pos h.critical h.nondegenerate n
  have hY : Measurable Y := measurable_const.mul
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_generationSize n))
  have hA : MeasurableSet A := hY measurableSet_Iic
  have hY0 : ∀ T, 0 ≤ Y T := fun T => mul_nonneg hp.le (Nat.cast_nonneg _)
  change ν.real A ≤ C * x ^ β
  have hglobalE : Real.exp 1 * B * x ^ β ≤ C * x ^ β := by
    dsimp [C]
    have hh : Real.exp 1 * B * x ^ β ≤ (Real.exp 1 * B + lam₀ ^ β + F) * x ^ β := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx _)
      exact (le_add_of_nonneg_right (Real.rpow_nonneg hlam₀.le β)).trans
        (le_add_of_nonneg_right hF)
    exact hh
  have hglobalLarge : lam₀ ^ β * x ^ β ≤ C * x ^ β := by
    dsimp [C]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx _)
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ Real.exp 1 * B)).trans
      (le_add_of_nonneg_right hF)
  have hglobalF (n : ℕ) (hnN : n < N) :
      (survivalProb μ n) ^ (-β) * x ^ β ≤ C * x ^ β := by
    dsimp [C]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx _)
    have hpiece : (survivalProb μ n) ^ (-β) ≤ F := by
      apply Finset.single_le_sum (fun i _ => Real.rpow_nonneg
        (survivalProb_mem_Icc μ i).1 _)
      exact Finset.mem_range.mpr hnN
    exact hpiece.trans (le_add_of_nonneg_left (by positivity : 0 ≤ Real.exp 1 * B + lam₀ ^ β))
  by_cases hxp : x < p
  · have hae : ∀ᵐ T ∂ν, T ∉ A := by
      filter_upwards [treeLaw_generation_size_ne_zero_ae μ hm0 hmfin n] with T hT hTA
      change Y T ≤ x at hTA
      have hpZ : p ≤ Y T := by
        dsimp [Y]
        apply le_mul_of_one_le_right hp.le
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hT
      have hlt : x < Y T := hxp.trans_le hpZ
      exact (not_le_of_gt hlt) hTA
    have hz : ν A = 0 := by
      simpa only [Set.mem_ofPred_eq, not_not, Set.ofPred_mem_eq] using ae_iff.1 hae
    rw [measureReal_def, hz]
    positivity
  have hpx : p ≤ x := le_of_not_gt hxp
  by_cases hxlam : x ≤ 1 / lam₀
  · by_cases hnN : N ≤ n
    · have hx0 : 0 < x := hp.trans_le hpx
      have hlam : lam₀ ≤ x⁻¹ := by
        rw [le_inv_comm₀ hlam₀ hx0]
        simpa only [one_div] using hxlam
      have hlamp : x⁻¹ ≤ p⁻¹ := inv_anti₀ hp hpx
      have hdec := hdecay n hnN x⁻¹ hlam hlamp
      have hEx : Integrable (fun T : Tree => Real.exp (-x⁻¹ * Y T)) ν := by
        apply (integrable_const (1 : ℝ)).mono'
        · exact (measurable_const.mul hY).exp.aestronglyMeasurable
        · filter_upwards [] with T
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          apply Real.exp_le_one_iff.mpr
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hx0.le))
            (hY0 T)
      have hmark : ν.real A ≤ Real.exp 1 *
          ∫ T, Real.exp (-x⁻¹ * Y T) ∂ν := by
        rw [← integral_indicator_one hA, ← integral_const_mul]
        apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator hA)
          (hEx.const_mul (Real.exp 1))
        filter_upwards [] with T
        by_cases hT : T ∈ A
        · rw [Set.indicator_of_mem hT]
          have hYT : Y T ≤ x := hT
          have hexp : Real.exp (-1 : ℝ) ≤ Real.exp (-x⁻¹ * Y T) := by
            apply Real.exp_le_exp.mpr
            have hh : x⁻¹ * Y T ≤ 1 := by
              rw [inv_mul_eq_div, div_le_one hx0]
              exact hYT
            linarith
          have heq : (1 : ℝ) = Real.exp 1 * Real.exp (-1 : ℝ) := by
            rw [← Real.exp_add]
            simp
          exact heq.le.trans (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le)
        · rw [Set.indicator_of_notMem hT]
          positivity
      have hdec' : (∫ T, Real.exp (-x⁻¹ * Y T) ∂ν) ≤ B * x ^ β := by
        apply hdec.trans_eq
        simp only [Real.inv_rpow hx0.le, div_inv_eq_mul]
      calc
        _ ≤ Real.exp 1 * (B * x ^ β) := hmark.trans
          (mul_le_mul_of_nonneg_left hdec' (Real.exp_pos _).le)
        _ = Real.exp 1 * B * x ^ β := by ring
        _ ≤ _ := hglobalE
    · have hnlt : n < N := by omega
      have hbound : 1 ≤ (survivalProb μ n) ^ (-β) * x ^ β := by
        calc
          1 = (survivalProb μ n) ^ β / (survivalProb μ n) ^ β :=
            (div_self (Real.rpow_pos_of_pos hp β).ne').symm
          _ ≤ x ^ β / (survivalProb μ n) ^ β :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow hp.le hpx hβ0.le)
              (Real.rpow_pos_of_pos hp β).le
          _ = _ := by rw [Real.rpow_neg hp.le]; ring
      exact measureReal_le_one.trans (hbound.trans (hglobalF n hnlt))
  · have hxlam' : 1 / lam₀ < x := lt_of_not_ge hxlam
    have hlargex : 1 ≤ lam₀ * x := by
      have hh := (div_lt_iff₀ hlam₀).1 hxlam'
      nlinarith
    have hbound : 1 ≤ lam₀ ^ β * x ^ β := by
      rw [← Real.mul_rpow hlam₀.le hx]
      exact Real.one_le_rpow hlargex hβ0.le
    exact measureReal_le_one.trans (hbound.trans hglobalLarge)

end BGW.Spine.SurvivedGenerationTailSmallBall
