/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Moment estimates for probability laws

The layer-cake formula bounds moments by polynomial tails. Truncation transfers
expectations of continuous nonnegative functions under a uniform second-moment bound.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.Combinatorics.Dissection.MomentsAuxIntegrals

/-- A uniform polynomial tail of order one above the requested moment controls that moment. -/
theorem exists_integral_rpow_bound_of_tail {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (f : Ω → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      (∀ s : ℝ, 0 < s → μ {x | s ≤ f x} ≤ ENNReal.ofReal (C / s ^ (r + 1))) →
      Integrable (fun x => f x ^ r) μ ∧ (∫ x, f x ^ r ∂μ) ≤ K := by
  let g : ℝ → ℝ := fun s => if s ≤ 1 then s ^ (r - 1) else C * s ^ (-2 : ℝ)
  have gI₁ : IntegrableOn g (Set.Ioc (0 : ℝ) 1) := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (r - 1)) (Set.Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).2
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith))
    apply hi.congr_fun
    · intro x hx
      simp [g, hx.2]
    · exact measurableSet_Ioc
  have gI₂ : IntegrableOn g (Set.Ioi (1 : ℝ)) := by
    have hi : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    apply hi.congr_fun
    · intro x hx
      have h : ¬ x ≤ 1 := not_le_of_gt hx
      simp [g, h]
    · exact measurableSet_Ioi
  have hset : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact zero_lt_one.trans h
    · intro hs
      by_cases h : s ≤ 1
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have gI : IntegrableOn g (Set.Ioi (0 : ℝ)) := hset ▸ gI₁.union gI₂
  let Z := ENNReal.ofReal r * (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t))
  have hg0 : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    unfold g
    split_ifs <;> positivity
  have hZ : Z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((hasFiniteIntegral_iff_ofReal hg0).mp gI.hasFiniteIntegral).ne
  refine ⟨Z.toReal + 1, by positivity, ?_⟩
  intro Ω m μ inst f hf hf0 htail
  have hh : (∫⁻ x, ENNReal.ofReal (f x ^ r) ∂μ) ≤ Z := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (Eventually.of_forall hf0) hf.aemeasurable hr]
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    by_cases hsmall : t ≤ 1
    · simp only [g, hsmall, ↓reduceIte]
      exact mul_le_of_le_one_left' (prob_le_one : μ {x | t ≤ f x} ≤ 1)
    · simp only [g, hsmall, ↓reduceIte]
      calc
        _ ≤ ENNReal.ofReal (C / t ^ (r + 1)) * ENNReal.ofReal (t ^ (r - 1)) :=
          mul_le_mul_left (htail t ht) _
        _ = ENNReal.ofReal (C * t ^ (-2 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc
            (C / t ^ (r + 1)) * t ^ (r - 1) =
                C * (t ^ (r - 1) / t ^ (r + 1)) := by ring
            _ = _ := by
              rw [← Real.rpow_sub ht, show r - 1 - (r + 1) = -2 by ring]
  have hm : AEStronglyMeasurable (fun x => f x ^ r) μ :=
    (hf.pow measurable_const).aestronglyMeasurable
  have hn : 0 ≤ᵐ[μ] (fun x => f x ^ r) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (hf0 x) r
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hn]
    exact hh.trans_lt (lt_top_iff_ne_top.mpr hZ)
  · rw [integral_eq_lintegral_of_nonneg_ae hn hm]
    exact (ENNReal.toReal_mono hZ hh).trans (by linarith)

/-- Weak convergence preserves the integral of a continuous nonnegative function whose
second moments have one finite bound along the approximating sequence. -/
theorem tendsto_integral_of_uniform_square
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (ν : ℕ → ProbabilityMeasure Ω) (ν₀ : ProbabilityMeasure Ω)
    (hν : Tendsto ν atTop (𝓝 ν₀))
    (F : Ω → ℝ) (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) {C : ℝ} (hC : 0 ≤ C)
    (hInt : ∀ k, Integrable (fun x => F x ^ 2) (ν k : Measure Ω))
    (hBound : ∀ k, (∫ x, F x ^ 2 ∂(ν k : Measure Ω)) ≤ C) :
    (∀ k, Integrable F (ν k : Measure Ω)) ∧ Integrable F (ν₀ : Measure Ω) ∧
      Tendsto (fun k => ∫ x, F x ∂(ν k : Measure Ω)) atTop
        (𝓝 (∫ x, F x ∂(ν₀ : Measure Ω))) := by
  let trunc (H : Ω → ℝ) (hH : Continuous H) (hH0 : ∀ x, 0 ≤ H x) (N : ℕ) :
      BoundedContinuousFunction Ω ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => min (H x) N, hH.min continuous_const⟩ N
      (fun x y => by
        change dist (min (H x) (N : ℝ)) (min (H y) (N : ℝ)) ≤ (N : ℝ)
        rw [Real.dist_eq, abs_le]
        have hx : 0 ≤ min (H x) (N : ℝ) := le_min (hH0 x) (by positivity)
        have hy : 0 ≤ min (H y) (N : ℝ) := le_min (hH0 y) (by positivity)
        constructor <;> linarith [min_le_right (H x) (N : ℝ), min_le_right (H y) (N : ℝ)])
  let G := fun x => F x ^ 2
  have hG : Continuous G := hF.pow 2
  have hG0 (x : Ω) : 0 ≤ G x := sq_nonneg _
  have hw (B : BoundedContinuousFunction Ω ℝ) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) B
  have hlimBound (N : ℕ) : (∫ x, trunc G hG hG0 N x ∂(ν₀ : Measure Ω)) ≤ C := by
    apply le_of_tendsto' (hw _)
    intro k
    exact (integral_mono ((trunc G hG hG0 N).integrable (μ := (ν k : Measure Ω))) (hInt k)
      (fun x => min_le_left (G x) (N : ℝ))).trans (hBound k)
  have hl (N : ℕ) : (∫⁻ x, ENNReal.ofReal (min (G x) N) ∂(ν₀ : Measure Ω)) ≤
      ENNReal.ofReal C := by
    have hmn : ∀ᵐ x ∂(ν₀ : Measure Ω), 0 ≤ min (G x) (N : ℝ) :=
      Eventually.of_forall fun x => le_min (hG0 x) (by positivity)
    change (∫⁻ x, ENNReal.ofReal (trunc G hG hG0 N x) ∂(ν₀ : Measure Ω)) ≤ _
    have hi := (trunc G hG hG0 N).integrable (μ := (ν₀ : Measure Ω))
    rw [← ofReal_integral_eq_lintegral_ofReal hi hmn]
    exact ENNReal.ofReal_le_ofReal (hlimBound N)
  have hsup : (fun x => ENNReal.ofReal (G x)) =
      fun x => ⨆ N : ℕ, ENNReal.ofReal (min (G x) N) := by
    funext x
    apply le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨N, hN⟩ := exists_nat_ge (G x)
    exact (le_iSup (fun N : ℕ => ENNReal.ofReal (min (G x) N)) N).trans' (by rw [min_eq_left hN])
  have hlin : (∫⁻ x, ENNReal.ofReal (G x) ∂(ν₀ : Measure Ω)) ≤ ENNReal.ofReal C := by
    rw [hsup, lintegral_iSup]
    · exact iSup_le hl
    · intro N
      exact (hG.measurable.min measurable_const).ennreal_ofReal
    · intro i j hij x
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij))
  have hGI : Integrable G (ν₀ : Measure Ω) := by
    refine ⟨hG.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hGC : (∫ x, G x ∂(ν₀ : Measure Ω)) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG0)
      hG.measurable.aestronglyMeasurable]
    simpa [hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  have hFI (μ : ProbabilityMeasure Ω) (hi : Integrable G (μ : Measure Ω)) :
      Integrable F (μ : Measure Ω) := by
    apply ((integrable_const (1 : ℝ)).add hi).mono' hF.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hF0 x)]
      dsimp [G]
      nlinarith [sq_nonneg (F x - 1)]
  refine ⟨fun k => hFI _ (hInt k), hFI _ hGI, ?_⟩
  have herror (μ : ProbabilityMeasure Ω) (hi : Integrable G (μ : Measure Ω))
      (hb : (∫ x, G x ∂(μ : Measure Ω)) ≤ C) (N : ℕ) (hN : 0 < N) :
      |(∫ x, F x ∂(μ : Measure Ω)) - ∫ x, trunc F hF hF0 N x ∂(μ : Measure Ω)| ≤ C / N := by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hTrunc := (trunc F hF hF0 N).integrable (μ := (μ : Measure Ω))
    rw [← integral_sub (hFI _ hi) hTrunc,
      abs_of_nonneg (integral_nonneg fun x => sub_nonneg.mpr (min_le_left _ _))]
    calc
      _ ≤ ∫ x, G x / (N : ℝ) ∂(μ : Measure Ω) := by
        apply integral_mono ((hFI _ hi).sub hTrunc)
          (hi.div_const _)
        intro x
        change F x - min (F x) N ≤ F x ^ 2 / (N : ℝ)
        by_cases hx : F x ≤ N
        · rw [min_eq_left hx, sub_self]
          positivity
        · rw [min_eq_right (le_of_not_ge hx), le_div_iff₀ hN']
          nlinarith [mul_nonneg (hF0 x) (sub_nonneg.mpr (le_of_not_ge hx))]
      _ ≤ _ := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right hb hN'.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * C / ε + 1)
  have hN0 : 0 < N := by
    have h : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast h
  have hsmall : C / (N : ℝ) < ε / 3 := by
    have hmul := (div_lt_iff₀ hε).mp
      (show 3 * C / ε < (N : ℝ) by linarith)
    apply (div_lt_iff₀ (by exact_mod_cast hN0)).mpr
    nlinarith
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hw (trunc F hF hF0 N)) (ε / 3) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  have hk' := hK k hk
  rw [Real.dist_eq] at hk' ⊢
  have ha := herror (ν k) (hInt k) (hBound k) N hN0
  have hb := herror ν₀ hGI hGC N hN0
  have h₁ := (abs_le.mp ha).1
  have h₂ := (abs_le.mp ha).2
  have h₃ := (abs_le.mp hb).1
  have h₄ := (abs_le.mp hb).2
  have h₅ := (abs_lt.mp hk').1
  have h₆ := (abs_lt.mp hk').2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end BGW.Combinatorics.Dissection.MomentsAuxIntegrals
