/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftPathTV
public import BGW.Probability.SkorokhodRepresentationReal
import BGW.Probability.RandomWalk.NegativeDriftPathAux
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import Mathlib.MeasureTheory.Function.Floor

/-!
# A common-space coupling for the rescaled big jump
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open BGW.Analysis.RegularVariation

namespace BGW.Probability.RandomWalk

private noncomputable def normalizedTailStepLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  (tailStepLaw ν (γ * (n : ℝ))).map (fun z : ℤ => (z : ℝ) / (n : ℝ))

private theorem tendsto_normalizedTailStepLaw_real_Ici (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hγ : 0 < γ) (hreg : IsRegVaryAtTop (rightTail ν) (-β))
    (Q : ProbabilityMeasure ℝ)
    (hQtail : ∀ x ≥ γ, Q.toMeasure.real (Ici x) = (γ / x) ^ β)
    (x : ℝ) :
    Tendsto (fun n : ℕ => (normalizedTailStepLaw ν γ n).toMeasure.real (Ici x))
      atTop (𝓝 (Q.toMeasure.real (Ici x))) := by
  have hformula (y : ℝ) (hy : γ ≤ y) (n : ℕ) (hn : 0 < n) :
      (normalizedTailStepLaw ν γ n).toMeasure.real (Ici y) =
        rightTail ν (y * (n : ℝ)) / rightTail ν (γ * (n : ℝ)) := by
    have hm : Measurable (fun z : ℤ => (z : ℝ) / (n : ℝ)) := measurable_of_countable _
    rw [normalizedTailStepLaw, ProbabilityMeasure.toMeasure_map, map_measureReal_apply hm
      measurableSet_Ici]
    have he : (fun z : ℤ => (z : ℝ) / (n : ℝ)) ⁻¹' Ici y =
        {z : ℤ | y * n ≤ (z : ℝ)} := by
      ext z
      exact le_div_iff₀ (Nat.cast_pos.mpr hn)
    rw [he]
    exact cond_real_tail_ratio ν (tail_ne_zero ν hreg _)
      (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg n))
  by_cases hx : γ ≤ x
  · rw [hQtail x hx]
    have hlim := tendsto_regVary_linear_ratio hreg hγ (hγ.trans_le hx)
    have he : (x / γ) ^ (-β) = (γ / x) ^ β := by
      rw [Real.rpow_neg (div_nonneg (hγ.trans_le hx).le hγ.le),
        ← Real.inv_rpow (div_nonneg (hγ.trans_le hx).le hγ.le), inv_div]
    rw [← he]
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun n hn => (hformula x hx n hn).symm)
  · have hs : Ici γ ⊆ Ici x := Ici_subset_Ici.mpr (le_of_not_ge hx)
    have hQ : Q.toMeasure.real (Ici γ) = 1 := by
      rw [hQtail γ le_rfl, div_self hγ.ne', Real.one_rpow]
    rw [le_antisymm measureReal_le_one (hQ ▸ measureReal_mono hs :
      1 ≤ Q.toMeasure.real (Ici x))]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have he := hformula γ le_rfl n hn
    have hnz : rightTail ν (γ * (n : ℝ)) ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨tail_ne_zero ν hreg _, measure_ne_top ν _⟩
    rw [div_self hnz] at he
    exact (le_antisymm measureReal_le_one (he ▸ measureReal_mono hs :
      1 ≤ (normalizedTailStepLaw ν γ n).toMeasure.real (Ici x))).symm

private theorem tendsto_normalizedTailStepLaw_cdf (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hγ : 0 < γ) (hreg : IsRegVaryAtTop (rightTail ν) (-β))
    (Q : ProbabilityMeasure ℝ)
    (hQtail : ∀ x ≥ γ, Q.toMeasure.real (Ici x) = (γ / x) ^ β)
    (hQAtom : ∀ x : ℝ, Q.toMeasure {x} = 0) (x : ℝ) :
    Tendsto (fun n : ℕ => cdf (normalizedTailStepLaw ν γ n).toMeasure x)
      atTop (𝓝 (cdf Q.toMeasure x)) := by
  let P (n : ℕ) := (normalizedTailStepLaw ν γ n).toMeasure
  let μ := Q.toMeasure
  have hlim (y : ℝ) : Tendsto (fun n => (P n).real (Iio y)) atTop (𝓝 (μ.real (Iio y))) := by
    have hc (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        μ.real (Iio y) = 1 - μ.real (Ici y) := by
      rw [← compl_Ici, measureReal_compl measurableSet_Ici]
      simp [measureReal_def]
    simpa only [hc] using
      tendsto_const_nhds (x := (1 : ℝ)) |>.sub
        (tendsto_normalizedTailStepLaw_real_Ici ν hγ hreg Q hQtail y)
  have hnull : ∀ᵐ y ∂μ, y ≠ x := ae_iff.mpr (by simpa using hQAtom x)
  have hQ : μ.real (Iio x) = cdf μ x := by
    rw [cdf_eq_real, measureReal_def, measureReal_def]
    congr 1
    apply measure_congr
    apply hnull.mono
    intro y hy
    have hne : y ≠ x := hy
    simp only [mem_Iio, mem_Iic]
    exact propext (lt_iff_le_and_ne.trans (and_iff_left hne))
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [← hQ] at ha
    filter_upwards [(hlim x).eventually_const_lt ha] with n hn
    exact hn.trans_le (by rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self)
  · have hright : Tendsto (cdf μ) (𝓝[>] x) (𝓝 (cdf μ x)) :=
      ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self
    obtain ⟨y, hy, hxy⟩ := ((hright.eventually (Iio_mem_nhds hb)).and
      self_mem_nhdsWithin).exists
    have hby : μ.real (Iio y) < b := (measureReal_mono Iio_subset_Iic_self).trans_lt
      (by rwa [← cdf_eq_real])
    filter_upwards [(hlim y).eventually_lt_const hby] with n hn
    exact lt_of_le_of_lt (by rw [cdf_eq_real]; exact measureReal_mono (Iic_subset_Iio.mpr hxy)) hn

/-- Couple the integer tail jumps so their rescalings tend a.s. to the Pareto variable. -/
theorem exists_tailStep_coupling (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hγ : 0 < γ) (hreg : IsRegVaryAtTop (rightTail ν) (-β))
    (Q : ProbabilityMeasure ℝ)
    (hQtail : ∀ x ≥ γ, Q.toMeasure.real (Ici x) = (γ / x) ^ β)
    (hQAtom : ∀ x : ℝ, Q.toMeasure {x} = 0) :
    ∃ X : ℕ → ℝ → ℤ, ∃ J : ℝ → ℝ,
      (∀ n, Measurable (X n)) ∧ Measurable J ∧
      (∀ n > 0, BGW.Probability.RealCoupling.unitProbability.map (X n) =
        (tailStepLaw ν (γ * (n : ℝ))).toMeasure) ∧
      BGW.Probability.RealCoupling.unitProbability.map J = Q.toMeasure ∧
      ∀ᵐ u ∂BGW.Probability.RealCoupling.unitProbability, γ ≤ J u ∧
        Tendsto (fun n : ℕ => (X n u : ℝ) / (n : ℝ)) atTop (𝓝 (J u)) := by
  let μ := BGW.Probability.RealCoupling.unitProbability
  obtain ⟨Y, J, hY, hJ, hJlaw, hconv⟩ :=
    BGW.Probability.RealCoupling.exists_measurable_real_coupling
      (fun n => (normalizedTailStepLaw ν γ n).toMeasure) Q.toMeasure
      (D := univ) dense_univ fun x _ =>
        tendsto_normalizedTailStepLaw_cdf ν hγ hreg Q hQtail hQAtom x
  let f (n : ℕ) (y : ℝ) : ℤ := ⌊y * (n : ℝ)⌋
  let g (n : ℕ) (z : ℤ) : ℝ := (z : ℝ) / (n : ℝ)
  have hf (n : ℕ) : Measurable (f n) := by
    exact Int.measurable_floor.comp (measurable_id.mul measurable_const)
  have hg (n : ℕ) : Measurable (g n) := measurable_of_countable _
  let X (n : ℕ) := f n ∘ Y n
  have hfg {n : ℕ} (hn : 0 < n) : f n ∘ g n = id := by
    funext z
    change ⌊(z : ℝ) / (n : ℝ) * (n : ℝ)⌋ = z
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Int.floor_intCast]
  refine ⟨X, J, fun n => (hf n).comp (hY n).1, hJ, ?_, hJlaw, ?_⟩
  · intro n hn
    change μ.map (f n ∘ Y n) = _
    rw [← Measure.map_map (hf n) (hY n).1, (hY n).2, normalizedTailStepLaw,
      ProbabilityMeasure.toMeasure_map, Measure.map_map (hf n) (hg n), hfg hn, Measure.map_id]
  · have hJae : ∀ᵐ u ∂μ, J u ∈ Ici γ := by
      change ∀ᵐ u ∂μ, γ ≤ J u
      rw [← ae_map_iff hJ.aemeasurable measurableSet_Ici, hJlaw]
      apply ae_iff.mpr
      have hp : Q.toMeasure (Ici γ) = 1 := by
        apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
        rw [← measureReal_def, hQtail γ le_rfl,
          div_self hγ.ne', Real.one_rpow, ENNReal.toReal_one]
      change Q.toMeasure (Ici γ)ᶜ = 0
      rw [measure_compl measurableSet_Ici (measure_ne_top _ _), hp, measure_univ, tsub_self]
    have he (n : ℕ) (hn : 0 < n) : ∀ᵐ u ∂μ, g n (X n u) = Y n u := by
      have hm : MeasurableSet {y | g n (f n y) = y} :=
        measurableSet_eq_fun ((hg n).comp (hf n)) measurable_id
      change ∀ᵐ u ∂μ, g n (f n (Y n u)) = Y n u
      rw [← ae_map_iff (hY n).1.aemeasurable hm, (hY n).2, normalizedTailStepLaw,
        ProbabilityMeasure.toMeasure_map, ae_map_iff (hg n).aemeasurable hm]
      exact Eventually.of_forall fun z => congrArg (g n) (congrFun (hfg hn) z)
    have he' : ∀ᵐ u ∂μ, ∀ n : ℕ, 0 < n → g n (X n u) = Y n u :=
      ae_all_iff.2 fun n => by
        by_cases hn : 0 < n
        · exact (he n hn).mono fun _ hu _ => hu
        · exact Eventually.of_forall fun _ h => (hn h).elim
    filter_upwards [hJae, hconv, he'] with u hu hlim hEq
    exact ⟨hu, hlim.congr' ((eventually_gt_atTop 0).mono fun n hn => (hEq n hn).symm)⟩

end BGW.Probability.RandomWalk
