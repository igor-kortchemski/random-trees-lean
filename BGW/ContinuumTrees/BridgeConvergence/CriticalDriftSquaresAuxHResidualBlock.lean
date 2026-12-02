/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxInfinite
import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHResidual

/-!
# Independent-block residual-square estimates

A centered truncated square is bounded by a raw truncated square and a quadratic centering
constant. Product-measure evaluation and Markov's inequality bound every independent block.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.GaussianBranch

private noncomputable def centeredTruncSquare (m B δ : ℝ) (j : ℕ) : ℝ :=
  if |((j : ℝ) - m) / B| ≤ δ then (((j : ℝ) - m) / B) ^ 2 else 0

private noncomputable def blockCenteredSquare (m B δ : ℝ) {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ∑ i, centeredTruncSquare m B δ (u i)

private theorem centeredTruncSquare_integrable (μ : PMF ℕ) (m B δ : ℝ) :
    Integrable (centeredTruncSquare m B δ) μ.toMeasure := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (δ ^ 2)
  filter_upwards with j
  rw [Real.norm_eq_abs]
  unfold centeredTruncSquare
  split_ifs with h
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · simp
    positivity

private theorem centeredTruncSquare_le (m B δ : ℝ) (hB : 0 < B)
    (hm : |m| ≤ δ * B) (j : ℕ) :
    centeredTruncSquare m B δ j ≤
      2 * CriticalDriftSquares.truncSquare (2 * δ * B) j / B ^ 2 + 2 * m ^ 2 / B ^ 2 := by
  unfold centeredTruncSquare CriticalDriftSquares.truncSquare
  by_cases hc : |((j : ℝ) - m) / B| ≤ δ
  · simp only [hc]
    by_cases hj : (j : ℝ) ≤ 2 * δ * B
    · simp only [Set.indicator_of_mem (show j ∈ {j : ℕ | (j : ℝ) ≤ 2 * δ * B} from hj),
]
      rw [div_pow]
      have hs : ((j : ℝ) - m) ^ 2 ≤ 2 * (j : ℝ) ^ 2 + 2 * m ^ 2 := by
        nlinarith [sq_nonneg ((j : ℝ) + m)]
      calc
        ((j : ℝ) - m) ^ 2 / B ^ 2 ≤ (2 * (j : ℝ) ^ 2 + 2 * m ^ 2) / B ^ 2 :=
          div_le_div_of_nonneg_right hs (sq_pos_of_pos hB).le
        _ = _ := by ring
    · simp only [Set.indicator_of_notMem (show j ∉ {j : ℕ | (j : ℝ) ≤ 2 * δ * B} from hj),
]
      rw [abs_div, abs_of_pos hB] at hc
      have habs : |(j : ℝ) - m| ≤ δ * B := (div_le_iff₀ hB).mp hc
      have htri : (j : ℝ) ≤ |(j : ℝ) - m| + |m| := by
        calc
          (j : ℝ) = ((j : ℝ) - m) + m := by ring
          _ ≤ |(j : ℝ) - m| + |m| := add_le_add (le_abs_self _) (le_abs_self m)
      exfalso
      linarith
  · simp only [hc, Set.indicator_apply]
    positivity

private theorem centeredTruncSquare_integral_le (μ : PMF ℕ) (m B δ : ℝ)
    (hB : 0 < B) (hm : |m| ≤ δ * B) :
    (∫ j, centeredTruncSquare m B δ j ∂μ.toMeasure) ≤
      2 * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * B) / B ^ 2 + 2 * m ^ 2 / B ^ 2 := by
  have hc := centeredTruncSquare_integrable μ m B δ
  have ht0 : MemLp (CriticalDriftSquares.truncSquare (2 * δ * B)) 2 μ.toMeasure :=
    CriticalDriftSquares.truncSquare_memLp μ
  have ht : Integrable (CriticalDriftSquares.truncSquare (2 * δ * B)) μ.toMeasure :=
    ht0.integrable (by norm_num)
  have hbound : Integrable
      (fun j => 2 * CriticalDriftSquares.truncSquare (2 * δ * B) j / B ^ 2 +
        2 * m ^ 2 / B ^ 2) μ.toMeasure :=
    ((ht.const_mul 2).div_const (B ^ 2)).add (integrable_const _)
  calc
    (∫ j, centeredTruncSquare m B δ j ∂μ.toMeasure) ≤
        ∫ j, (2 * CriticalDriftSquares.truncSquare (2 * δ * B) j / B ^ 2 +
          2 * m ^ 2 / B ^ 2) ∂μ.toMeasure := integral_mono hc hbound
      (fun j => centeredTruncSquare_le m B δ hB hm j)
    _ = 2 * (∫ j, CriticalDriftSquares.truncSquare (2 * δ * B) j ∂μ.toMeasure) / B ^ 2 +
        2 * m ^ 2 / B ^ 2 := by
      rw [integral_add ((ht.const_mul 2).div_const (B ^ 2)) (integrable_const _),
        integral_div, integral_const_mul, integral_const]
      simp
    _ = _ := by rw [CriticalDriftSquares.truncSquare_nat]

private theorem integrable_blockCenteredSquare (μ : PMF ℕ) (m B δ : ℝ) {k : ℕ} :
    Integrable (blockCenteredSquare m B δ (k := k))
      (Measure.pi fun _ : Fin k => μ.toMeasure) := by
  apply integrable_finsetSum
  intro i hi
  exact integrable_comp_eval (μ := fun _ : Fin k => μ.toMeasure) (i := i)
    (centeredTruncSquare_integrable μ m B δ)

private theorem integral_blockCenteredSquare_le (μ : PMF ℕ) (m B δ : ℝ)
    (hB : 0 < B) (hm : |m| ≤ δ * B) {k : ℕ} :
    (∫ u, blockCenteredSquare m B δ u ∂(Measure.pi fun _ : Fin k => μ.toMeasure)) ≤
      (k : ℝ) * (2 * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * B) / B ^ 2 +
        2 * m ^ 2 / B ^ 2) := by
  let P : Measure (Fin k → ℕ) := Measure.pi fun _ : Fin k => μ.toMeasure
  have hc (i : Fin k) : Integrable (fun u : Fin k → ℕ => centeredTruncSquare m B δ (u i)) P :=
    integrable_comp_eval (μ := fun _ : Fin k => μ.toMeasure) (i := i)
      (centeredTruncSquare_integrable μ m B δ)
  have he (i : Fin k) : (∫ u, centeredTruncSquare m B δ (u i) ∂P) =
      ∫ j, centeredTruncSquare m B δ j ∂μ.toMeasure := by
    calc
      _ = ∫ j, centeredTruncSquare m B δ j ∂(P.map (fun u => u i)) := by
        rw [integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      _ = _ := by rw [(measurePreserving_eval (fun _ : Fin k => μ.toMeasure) i).map_eq]
  unfold blockCenteredSquare
  rw [integral_finsetSum _ (fun i _ => hc i)]
  calc
    (∑ i, ∫ u, centeredTruncSquare m B δ (u i) ∂P) ≤
        ∑ _i : Fin k, (2 * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * B) /
          B ^ 2 + 2 * m ^ 2 / B ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [he i]
      exact centeredTruncSquare_integral_le μ m B δ hB hm
    _ = _ := by simp; ring

private theorem blockCenteredSquare_tail_le (μ : PMF ℕ) (m B δ : ℝ)
    (hB : 0 < B) (hm : |m| ≤ δ * B) {k n : ℕ} (hkn : k ≤ n)
    {η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : Fin k => μ.toMeasure).real {u | η < blockCenteredSquare m B δ u} ≤
      (n : ℝ) * (2 * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * B) / B ^ 2 +
        2 * m ^ 2 / B ^ 2) / η := by
  let P : Measure (Fin k → ℕ) := Measure.pi fun _ : Fin k => μ.toMeasure
  let E : ℝ := 2 * truncSecondMoment (stepIntegerMeasure μ) (2 * δ * B) / B ^ 2 +
    2 * m ^ 2 / B ^ 2
  have hE : 0 ≤ E := by
    dsimp [E]
    exact add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (truncSecondMoment_nonneg' _)) (sq_nonneg _))
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  have hnonneg : 0 ≤ᵐ[P] blockCenteredSquare m B δ := by
    apply ae_of_all
    intro u
    unfold blockCenteredSquare centeredTruncSquare
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    all_goals positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg
    (integrable_blockCenteredSquare μ m B δ) η
  have hsub : {u : Fin k → ℕ | η < blockCenteredSquare m B δ u} ⊆
      {u | η ≤ blockCenteredSquare m B δ u} := by
    intro u hu
    change η < blockCenteredSquare m B δ u at hu
    change η ≤ blockCenteredSquare m B δ u
    exact hu.le
  have hprob : P.real {u | η < blockCenteredSquare m B δ u} ≤ (n : ℝ) * E / η := by
    apply (le_div_iff₀ hη).2
    calc
      P.real {u | η < blockCenteredSquare m B δ u} * η =
          η * P.real {u | η < blockCenteredSquare m B δ u} := by ring
      _ ≤ η * P.real {u | η ≤ blockCenteredSquare m B δ u} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) hη.le
      _ ≤ ∫ u, blockCenteredSquare m B δ u ∂P := hmarkov
      _ ≤ (k : ℝ) * E := integral_blockCenteredSquare_le μ m B δ hB hm
      _ ≤ (n : ℝ) * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hE
  exact hprob

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
