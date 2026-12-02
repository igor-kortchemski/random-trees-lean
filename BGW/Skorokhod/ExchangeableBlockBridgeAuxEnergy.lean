/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import BGW.Skorokhod.ExchangeableBlockBridgeAuxCycle
import BGW.Skorokhod.ExchangeableBlockBridgeAuxOccupation
public import BGW.Skorokhod.ExchangeableBlockBridgeAuxTransport
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# A tail bound for cyclic bridge increment phases

A bridge window controls the mean defect of the vertex phases. Exchangeability transfers
this to the defects of arbitrary subset products and hence to the energy of the edge phases.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]

private lemma measure_edgeEnergy_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (V : Ω → Fin n → ℂ) (hV : Measurable V) (hu : ∀ ω i, ‖V ω i‖ = 1)
    (hex : ∀ π : Equiv.Perm (Fin n),
      Measure.map (fun ω i => V ω (π i + 1) / V ω (π i)) μ =
        Measure.map (fun ω i => V ω (i + 1) / V ω i) μ)
    {c : ℝ} (hc : 0 < c) :
    (1 - Real.exp (-c / 8)) *
        μ.real {ω | c ≤ ∑ i, ‖V ω (i + 1) / V ω i - 1‖ ^ 2} ≤
      ∫ ω, (2 * ∑ i, ‖V ω i - 1‖) / (n : ℝ) ∂μ := by
  let Z (ω : Ω) (i : Fin n) := V ω (i + 1) / V ω i
  let D (s : Finset (Fin n)) (ω : Ω) := 1 - (∏ i ∈ s, Z ω i).re
  let S := (Finset.univ : Finset (Fin n)).powerset
  let E (ω : Ω) := (∑ s ∈ S, D s ω) / (2 : ℝ) ^ n
  have hDu (s : Finset (Fin n)) (ω : Ω) : D s ω ∈ Set.Icc (0 : ℝ) 2 := by
    have hnorm : ‖∏ i ∈ s, Z ω i‖ = 1 := by simp [Z, hu]
    have hre := Complex.abs_re_le_norm (∏ i ∈ s, Z ω i)
    rw [hnorm, abs_le] at hre
    exact ⟨sub_nonneg.mpr hre.2, by dsimp [D]; linarith [hre.1]⟩
  have hD (s : Finset (Fin n)) : Integrable (D s) μ := by
    have hm : Measurable (fun ω => ∏ i ∈ s, Z ω i) := by
      apply Finset.measurable_prod
      intro i _
      exact ((measurable_pi_apply (i + 1)).comp hV).div ((measurable_pi_apply i).comp hV)
    have hd : Measurable (D s) := measurable_const.sub (Complex.measurable_re.comp hm)
    refine Integrable.of_bound hd.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun ω => ?_)
    exact (Real.norm_of_nonneg (hDu s ω).1).trans_le (hDu s ω).2
  have hE : Integrable E μ := (integrable_finsetSum _ fun s _ => hD s).div_const _
  have hE0 (ω : Ω) : 0 ≤ E ω :=
    div_nonneg (Finset.sum_nonneg fun s _ => (hDu s ω).1) (by positivity)
  have hevent : {ω | c ≤ ∑ i, ‖V ω (i + 1) / V ω i - 1‖ ^ 2} ⊆
      {ω | 1 - Real.exp (-c / 8) ≤ E ω} := by
    intro ω hω
    have hc : c ≤ ∑ i, ‖Z ω i - 1‖ ^ 2 := hω
    have hmono := sub_le_sub_left (Real.exp_le_exp.mpr
      (show -(∑ i, ‖Z ω i - 1‖ ^ 2) / 8 ≤ -c / 8 by linarith)) 1
    apply hmono.trans
    simpa only [E, S, D, Finset.card_univ, Fintype.card_fin] using
      subsetMean_defect_ge Finset.univ (Z ω) (fun i _ => by simp [Z, hu])
  calc
    _ ≤ (1 - Real.exp (-c / 8)) * μ.real {ω | 1 - Real.exp (-c / 8) ≤ E ω} := by
      exact mul_le_mul_of_nonneg_left (measureReal_mono hevent)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    _ ≤ ∫ ω, E ω ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hE0) hE _
    _ ≤ _ := by
      dsimp only [E]
      rw [integral_div, integral_finsetSum _ fun s _ => hD s,
        div_le_iff₀ (show 0 < (2 : ℝ) ^ n by positivity)]
      calc
        _ ≤ ∑ _s ∈ S, ∫ ω, (2 * ∑ i, ‖V ω i - 1‖) / (n : ℝ) ∂μ :=
          Finset.sum_le_sum fun s _ => integral_subsetDefect_le μ V hV hu hex s
        _ = _ := by simp [S, nsmul_eq_mul, mul_comm]

/-- Tail bound for the phase energy of exchangeable edges of a cyclic grid on a bridge window. -/
theorem measure_edgeEnergy_le_of_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin n → ℝ) (hX : Measurable X)
    (hex : ∀ π : Equiv.Perm (Fin n),
      Measure.map (fun ω i => phase (X ω (π i + 1)) / phase (X ω (π i))) μ =
        Measure.map (fun ω i => phase (X ω (i + 1)) / phase (X ω i)) μ)
    (A : Set Ω) (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε)
    (hwindow : ∀ ω ∈ A, ∃ u : ℝ,
      (∀ i : Fin n, (i : ℝ) / n ≤ u → |X ω i| ≤ ε) ∧
      (∀ i : Fin n, u + ε ≤ (i : ℝ) / n → |X ω i - 1| ≤ ε))
    {c : ℝ} (hc : 0 < c) :
    (1 - Real.exp (-c / 8)) *
        μ.real {ω | c ≤ ∑ i, ‖phase (X ω (i + 1)) / phase (X ω i) - 1‖ ^ 2} ≤
      4 * Real.pi * ε + 4 * ε + 4 / (n : ℝ) + 4 * (1 - μ.real A) := by
  let V (ω : Ω) (i : Fin n) := phase (X ω i)
  have hV : Measurable V :=
    Measurable.of_eval fun i => continuous_phase.measurable.comp
      ((measurable_pi_apply i).comp hX)
  have hVu (ω : Ω) (i : Fin n) : ‖V ω i‖ = 1 := norm_phase _
  refine (measure_edgeEnergy_le μ V hV hVu hex hc).trans ?_
  let F (ω : Ω) := (2 * ∑ i, ‖V ω i - 1‖) / (n : ℝ)
  let K := 4 * Real.pi * ε + 4 * ε + 4 / (n : ℝ)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF0 (ω : Ω) : 0 ≤ F ω := by dsimp [F]; positivity
  have hF4 (ω : Ω) : F ω ≤ 4 := by
    apply (div_le_iff₀ hn).mpr
    have hsum : (∑ i, ‖V ω i - 1‖) ≤ (n : ℝ) * 2 := by
      calc
        _ ≤ ∑ _i : Fin n, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            simpa [hVu ω i, one_add_one_eq_two] using norm_sub_le (V ω i) (1 : ℂ)
        _ = _ := by simp [nsmul_eq_mul]
    linarith only [hsum]
  have hF : Integrable F μ := by
    have hm : Measurable F :=
      (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (((measurable_pi_apply i).comp hV).sub_const 1).norm)).div_const _
    exact Integrable.of_bound hm.aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hF0 ω)]
        exact hF4 ω)
  have hFA (ω : Ω) (hω : ω ∈ A) : F ω ≤ K := by
    obtain ⟨u, hp, hs⟩ := hwindow ω hω
    apply (div_le_iff₀ hn).mpr
    have h := sum_phase_le_of_window (Nat.pos_of_ne_zero (NeZero.ne n)) (X ω) hε hp hs
    dsimp [K]
    have heq : (4 * Real.pi * ε + 4 * ε + 4 / (n : ℝ)) * n =
        2 * ((n : ℝ) * (2 * Real.pi * ε) + 2 * ((n : ℝ) * ε + 1)) := by
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hInd : Integrable (Aᶜ.indicator (fun _ : Ω => (4 : ℝ))) μ :=
    (integrable_const _).indicator hA.compl
  have hDom (ω : Ω) : F ω ≤ K + Aᶜ.indicator (fun _ : Ω => (4 : ℝ)) ω := by
    by_cases hω : ω ∈ A
    · simpa [hω] using hFA ω hω
    · simpa [hω] using (hF4 ω).trans (le_add_of_nonneg_left hK)
  change (∫ ω, F ω ∂μ) ≤ K + 4 * (1 - μ.real A)
  refine (integral_mono hF ((integrable_const K).add hInd) hDom).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const K) hInd, integral_const, integral_indicator_const _ hA.compl,
    measureReal_compl hA, probReal_univ]
  simp [smul_eq_mul, mul_comm]

end BGW.Skorokhod.ExchangeableBlockBridge
