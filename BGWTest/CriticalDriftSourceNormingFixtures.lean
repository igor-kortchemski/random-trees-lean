/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNorming

public import Mathlib.Analysis.Analytic.Binomial

/-!
# Generic fixtures for the [KortchemskiMarzouk2021] narrow consumer
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGWTest.CriticalDriftSourceNormingNarrow.Fixtures

open BGW.Probability BGW.Probability.RandomWalk
open BGW.Probability.BridgeConvergence

theorem alternating_choose_pos {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {k : ℕ} (hk : 2 ≤ k) : 0 < (-1 : ℝ) ^ k * Ring.choose α k := by
  have hp : 0 < (ascPochhammer ℕ k).smeval (-α) := by
    rw [Polynomial.ascPochhammer_smeval_eq_eval]
    induction k, hk using Nat.le_induction with
    | base => norm_num [ascPochhammer_succ_eval]; nlinarith
    | succ k hk ih =>
      rw [ascPochhammer_succ_eval]
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_pos ih (by linarith)
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have h := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer α k
  have h' : (ascPochhammer ℕ k).smeval (-α) =
      (-1 : ℝ) ^ k * (descPochhammer ℤ k).smeval α := by
    simpa [Int.negOnePow, Units.smul_def] using h
  calc
    0 < ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℕ k).smeval (-α)) :=
      mul_pos (by positivity) hp
    _ = (-1 : ℝ) ^ k * ((k.factorial : ℝ)⁻¹ * (descPochhammer ℤ k).smeval α) := by
      rw [h']
      ring

private theorem unitMass (μ : PMF ℕ) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt (stepWeights μ) 1 1) = 1 := by
  unfold WeightedBridge.stepTotalMass
  simp [WeightedBridge.tilt, stepWeights, ENNReal.coe_toNNReal, PMF.apply_ne_top]

theorem unitMass_ne_zero (μ : PMF ℕ) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt (stepWeights μ) 1 1) ≠ 0 := by
  rw [unitMass]
  norm_num

theorem unitMass_ne_top (μ : PMF ℕ) :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt (stepWeights μ) 1 1) ≠ ∞ := by
  rw [unitMass]
  exact ENNReal.one_ne_top

theorem normalized_unitTilt (μ : PMF ℕ) :
    normalizedTiltAt (stepWeights μ) 1 (unitMass_ne_zero μ) (unitMass_ne_top μ) = μ := by
  apply PMF.ext
  intro k
  rw [normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    unitMass, div_one]
  simp [WeightedBridge.tilt, stepWeights, ENNReal.coe_toNNReal, PMF.apply_ne_top]

theorem weight_pos_of_toReal_pos {μ : PMF ℕ} {k : ℕ}
    (hk : 0 < (μ k).toReal) :
    0 < stepWeights μ k := by
  apply ENNReal.toNNReal_pos
  · intro h
    exact hk.ne' (by rw [h]; rfl)
  · exact PMF.apply_ne_top _ _

theorem normalizer_pos_of_ne_one (w : ℕ → ℝ≥0) (hw : ∀ k, k ≠ 1 → 0 < w k)
    (n m : ℕ) (hn : n = 0 → m = 0) (hm : m ≠ 1) :
    0 < WeightedBridge.normalizer w n m := by
  classical
  unfold WeightedBridge.normalizer
  apply Finset.sum_pos' (fun _ _ => zero_le)
  cases n with
  | zero =>
      let p : WeightedBridge.Bridge 0 m := ⟨Fin.elim0, by simp [hn rfl]⟩
      exact ⟨p, Finset.mem_univ _, by simp [WeightedBridge.weight]⟩
  | succ n =>
      let p : WeightedBridge.Bridge (n + 1) m :=
        ⟨fun i => if i = 0 then m else 0, by rw [Fin.sum_univ_succ]; simp⟩
      refine ⟨p, Finset.mem_univ _, Finset.prod_pos fun i _ => ?_⟩
      by_cases hi : i = 0
      · subst i
        simpa [p] using hw m hm
      · simpa [p, hi] using hw 0 zero_ne_one

def swapIndex (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

private theorem swapIndex_tendsto : Tendsto swapIndex atTop atTop := by
  apply tendsto_atTop_mono (fun n => show n - 1 ≤ swapIndex n by
    unfold swapIndex
    split_ifs <;> omega)
  exact tendsto_sub_atTop_nat 1

private theorem swapIndex_isEquivalent :
    Asymptotics.IsEquivalent atTop (fun n => (swapIndex n : ℝ)) (fun n => (n : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => (swapIndex n : ℝ) / n - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => (n : ℝ)⁻¹)
    · filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hj : (swapIndex n : ℝ) / n - 1 =
          (if n % 2 = 0 then (1 : ℝ) else -1) / n := by
        unfold swapIndex
        split_ifs with he
        · field_simp
          push_cast
          ring
        · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
          field_simp
          ring
      rw [hj]
      split_ifs <;> simp
    · simpa using hinv
  change Tendsto (fun n => (swapIndex n : ℝ) / (n : ℝ)) atTop (𝓝 1)
  have h := he.const_add 1
  rw [add_zero] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun n => by ring

noncomputable def swapScale (r : ℕ → ℝ) (n : ℕ) : ℝ := r (swapIndex n)

theorem swapScale_tendsto {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (swapScale r) atTop atTop := hr.comp swapIndex_tendsto

theorem swapScale_not_monotone {r : ℕ → ℝ} (hr : StrictMono r) :
    ¬ Monotone (swapScale r) := by
  intro hm
  have h := hm (show 2 ≤ 3 by omega)
  have hlt : r 2 < r 3 := hr (by omega)
  norm_num [swapScale, swapIndex] at h
  exact (not_le_of_gt hlt) h

theorem swapScale_isEquivalent {r : ℕ → ℝ} {α c : ℝ}
    (hr : Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * c)) :
    Asymptotics.IsEquivalent atTop (fun n => swapScale r n ^ α) (fun n => (n : ℝ) * c) := by
  have hcomp := hr.comp_tendsto swapIndex_tendsto
  have hconst : Asymptotics.IsEquivalent atTop (fun _ : ℕ => c) (fun _ => c) :=
    Asymptotics.IsEquivalent.refl
  have hmul := swapIndex_isEquivalent.mul hconst
  have ht := hcomp.trans hmul
  apply ht.congr_right
  exact Filter.Eventually.of_forall fun n => rfl

noncomputable def cleanedEndpoint (r : ℕ → ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let y := ⌊(n : ℝ) / 2 + r n⌋₊
    if y = 1 then 0 else y

theorem cleanedEndpoint_ne_one (r : ℕ → ℝ) (n : ℕ) : cleanedEndpoint r n ≠ 1 := by
  by_cases hn : n = 0
  · simp [cleanedEndpoint, hn]
  · simp only [cleanedEndpoint, hn, ↓reduceIte]
    split_ifs <;> simp_all

private theorem cleanedEndpoint_eventually (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    ∀ᶠ n in atTop, 2 ≤ cleanedEndpoint r n ∧
      cleanedEndpoint r n = ⌊(n : ℝ) / 2 + r n⌋₊ := by
  filter_upwards [eventually_ge_atTop 2, hr.eventually_ge_atTop 2] with n hn hrn
  have hn0 : n ≠ 0 := by omega
  have hn' : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrn' : (2 : ℝ) ≤ r n := hrn
  have hy : 2 ≤ ⌊(n : ℝ) / 2 + r n⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) / 2 + r n by linarith)
  simp only [cleanedEndpoint, hn0, ↓reduceIte]
  simp only [show ⌊(n : ℝ) / 2 + r n⌋₊ ≠ 1 by omega, ↓reduceIte]
  exact ⟨hy, trivial⟩

theorem cleanedEndpoint_limit {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ((cleanedEndpoint r n : ℝ) - n * (1 / 2 : ℝ)) / r n)
      atTop (𝓝 1) := by
  let e : ℕ → ℝ := fun n => (cleanedEndpoint r n : ℝ) - ((n : ℝ) / 2 + r n)
  have he : ∀ᶠ n in atTop, |e n| ≤ 1 := by
    filter_upwards [cleanedEndpoint_eventually r hr, hr.eventually_ge_atTop 0] with n hn hrn
    dsimp only [e]
    rw [hn.2]
    rw [abs_le]
    exact ⟨by linarith [Nat.sub_one_lt_floor ((n : ℝ) / 2 + r n)],
      by linarith [Nat.floor_le (show 0 ≤ (n : ℝ) / 2 + r n by positivity)]⟩
  have heTop : Tendsto (fun n => e n / r n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => |(r n)⁻¹|)
    · filter_upwards [he] with n hn
      rw [Real.norm_eq_abs, abs_div, abs_inv]
      simpa only [one_div] using (div_le_div_of_nonneg_right hn (abs_nonneg (r n)))
    · simpa only [one_div, one_mul, abs_zero] using (hr.const_div_atTop (1 : ℝ)).abs
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add heTop
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  dsimp only [e]
  field_simp
  ring

end BGWTest.CriticalDriftSourceNormingNarrow.Fixtures
