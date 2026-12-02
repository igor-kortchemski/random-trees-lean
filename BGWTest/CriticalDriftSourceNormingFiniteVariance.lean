/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSourceNorming


/-!
# Finite-variance fixture for the [KortchemskiMarzouk2021] narrow consumer
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGWTest.CriticalDriftSourceNormingNarrow.FiniteVariance

open BGW.Probability BGW.Skorokhod BGW.Probability.RandomWalk
open BGW.Probability.BridgeConvergence
open BGW.StableTrees.Attraction

noncomputable def w₄ : ℕ → ℝ≥0 := fun k => ((k + 1 : ℝ≥0) ^ 4)⁻¹

private theorem w₄_pos (k : ℕ) : 0 < w₄ k := by
  unfold w₄
  positivity

private theorem w₄_ne (k : ℕ) : w₄ k ≠ 0 := (w₄_pos k).ne'

private theorem w₄_tilt (k : ℕ) : WeightedBridge.tilt w₄ 1 1 k = w₄ k := by
  simp [WeightedBridge.tilt]

private theorem tilt_w₄ : WeightedBridge.tilt w₄ 1 1 = w₄ := by
  funext k
  exact w₄_tilt k

theorem hq0₄ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1) ≠ 0 := by
  rw [WeightedBridge.stepTotalMass, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  exact ⟨0, by simp [w₄_tilt, w₄_ne]⟩

private theorem summable_w₄_real : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 4)⁻¹) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 4)⁻¹) 1).2
    (Real.summable_nat_pow_inv.mpr (by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem hqtop₄ : WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1) ≠ ∞ := by
  rw [WeightedBridge.stepTotalMass, ENNReal.tsum_coe_ne_top_iff_summable]
  apply NNReal.summable_coe.mp
  simpa [w₄_tilt, w₄] using summable_w₄_real

noncomputable def ν₄ : PMF ℕ := normalizedTiltAt w₄ 1 hq0₄ hqtop₄

private theorem ν₄_atom (k : ℕ) :
    (ν₄ k).toReal = (w₄ k : ℝ) /
      (WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1)).toReal := by
  simp only [ν₄, normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    ENNReal.toReal_div, ENNReal.coe_toReal, w₄_tilt]

private theorem ν₄_pos (k : ℕ) : 0 < (ν₄ k).toReal := by
  rw [ν₄_atom]
  exact div_pos (by exact_mod_cast w₄_pos k) (ENNReal.toReal_pos hq0₄ hqtop₄)

private theorem ν₄_ne (k : ℕ) : ν₄ k ≠ 0 := by
  intro h
  exact (ν₄_pos k).ne' (by rw [h]; rfl)

private theorem span₄ : HasSpan (stepIntegerMeasure ν₄) 1 := by
  refine ⟨one_pos, ⟨0, Eventually.of_forall fun z => by simp⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have hatom (k : ℕ) : (d : ℤ) ∣ (k : ℤ) - b := by
    by_contra hnot
    have hnull : stepIntegerMeasure ν₄ {z : ℤ | ¬ (d : ℤ) ∣ z - b} = 0 := ae_iff.mp hb
    have hsub : ({(k : ℤ)} : Set ℤ) ⊆ {z : ℤ | ¬ (d : ℤ) ∣ z - b} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hnot
    have h0 := measure_mono_null hsub hnull
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)] at h0
    have hpre : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by
      ext j
      simp
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h0
    exact (ν₄_ne k) h0
  have h1 := hatom 1
  have h2 := hatom 2
  have h12 : (d : ℤ) ∣ 1 := by simpa using dvd_sub h2 h1
  exact_mod_cast h12

private theorem integrable_sq₄ : Integrable (fun z : ℤ => (z : ℝ) ^ 2)
    (stepIntegerMeasure ν₄) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable]
  rw [← Measure.sum_smul_dirac ν₄.toMeasure]
  simp_rw [ν₄.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  apply integrable_sum_dirac (fun k => PMF.apply_ne_top ν₄ k)
  have hbase : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2
      (Real.summable_nat_pow_inv.mpr (by norm_num))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hscaled := hbase.mul_left
    ((WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1)).toReal)⁻¹
  apply hscaled.of_nonneg_of_le (fun k => by positivity)
  intro k
  rw [ν₄_atom, tilt_w₄, w₄]
  simp only [Function.comp_apply, Int.cast_natCast, norm_pow, Real.norm_natCast]
  push_cast
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hK : (WeightedBridge.stepTotalMass (WeightedBridge.tilt w₄ 1 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hq0₄ hqtop₄).ne'
  have hs : (k : ℝ) ^ 2 ≤ (k + 1 : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hle : (k : ℝ) ^ 2 / (k + 1 : ℝ) ^ 4 ≤ 1 / (k + 1 : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ((k : ℝ) + 1))]
  have h := mul_le_mul_of_nonneg_right hle
    (inv_nonneg.mpr ENNReal.toReal_nonneg :
      0 ≤ (WeightedBridge.stepTotalMass w₄).toReal⁻¹)
  convert h using 1 <;> ring

private theorem radius₄ : ((1 : ℝ≥0) : ℝ≥0∞) =
    (FormalMultilinearSeries.ofScalars ℂ (fun k => (w₄ k : ℂ))).radius := by
  have hb : Tendsto (fun n : ℕ => ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def, add_assoc,
      show (1 + 1 : ℝ) = 2 by norm_num] using h
  have hr := (hb.inv₀ one_ne_zero).pow 4
  have hradius := FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto (E := ℂ)
    (c := fun k => (w₄ k : ℂ)) (r := 1) one_ne_zero (by
      convert hr using 1
      · funext n
        simp only [w₄, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        push_cast
        field_simp
        ring
      · norm_num)
  exact hradius.symm

noncomputable def r₄ : ℕ → ℝ := fun n => Real.sqrt
  (n * RandomWalk.variance (stepIntegerMeasure ν₄) / 2)

noncomputable def m₄ : ℝ := stepMean ν₄

noncomputable def x₄ : ℕ → ℕ := fun n => ⌊(n : ℝ) * m₄ + r₄ n⌋₊

private theorem r₄_zero : r₄ 0 = 0 := by simp [r₄]

private theorem hrTop₄ : Tendsto r₄ atTop atTop := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν₄) := by
    unfold stepIntegerMeasure
    infer_instance
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (stepIntegerMeasure ν₄) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
      integrable_sq₄
  have hv : 0 < RandomWalk.variance (stepIntegerMeasure ν₄) := by
    by_contra hv
    have hzero : RandomWalk.variance (stepIntegerMeasure ν₄) = 0 :=
      le_antisymm (le_of_not_gt hv) (integral_nonneg fun z => sq_nonneg _)
    have hvar : Var[(fun z : ℤ => (z : ℝ)); stepIntegerMeasure ν₄] = 0 := by
      rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable]
      exact hzero
    have hae := ae_eq_integral_of_variance_eq_zero hmem hvar
    have ha (k : ℕ) : stepIntegerMeasure ν₄ {(k : ℤ)} ≠ 0 := by
      rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
        (measurableSet_singleton _)]
      have he : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by
        ext j
        simp
      rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact ν₄_ne k
    have h0 := (ae_iff_of_countable.mp hae) 0 (ha 0)
    have h1 := (ae_iff_of_countable.mp hae) 1 (ha 1)
    norm_num at h0 h1
    linarith
  have hmul : Tendsto (fun n : ℕ =>
      (n : ℝ) * RandomWalk.variance (stepIntegerMeasure ν₄)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hv
  exact Real.tendsto_sqrt_atTop.comp (hmul.atTop_div_const (by norm_num))

theorem hpos₄ : ∀ n, 0 < WeightedBridge.normalizer w₄ n (x₄ n) := by
  classical
  intro n
  rw [pos_iff_ne_zero, ne_eq, WeightedBridge.normalizer_eq_zero_iff]
  push Not
  cases n with
  | zero =>
      let p : WeightedBridge.Bridge 0 (x₄ 0) := ⟨Fin.elim0, by simp [x₄, r₄_zero]⟩
      exact ⟨p, by simp [WeightedBridge.weight]⟩
  | succ n =>
      let p : Fin (n + 1) → ℕ := fun i => if i = 0 then x₄ (n + 1) else 0
      have hp : ∑ i, p i = x₄ (n + 1) := by
        rw [Fin.sum_univ_succ]
        simp [p]
      let q : WeightedBridge.Bridge (n + 1) (x₄ (n + 1)) := ⟨p, hp⟩
      refine ⟨q, ?_⟩
      unfold WeightedBridge.weight
      exact Finset.prod_ne_zero_iff.mpr fun i _ => w₄_ne _

private theorem hx₄ : Tendsto (fun n => ((x₄ n : ℝ) - n * m₄) / r₄ n) atTop (𝓝 1) := by
  let e : ℕ → ℝ := fun n => (x₄ n : ℝ) - ((n : ℝ) * m₄ + r₄ n)
  have he (n : ℕ) : |e n| ≤ 1 := by
    dsimp only [e, x₄]
    rw [abs_le]
    exact ⟨by linarith [Nat.sub_one_lt_floor ((n : ℝ) * m₄ + r₄ n)],
      by linarith [Nat.floor_le (show 0 ≤ (n : ℝ) * m₄ + r₄ n by
        have hm : 0 ≤ m₄ := by unfold m₄ stepMean; positivity
        have hr : 0 ≤ r₄ n := by unfold r₄; positivity
        positivity)]⟩
  have heTop : Tendsto (fun n => e n / r₄ n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => |(r₄ n)⁻¹|)
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_inv]
      simpa only [one_div] using (div_le_div_of_nonneg_right (he n) (abs_nonneg (r₄ n)))
    · simpa only [one_div, one_mul, abs_zero] using (hrTop₄.const_div_atTop (1 : ℝ)).abs
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add heTop
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hrTop₄.eventually_gt_atTop 0] with n hn
  dsimp only [e]
  field_simp
  ring

theorem limit₄ : Tendsto (fun n => weightedMovingBridgeLaw w₄ x₄ r₄ n (hpos₄ n)) atTop
    (𝓝 (centeredStableBridgeLaw 2 1)) := by
  exact criticalDriftWeightedBridge_tendsto_sqrt_variance w₄ 1 zero_lt_one hq0₄ hqtop₄
    radius₄ integrable_sq₄ span₄ x₄ hx₄ hpos₄

end BGWTest.CriticalDriftSourceNormingNarrow.FiniteVariance
