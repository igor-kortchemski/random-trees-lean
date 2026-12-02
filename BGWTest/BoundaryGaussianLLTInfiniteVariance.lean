/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.StableTrees.Attraction.BoundaryGaussianLLT
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Infinite-variance checks for the boundary Gaussian LLT -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators
namespace BGW.Probability.BridgeConvergence.BoundaryInfinite
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk BGW.StableTrees.Attraction
private theorem alternating_choose_pos {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {k : ℕ} (hk : 2 ≤ k) : 0 < (-1 : ℝ) ^ k * Ring.choose α k := by
  have hp : 0 < (ascPochhammer ℕ k).smeval (-α) := by
    rw [Polynomial.ascPochhammer_smeval_eq_eval]
    induction k, hk using Nat.le_induction with
    | base => norm_num [ascPochhammer_succ_eval]; nlinarith
    | succ k hk ih =>
      rw [ascPochhammer_succ_eval]; have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_pos ih (by linarith)
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have h := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer α k
  have h' : (ascPochhammer ℕ k).smeval (-α) = (-1 : ℝ) ^ k * (descPochhammer ℤ k).smeval α := by
    simpa [Int.negOnePow, Units.smul_def] using h
  calc
    0 < ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℕ k).smeval (-α)) := mul_pos (by positivity) hp
    _ = (-1 : ℝ) ^ k * ((k.factorial : ℝ)⁻¹ * (descPochhammer ℤ k).smeval α) := by
      rw [h']
      ring
private noncomputable def intLaw (μ : PMF ℕ) : Measure ℤ := μ.toMeasure.map fun k : ℕ => (k : ℤ)
private instance (μ : PMF ℕ) : IsProbabilityMeasure (intLaw μ) := by unfold intLaw; infer_instance
private theorem intLaw_natural (μ : PMF ℕ) : intLaw μ {z : ℤ | z < 0} = 0 := by
  rw [intLaw, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  rw [show (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ by ext k; simp]; exact measure_empty
private theorem intLaw_gf (μ : PMF ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    generatingFunction (intLaw μ) s = ∑' k : ℕ, (μ k).toReal * s ^ k := by
  have hi : Integrable (fun k : ℕ => s ^ k) μ.toMeasure := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with k; rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]
    exact pow_le_one₀ hs.1 hs.2
  rw [generatingFunction, intLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [zpow_natCast]; rw [PMF.integral_eq_tsum μ _ hi]
  apply tsum_congr
  intro k; simp only [smul_eq_mul]
private theorem intLaw_mean_of_integrable (μ : PMF ℕ)
    (hi : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure) :
    mean (intLaw μ) = ∑' k : ℕ, (k : ℝ) * (μ k).toReal := by
  rw [mean, intLaw, integral_map (by fun_prop) (by fun_prop)]; simp only [Int.cast_natCast]
  rw [PMF.integral_eq_tsum μ _ hi]
  apply tsum_congr
  intro k; simp only [smul_eq_mul]
  ring
private theorem integrable_pmf_iff_local (μ : PMF ℕ) (f : ℕ → ℝ) :
    Integrable f μ.toMeasure ↔ Summable (fun j => (μ j).toReal * ‖f j‖) := by
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact integrable_sum_dirac_iff (x := fun j : ℕ => j) (c := fun j => μ j) (f := f)
    (fun j => PMF.apply_ne_top μ j)
private noncomputable def stableAtom (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then α⁻¹ else if k = 1 then 0 else (-1 : ℝ) ^ k * Ring.choose α k / α
private theorem stableAtom_add_two (α : ℝ) (k : ℕ) :
    stableAtom α (k + 2) = (-1 : ℝ) ^ (k + 2) * Ring.choose α (k + 2) / α := by
  simp [stableAtom]
private theorem alternating_choose_nonneg {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {k : ℕ} (hk : 2 ≤ k) : 0 ≤ (-1 : ℝ) ^ k * Ring.choose α k := by
  have hp : 0 ≤ (ascPochhammer ℕ k).smeval (-α) := by
    rw [Polynomial.ascPochhammer_smeval_eq_eval]
    induction k, hk using Nat.le_induction with
    | base =>
      norm_num [ascPochhammer_succ_eval]; nlinarith
    | succ k hk ih =>
      rw [ascPochhammer_succ_eval]; have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg ih (by linarith)
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have h := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer α k
  have h' : (ascPochhammer ℕ k).smeval (-α) = (-1 : ℝ) ^ k * (descPochhammer ℤ k).smeval α := by
    simpa [Int.negOnePow, Units.smul_def] using h
  calc
    0 ≤ ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℕ k).smeval (-α)) := mul_nonneg (by positivity) hp
    _ = (-1 : ℝ) ^ k * ((k.factorial : ℝ)⁻¹ * (descPochhammer ℤ k).smeval α) := by
      rw [h']
      ring
private theorem stableAtom_nonneg {α : ℝ} (hα : 1 < α) (hα2 : α < 2) (k : ℕ) :
    0 ≤ stableAtom α k := by
  rcases k with _ | _ | k
  · simp [stableAtom, inv_nonneg, (show 0 ≤ α by linarith)]
  · simp [stableAtom]
  · rw [stableAtom_add_two]
    exact div_nonneg (alternating_choose_nonneg hα hα2 (Nat.le_add_left 2 k))
      (by linarith)
private theorem stableAtom_hasSum {α : ℝ} (hα : α ≠ 0) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k => stableAtom α k * x ^ k) (x + (1 - x) ^ α / α) := by
  have hx' : ‖-x‖ < 1 := by
    simpa
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum
    (y := -x) (by simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using! hx')
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have h' := h.mul_left α⁻¹
  convert h'.add (hasSum_ite_eq 1 x) using 1
  · ext (_ | _ | k)
    · simp [stableAtom]
    · simp [stableAtom, hα]
    · rw [stableAtom_add_two]
      rw [neg_pow]; simp only [show k + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
      ring
  · simp only [sub_eq_add_neg]
    field_simp; ring
private theorem hasSum_one_of_power_series_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {A : ℝ → ℝ} (hA : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun k => p k * x ^ k) (A x))
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, A x ≤ 1) (hlim : Tendsto A (𝓝[<] 1) (𝓝 1)) : HasSum p 1 := by
  have hs : Summable p := by
    apply summable_of_sum_range_le hp
    intro N; have ht : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k)
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, p k)) := by
      have hc : Continuous (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k) := by
        apply continuous_finsetSum
        intro k hk; exact continuous_const.mul (continuous_id.pow k)
      have ht' : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range N, p k * x ^ k)
          (𝓝 1) (𝓝 (∑ k ∈ Finset.range N, p k)) := by
        simpa only [one_pow, mul_one] using hc.tendsto 1
      exact ht'.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    calc
      (∑ k ∈ Finset.range N, p k * x ^ k) ≤ ∑' k, p k * x ^ k :=
        (hA x hx).summable.sum_le_tsum _ fun k _ => mul_nonneg (hp k) (pow_nonneg hx.1.le k)
      _ = A x := (hA x hx).tsum_eq
      _ ≤ 1 := hbound x hx
  have hab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat
  have heq : Tendsto (fun x : ℝ => ∑' k, p k * x ^ k) (𝓝[<] 1) (𝓝 1) := by
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hA x hx).tsum_eq.symm
  have ht : ∑' k, p k = 1 := tendsto_nhds_unique hab heq; exact ht ▸ hs.hasSum
private theorem stableAtom_hasSum_one {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    HasSum (stableAtom α) 1 := by
  apply hasSum_one_of_power_series_nonneg (stableAtom_nonneg hα hα2)
    (fun x hx => stableAtom_hasSum (by linarith) (by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2))
  · intro x hx
    have hp : (1 - x) ^ α ≤ 1 - x := by
      calc
        (1 - x) ^ α ≤ (1 - x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge
          (sub_pos.2 hx.2) (sub_le_self 1 hx.1.le) (by linarith)
        _ = 1 - x := Real.rpow_one _
    have hdiv : (1 - x) ^ α / α ≤ 1 - x := by
      apply (div_le_iff₀ (by linarith)).2
      calc
        (1 - x) ^ α ≤ 1 - x := hp
        _ ≤ (1 - x) * α := by nlinarith [sub_pos.2 hx.2]
    linarith
  · have hp : ContinuousAt (fun x : ℝ => (1 - x) ^ α) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    convert (continuousAt_id.add (hp.div_const α)).tendsto.mono_left
      nhdsWithin_le_nhds using 1
    · ext x
      rfl
    · norm_num [Real.zero_rpow (by linarith : α ≠ 0), (by linarith : α ≠ 0)]
private theorem choose_mul_succ (α : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * Ring.choose α (n + 1) = α * Ring.choose (α - 1) n := by
  have hp : (descPochhammer ℤ (n + 1)).smeval α = α * (descPochhammer ℤ n).smeval (α - 1) := by
    simp only [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Nat.cast_add, Nat.cast_one]
    rw [show α - (n + 1 : ℝ) + 1 = α - n by ring, show α - 1 - (n : ℝ) + 1 = α - n by ring]
    rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval,
      ← Polynomial.ascPochhammer_smeval_eq_eval]
    ring
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, hp, Nat.factorial_succ]
  push_cast
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfact]
  symm
  simp only [smul_eq_mul, one_div]; field_simp [hfact]
private theorem stableAtom_moment_hasSum {α : ℝ} (hα : α ≠ 0) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * stableAtom α k * x ^ k) (x * (1 - (1 - x) ^ (α - 1))) := by
  have hx' : ‖-x‖ < 1 := by simpa
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α - 1)).hasSum
    (y := -x) (by simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using! hx')
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have htail := (h.mul_right (-x)).add (hasSum_ite_eq 0 x)
  simp only [zero_add, sub_eq_add_neg] at htail
  let q : ℕ → ℝ := fun k => (k : ℝ) * stableAtom α k * x ^ k
  change HasSum q (x * (1 - (1 - x) ^ (α - 1)))
  have htail' : HasSum (fun k : ℕ => q (k + 1)) ((1 - x) ^ (α - 1) * (-x) + x) := by
    dsimp only [q]
    refine htail.congr_fun (fun k => ?_)
    rcases k with _ | k
    · simp [stableAtom]
    · rw [stableAtom_add_two]
      simp only [Nat.cast_add, Nat.cast_one]; have hc := choose_mul_succ α (k + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hc; rw [neg_pow]
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, add_zero]; simp only [sub_eq_add_neg] at hc ⊢
      calc
        _ = ((-1 : ℝ) ^ (k + 2) * x ^ (k + 2)) *
            (((k : ℝ) + 1 + 1) * Ring.choose α (k + 2) / α) := by ring
        _ = ((-1 : ℝ) ^ (k + 2) * x ^ (k + 2)) * Ring.choose (α + -1) (k + 1) := by
          rw [hc]
          field_simp [hα]
        _ = _ := by ring
  rw [show x * (1 - (1 - x) ^ (α - 1)) = (1 - x) ^ (α - 1) * (-x) + x by ring]
  simp only [sub_eq_add_neg]; have hfinal := htail'.zero_add
  simp only [sub_eq_add_neg] at hfinal ⊢
  simpa only [q, Nat.cast_zero, zero_mul, zero_add] using hfinal
private theorem stableAtom_moment_hasSum_one {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    HasSum (fun k : ℕ => (k : ℝ) * stableAtom α k) 1 := by
  have hq : ∀ k : ℕ, 0 ≤ (k : ℝ) * stableAtom α k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (stableAtom_nonneg hα hα2 k)
  apply hasSum_one_of_power_series_nonneg hq
    (fun x hx => stableAtom_moment_hasSum (x := x) (by linarith) (by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2))
  · intro x hx
    have hp : (1 - x) ^ (α - 1) ≤ 1 := Real.rpow_le_one
      (sub_nonneg.2 hx.2.le) (sub_le_self 1 hx.1.le) (by linarith)
    calc
      x * (1 - (1 - x) ^ (α - 1)) ≤ x * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg
          (sub_nonneg.2 hx.2.le) _)) hx.1.le
      _ = x := mul_one x
      _ ≤ 1 := hx.2.le
  · have hp : ContinuousAt (fun x : ℝ => (1 - x) ^ (α - 1)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    convert (continuousAt_id.mul (continuousAt_const.sub hp)).tendsto.mono_left
      nhdsWithin_le_nhds using 1
    · ext x
      rfl
    · norm_num [Real.zero_rpow (by linarith : α - 1 ≠ 0)]
private noncomputable def mixtureAtom (k : ℕ) : ℝ :=
  (if k = 0 then 1 / 2 else 0) + (1 / 2 : ℝ) * stableAtom (3 / 2 : ℝ) k
private theorem mixtureAtom_nonneg (k : ℕ) : 0 ≤ mixtureAtom k := by
  unfold mixtureAtom
  positivity [stableAtom_nonneg (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) k]
private theorem mixture_hasSum : HasSum mixtureAtom 1 := by
  have hs := (stableAtom_hasSum_one (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)).mul_left (1 / 2 : ℝ)
  convert (hasSum_ite_eq 0 (1 / 2 : ℝ)).add hs using 1
  · ext k
    rfl
  · norm_num
private theorem mixture_moment_hasSum : HasSum (fun k : ℕ => (k : ℝ) * mixtureAtom k) (1 / 2) := by
  have hs := (stableAtom_moment_hasSum_one (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2)).mul_left (1 / 2 : ℝ)
  convert hs using 1
  · ext (_ | k)
    · simp [mixtureAtom]
    · simp [mixtureAtom]
      ring
  · norm_num
private theorem mixture_gf_hasSum {x : ℝ} (hx : ‖x‖ < 1) : HasSum (fun k => mixtureAtom k * x ^ k)
      ((1 + x) / 2 + (1 - x) ^ (3 / 2 : ℝ) / 3) := by
  have hs := (stableAtom_hasSum (α := (3 / 2 : ℝ)) (by norm_num) hx).mul_left (1 / 2 : ℝ)
  have hd : HasSum (fun k : ℕ => (if k = 0 then 1 / 2 else 0) * x ^ k) (1 / 2 : ℝ) := by
    convert hasSum_ite_eq 0 (1 / 2 : ℝ) using 1
    ext (_ | k) <;> simp
  convert hd.add hs using 1
  · ext k
    simp only [mixtureAtom, add_mul, mul_assoc]
  · ring
private noncomputable def mixturePMF : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (mixtureAtom k), ENNReal.summable.hasSum_iff.2 (by
    rw [← ENNReal.ofReal_tsum_of_nonneg mixtureAtom_nonneg mixture_hasSum.summable,
      mixture_hasSum.tsum_eq, ENNReal.ofReal_one])⟩
private theorem mixturePMF_toReal (k : ℕ) : (mixturePMF k).toReal = mixtureAtom k :=
  ENNReal.toReal_ofReal (mixtureAtom_nonneg k)
private noncomputable def mixtureInt : Measure ℤ := intLaw mixturePMF
private instance : IsProbabilityMeasure mixtureInt := by unfold mixtureInt; infer_instance
private theorem mixture_integrable : Integrable (fun k : ℕ => (k : ℝ)) mixturePMF.toMeasure := by
  rw [integrable_pmf_iff_local]
  apply mixture_moment_hasSum.summable.congr
  intro k; simp only [mixturePMF_toReal, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  ring
private theorem mixture_mean : mean mixtureInt = 1 / 2 := by
  rw [mixtureInt, intLaw_mean_of_integrable _ mixture_integrable]
  calc
    (∑' k : ℕ, (k : ℝ) * (mixturePMF k).toReal) = ∑' k : ℕ, (k : ℝ) * mixtureAtom k := by
      apply tsum_congr
      intro k; rw [mixturePMF_toReal]
    _ = 1 / 2 := mixture_moment_hasSum.tsum_eq
private theorem mixture_gf {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    generatingFunction mixtureInt s = (1 + s) / 2 + (1 - s) ^ (3 / 2 : ℝ) / 3 := by
  rw [mixtureInt, intLaw_gf _ ⟨hs.1.le, hs.2.le⟩]
  calc
    (∑' k : ℕ, (mixturePMF k).toReal * s ^ k) = ∑' k : ℕ, mixtureAtom k * s ^ k := by
      apply tsum_congr
      intro k; rw [mixturePMF_toReal]
    _ = (1 + s) / 2 + (1 - s) ^ (3 / 2 : ℝ) / 3 := by
      apply HasSum.tsum_eq
      apply mixture_gf_hasSum
      rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
private theorem mixture_stable : IsGeneratingFunctionStable mixtureInt (3 / 2 : ℝ)
    (fun _ => 1 / 3) := by
  constructor
  · intro c hc
    simp
  · intro s hs
    rw [mixture_gf hs, mixture_mean]; ring
private theorem stableAtom_pos (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    (k : ℕ) (hk : 2 ≤ k) : 0 < stableAtom α k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [stableAtom_add_two]; exact div_pos (alternating_choose_pos hα hα2 (by omega)) (by linarith)
private theorem mixtureAtom_pos (k : ℕ) (hk : k ≠ 1) : 0 < mixtureAtom k := by
  by_cases hk0 : k = 0
  · norm_num [mixtureAtom, stableAtom, hk0]
  have hk2 : 2 ≤ k := by omega
  have hpos := stableAtom_pos (3 / 2 : ℝ) (by norm_num) (by norm_num) k hk2
  simp only [mixtureAtom, hk0, ↓reduceIte, zero_add]; positivity
private theorem mixture_span : HasSpan (stepIntegerMeasure mixturePMF) 1 := by
  have ha (k : ℕ) (hk : k ≠ 1) : stepIntegerMeasure mixturePMF {(k : ℤ)} ≠ 0 := by
    rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    have he : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by ext j; simp
    rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; intro h
    have hz : (mixturePMF k).toReal = 0 := by rw [h]; rfl
    exact (mixtureAtom_pos k hk).ne' (by simpa only [mixturePMF_toReal] using hz)
  refine ⟨by norm_num, ⟨0, ae_of_all _ (fun z => by simp)⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have h2 := (ae_iff_of_countable.mp hb) 2 (ha 2 (by omega))
  have h3 := (ae_iff_of_countable.mp hb) 3 (ha 3 (by omega)); have h := dvd_sub h3 h2
  norm_num at h
  exact_mod_cast h
private noncomputable def thirdScale (n : ℕ) : ℝ := (n / 3 : ℝ) ^ (2 / 3 : ℝ)
private theorem thirdScale_tendsto : Tendsto thirdScale atTop atTop := by
  apply tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3) |>.comp
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
private noncomputable def xs (n : ℕ) : ℕ := ⌊(n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4)⌋₊
private noncomputable def lams (n : ℕ) : ℝ := (xs n : ℝ) - n * mean (stepIntegerMeasure mixturePMF)
private theorem rpow_div_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4) / n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_sub_one hn0.ne', show (3 : ℝ) / 4 - 1 = -(1 / 4) by norm_num]
private theorem xs_facts : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ (n : ℝ) ^ ((3 : ℝ) / 4) ≤ n / 4 ∧
    (n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4) - 1 < xs n ∧
    (xs n : ℝ) ≤ n / 2 - (n : ℝ) ^ ((3 : ℝ) / 4) := by
  filter_upwards [eventually_ge_atTop 8, rpow_div_tendsto.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy' : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ n / 4 := by
    rw [div_lt_iff₀ hn0] at hy
    linarith
  have hnn : 0 ≤ (n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4) := by linarith
  refine ⟨hn, hy', ?_, Nat.floor_le hnn⟩
  have := Nat.lt_floor_add_one ((n : ℝ) / 2 - (n : ℝ) ^ ((3 : ℝ) / 4)); unfold xs
  linarith
private theorem xs_cond : ∀ᶠ n : ℕ in atTop, 0 < xs n ∧ 2 * xs n < n := by
  filter_upwards [xs_facts] with n ⟨hn, hy, hlo, hhi⟩
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
  constructor
  · have : (0 : ℝ) < xs n := by linarith
    exact_mod_cast this
  · have : (2 : ℝ) * xs n < n := by linarith
    exact_mod_cast this
private theorem mixture_hx : ∀ᶠ n : ℕ in atTop,
    (xs n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure mixturePMF) + lams n :=
  Filter.Eventually.of_forall fun n => by unfold lams; ring
private theorem mixture_hln : Tendsto (fun n => lams n / (n : ℝ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => -((n : ℝ) ^ ((3 : ℝ) / 4) / n + 1 / n)) atTop (𝓝 0) := by
    have h := (rpow_div_tendsto.add tendsto_one_div_atTop_nhds_zero_nat).neg; simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [xs_facts] with n ⟨hn, hy, hlo, hhi⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h : -((n : ℝ) ^ ((3 : ℝ) / 4) + 1) ≤ lams n := by
      unfold lams
      rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean]; linarith
    calc -((n : ℝ) ^ ((3 : ℝ) / 4) / n + 1 / n) = -((n : ℝ) ^ ((3 : ℝ) / 4) + 1) / n := by ring
      _ ≤ lams n / n := div_le_div_of_nonneg_right h hn0.le
  · filter_upwards [xs_facts] with n ⟨hn, hy, hlo, hhi⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hy0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hn0.le _; unfold lams
    rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean, div_nonpos_iff]
    right
    exact ⟨by linarith, hn0.le⟩
private noncomputable def mixN (q : ℝ) : ℝ := q / 2 * (1 - (1 - q) ^ ((1 : ℝ) / 2))
private noncomputable def mixD (q : ℝ) : ℝ := (1 + q) / 2 + (1 - q) ^ ((3 : ℝ) / 2) / 3
private theorem mixture_moment_gf_hasSum {q : ℝ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * mixtureAtom k * q ^ k)
      ((1 / 2 : ℝ) * (q * (1 - (1 - q) ^ ((1 : ℝ) / 2)))) := by
  have hs := (stableAtom_moment_hasSum (α := (3 / 2 : ℝ)) (by norm_num) hq).mul_left (1 / 2 : ℝ)
  convert hs using 1
  · ext (_ | k)
    · simp [mixtureAtom]
    · simp [mixtureAtom]
      ring
  · norm_num
private theorem mixture_weight_toReal (k : ℕ) :
    (stepWeights mixturePMF k : ℝ) = mixtureAtom k := mixturePMF_toReal k
private theorem tiltMean_mixture {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    tiltMean (stepWeights mixturePMF) q = mixN q / mixD q := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq.1.le] using hq.2
  have hm : (∑' k : ℕ, (k : ℝ) * (stepWeights mixturePMF k : ℝ) * q ^ k) =
      (1 / 2 : ℝ) * (q * (1 - (1 - q) ^ ((1 : ℝ) / 2))) := by
    simpa only [mixture_weight_toReal] using (mixture_moment_gf_hasSum hnorm).tsum_eq
  have hd : (∑' k : ℕ, (stepWeights mixturePMF k : ℝ) * q ^ k) =
      (1 + q) / 2 + (1 - q) ^ (3 / 2 : ℝ) / 3 := by
    simpa only [mixture_weight_toReal] using (mixture_gf_hasSum hnorm).tsum_eq
  simp only [tiltMean, mixN, mixD, hm, hd]; ring
private theorem mixture_hsum (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (stepWeights mixturePMF k : ℝ) * q ^ k) ∧
      Summable (fun k : ℕ => (k : ℝ) * (stepWeights mixturePMF k : ℝ) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq.1.le] using hq.2
  constructor
  · simpa only [mixture_weight_toReal] using (mixture_gf_hasSum hnorm).summable
  · simpa only [mixture_weight_toReal] using (mixture_moment_gf_hasSum hnorm).summable
private theorem tiltMean_mixture_limit :
    Tendsto (tiltMean (stepWeights mixturePMF)) (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
  have hN : Tendsto mixN (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
    have hc : ContinuousAt mixN 1 := by
      exact (continuousAt_id.div_const 2).mul (continuousAt_const.sub
        ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))))
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    norm_num [mixN, Real.zero_rpow]
  have hD : Tendsto mixD (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt mixD 1 := by
      exact (continuousAt_const.add continuousAt_id).div_const 2 |>.add
        (((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))).div_const 3)
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    norm_num [mixD, Real.zero_rpow]
  have hdiv := hN.div hD one_ne_zero; rw [div_one] at hdiv
  apply hdiv.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
  exact (tiltMean_mixture hq).symm
private theorem exists_upper_mixture {m : ℝ} (hm : m < 1 / 2) :
    ∃ q ∈ Ioo (0 : ℝ) 1, m < tiltMean (stepWeights mixturePMF) q := by
  have hev := tiltMean_mixture_limit.eventually (Ioi_mem_nhds hm)
  obtain ⟨q, hmq, hq⟩ := (hev.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨q, hq, hmq⟩
private theorem mixture_weight_zero : stepWeights mixturePMF 0 ≠ 0 := by
  rw [ne_eq, ← NNReal.coe_eq_zero]; change (mixturePMF 0).toReal ≠ 0
  rw [mixturePMF_toReal]; norm_num [mixtureAtom, stableAtom]
private theorem mixture_least : leastPositiveDegree (stepWeights mixturePMF) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  exact Nat.sInf_le (show 0 ∈ {k | stepWeights mixturePMF k ≠ 0} from mixture_weight_zero)
private theorem exists_mixture_tilt {m : ℝ} (hm0 : 0 < m) (hm : m < 1 / 2) :
    ∃ q, 0 < q ∧ q < 1 ∧ tiltMean (stepWeights mixturePMF) q = m := by
  obtain ⟨q₁, hq₁, hmq₁⟩ := exists_upper_mixture hm
  apply exists_tilt_mean (stepWeights mixturePMF) 1 ⟨0, mixture_weight_zero⟩
    mixture_hsum hq₁
  · rw [mixture_least]
    simpa using hm0
  · exact hmq₁
private theorem xs_div_mem (n : ℕ) (hc : 0 < xs n ∧ 2 * xs n < n) :
    0 < (xs n : ℝ) / (n : ℝ) ∧ (xs n : ℝ) / (n : ℝ) < 1 / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : (0 : ℝ) < xs n := by exact_mod_cast hc.1
  have hx2 : (2 : ℝ) * xs n < n := by exact_mod_cast hc.2
  exact ⟨div_pos hx1 hn, (div_lt_iff₀ hn).2 (by linarith)⟩
private noncomputable def bs (n : ℕ) : ℝ := if hc : 0 < xs n ∧ 2 * xs n < n then
    Classical.choose (exists_mixture_tilt (m := (xs n : ℝ) / (n : ℝ))
      (xs_div_mem n hc).1 (xs_div_mem n hc).2)
  else 1
private theorem bs_spec (n : ℕ) (hc : 0 < xs n ∧ 2 * xs n < n) :
    0 < bs n ∧ bs n < 1 ∧ tiltMean (stepWeights mixturePMF) (bs n) = (xs n : ℝ) / (n : ℝ) := by
  simp only [bs, hc, and_self, ↓reduceDIte]
  exact Classical.choose_spec (exists_mixture_tilt (m := (xs n : ℝ) / (n : ℝ))
    (xs_div_mem n hc).1 (xs_div_mem n hc).2)
private theorem bs_mem (n : ℕ) : 0 < bs n ∧ bs n ≤ 1 := by
  by_cases hc : 0 < xs n ∧ 2 * xs n < n
  · exact ⟨(bs_spec n hc).1, (bs_spec n hc).2.1.le⟩
  · simp [bs, hc]
private theorem hθs (n : ℕ) :
    Summable (fun k : ℕ => Real.exp (Real.log (bs n) * (k : ℝ)) * (mixturePMF k).toReal) := by
  obtain ⟨h0, h1⟩ := bs_mem n
  have hs : Summable (fun k : ℕ => (mixturePMF k).toReal) :=
    ENNReal.summable_toReal (by rw [mixturePMF.tsum_coe]; exact ENNReal.one_ne_top)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  rw [mul_comm (Real.log (bs n)), Real.exp_nat_mul, Real.exp_log h0]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (pow_le_one₀ h0.le h1)
private theorem stepWeights_toReal (μ : PMF ℕ) (k : ℕ) : (stepWeights μ k : ℝ) = (μ k).toReal := by
  change ((μ k).toNNReal : ℝ) = (μ k).toReal
  rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (PMF.apply_ne_top μ k)]
private theorem stepMean_tiltMean (μ : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) :
    stepMean (tiltedStepLaw μ (Real.log b) hθ) = tiltMean (stepWeights μ) b := by
  rw [← stepRawMoment_one, stepRawMoment_tiltedStepLaw, tiltMass, tiltMean]
  congr 1
  · apply tsum_congr
    intro k; rw [pow_one, mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb]
    rw [stepWeights_toReal]; ring
  · apply tsum_congr
    intro k; rw [mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb, stepWeights_toReal]
    ring
private theorem mixture_hb : ∀ᶠ n : ℕ in atTop, 0 < bs n ∧ bs n < 1 := by
  filter_upwards [xs_cond] with n hc; exact ⟨(bs_spec n hc).1, (bs_spec n hc).2.1⟩
private theorem mixture_hmatch : ∀ᶠ n : ℕ in atTop,
    stepMean (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n) =
      (xs n : ℝ) / (n : ℝ) := by
  filter_upwards [xs_cond] with n hc
  change stepMean (tiltedStepLaw mixturePMF (Real.log (bs n)) (hθs n)) = _
  rw [stepMean_tiltMean mixturePMF (bs_spec n hc).1]; exact (bs_spec n hc).2.2
private theorem mixture_hnat : stepIntegerMeasure mixturePMF {z : ℤ | z < 0} = 0 :=
  intLaw_natural mixturePMF
private theorem mixture_no_sq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) mixtureInt := by
  intro hs; have h := mixture_stable.eq_two_of_integrable_sq mixture_hnat hs; norm_num at h
private theorem mixture_norming_facts :
    Tendsto (norming (stepIntegerMeasure mixturePMF) (3 / 2)) atTop atTop ∧
      Asymptotics.IsEquivalent atTop
        (fun n => norming (stepIntegerMeasure mixturePMF) (3 / 2) n ^ (3 / 2 : ℝ))
        (fun n => (n : ℝ) * (1 / 3 : ℝ)) :=
  mixture_stable.norming_rpow_isEquivalent mixture_hnat (by norm_num)
    (fun h => by norm_num at h)
private theorem mixture_norming_equiv :
    Asymptotics.IsEquivalent atTop (norming (stepIntegerMeasure mixturePMF) (3 / 2))
      thirdScale := by
  have hp := Asymptotics.IsEquivalent.rpow
    (fun n : ℕ => show 0 ≤ (n : ℝ) * (1 / 3 : ℝ) by positivity)
    mixture_norming_facts.2 (r := (2 : ℝ) / 3)
  apply hp.congr'
  · filter_upwards [mixture_norming_facts.1.eventually_gt_atTop 0] with n hn
    change (norming (stepIntegerMeasure mixturePMF) (3 / 2) n ^ (3 / 2 : ℝ)) ^
        (2 / 3 : ℝ) - ((n : ℝ) * (1 / 3 : ℝ)) ^ (2 / 3 : ℝ) =
      norming (stepIntegerMeasure mixturePMF) (3 / 2) n - thirdScale n
    rw [← Real.rpow_mul hn.le]; norm_num [thirdScale]
    congr 1
    ring
  · filter_upwards with n
    change ((n : ℝ) * (1 / 3 : ℝ)) ^ (2 / 3 : ℝ) = thirdScale n; unfold thirdScale
    congr 1
    ring
private theorem mixture_hlr :
    Tendsto (fun n => lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n) atTop atBot := by
  have hden : ∀ᶠ n : ℕ in atTop, 0 < norming (stepIntegerMeasure mixturePMF) (3 / 2) n ∧
      norming (stepIntegerMeasure mixturePMF) (3 / 2) n ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hthird : ∀ᶠ n in atTop, thirdScale n ≠ 0 := thirdScale_tendsto.eventually_ne_atTop 0
    have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hthird).mp mixture_norming_equiv
    filter_upwards [hratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      mixture_norming_facts.1.eventually_gt_atTop 0,
      thirdScale_tendsto.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hr ht hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle : norming (stepIntegerMeasure mixturePMF) (3 / 2) n ≤ 2 * thirdScale n := by
      change norming (stepIntegerMeasure mixturePMF) (3 / 2) n / thirdScale n < 2 at hn
      rw [div_lt_iff₀ ht] at hn; linarith
    refine ⟨hr, hle.trans ?_⟩
    have hbase : (n : ℝ) / 3 ≤ n := by linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
      (by norm_num)
  have hbot : Tendsto (fun n : ℕ => -((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 12))) atTop atBot := by
    have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 12)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_comm] using
      tendsto_neg_atTop_atBot.comp (hp.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_atBot_mono' _ ?_ hbot
  filter_upwards [xs_facts, hden] with n hx ⟨hr0, hrle⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hn0.le _
  have hlam : lams n ≤ -(n : ℝ) ^ ((3 : ℝ) / 4) := by
    unfold lams
    rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean]; linarith [hx.2.2.1]
  calc lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n ≤
        -(n : ℝ) ^ ((3 : ℝ) / 4) / norming (stepIntegerMeasure mixturePMF) (3 / 2) n :=
      div_le_div_of_nonneg_right hlam hr0.le
    _ ≤ -(n : ℝ) ^ ((3 : ℝ) / 4) / (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hy0 hr0 (by simpa [mul_comm] using hrle)
    _ = -((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 12)) := by
      rw [show -(n : ℝ) ^ ((3 : ℝ) / 4) / (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) =
        -((1 / 2 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((2 : ℝ) / 3))) by ring,
        ← Real.rpow_sub hn0]
      norm_num
private theorem mixture_scale : Asymptotics.IsEquivalent atTop
      (fun n => boundaryScale (3 / 2) lams (fun n => 1 - bs n) n ^ 2)
      (fun n => (n : ℝ) * stepVariance
        (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n)) :=
  boundaryScale_asymp mixturePMF (3 / 2) (fun _ => 1 / 3) bs lams xs hθs mixture_stable
    (by norm_num) mixture_span mixture_hlr mixture_hln mixture_hb mixture_hmatch mixture_hx
private theorem mixture_llt :
    UniformGaussianLLT (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs)
      (boundaryScale (3 / 2) lams (fun n => 1 - bs n)) xs :=
  boundaryGaussianLLT mixturePMF (3 / 2) (fun _ => 1 / 3) bs lams xs hθs mixture_stable
    (by norm_num) mixture_span mixture_hlr mixture_hln mixture_hb mixture_hmatch mixture_hx
example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z : ℤ, -(xs n : ℤ) ≤ z →
    |boundaryScale (3 / 2) lams (fun n => 1 - bs n) n *
        (Real.exp (Real.log (bs n) * ((xs n : ℝ) + (z : ℝ))) /
          tiltMass mixturePMF (Real.log (bs n)) ^ n) *
        (sumMeasureZ mixturePMF n {(xs n : ℤ) + z}).toReal -
      normalDensity 1 ((z : ℝ) / boundaryScale (3 / 2) lams (fun n => 1 - bs n) n)| < ε :=
  uniformGaussianLLT_untilt mixturePMF (fun n => Real.log (bs n)) hθs _ xs mixture_llt ε hε
private noncomputable def BS (n : ℕ) : ℝ := boundaryScale (3 / 2) lams (fun n => 1 - bs n) n
private noncomputable def mixA (b : ℝ) : ℝ := Real.sqrt (1 - b) / 4 + (1 - b) / 6 + b / 2
private theorem mixD_pos {b : ℝ} (hb : 0 < b ∧ b < 1) : 0 < mixD b := by
  have he : 0 ≤ (1 - b) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hb.2]) _; unfold mixD
  linarith [hb.1]
private theorem mean_defect_identity {b : ℝ} (hb : 0 < b ∧ b < 1) :
    1 / 2 - tiltMean (stepWeights mixturePMF) b = Real.sqrt (1 - b) * mixA b / mixD b := by
  have he0 : 0 < 1 - b := by linarith [hb.2]
  have he3 : (1 - b) ^ (3 / 2 : ℝ) = (1 - b) * Real.sqrt (1 - b) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add he0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [tiltMean_mixture ⟨hb.1, hb.2⟩]; field_simp [(mixD_pos hb).ne']
  unfold mixN mixD mixA; rw [he3, ← Real.sqrt_eq_rpow]
  ring_nf; rw [Real.sq_sqrt he0.le]
  ring
private theorem mean_defect_le {b : ℝ} (hb : 0 < b ∧ b < 1) :
    1 / 2 - tiltMean (stepWeights mixturePMF) b ≤ 2 * Real.sqrt (1 - b) := by
  have he0 : 0 < 1 - b := by linarith [hb.2]
  have hs0 : 0 ≤ Real.sqrt (1 - b) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - b) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show 1 - b ≤ 1 by linarith [hb.1]); simpa using h
  have hA0 : 0 ≤ mixA b := by
    unfold mixA
    nlinarith [hs0, hb.1, hb.2]
  have hA1 : mixA b ≤ 1 := by unfold mixA; linarith [hb.1, hb.2]
  have hD0 := mixD_pos hb
  have hD1 : 1 / 2 ≤ mixD b := by
    have he : 0 ≤ (1 - b) ^ (3 / 2 : ℝ) := Real.rpow_nonneg he0.le _
    unfold mixD; linarith [hb.1]
  rw [mean_defect_identity hb]
  calc Real.sqrt (1 - b) * mixA b / mixD b = Real.sqrt (1 - b) * (mixA b / mixD b) := by ring
    _ ≤ Real.sqrt (1 - b) * 2 := by
      apply mul_le_mul_of_nonneg_left _ hs0
      exact (div_le_iff₀ hD0).2 (by linarith)
    _ = 2 * Real.sqrt (1 - b) := by ring
private theorem thirdScale_sq_div_top :
    Tendsto (fun n => thirdScale n ^ 2 / (n : ℝ)) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have htop := hpow.atTop_mul_const
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3) ((4 : ℝ) / 3))
  apply htop.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change (n : ℝ) ^ ((1 : ℝ) / 3) * (1 / 3 : ℝ) ^ ((4 : ℝ) / 3) = thirdScale n ^ 2 / (n : ℝ)
  symm
  unfold thirdScale; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) / 3)]
  norm_num only [Nat.cast_ofNat, Nat.cast_two]; rw [show (n : ℝ) / 3 = n * (1 / 3) by ring,
    Real.mul_rpow hn0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rw [show (n : ℝ) ^ ((4 : ℝ) / 3) * (1 / 3 : ℝ) ^ ((4 : ℝ) / 3) / n =
    (1 / 3 : ℝ) ^ ((4 : ℝ) / 3) * ((n : ℝ) ^ ((4 : ℝ) / 3) / n) by ring,
    ← Real.rpow_sub_one hn0.ne', show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num]
  ring
private theorem norming_sq_div_top :
    Tendsto (fun n => norming (stepIntegerMeasure mixturePMF) (3 / 2) n ^ 2 / (n : ℝ))
      atTop atTop := by
  have he : Asymptotics.IsEquivalent atTop
      (fun n => norming (stepIntegerMeasure mixturePMF) (3 / 2) n ^ 2 / (n : ℝ))
      (fun n => thirdScale n ^ 2 / (n : ℝ)) :=
    (mixture_norming_equiv.pow 2).div Asymptotics.IsEquivalent.refl
  exact he.symm.tendsto_atTop thirdScale_sq_div_top
private theorem lams_sq_div_top : Tendsto (fun n => lams n ^ 2 / (n : ℝ)) atTop atTop := by
  have hneg : Tendsto (fun n => -(lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n))
      atTop atTop := tendsto_neg_atBot_atTop.comp mixture_hlr
  have hs := hneg.atTop_mul_atTop₀ hneg; have hp := hs.atTop_mul_atTop₀ norming_sq_div_top
  apply hp.congr'
  filter_upwards [mixture_norming_facts.1.eventually_gt_atTop 0, eventually_ge_atTop 1]
    with n hr hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change -(lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n) *
      -(lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n) *
      (norming (stepIntegerMeasure mixturePMF) (3 / 2) n ^ 2 / n) = lams n ^ 2 / n
  field_simp [hr.ne', hn0.ne']
private theorem n_eps_top : Tendsto (fun n : ℕ => (n : ℝ) * (1 - bs n)) atTop atTop := by
  have hbase : Tendsto (fun n => (1 / 4 : ℝ) * (lams n ^ 2 / (n : ℝ))) atTop atTop := by
    simpa only [mul_comm] using lams_sq_div_top.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)
  refine tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [xs_cond, mixture_hb, mixture_hmatch, mixture_hx,
    mixture_hlr.eventually (eventually_lt_atBot (0 : ℝ)),
    mixture_norming_facts.1.eventually_gt_atTop 0, eventually_ge_atTop 1]
    with n hc hb hm hx hlr hr hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : lams n < 0 := by
    have hratio : lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n < 0 := hlr
    exact ((div_neg_iff.mp hratio).resolve_left (fun h => by linarith [hr, h.2])).1
  have hmean := stepMean_tiltMean mixturePMF (bs_spec n hc).1 (hθs n)
  have hspec := (bs_spec n hc).2.2
  change stepMean (tiltedStepLaw mixturePMF (Real.log (bs n)) (hθs n)) = _ at hm
  rw [hmean, hspec] at hm
  rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean] at hx
  have hgap : 1 / 2 - tiltMean (stepWeights mixturePMF) (bs n) = -lams n / n := by
    rw [hspec]
    apply (eq_div_iff hn0.ne').2
    field_simp [hn0.ne']; nlinarith
  have habs : |lams n| ≤ 2 * (n : ℝ) * Real.sqrt (1 - bs n) := by
    have hd := mean_defect_le hb
    rw [hgap] at hd; have hnabs : |lams n| = -lams n := abs_of_neg hl
    rw [← hnabs] at hd
    have hdiv : |lams n| / (n : ℝ) ≤ 2 * Real.sqrt (1 - bs n) := by simpa using hd
    have hmul := (div_le_iff₀ hn0).mp hdiv; nlinarith [Real.sqrt_nonneg (1 - bs n)]
  have hsq : lams n ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (1 - bs n) := by
    have hp := pow_le_pow_left₀ (abs_nonneg (lams n)) habs 2; rw [sq_abs] at hp
    rw [show (2 * (n : ℝ) * Real.sqrt (1 - bs n)) ^ 2 = 4 * (n : ℝ) ^ 2 * (1 - bs n) by
      calc (2 * (n : ℝ) * Real.sqrt (1 - bs n)) ^ 2 =
          4 * (n : ℝ) ^ 2 * Real.sqrt (1 - bs n) ^ 2 := by ring
        _ = 4 * (n : ℝ) ^ 2 * (1 - bs n) := by
          rw [Real.sq_sqrt (by linarith [hb.2] : 0 ≤ 1 - bs n)]] at hp
    exact hp
  rw [show (1 / 4 : ℝ) * (lams n ^ 2 / n) = lams n ^ 2 / (4 * n) by ring]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * n)).2
  calc lams n ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (1 - bs n) := hsq
    _ = 4 * n * ((n : ℝ) * (1 - bs n)) := by ring
    _ = (n : ℝ) * (1 - bs n) * (4 * n) := by ring
private theorem BS_pos : ∀ᶠ n : ℕ in atTop, 0 < BS n := by
  filter_upwards [mixture_hb, mixture_hlr.eventually (eventually_lt_atBot (0 : ℝ)),
    mixture_norming_facts.1.eventually_gt_atTop 0] with n hb hlr hr
  have hl : lams n < 0 := by
    have ht : lams n / norming (stepIntegerMeasure mixturePMF) (3 / 2) n < 0 := hlr
    exact ((div_neg_iff.mp ht).resolve_left (fun h => by linarith [hr, h.2])).1
  unfold BS boundaryScale
  apply Real.sqrt_pos.2
  have ha : 0 < |lams n| := abs_pos.2 hl.ne; have he : 0 < 1 - bs n := by linarith [hb.2]
  exact div_pos (mul_pos (by norm_num) ha) he
private theorem xs_div_limit : Tendsto (fun n => (xs n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add mixture_hln; simp only [add_zero] at h
  apply h.congr'
  filter_upwards [mixture_hx, eventually_ge_atTop 1] with n hx hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show mean (stepIntegerMeasure mixturePMF) = 1 / 2 from mixture_mean] at hx
  change 1 / 2 + lams n / (n : ℝ) = (xs n : ℝ) / n; rw [hx]
  field_simp [hn0.ne']
private theorem BS_sq_div_zero : Tendsto (fun n => BS n ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have habs : Tendsto (fun n => |lams n| / (n : ℝ)) atTop (𝓝 0) := by
    simpa [abs_div] using mixture_hln.abs
  have hinv := tendsto_inv_atTop_zero.comp n_eps_top
  have hp := (habs.mul hinv).const_mul (1 / 2 : ℝ); norm_num at hp
  have hp0 : Tendsto (fun n => (1 / 2 : ℝ) * (|lams n| / (n : ℝ)) /
      ((n : ℝ) * (1 - bs n))) atTop (𝓝 0) := by
    apply hp.congr'
    filter_upwards with n; simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  apply hp0.congr'
  filter_upwards [mixture_hb, eventually_ge_atTop 1] with n hb hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change (1 / 2 : ℝ) * (|lams n| / n) / (n * (1 - bs n)) = BS n ^ 2 / (n : ℝ) ^ 2
  unfold BS boundaryScale; have he : 0 ≤ 1 - bs n := by linarith [hb.2]
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) he)]
  field_simp [hn0.ne', (show 1 - bs n ≠ 0 by linarith [hb.2])]; ring
private theorem scale_top : Tendsto (fun n => (xs n : ℝ) / BS n) atTop atTop := by
  have hxsq := xs_div_limit.pow 2; norm_num at hxsq
  have hd := BS_sq_div_zero.div hxsq (by norm_num : (1 / 4 : ℝ) ≠ 0); norm_num at hd
  have hQ2 : Tendsto (fun n => (BS n / (xs n : ℝ)) ^ 2) atTop (𝓝 0) := by
    apply hd.congr'
    filter_upwards [BS_pos, xs_cond, eventually_ge_atTop 1] with n hB hc hn
    have hx : (0 : ℝ) < xs n := by exact_mod_cast hc.1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    change BS n ^ 2 / (n : ℝ) ^ 2 / ((xs n : ℝ) / n) ^ 2 = (BS n / (xs n : ℝ)) ^ 2
    field_simp [hB.ne', hx.ne', hn0.ne']
  have hQ := Real.continuous_sqrt.continuousAt.tendsto.comp hQ2
  have hQ0 : Tendsto (fun n => BS n / (xs n : ℝ)) atTop (𝓝 0) := by
    simp only [Function.comp_def, Real.sqrt_zero] at hQ
    apply hQ.congr'
    filter_upwards [BS_pos, xs_cond] with n hB hc
    have hx : (0 : ℝ) < xs n := by exact_mod_cast hc.1
    change Real.sqrt ((BS n / (xs n : ℝ)) ^ 2) = BS n / (xs n : ℝ)
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hB hx)]
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < BS n / (xs n : ℝ) := by
    filter_upwards [BS_pos, xs_cond] with n hB hc
    have hx : (0 : ℝ) < xs n := by exact_mod_cast hc.1
    exact div_pos hB hx
  have hQ0' : Tendsto (fun n => BS n / (xs n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hQ0, hpos⟩
  have hi := tendsto_inv_nhdsGT_zero.comp hQ0'
  apply hi.congr'
  filter_upwards [BS_pos, xs_cond] with n hB hc; have hx : (0 : ℝ) < xs n := by exact_mod_cast hc.1
  change (BS n / (xs n : ℝ))⁻¹ = (xs n : ℝ) / BS n; field_simp
example : Tendsto (fun n => (xs n : ℝ) / boundaryScale (3 / 2) lams (fun n => 1 - bs n) n)
    atTop atTop := scale_top
private theorem sumMeasureZ_as_map (μ : PMF ℕ) (n : ℕ) :
    sumMeasureZ μ n = Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin n => μ.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi fun _ : Fin n => μ.toMeasure) =
      Measure.pi (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin n => μ.toMeasure)
      (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) μ.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl
example (n : ℕ) (z : ℤ) (hz : z < -(xs n : ℤ)) : sumMeasureZ mixturePMF n {(xs n : ℤ) + z} = 0 := by
  rw [sumMeasureZ_as_map, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (fun x : Fin n → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {(xs n : ℤ) + z} = ∅ := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    have hn : 0 ≤ ∑ i, (v i : ℤ) := by positivity
    omega
  rw [he, measure_empty]
private theorem normalDensity_neg (y : ℝ) : normalDensity 1 (-y) = normalDensity 1 y := by
  simp [normalDensity]
private theorem normalDensity_top : Tendsto (fun y : ℝ => normalDensity 1 y) atTop (𝓝 0) := by
  have hy2 : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hy : Tendsto (fun y : ℝ => -y ^ 2 / 2) atTop atBot := by
    simpa only [Function.comp_def, neg_div] using
      tendsto_neg_atTop_atBot.comp (hy2.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have he := Real.tendsto_exp_atBot.comp hy
  have hd := he.div_const (Real.sqrt (2 * Real.pi * (1 : ℝ)))
  simpa only [normalDensity, zero_div, Function.comp_def, neg_div, mul_one] using hd
private theorem normalDensity_one_le (y : ℝ) : normalDensity 1 y ≤ 1 := by
  have hD : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  unfold normalDensity; norm_num only [mul_one]
  apply (div_le_one (Real.sqrt_pos.2 (by positivity))).2
  exact (Real.exp_le_one_iff.2 (by rw [neg_div, neg_nonpos]; positivity)).trans hD
private theorem normalDensity_abs (y : ℝ) : normalDensity 1 |y| = normalDensity 1 y := by
  rcases abs_cases y with h | h <;> rw [h.1]; try rw [normalDensity_neg]
private theorem normalDensity_scale_uniform {B C : ℕ → ℝ}
    (hB : ∀ᶠ n in atTop, 0 < B n) (hC : ∀ᶠ n in atTop, 0 < C n)
    (hq : Tendsto (fun n => B n / C n) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z : ℤ,
      |normalDensity 1 ((z : ℝ) / B n) - normalDensity 1 ((z : ℝ) / C n)| < ε := by
  have ht : Tendsto (fun y : ℝ => |normalDensity 1 y|) atTop (𝓝 0) := by
    simpa using normalDensity_top.abs
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((ht.eventually (Iio_mem_nhds (by positivity : 0 < ε / 8))).and (eventually_gt_atTop (0 : ℝ)))
  have hApos : 0 < A := (hA A le_rfl).2
  have hsmall (y : ℝ) (hy : A ≤ |y|) : |normalDensity 1 y| < ε / 8 := by
    have h := (hA |y| hy).1
    rwa [normalDensity_abs] at h
  let K := A ^ 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hqabs : Tendsto (fun n => |B n / C n - 1|) atTop (𝓝 0) := by simpa using (hq.sub_const 1).abs
  filter_upwards [hB, hC, hq.eventually (Ioo_mem_nhds
      (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hqabs.eventually (Iio_mem_nhds (by positivity : 0 < 1 / (24 * K))),
    hqabs.eventually (Iio_mem_nhds (by positivity : 0 < ε / (48 * K)))]
    with n hBn hCn hqi hq1 hqε
  intro z; let q := B n / C n
  let y := (z : ℝ) / B n; have hq0 : 0 < q := div_pos hBn hCn
  have hyq : (z : ℝ) / C n = y * q := by
    dsimp [y, q]
    field_simp
  change |normalDensity 1 y - normalDensity 1 ((z : ℝ) / C n)| < ε; rw [hyq]
  by_cases hy : 2 * A ≤ |y|
  · have hyA : A ≤ |y| := by linarith
    have hyqA : A ≤ |y * q| := by
      rw [abs_mul, abs_of_pos hq0]
      calc
        A = (2 * A) * (1 / 2) := by ring
        _ ≤ |y| * q := mul_le_mul hy hqi.1.le (by norm_num) (abs_nonneg y)
    calc
      |normalDensity 1 y - normalDensity 1 (y * q)| ≤
          |normalDensity 1 y| + |normalDensity 1 (y * q)| := abs_sub _ _
      _ < ε / 8 + ε / 8 := add_lt_add (hsmall y hyA) (hsmall (y * q) hyqA)
      _ = ε / 4 := by ring
      _ < ε := by linarith
  · have hy' : |y| ≤ 2 * A := le_of_not_ge hy
    have hy2 : y ^ 2 ≤ 4 * A ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg y) hy' 2
      rwa [sq_abs, show (2 * A) ^ 2 = 4 * A ^ 2 by ring] at h
    have hq2 : |1 - q ^ 2| ≤ 3 * |q - 1| := by
      rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring, abs_mul,
        abs_of_pos (by linarith [hqi.1] : 0 < 1 + q), abs_sub_comm, show 1 + q = q + 1 by ring]
      calc
        |q - 1| * (q + 1) ≤ |q - 1| * 3 :=
          mul_le_mul_of_nonneg_left (by linarith [hqi.2]) (abs_nonneg _)
        _ = 3 * |q - 1| := by ring
    let a := -(y * q) ^ 2 / 2; let b := -y ^ 2 / 2
    have hform : |b - a| = y ^ 2 / 2 * |1 - q ^ 2| := by
      dsimp [a, b]
      rw [show -y ^ 2 / 2 - -(y * q) ^ 2 / 2 = y ^ 2 / 2 * (q ^ 2 - 1) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2), abs_sub_comm (q ^ 2) 1]
    have hgap : |b - a| ≤ 6 * A ^ 2 * |q - 1| := by
      rw [hform]
      calc
        y ^ 2 / 2 * |1 - q ^ 2| ≤ y ^ 2 / 2 * (3 * |q - 1|) :=
          mul_le_mul_of_nonneg_left hq2 (by positivity)
        _ ≤ (4 * A ^ 2) / 2 * (3 * |q - 1|) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy2 (by norm_num))
            (by positivity)
        _ = 6 * A ^ 2 * |q - 1| := by ring
    have hgap1 : |b - a| ≤ 1 := by
      apply hgap.trans
      apply le_of_lt
      calc
        6 * A ^ 2 * |q - 1| < 6 * A ^ 2 * (1 / (24 * K)) :=
          mul_lt_mul_of_pos_left hq1 (by positivity)
        _ = A ^ 2 / (4 * K) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).2 (by dsimp [K]; nlinarith [sq_nonneg A])
    have hAK : A ^ 2 / K < 1 := (div_lt_one hK).2 (by dsimp [K]; nlinarith [sq_nonneg A])
    have hcoef : 12 * A ^ 2 * (ε / (48 * K)) < ε / 4 := by
      calc
        12 * A ^ 2 * (ε / (48 * K)) = (ε / 4) * (A ^ 2 / K) := by ring
        _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hAK (by positivity)
        _ = ε / 4 := by ring
    have h2gap : 2 * |b - a| < ε / 4 := by
      calc
        2 * |b - a| ≤ 12 * A ^ 2 * |q - 1| := by linarith
        _ < 12 * A ^ 2 * (ε / (48 * K)) := mul_lt_mul_of_pos_left hqε (by positivity)
        _ < ε / 4 := hcoef
    have hexp : |Real.exp b - Real.exp a| ≤ 2 * |b - a| := by
      have hfac : Real.exp b - Real.exp a = Real.exp a * (Real.exp (b - a) - 1) := by
        rw [show Real.exp b = Real.exp a * Real.exp (b - a) by rw [← Real.exp_add]; congr 1; ring]
        ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos a)]
      calc
        Real.exp a * |Real.exp (b - a) - 1| ≤ 1 * (2 * |b - a|) :=
          mul_le_mul (Real.exp_le_one_iff.2 (by dsimp [a]; rw [neg_div, neg_nonpos]; positivity))
            (Real.abs_exp_sub_one_le hgap1) (abs_nonneg _) (by norm_num)
        _ = 2 * |b - a| := by ring
    have hD0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hD1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]
      linarith [Real.two_le_pi]
    have hnorm : |normalDensity 1 y - normalDensity 1 (y * q)| ≤ |Real.exp b - Real.exp a| := by
      dsimp [a, b]
      unfold normalDensity; norm_num only [mul_one]
      rw [← sub_div, abs_div, abs_of_pos hD0]
      simpa using div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hD1
    exact (hnorm.trans hexp).trans_lt (h2gap.trans (by linarith))
private theorem uniformGaussianLLT_of_ratio {ν : ℕ → PMF ℕ} {B C : ℕ → ℝ} {x : ℕ → ℕ}
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hr : Tendsto (fun n => C n / B n) atTop (𝓝 1))
    (h : UniformGaussianLLT ν B x) : UniformGaussianLLT ν C x := by
  have hC : ∀ᶠ n in atTop, 0 < C n := by
    filter_upwards [hr.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)), hB] with n hrn hBn
    exact (div_pos_iff_of_pos_right hBn).mp hrn
  have hi := hr.inv₀ one_ne_zero; rw [inv_one] at hi
  have hq : Tendsto (fun n => B n / C n) atTop (𝓝 1) := by
    apply hi.congr'
    filter_upwards [hB, hC] with n hBn hCn; field_simp
  intro ε hε; have hd := normalDensity_scale_uniform hB hC hq (ε / 4) (by positivity)
  have hclose : ∀ᶠ n in atTop, |C n / B n - 1| < ε / 4 := by
    have ht : Tendsto (fun n => |C n / B n - 1|) atTop (𝓝 0) := by simpa using (hr.sub_const 1).abs
    exact ht.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [h (ε / 4) (by positivity), hd, hclose,
    hr.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2)),
    hB, hC] with n he hd hrn hri hBn hCn
  intro z; have hez := he z
  unfold endpointLLTError at hez ⊢; let r := C n / B n
  let p := (sumMeasureZ (ν n) n {(x n : ℤ) + z}).toReal; let φ := normalDensity 1 ((z : ℝ) / B n)
  let ψ := normalDensity 1 ((z : ℝ) / C n); have hr0 : 0 < r := div_pos hCn hBn
  have hφ0 : 0 ≤ φ := by
    dsimp [φ]; unfold normalDensity; positivity
  have hφ1 : φ ≤ 1 := normalDensity_one_le _
  have hid : C n * p - ψ = r * (B n * p - φ) + (r - 1) * φ + (φ - ψ) := by
    dsimp [r]
    field_simp [hBn.ne']; ring
  have h1 : |r * (B n * p - φ)| ≤ 2 * (ε / 4) := by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul hri.2.le hez.le (abs_nonneg _) (by norm_num)
  have h2 : |(r - 1) * φ| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg hφ0]
    calc
      |r - 1| * φ ≤ |r - 1| * 1 := mul_le_mul_of_nonneg_left hφ1 (abs_nonneg _)
      _ < (ε / 4) * 1 := mul_lt_mul_of_pos_right hrn (by positivity)
      _ = ε / 4 := by ring
  change |C n * p - ψ| < ε; rw [hid]
  calc
    |r * (B n * p - φ) + (r - 1) * φ + (φ - ψ)| ≤
        |r * (B n * p - φ)| + |(r - 1) * φ| + |φ - ψ| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < 2 * (ε / 4) + ε / 4 + ε / 4 := by linarith [h1, h2, hd z]
    _ = ε := by ring
private noncomputable def VS (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * stepVariance
    (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n))
private theorem VS_div_BS : Tendsto (fun n => VS n / BS n) atTop (𝓝 1) := by
  have hne : ∀ᶠ n in atTop, BS n ^ 2 ≠ 0 := BS_pos.mono fun n hn => pow_ne_zero 2 hn.ne'
  have hs : Asymptotics.IsEquivalent atTop (fun n => BS n ^ 2) (fun n => (n : ℝ) * stepVariance
        (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n)) := mixture_scale
  have hr := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hs.symm
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hr
  simp only [Function.comp_def, Real.sqrt_one] at hsqrt
  apply hsqrt.congr'
  filter_upwards [BS_pos] with n hBn; change Real.sqrt (((n : ℝ) * stepVariance
    (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n)) / BS n ^ 2) = VS n / BS n
  unfold VS; rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hBn.le]
example : Asymptotics.IsEquivalent atTop (fun n => BS n ^ 2) (fun n => (n : ℝ) * stepVariance
        (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs n)) ∧
    UniformGaussianLLT (movingStepLaw mixturePMF (fun n => Real.log (bs n)) hθs) VS xs :=
  ⟨mixture_scale, uniformGaussianLLT_of_ratio BS_pos VS_div_BS mixture_llt⟩
example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, z < -(xs n : ℤ) →
    |normalDensity 1 ((z : ℝ) / BS n)| < ε := by
  have hlim : Tendsto (fun n => normalDensity 1 (-((xs n : ℝ) / BS n))) atTop (𝓝 0) := by
    have h := normalDensity_top.comp scale_top; simp only [Function.comp_def] at h
    apply h.congr'
    filter_upwards with n; exact (normalDensity_neg ((xs n : ℝ) / BS n)).symm
  have hev : ∀ᶠ n : ℕ in atTop, |normalDensity 1 (-((xs n : ℝ) / BS n))| < ε := by
    have ha : Tendsto (fun n => |normalDensity 1 (-((xs n : ℝ) / BS n))|) atTop (𝓝 0) := by
      simpa using hlim.abs
    exact ha.eventually (Iio_mem_nhds hε)
  filter_upwards [hev, BS_pos, xs_cond] with n hn hB hc; intro z hz
  have hx : (0 : ℝ) < xs n := by exact_mod_cast hc.1
  have hq : 0 < (xs n : ℝ) / BS n := div_pos hx hB
  have hzy : (z : ℝ) / BS n ≤ -((xs n : ℝ) / BS n) := by
    rw [← neg_div]
    apply (div_le_div_iff_of_pos_right hB).2
    exact_mod_cast (show z ≤ -(xs n : ℤ) by omega)
  have hsq : ((xs n : ℝ) / BS n) ^ 2 ≤ ((z : ℝ) / BS n) ^ 2 := by nlinarith
  have hd : normalDensity 1 ((z : ℝ) / BS n) ≤ normalDensity 1 (-((xs n : ℝ) / BS n)) := by
    unfold normalDensity
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h0 : 0 ≤ normalDensity 1 ((z : ℝ) / BS n) := by
    unfold normalDensity
    positivity
  rw [abs_of_nonneg h0]
  have hnon : 0 ≤ normalDensity 1 (-((xs n : ℝ) / BS n)) := by
    unfold normalDensity
    positivity
  rw [abs_of_nonneg hnon] at hn; exact lt_of_le_of_lt hd hn
example (n : ℕ) : normalDensity 1 ((0 : ℤ) / BS n) = 1 / Real.sqrt (2 * Real.pi) := by
  simp [normalDensity]
end BGW.Probability.BridgeConvergence.BoundaryInfinite
