/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGenerator
public import Mathlib.Probability.Distributions.Gaussian.Real

import BGW.Probability.Levy.FellerCore
import BGW.Probability.NNReal
import Mathlib.Data.NNRat.Encodable
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Fixtures for generator convergence test

This module contains the complete unit-descent, symmetric-kernel, Gaussian-marginal,
capped-exit and cutoff fixtures split from the narrow consumer; a separate consumer of the public
[BertoinKortchemski2016] module, it keeps private helpers shared by the descent and symmetric groups
with both fixture
groups.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

open BGW.Skorokhod BGW.Probability BGW.Analysis.RegularVariation
open BGW.Probability.Feller BGW.Probability.TimeChange

/-- The reflected one-step descent kernel: positive states descend by one and zero moves to one. -/
@[no_expose] noncomputable abbrev narrowDescentKernel : Kernel ℕ ℕ :=
  Kernel.deterministic (fun j => max 1 (j - 1)) (measurable_of_countable _)

/-- The unit-drift data with the prescribed reflected descent chain. -/
@[no_expose] noncomputable def narrowUnitDescentData : LogJumpGeneratorData where
  P := narrowDescentKernel
  a j := j
  Pi := 0
  b := -1
  σ := 0

private theorem narrowUnitDescentData_valid : narrowUnitDescentData.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change IsMarkovKernel narrowDescentKernel
    infer_instance
  · intro j hj
    change (Measure.dirac (max 1 (j - 1))) {0} = 0
    have hne : max 1 (j - 1) ≠ 0 := by omega
    simp [Measure.dirac_apply' _ (measurableSet_singleton 0), hne]
  · exact fun _ => Nat.cast_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  · simp [validLevyData, narrowUnitDescentData]

private noncomputable def narrowDescentIncrement (n : ℕ) : ℝ :=
  Real.log ((max 1 (n - 1) : ℕ) : ℝ) - Real.log n

private theorem narrowUnitDescent_jumpLaw {n : ℕ} (hn : 1 ≤ n) :
    logRatioJumpLaw narrowUnitDescentData.P n = Measure.dirac (narrowDescentIncrement n) := by
  rw [logRatioJumpLaw, ite_eq_right (by omega : n ≠ 0)]
  change (Measure.dirac (max 1 (n - 1))).map
    (fun k : ℕ => Real.log k - Real.log n) = _
  rw [Measure.map_dirac' (measurable_of_countable _)]
  rfl

private theorem narrowDescentIncrement_mem {n : ℕ} (hn : 2 ≤ n) :
    narrowDescentIncrement n ∈ Icc (-1 : ℝ) 1 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hmax : max 1 (n - 1) = n - 1 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hrpos : 0 < ((n : ℝ) - 1) / n := div_pos (by linarith) (by linarith)
  have hrle : ((n : ℝ) - 1) / n ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hrinv : (((n : ℝ) - 1) / n)⁻¹ ≤ 2 := by
    rw [inv_div, div_le_iff₀ (by linarith : (0 : ℝ) < n - 1)]
    nlinarith
  have hlow := Real.one_sub_inv_le_log_of_pos hrpos
  have hupp := Real.log_le_sub_one_of_pos hrpos
  rw [Real.log_div hne hn0] at hlow hupp
  rw [narrowDescentIncrement, hmax, hcast]
  constructor <;> linarith

private theorem narrowDescentIncrement_tendsto_zero :
    Tendsto narrowDescentIncrement atTop (𝓝 0) := by
  have hlim := (Real.tendsto_log_comp_add_sub_log (-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [narrowDescentIncrement, max_eq_right (by omega : 1 ≤ n - 1),
    Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num
  congr 1

private theorem narrowDescentFirstMoment_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * narrowDescentIncrement n) atTop (𝓝 (-1)) := by
  have hlim := (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [narrowDescentIncrement, max_eq_right (by omega : 1 ≤ n - 1), hcast,
    ← Real.log_div hne hn0]
  rw [show ((n : ℝ) - 1) / n = 1 + -1 / n by
    field_simp [hn0]
    ring]
  rfl

private theorem narrowUnitDescent_A2 : scaledTruncatedLogJumpMomentsConverge narrowUnitDescentData := by
  have hsecond : Tendsto (fun n : ℕ => (n : ℝ) * narrowDescentIncrement n ^ 2) atTop
      (𝓝 0) := by
    convert narrowDescentFirstMoment_tendsto.mul narrowDescentIncrement_tendsto_zero using 1
    · ext n
      ring
    · norm_num
  constructor
  · apply narrowDescentFirstMoment_tendsto.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [narrowUnitDescent_jumpLaw (by omega : 1 ≤ n), MeasureTheory.setIntegral_dirac,
      ite_eq_left (narrowDescentIncrement_mem hn)]
    rfl
  · rw [show ((narrowUnitDescentData.σ : ℝ) ^ 2 +
        ∫ _y in Icc (-1 : ℝ) 1, _y ^ 2 ∂narrowUnitDescentData.Pi) = 0 by
      simp [narrowUnitDescentData]]
    apply hsecond.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [narrowUnitDescent_jumpLaw (by omega : 1 ≤ n), MeasureTheory.setIntegral_dirac,
      ite_eq_left (narrowDescentIncrement_mem hn)]
    simp [narrowUnitDescentData]

private theorem narrowVagueExp_increment {n : ℕ} (hn : 2 ≤ n) :
    vagueRatioExp (narrowDescentIncrement n) = ENNReal.ofReal (((n : ℝ) - 1) / n) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hrpos : 0 < ((n : ℝ) - 1) / n := div_pos (by linarith) (by linarith)
  rw [vagueRatioExp, narrowDescentIncrement, max_eq_right (by omega : 1 ≤ n - 1), hcast,
    ← Real.log_div hne hn0, Real.exp_log hrpos]

private theorem narrowUnitDescent_A1 : scaledJumpRatioVagueConvergence narrowUnitDescentData := by
  intro f hf
  let K : Set ℝ≥0∞ := Subtype.val '' tsupport f
  have hK : IsCompact K := hf.image continuous_subtype_val
  have h1 : (1 : ℝ≥0∞) ∉ K := by
    rintro ⟨z, _hz, hz1⟩
    exact z.2 hz1
  have hKnhds : Kᶜ ∈ 𝓝 (1 : ℝ≥0∞) := hK.isClosed.compl_mem_nhds h1
  have hexp : Tendsto (fun n => Real.exp (narrowDescentIncrement n)) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ narrowDescentIncrement) atTop (𝓝 1)
    simpa using (Real.continuous_exp.tendsto 0).comp narrowDescentIncrement_tendsto_zero
  have hofReal := (ENNReal.continuous_ofReal.tendsto 1).comp hexp
  have hratio : Tendsto (fun n => vagueRatioExp (narrowDescentIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    change Tendsto (ENNReal.ofReal ∘ fun n => Real.exp (narrowDescentIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞))
    simpa using hofReal
  have hzero : Tendsto (fun n => narrowUnitDescentData.a n *
      ∫ y, vagueRatioExtend f (vagueRatioExp y) ∂logRatioJumpLaw narrowUnitDescentData.P n)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hratio.eventually hKnhds, eventually_ge_atTop 2] with n hnK hn
    rw [narrowUnitDescent_jumpLaw (by omega : 1 ≤ n), MeasureTheory.integral_dirac]
    rw [narrowVagueExp_increment hn] at hnK ⊢
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hrne : ENNReal.ofReal (((n : ℝ) - 1) / n) ≠ 1 := by
      apply ne_of_lt
      rw [ENNReal.ofReal_lt_one]
      exact (div_lt_one (by linarith)).2 (by linarith)
    rw [vagueRatioExtend, dite_eq_right hrne]
    have hfn : f ⟨ENNReal.ofReal (((n : ℝ) - 1) / n), hrne⟩ = 0 := by
      by_contra hne
      exact hnK ⟨_, subset_tsupport f (Function.mem_support.mpr hne), rfl⟩
    simp [hfn]
  simpa [narrowUnitDescentData] using hzero

/-- The unit-descent fixture discharges both analytical [BertoinKortchemski2016] hypotheses. -/
theorem generatorConvergenceNarrow_unitDescent_A1_A2 :
    scaledJumpRatioVagueConvergence narrowUnitDescentData ∧ scaledTruncatedLogJumpMomentsConverge narrowUnitDescentData :=
  ⟨narrowUnitDescent_A1, narrowUnitDescent_A2⟩

private theorem narrowUnitDescent_exponent (u : ℝ) :
    logJumpLevyExponent narrowUnitDescentData u = -Complex.I * u := by
  simp [logJumpLevyExponent, narrowUnitDescentData]

/-- At a fixed time the unit-descent Lévy marginal is the expected Dirac mass. -/
theorem generatorConvergenceNarrow_unitDescent_marginal (x : ℝ) (t : ℝ≥0) :
    (levyLocalLaw narrowUnitDescentData x).map (DLoc.eval t) =
      ⟨Measure.dirac (x - t), inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (levyLocalLaw narrowUnitDescentData x : Measure DLoc).map (DLoc.eval t) =
    Measure.dirac (x - t)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_levyLocalLaw narrowUnitDescentData narrowUnitDescentData_valid.2.2.2.2,
    narrowUnitDescent_exponent, charFun_dirac, Real.inner_apply]
  congr 1
  push_cast
  ring

/-- The deterministic whole descent path from a real start. -/
@[no_expose] noncomputable def narrowUnitDescentPath (x : ℝ) : DLoc :=
  ⟨fun t => x - (t : ℝ), (continuous_const.sub NNReal.continuous_coe).isCadlag⟩

private theorem narrow_cadlag_eq_of_nnrat (p q : DLoc)
    (h : ∀ r : ℚ≥0, p.1 (r : ℝ≥0) = q.1 (r : ℝ≥0)) : p = q := by
  apply Subtype.ext
  funext t
  by_contra hne
  let d : ℝ≥0 → ℝ := fun u => p.1 u - q.1 u
  have hd : IsCadlag d := p.2.sub q.2
  have hdt : d t ≠ 0 := sub_ne_zero.mpr hne
  have hnhds : d ⁻¹' ({0}ᶜ : Set ℝ) ∈ 𝓝[>] t :=
    hd.isRightContinuous t (isOpen_compl_singleton.mem_nhds hdt)
  obtain ⟨u, hu, hsub⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (by simp : t < t + 1)).1 hnhds
  obtain ⟨r, htr, hru⟩ := exists_nnrat_btwn hu.1
  have hdr : d (r : ℝ≥0) ≠ 0 := hsub ⟨htr, hru⟩
  exact hdr (sub_eq_zero.mpr (h r))

private theorem narrow_unitDescent_pathLaw (x : ℝ) :
    levyLocalLaw narrowUnitDescentData x =
      ⟨Measure.dirac (narrowUnitDescentPath x), inferInstance⟩ := by
  let d := narrowUnitDescentPath x
  let μ : Measure DLoc := levyLocalLaw narrowUnitDescentData x
  have hrational : ∀ᵐ p ∂μ, ∀ r : ℚ≥0, p.1 (r : ℝ≥0) = d.1 (r : ℝ≥0) := by
    apply ae_all_iff.2
    intro r
    have hmap : μ.map (DLoc.eval r) = Measure.dirac (d.1 (r : ℝ≥0)) := by
      have hm := congrArg ProbabilityMeasure.toMeasure
        (generatorConvergenceNarrow_unitDescent_marginal x (r : ℝ≥0))
      simpa [μ, d, narrowUnitDescentPath, DLoc.eval] using hm
    have hae : ∀ᵐ y ∂(μ.map (DLoc.eval r)), y = d.1 (r : ℝ≥0) := by
      rw [hmap]
      exact ae_eq_dirac _
    exact (ae_map_iff (DLoc.measurable_eval (r : ℝ≥0)).aemeasurable
      (measurableSet_singleton (d.1 (r : ℝ≥0)))).mp hae
  have hpaths : ∀ᵐ p ∂μ, p = d := hrational.mono fun p hp =>
    narrow_cadlag_eq_of_nnrat p d hp
  apply ProbabilityMeasure.toMeasure_injective
  change μ = Measure.dirac d
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ => d) := Measure.map_congr hpaths
    _ = Measure.dirac d := by rw [Measure.map_const, measure_univ, one_smul]

/-- The two starts required by the unit-descent test have deterministic whole-path laws,
proved from their rational evaluations and càdlàg uniqueness. -/
theorem generatorConvergenceNarrow_unitDescent_starts :
    levyLocalLaw narrowUnitDescentData 0 =
        ⟨Measure.dirac (narrowUnitDescentPath 0), inferInstance⟩ ∧
      levyLocalLaw narrowUnitDescentData (Real.log 2) =
        ⟨Measure.dirac (narrowUnitDescentPath (Real.log 2)), inferInstance⟩ :=
  ⟨narrow_unitDescent_pathLaw 0, narrow_unitDescent_pathLaw (Real.log 2)⟩

/-- Positive holding clocks and a zero rate hold the initial state forever. -/
theorem generatorConvergenceNarrow_zeroRate_positiveHolds (t : ℝ) :
    minimalCemeteryPathValue (fun _ : ℕ => (0 : WithTop ℝ)) (fun _ => 0) (fun _ => 1) t = 0 := by
  simp [minimalCemeteryPathValue, cemeteryJumpTime]

/-- The [BertoinKortchemski2016] cutoff generator agrees with interpolation below the cutoff for the
unit fixture. -/
theorem generatorConvergenceNarrow_unitDescent_generator {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) {x : ℝ} (hx : x < Real.log n) :
    truncatedGenerator narrowUnitDescentData n f x =
      interpGenerator narrowUnitDescentData n f x := by
  exact truncatedGenerator_eq_interpolate narrowUnitDescentData
    narrowUnitDescentData_valid hn f hf hx

/-- Accumulating zero holds take the pre-regularization value to its cemetery fallback. -/
theorem generatorConvergenceNarrow_accumulatingHolds_fallback (t : ℝ) :
    minimalCemeteryPathValue (fun k : ℕ => if k % 2 = 0 then (0 : WithTop ℝ) else 1)
      (fun _ => 1) (fun _ => 0) t = ⊤ := by
  simp [minimalCemeteryPathValue, cemeteryJumpTime]

/-- A symmetric nearest-neighbour chain: above state one, both neighbours have weight one half. -/
@[no_expose] noncomputable def narrowSymmetricKernel : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun j =>
    if j = 0 then Measure.dirac 0 else
    if j = 1 then Measure.dirac 2 else
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (j - 1) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (j + 1)

/-- The symmetric fixture has drift minus one half, variance one, and zero Lévy measure. -/
@[no_expose] noncomputable def narrowSymmetricData : LogJumpGeneratorData where
  P := narrowSymmetricKernel
  a j := (j : ℝ) ^ 2
  Pi := 0
  b := -1 / 2
  σ := 1

private theorem narrowSymmetricData_validLevy : validLevyData narrowSymmetricData := by
  simp [validLevyData, narrowSymmetricData]

private theorem narrowSymmetricKernel_markov : IsMarkovKernel narrowSymmetricKernel := by
  constructor
  intro j
  constructor
  change (if j = 0 then Measure.dirac 0 else if j = 1 then Measure.dirac 2 else
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (j - 1) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (j + 1)) univ = 1
  by_cases h0 : j = 0
  · simp [h0]
  by_cases h1 : j = 1
  · rw [h1]
    simp
  simp [h0, h1, ENNReal.inv_two_add_inv_two]

private theorem narrowSymmetricKernel_apply (j : ℕ) :
    narrowSymmetricKernel j = if j = 0 then Measure.dirac 0 else
      if j = 1 then Measure.dirac 2 else
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (j - 1) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (j + 1) := rfl

/-- The symmetric nearest-neighbour data are valid at every discrete index. -/
theorem narrowSymmetricData_valid : narrowSymmetricData.Valid := by
  refine ⟨narrowSymmetricKernel_markov, ?_, ?_, ?_, narrowSymmetricData_validLevy⟩
  · intro j hj
    have h0 : j ≠ 0 := by omega
    by_cases h1 : j = 1
    · change narrowSymmetricKernel j {0} = 0
      rw [narrowSymmetricKernel_apply, ite_eq_right h0, ite_eq_left h1]
      simp
    have hm : j - 1 ≠ 0 := by omega
    change narrowSymmetricKernel j {0} = 0
    rw [narrowSymmetricKernel_apply, ite_eq_right h0, ite_eq_right h1]
    simp [Measure.add_apply, Measure.smul_apply, hm]
  · intro j
    exact sq_nonneg (j : ℝ)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    change (0 : ℝ) < (n : ℝ) ^ 2
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity

private noncomputable def narrowSymmetricUpIncrement (n : ℕ) : ℝ :=
  Real.log (n + 1 : ℕ) - Real.log n

private theorem narrowSymmetricUpIncrement_eq {n : ℕ} (hn : 1 ≤ n) :
    narrowSymmetricUpIncrement n = Real.log (1 + 1 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [narrowSymmetricUpIncrement, Nat.cast_add, Nat.cast_one,
    ← Real.log_div (by positivity) hn0]
  congr 1
  field_simp

private theorem narrowSymmetricDownIncrement_eq {n : ℕ} (hn : 2 ≤ n) :
    narrowDescentIncrement n = Real.log (1 + -1 / (n : ℝ)) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [narrowDescentIncrement, max_eq_right (by omega : 1 ≤ n - 1), hcast,
    ← Real.log_div hne hn0]
  congr 1
  field_simp
  ring

private theorem narrowSymmetricUpIncrement_mem {n : ℕ} (hn : 1 ≤ n) :
    narrowSymmetricUpIncrement n ∈ Icc (-1 : ℝ) 1 := by
  rw [narrowSymmetricUpIncrement_eq hn]
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 1 + 1 / n := by positivity
  have hfraction : (0 : ℝ) ≤ 1 / n := by positivity
  constructor
  · have hnonneg : 0 ≤ Real.log (1 + 1 / (n : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  · have hdiv : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hnreal
    exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)

private theorem narrowSymmetricUpIncrement_tendsto_zero :
    Tendsto narrowSymmetricUpIncrement atTop (𝓝 0) := by
  apply Real.tendsto_log_nat_add_one_sub_log.congr'
  filter_upwards [] with n
  simp only [narrowSymmetricUpIncrement, Nat.cast_add, Nat.cast_one]

private theorem narrowSymmetricUpFirstMoment_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * narrowSymmetricUpIncrement n) atTop (𝓝 1) := by
  have hlim := (Real.tendsto_mul_log_one_add_div_atTop 1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [narrowSymmetricUpIncrement_eq hn]
  rfl

private theorem narrowSymmetric_jumpLaw {n : ℕ} (hn : 2 ≤ n) :
    logRatioJumpLaw narrowSymmetricData.P n =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (narrowDescentIncrement n) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (narrowSymmetricUpIncrement n) := by
  rw [logRatioJumpLaw, ite_eq_right (by omega : n ≠ 0)]
  change ((if n = 0 then Measure.dirac 0 else if n = 1 then Measure.dirac 2 else
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (n - 1) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (n + 1)).map
        (fun k : ℕ => Real.log k - Real.log n)) = _
  rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1),
    Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_dirac' (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _)]
  have hmax : max 1 (n - 1) = n - 1 := by omega
  simp only [narrowDescentIncrement, narrowSymmetricUpIncrement, hmax]

private theorem narrowSymmetric_integral (g : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∫ y, g y ∂logRatioJumpLaw narrowSymmetricData.P n) =
      (g (narrowDescentIncrement n) + g (narrowSymmetricUpIncrement n)) / 2 := by
  rw [narrowSymmetric_jumpLaw hn, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by finiteness))
    ((integrable_dirac (by simp)).smul_measure (by finiteness))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem narrowSymmetricFirstMoment_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      (narrowDescentIncrement n + narrowSymmetricUpIncrement n) / 2) atTop (𝓝 (-1 / 2)) := by
  have hsquare : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
    simpa only [pow_two] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := ((Real.tendsto_mul_log_one_add_div_atTop (-1)).comp hsquare).const_mul
    (1 / 2 : ℝ)
  have hconv : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      (narrowDescentIncrement n + narrowSymmetricUpIncrement n) / 2) atTop
      (𝓝 ((1 / 2 : ℝ) * (-1))) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsub : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hdown : narrowDescentIncrement n = Real.log (((n : ℝ) - 1) / n) := by
      rw [narrowSymmetricDownIncrement_eq hn, show (1 : ℝ) + -1 / n = ((n : ℝ) - 1) / n by
        field_simp
        ring]
    have hup : narrowSymmetricUpIncrement n = Real.log (((n : ℝ) + 1) / n) := by
      rw [narrowSymmetricUpIncrement_eq (by omega), show (1 : ℝ) + 1 / n = ((n : ℝ) + 1) / n by
        field_simp]
    have hlog : narrowDescentIncrement n + narrowSymmetricUpIncrement n =
        Real.log (1 + -1 / (n : ℝ) ^ 2) := by
      rw [hdown, hup, ← Real.log_mul (div_ne_zero hsub hn0)
        (div_ne_zero (by linarith) hn0)]
      congr 1
      field_simp
      ring
    rw [hlog]
    simp only [Function.comp_apply, one_div]
    ring
  norm_num at hconv ⊢
  exact hconv

private theorem narrowSymmetricSecondMoment_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      (narrowDescentIncrement n ^ 2 + narrowSymmetricUpIncrement n ^ 2) / 2) atTop (𝓝 1) := by
  have hlim := ((narrowDescentFirstMoment_tendsto.pow 2).add
    (narrowSymmetricUpFirstMoment_tendsto.pow 2)).const_mul (1 / 2 : ℝ)
  convert hlim using 1
  · ext n
    ring
  · norm_num

/-- Both truncated logarithmic moment limits of the symmetric nearest-neighbour rows. -/
theorem narrowSymmetric_A2 : scaledTruncatedLogJumpMomentsConverge narrowSymmetricData := by
  constructor
  · apply narrowSymmetricFirstMoment_tendsto.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← integral_indicator measurableSet_Icc, narrowSymmetric_integral _ hn,
      indicator_of_mem (narrowDescentIncrement_mem hn),
      indicator_of_mem (narrowSymmetricUpIncrement_mem (by omega))]
    simp only [narrowSymmetricData]
    ring
  · rw [show ((narrowSymmetricData.σ : ℝ) ^ 2 +
        ∫ _y in Icc (-1 : ℝ) 1, _y ^ 2 ∂narrowSymmetricData.Pi) = 1 by
      simp [narrowSymmetricData]]
    apply narrowSymmetricSecondMoment_tendsto.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← integral_indicator measurableSet_Icc, narrowSymmetric_integral _ hn,
      indicator_of_mem (narrowDescentIncrement_mem hn),
      indicator_of_mem (narrowSymmetricUpIncrement_mem (by omega))]
    simp only [narrowSymmetricData]
    ring

private theorem narrowVagueExp_upIncrement {n : ℕ} (hn : 1 ≤ n) :
    vagueRatioExp (narrowSymmetricUpIncrement n) = ENNReal.ofReal (((n : ℝ) + 1) / n) := by
  rw [vagueRatioExp, narrowSymmetricUpIncrement_eq hn]
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / n := by positivity
  have heq : (1 : ℝ) + 1 / n = ((n : ℝ) + 1) / n := by field_simp
  rw [heq, Real.exp_log hpos]

/-- A1 for the symmetric nearest-neighbour rows, away from the neutral ratio. -/
theorem narrowSymmetric_A1 : scaledJumpRatioVagueConvergence narrowSymmetricData := by
  intro f hf
  let K : Set ℝ≥0∞ := Subtype.val '' tsupport f
  have hK : IsCompact K := hf.image continuous_subtype_val
  have h1 : (1 : ℝ≥0∞) ∉ K := by
    rintro ⟨z, _hz, hz1⟩
    exact z.2 hz1
  have hKnhds : Kᶜ ∈ 𝓝 (1 : ℝ≥0∞) := hK.isClosed.compl_mem_nhds h1
  have hdownExp : Tendsto (fun n => Real.exp (narrowDescentIncrement n)) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ narrowDescentIncrement) atTop (𝓝 1)
    simpa using (Real.continuous_exp.tendsto 0).comp narrowDescentIncrement_tendsto_zero
  have hupExp : Tendsto (fun n => Real.exp (narrowSymmetricUpIncrement n)) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ narrowSymmetricUpIncrement) atTop (𝓝 1)
    simpa using (Real.continuous_exp.tendsto 0).comp narrowSymmetricUpIncrement_tendsto_zero
  have hdown : Tendsto (fun n => vagueRatioExp (narrowDescentIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    change Tendsto (ENNReal.ofReal ∘ fun n => Real.exp (narrowDescentIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞))
    simpa using (ENNReal.continuous_ofReal.tendsto 1).comp hdownExp
  have hup : Tendsto (fun n => vagueRatioExp (narrowSymmetricUpIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    change Tendsto (ENNReal.ofReal ∘ fun n => Real.exp (narrowSymmetricUpIncrement n)) atTop
      (𝓝 (1 : ℝ≥0∞))
    simpa using (ENNReal.continuous_ofReal.tendsto 1).comp hupExp
  have hzero : Tendsto (fun n => narrowSymmetricData.a n *
      ∫ y, vagueRatioExtend f (vagueRatioExp y) ∂logRatioJumpLaw narrowSymmetricData.P n)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hdown.eventually hKnhds, hup.eventually hKnhds,
      eventually_ge_atTop 2] with n hdn hun hn
    rw [narrowSymmetric_integral _ hn]
    rw [narrowVagueExp_increment hn] at hdn ⊢
    rw [narrowVagueExp_upIncrement (by omega)] at hun ⊢
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hdne : ENNReal.ofReal (((n : ℝ) - 1) / n) ≠ 1 := by
      apply ne_of_lt
      rw [ENNReal.ofReal_lt_one]
      exact (div_lt_one (by linarith)).2 (by linarith)
    have hune : ENNReal.ofReal (((n : ℝ) + 1) / n) ≠ 1 := by
      apply ne_of_gt
      rw [ENNReal.one_lt_ofReal]
      exact (one_lt_div (by linarith)).2 (by linarith)
    rw [vagueRatioExtend, dite_eq_right hdne, vagueRatioExtend, dite_eq_right hune]
    have hfd : f ⟨ENNReal.ofReal (((n : ℝ) - 1) / n), hdne⟩ = 0 := by
      by_contra hne
      exact hdn ⟨_, subset_tsupport f (Function.mem_support.mpr hne), rfl⟩
    have hfu : f ⟨ENNReal.ofReal (((n : ℝ) + 1) / n), hune⟩ = 0 := by
      by_contra hne
      exact hun ⟨_, subset_tsupport f (Function.mem_support.mpr hne), rfl⟩
    simp [hfd, hfu, narrowSymmetricData]
  simpa [narrowSymmetricData] using hzero

/-- The symmetric nearest-neighbour rows themselves satisfy A1 and both A2 moment limits. -/
theorem generatorConvergenceNarrow_symmetric_A1_A2 :
    scaledJumpRatioVagueConvergence narrowSymmetricData ∧ scaledTruncatedLogJumpMomentsConverge narrowSymmetricData :=
  ⟨narrowSymmetric_A1, narrowSymmetric_A2⟩

private theorem narrowSymmetric_exponent (u : ℝ) :
    logJumpLevyExponent narrowSymmetricData u = -(u : ℂ) ^ 2 / 2 - Complex.I * u / 2 := by
  simp [logJumpLevyExponent, narrowSymmetricData]
  ring

/-- The time-one symmetric marginal is identified through its actual Gaussian characteristic
function, not merely by an equality of drifts and variances. -/
theorem generatorConvergenceNarrow_symmetric_timeOne_gaussian :
    (levyLocalLaw narrowSymmetricData 0).map (DLoc.eval 1) =
      ⟨gaussianReal (-1 / 2) 1, inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (levyLocalLaw narrowSymmetricData 0 : Measure DLoc).map (DLoc.eval 1) =
    gaussianReal (-1 / 2) 1
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_levyLocalLaw narrowSymmetricData narrowSymmetricData_validLevy,
    narrowSymmetric_exponent, charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- Capped first strict exit from the closed unit interval on the horizon `[0,2]`. -/
@[no_expose] noncomputable def narrowCappedExit (f : ℝ → ℝ) : ℝ :=
  sInf (insert 2 {t : ℝ | t ∈ Icc (0 : ℝ) 2 ∧ 1 < |f t|})

/-- The capped path and its uncapped counterpart agree through time one. -/
theorem generatorConvergenceNarrow_exit_paths_prefix {t : ℝ} (ht : t ≤ 1) :
    min t 1 = t := min_eq_left ht

/-- For the capped path there is no strict exit before the terminal sentinel. -/
theorem generatorConvergenceNarrow_cappedExit_cappedPath :
    narrowCappedExit (fun t => min t 1) = 2 := by
  have hset : insert 2 {t : ℝ | t ∈ Icc (0 : ℝ) 2 ∧ 1 < |min t 1|} = {2} := by
    ext t
    constructor
    · rintro (rfl | ⟨ht, hexit⟩)
      · rfl
      · have hle : |min t 1| ≤ 1 := abs_le.mpr ⟨le_min (by linarith [ht.1])
          (by norm_num), min_le_right _ _⟩
        exact (not_lt_of_ge hle hexit).elim
    · intro ht
      subst t
      exact Or.inl rfl
  rw [narrowCappedExit, hset, csInf_singleton]

/-- The uncapped path has capped strict-exit infimum one, its first genuine exit time. -/
theorem generatorConvergenceNarrow_cappedExit_uncappedPath :
    narrowCappedExit id = 1 := by
  have hset : insert 2 {t : ℝ | t ∈ Icc (0 : ℝ) 2 ∧ 1 < |id t|} = Ioc 1 2 := by
    ext t
    constructor
    · rintro (rfl | ⟨⟨ht0, ht2⟩, hexit⟩)
      · exact ⟨by norm_num, le_rfl⟩
      · refine ⟨?_, ht2⟩
        have ht1 : 1 < t := by simpa only [id_eq, abs_of_nonneg ht0] using hexit
        exact ht1
    · rintro ⟨ht1, ht2⟩
      have ht0 : 0 ≤ t := by linarith
      exact Or.inr ⟨⟨ht0, ht2⟩, by simpa [id_eq, abs_of_nonneg ht0]⟩
  rw [narrowCappedExit, hset]
  exact (isGLB_Ioc (by norm_num : (1 : ℝ) < 2)).csInf_eq ⟨2, by norm_num⟩

/-- Cutoff coincidence is exercised both strictly before exit and at the exit jump. -/
theorem generatorConvergenceNarrow_cutoff_through_exit
    (data : LogJumpGeneratorData) (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (n : ℕ) (x : ℝ) (T : ℝ≥0) {Ω : Type} [MeasurableSpace Ω]
    (C : CutoffCoupling data hdata hA1 hA2 n x T Ω) :
    (∀ᵐ w ∂(C.law : Measure Ω), ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
        ENNReal.ofReal t.1 < C.exitTime w → C.truncatedPath w t = C.untruncatedPath w t) ∧
      ∀ᵐ w ∂(C.law : Measure Ω), C.exitTime w ≠ ⊤ →
        ∀ hT : (C.exitTime w).toReal ≤ (T : ℝ),
          C.truncatedPath w ⟨(C.exitTime w).toReal, ENNReal.toReal_nonneg, hT⟩ =
            C.untruncatedPath w
              ⟨(C.exitTime w).toReal, ENNReal.toReal_nonneg, hT⟩ := by
  refine ⟨C.coincide_through_exit.mono fun _ h t ht => h t ht.le, ?_⟩
  filter_upwards [C.coincide_through_exit] with w hw htop hT
  apply hw
  rw [ENNReal.ofReal_toReal htop]

/-- The actual symmetric coupling at `n = 2`, started at `log 2`, coincides before and at the
exit jump. The embedded `4 → 5` jump has probability one half and exits the log-cutoff. Positivity
of the exit event `{exitTime ≤ 1}` under the coupling law is not formalized, so the "at exit"
clause is exercised only through `coincide_through_exit`. -/
theorem generatorConvergenceNarrow_cutoff_symmetric_four_five :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (C : CutoffCoupling narrowSymmetricData narrowSymmetricData_valid
        narrowSymmetric_A1 narrowSymmetric_A2 2 (Real.log 2) 1 Ω),
      (∀ᵐ w ∂(C.law : Measure Ω), ∀ t : Set.Icc (0 : ℝ) (1 : ℝ),
          ENNReal.ofReal t.1 < C.exitTime w → C.truncatedPath w t = C.untruncatedPath w t) ∧
        (∀ᵐ w ∂(C.law : Measure Ω), C.exitTime w ≠ ⊤ →
          ∀ hT : (C.exitTime w).toReal ≤ (1 : ℝ),
            C.truncatedPath w ⟨(C.exitTime w).toReal, ENNReal.toReal_nonneg, hT⟩ =
              C.untruncatedPath w
                ⟨(C.exitTime w).toReal, ENNReal.toReal_nonneg, hT⟩) ∧
        narrowSymmetricData.P 4 {5} = (2 : ℝ≥0∞)⁻¹ ∧
        Real.log 2 < |Real.log 5 - Real.log 2| := by
  obtain ⟨Ω, mΩ, ⟨C⟩⟩ := exists_cutoffCoupling narrowSymmetricData
    narrowSymmetricData_valid narrowSymmetric_A1 narrowSymmetric_A2 2 (Real.log 2) 1
  let _ := mΩ
  refine ⟨Ω, mΩ, C, ?_⟩
  have hcoincidence := generatorConvergenceNarrow_cutoff_through_exit narrowSymmetricData
    narrowSymmetricData_valid narrowSymmetric_A1 narrowSymmetric_A2 2 (Real.log 2) 1 C
  refine ⟨hcoincidence.1, hcoincidence.2, ?_, ?_⟩
  · change (if (4 : ℕ) = 0 then Measure.dirac 0 else if (4 : ℕ) = 1 then Measure.dirac 2 else
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (4 - 1) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (4 + 1)) {5} = _
    norm_num [Measure.add_apply, Measure.smul_apply]
  · rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))]
    have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hlog45 : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith

