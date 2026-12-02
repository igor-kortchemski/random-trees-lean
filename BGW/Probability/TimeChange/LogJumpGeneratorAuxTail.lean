/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.LogJumpGeneratorAuxIntegrability

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.UrysohnsLemma

/-!
# Uniform extreme-jump tails from [BertoinKortchemski2016]'s A1

This module bounds simultaneous extreme jumps for all scaled lattice laws and deduces the
uniform-at-infinity estimate for the truncated generators.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

private def jumpTail (Y : ℕ) : Set ℝ := {y | (Y : ℝ) < |y|}

private theorem measurable_jumpTail (Y : ℕ) : MeasurableSet (jumpTail Y) := by
  exact measurableSet_lt measurable_const continuous_abs.measurable

private theorem jumpTail_antitone : Antitone jumpTail := by
  intro Y Z hYZ y hy
  change (Y : ℝ) < |y|
  change (Z : ℝ) < |y| at hy
  exact (Nat.cast_le.2 hYZ).trans_lt hy

private theorem iInter_jumpTail : ⋂ Y, jumpTail Y = ∅ := by
  ext y
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨Y, hY⟩ := exists_nat_gt |y|
  exact (not_lt_of_ge hY.le) (h Y)

private theorem tendsto_finite_jumpTail (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun Y => μ (jumpTail Y)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := jumpTail)
    (fun Y => (measurable_jumpTail Y).nullMeasurableSet) jumpTail_antitone
    ⟨0, measure_ne_top _ _⟩
  rw [iInter_jumpTail, measure_empty] at h
  exact h

private theorem exists_finite_tail (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) : ∃ Y : ℕ, ∀ Z ≥ Y, μ.real (jumpTail Z) < ε := by
  have h := tendsto_finite_jumpTail μ
  have hreal : Tendsto (fun Y => μ.real (jumpTail Y)) atTop (𝓝 0) := by
    exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp h
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hreal.eventually (Iio_mem_nhds hε))
  exact ⟨Y, fun Z hZ => hY Z hZ⟩

private noncomputable def ratioPoint (y : ℝ) : VagueRatioState :=
  if hy : y = 0 then ⟨0, zero_ne_one⟩ else ⟨vagueRatioExp y, by
    simp only [vagueRatioExp, ne_eq, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff]
    exact hy⟩

private noncomputable def ratioTest (f : C(VagueRatioState, ℝ)) (y : ℝ) : ℝ :=
  ({0}ᶜ : Set ℝ).indicator (fun z => f (ratioPoint z)) y

private theorem measurable_ratioPoint : Measurable ratioPoint := by
  unfold ratioPoint
  have hm := Measurable.dite (s := ({0} : Set ℝ))
    (f := fun _ : ({0} : Set ℝ) => (⟨0, zero_ne_one⟩ : VagueRatioState))
    (g := fun y : ({0}ᶜ : Set ℝ) => ⟨ENNReal.ofReal (Real.exp (y : ℝ)), by
      have hy : (y : ℝ) ≠ 0 := by
        intro hy
        exact y.2 (by simp [hy])
      simp only [ne_eq, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff]
      exact hy⟩)
    measurable_const (by fun_prop)
    (measurableSet_singleton 0)
  simpa only [Set.mem_singleton_iff, vagueRatioExp] using hm

private theorem ratioTest_eq (f : C(VagueRatioState, ℝ)) {y : ℝ} (hy : y ≠ 0) :
    ratioTest f y = vagueRatioExtend f (vagueRatioExp y) := by
  simp [ratioTest, ratioPoint, vagueRatioExtend, hy, vagueRatioExp]

private theorem exists_ratioTest (data : LogJumpGeneratorData) (hdata : validLevyData data)
    (Y : ℕ) (hY : 1 ≤ Y) : ∃ (F : C(VagueRatioState, ℝ)) (G : ℝ → ℝ),
      HasCompactSupport F ∧ G = ratioTest F ∧
      Measurable G ∧ Integrable G data.Pi ∧ (∀ y, 0 ≤ G y) ∧ (∀ y, G y ≤ 1) ∧
      (∀ y, ((Y + 1 : ℕ) : ℝ) < |y| → G y = 1) ∧
      (∀ y, |y| ≤ (Y : ℝ) → G y = 0) ∧
      (∫ y, G y ∂data.Pi) ≤ data.Pi.real (jumpTail Y) := by
  let low : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((Y + 1 : ℕ) : ℝ)))
  let high : ℝ≥0∞ := ENNReal.ofReal (Real.exp (((Y + 1 : ℕ) : ℝ)))
  let midlow : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(Y : ℝ)))
  let midhigh : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Y : ℝ))
  let S₀ : Set ℝ≥0∞ := Iic low ∪ Ici high
  let C₀ : Set ℝ≥0∞ := Icc midlow midhigh
  let S : Set VagueRatioState := Subtype.val ⁻¹' S₀
  let C : Set VagueRatioState := Subtype.val ⁻¹' C₀
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hY)
  have hstep : (Y : ℝ) < ((Y + 1 : ℕ) : ℝ) := by push_cast; norm_num
  have hlow_one : low < 1 := by
    dsimp [low]
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hone_high : 1 < high := by
    dsimp [high]
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
    exact Real.one_lt_exp_iff.2 (by linarith)
  have himage : Subtype.val '' S = S₀ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      have hz1 : z ≠ 1 := by
        intro hz1
        subst z
        rcases hz with hz | hz
        · exact (not_le_of_gt hlow_one) hz
        · exact (not_le_of_gt hone_high) hz
      exact ⟨⟨z, hz1⟩, hz, rfl⟩
  have hScompact : IsCompact S := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, himage]
    exact (isClosed_Iic.union isClosed_Ici).isCompact
  have hCclosed : IsClosed C := isClosed_Icc.preimage continuous_subtype_val
  have hdisjoint : Disjoint S C := by
    apply Set.disjoint_left.2
    intro z hzS hzC
    change (z : ℝ≥0∞) ∈ S₀ at hzS
    change (z : ℝ≥0∞) ∈ C₀ at hzC
    rcases hzS with hzS | hzS
    · have hlt : low < midlow := by
        dsimp [low, midlow]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
          (Real.exp_lt_exp.2 (by push_cast; linarith))
      exact (not_le_of_gt (hlt.trans_le hzC.1)) hzS
    · have hlt : midhigh < high := by
        dsimp [midhigh, high]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
          (Real.exp_lt_exp.2 hstep)
      exact (not_le_of_gt (hlt.trans_le hzS)) hzC.2
  have hopen : IsOpen {z : ℝ≥0∞ | z ≠ 1} := isOpen_compl_singleton
  let _ : LocallyCompactSpace VagueRatioState := hopen.locallyCompactSpace
  obtain ⟨F, hFS, hFC, hFcompact, hFrange⟩ :=
    exists_continuous_one_zero_of_isCompact hScompact hCclosed hdisjoint
  let G := ratioTest F
  have hGmeas : Measurable G := by
    exact (F.continuous.measurable.comp measurable_ratioPoint).indicator
      (measurableSet_singleton 0).compl
  have hG_of_mem {y : ℝ} (hy : y ≠ 0) :
      G y = F (ratioPoint y) := Set.indicator_of_mem (by simp [hy]) _
  have hGzero_near {y : ℝ} (hy : |y| ≤ (Y : ℝ)) : G y = 0 := by
    by_cases hy0 : y = 0
    · simp [G, ratioTest, hy0]
    · rw [hG_of_mem hy0]
      apply hFC
      simp only [ratioPoint, dite_eq_right hy0]
      change (vagueRatioExp y) ∈ C₀
      dsimp [C₀, midlow, midhigh, vagueRatioExp]
      constructor
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((abs_le.1 hy).1))
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((abs_le.1 hy).2))
  have hGone_far {y : ℝ} (hy : ((Y + 1 : ℕ) : ℝ) < |y|) : G y = 1 := by
    have hy0 : y ≠ 0 := by
      intro h
      subst y
      have hnonneg : (0 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_zero] at hy
      linarith
    rw [hG_of_mem hy0]
    apply hFS
    simp only [ratioPoint, dite_eq_right hy0]
    change (vagueRatioExp y) ∈ S₀
    dsimp [S₀, low, high, vagueRatioExp]
    rcases le_total 0 y with hypos | hyneg
    · rw [abs_of_nonneg hypos] at hy
      apply Or.inr
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hy.le)
    · rw [abs_of_nonpos hyneg] at hy
      apply Or.inl
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (by linarith : y ≤ -((Y + 1 : ℕ) : ℝ)))
  have hGnonneg (y : ℝ) : 0 ≤ G y := by
    by_cases hy : y = 0
    · simp [G, ratioTest, hy]
    · rw [hG_of_mem hy]
      exact (hFrange _).1
  have hGle_one (y : ℝ) : G y ≤ 1 := by
    by_cases hy : y = 0
    · simp [G, ratioTest, hy]
    · rw [hG_of_mem hy]
      exact (hFrange _).2
  have hGle_moment (y : ℝ) : G y ≤ min 1 (y ^ 2) := by
    by_cases hy : |y| ≤ (Y : ℝ)
    · rw [hGzero_near hy]
      exact le_min zero_le_one (sq_nonneg y)
    · have hy1 : 1 ≤ |y| := by
        have hYreal : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
        exact hYreal.trans (le_of_not_ge hy)
      have hmoment : min 1 (y ^ 2) = 1 := by
        apply min_eq_left
        nlinarith [sq_abs y]
      rw [hmoment]
      exact hGle_one y
  have hGint : Integrable G data.Pi := by
    apply hdata.2.2.2.mono' hGmeas.aestronglyMeasurable
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hGnonneg y), abs_of_nonneg
      (le_min zero_le_one (sq_nonneg y))] using hGle_moment y
  have hindint : Integrable ((jumpTail Y).indicator (fun _ => (1 : ℝ))) data.Pi := by
    apply hdata.2.2.2.mono'
      (measurable_const.indicator (measurable_jumpTail Y)).aestronglyMeasurable
    filter_upwards [] with y
    by_cases hy : y ∈ jumpTail Y
    · rw [Set.indicator_of_mem hy]
      have hy1 : 1 ≤ |y| := by
        have hYreal : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
        exact hYreal.trans hy.le
      simp only [Real.norm_eq_abs, abs_one]
      exact le_min le_rfl (by nlinarith [sq_abs y])
    · simp only [Set.indicator_of_notMem hy, norm_zero]
      exact le_min zero_le_one (sq_nonneg y)
  refine ⟨F, G, hFcompact, rfl, hGmeas, hGint, hGnonneg, hGle_one,
    fun y => hGone_far, fun y => hGzero_near, ?_⟩
  have hle (y : ℝ) : G y ≤ (jumpTail Y).indicator (fun _ => (1 : ℝ)) y := by
    by_cases hy : y ∈ jumpTail Y
    · rw [Set.indicator_of_mem hy]
      exact hGle_one y
    · rw [Set.indicator_of_notMem hy]
      change ¬(Y : ℝ) < |y| at hy
      exact (hGzero_near (not_lt.1 hy)).le
  calc
    (∫ y, G y ∂data.Pi) ≤ ∫ y, (jumpTail Y).indicator (fun _ => (1 : ℝ)) y ∂data.Pi :=
      integral_mono hGint hindint hle
    _ = data.Pi.real (jumpTail Y) := by
      rw [integral_indicator_const _ (measurable_jumpTail Y)]
      simp

private noncomputable def scaledJumpLaw (data : LogJumpGeneratorData) (j : ℕ) : Measure ℝ :=
  ENNReal.ofReal (data.a j) • logRatioJumpLaw data.P j

private instance finite_scaledJumpLaw (data : LogJumpGeneratorData) [IsMarkovKernel data.P] (j : ℕ) :
    IsFiniteMeasure (scaledJumpLaw data j) := by
  let _ : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  unfold scaledJumpLaw
  exact ⟨by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private theorem integral_scaledJumpLaw (data : LogJumpGeneratorData)
    (hdata : data.Valid) (j : ℕ) (G : ℝ → ℝ) :
    (∫ y, G y ∂scaledJumpLaw data j) = data.a j * ∫ y, G y ∂logRatioJumpLaw data.P j := by
  rw [scaledJumpLaw, integral_smul_measure, ENNReal.toReal_ofReal (hdata.2.2.1 j),
    smul_eq_mul]

private theorem integrable_of_bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {G : ℝ → ℝ}
    (hGmeas : Measurable G) (hGnonneg : ∀ y, 0 ≤ G y) (hGle : ∀ y, G y ≤ 1) :
    Integrable G μ := by
  apply (integrable_const 1).mono' hGmeas.aestronglyMeasurable
  filter_upwards [] with y
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hGnonneg y), abs_one] using hGle y

private theorem real_tail_le_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {G : ℝ → ℝ} (hGint : Integrable G μ)
    (hGnonneg : ∀ y, 0 ≤ G y) {Y : ℕ}
    (hGone : ∀ y, ((Y + 1 : ℕ) : ℝ) < |y| → G y = 1) :
    μ.real (jumpTail (Y + 1)) ≤ ∫ y, G y ∂μ := by
  have hI : Integrable ((jumpTail (Y + 1)).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator (measurable_jumpTail _)
  have hle (y : ℝ) : (jumpTail (Y + 1)).indicator (fun _ => (1 : ℝ)) y ≤ G y := by
    by_cases hy : y ∈ jumpTail (Y + 1)
    · rw [Set.indicator_of_mem hy, hGone y hy]
    · rw [Set.indicator_of_notMem hy]
      exact hGnonneg y
  calc
    μ.real (jumpTail (Y + 1)) =
        ∫ y, (jumpTail (Y + 1)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
      rw [integral_indicator_const _ (measurable_jumpTail _)]
      simp
    _ ≤ ∫ y, G y ∂μ := integral_mono hI hGint hle

private theorem ratioTest_eq_all (F : C(VagueRatioState, ℝ)) (y : ℝ) :
    ratioTest F y = vagueRatioExtend F (vagueRatioExp y) := by
  by_cases hy : y = 0
  · subst y
    simp [ratioTest, ratioPoint, vagueRatioExtend, vagueRatioExp]
  · exact ratioTest_eq F hy

private theorem exists_uniform_scaled_tail (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ j, (scaledJumpLaw data j).real (jumpTail R) < ε := by
  let _ : IsMarkovKernel data.P := hdata.1
  let E := jumpTail 1
  have hEmoment : data.Pi E ≠ (⊤ : ℝ≥0∞) := by
    have hfinite := hdata.2.2.2.2.2.2.2.measure_ge_lt_top (f := fun y => min 1 (y ^ 2))
      zero_lt_one
    apply ne_top_of_le_ne_top hfinite.ne
    apply measure_mono
    intro y hy
    dsimp [E, jumpTail] at hy
    norm_num only [Nat.cast_one] at hy
    exact le_min le_rfl (by nlinarith [sq_abs y])
  let ν := data.Pi.restrict E
  let _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hEmoment⟩
  obtain ⟨Y₀, hY₀⟩ := exists_finite_tail ν (half_pos hε)
  let Y := max 1 Y₀
  have hY : 1 ≤ Y := le_max_left _ _
  have hY₀Y : Y₀ ≤ Y := le_max_right _ _
  have htailE {Z : ℕ} (hZ : 1 ≤ Z) : ν (jumpTail Z) = data.Pi (jumpTail Z) := by
    rw [Measure.restrict_apply (measurable_jumpTail Z)]
    congr 1
    apply Set.inter_eq_left.mpr
    intro y hy
    have hreal : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
    dsimp [E, jumpTail]
    norm_num only [Nat.cast_one]
    exact hreal.trans_lt hy
  have htailReal (Z : ℕ) (hZ : 1 ≤ Z) : ν.real (jumpTail Z) = data.Pi.real (jumpTail Z) := by
    simp only [measureReal_def, htailE hZ]
  have hPitail : data.Pi.real (jumpTail Y) < ε / 2 := by
    rw [← htailReal Y hY]
    exact hY₀ Y hY₀Y
  obtain ⟨F, G, hFcompact, hGF, hGmeas, hGint, hGnonneg, hGle, hGone, hGzero, hGlimit⟩ :=
    exists_ratioTest data hdata.2.2.2.2 Y hY
  have hGlarget : (∫ y, G y ∂data.Pi) < ε / 2 := hGlimit.trans_lt hPitail
  have hconv : Tendsto (fun j => data.a j * ∫ y, G y ∂logRatioJumpLaw data.P j) atTop
      (𝓝 (∫ y, G y ∂data.Pi)) := by
    subst G
    simpa only [ratioTest_eq_all] using hA1 F hFcompact
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hconv.eventually (Iio_mem_nhds hGlarget))
  choose Ys hYs using fun j => exists_finite_tail (scaledJumpLaw data j) (half_pos hε)
  let R := max (Y + 1) (Finset.sup (Finset.range N) Ys)
  refine ⟨R, fun j => ?_⟩
  by_cases hj : N ≤ j
  · have hYR : Y + 1 ≤ R := le_max_left _ _
    calc
      (scaledJumpLaw data j).real (jumpTail R) ≤
          (scaledJumpLaw data j).real (jumpTail (Y + 1)) :=
        measureReal_mono (jumpTail_antitone hYR)
      _ ≤ ∫ y, G y ∂scaledJumpLaw data j :=
        real_tail_le_integral (integrable_of_bounds hGmeas hGnonneg hGle) hGnonneg hGone
      _ = data.a j * ∫ y, G y ∂logRatioJumpLaw data.P j := integral_scaledJumpLaw data hdata j G
      _ < ε / 2 := hN j hj
      _ < ε := half_lt_self hε
  · have hjN : j < N := Nat.lt_of_not_ge hj
    have hJR : Ys j ≤ R := by
      apply le_trans (Finset.le_sup (f := Ys) (Finset.mem_range.2 hjN))
      exact le_max_right _ _
    calc
      (scaledJumpLaw data j).real (jumpTail R) < ε / 2 := hYs j R hJR
      _ < ε := half_lt_self hε

/-- A1 gives simultaneous small extreme-jump tails for every approximant and for the limit. -/
private theorem exists_uniform_logRatioJumpTail (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ (∀ j, (ENNReal.ofReal (data.a j) • logRatioJumpLaw data.P j).real
        {y | (R : ℝ) < |y|} < ε) ∧ data.Pi.real {y | (R : ℝ) < |y|} < ε := by
  let _ : IsMarkovKernel data.P := hdata.1
  obtain ⟨Y, hY⟩ := exists_uniform_scaled_tail data hdata hA1 (half_pos hε)
  have hE : data.Pi (jumpTail 1) ≠ ⊤ := by
    have hfin := hdata.2.2.2.2.2.2.2.measure_ge_lt_top
      (f := fun y => min 1 (y ^ 2)) zero_lt_one
    apply ne_top_of_le_ne_top hfin.ne
    apply measure_mono
    intro y hy
    dsimp [jumpTail] at hy
    norm_num only [Nat.cast_one] at hy
    exact le_min le_rfl (by nlinarith [sq_abs y])
  let ν := data.Pi.restrict (jumpTail 1)
  let _ : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply_univ] using
    (lt_top_iff_ne_top.mpr hE)⟩
  obtain ⟨Z₀, hZ₀⟩ := exists_finite_tail ν (half_pos hε)
  let Z := max 1 Z₀
  have hZν : ν.real (jumpTail Z) < ε / 2 :=
    hZ₀ Z (le_max_right _ _)
  have hZeq : ν.real (jumpTail Z) = data.Pi.real (jumpTail Z) := by
    have hinter : jumpTail Z ∩ jumpTail 1 = jumpTail Z := by
      apply Set.inter_eq_left.mpr
      apply jumpTail_antitone
      exact le_max_left _ _
    simp [measureReal_def, ν, Measure.restrict_apply (measurable_jumpTail Z), hinter]
  refine ⟨max Y Z, (le_max_left 1 Z₀).trans (le_max_right Y Z), ?_, ?_⟩
  · intro j
    let _ : IsFiniteMeasure (ENNReal.ofReal (data.a j) • logRatioJumpLaw data.P j) := by
      change IsFiniteMeasure (scaledJumpLaw data j)
      infer_instance
    exact (measureReal_mono (h₂ := measure_ne_top _ _)
      (jumpTail_antitone (le_max_left Y Z))).trans_lt
      (show (ENNReal.ofReal (data.a j) • logRatioJumpLaw data.P j).real (jumpTail Y) < ε from
        (hY j).trans (half_lt_self hε))
  · have hZtop : data.Pi (jumpTail Z) ≠ ⊤ := ne_top_of_le_ne_top hE
      (measure_mono (jumpTail_antitone (le_max_left 1 Z₀)))
    have hmono := measureReal_mono (μ := data.Pi) (h₂ := hZtop)
      (jumpTail_antitone (le_max_right Y Z))
    exact hmono.trans_lt (by rw [← hZeq]; exact hZν.trans (half_lt_self hε))

private theorem abs_integral_compound_le_tail (data : LogJumpGeneratorData)
    (hdata : data.Valid) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (j : ℕ) (x : ℝ)
    {C : ℝ} (hCf : ∀ z, |f z| ≤ C) {Y : ℕ}
    (hfx : f x = 0) (hshift : ∀ y, |y| ≤ (Y : ℝ) → f (x + y) = 0) :
    |∫ y, (f (x + y) - f x) ∂logRatioJumpLaw data.P j| ≤
      C * (logRatioJumpLaw data.P j).real (jumpTail Y) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let _ : IsFiniteMeasure (logRatioJumpLaw data.P j) := by
    by_cases hj : j = 0
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
    · simp only [logRatioJumpLaw, hj, ↓reduceIte]
      infer_instance
  let g : ℝ → ℝ := fun y => f (x + y) - f x
  have hgint : Integrable g (logRatioJumpLaw data.P j) :=
    LogJumpApproximation.integrable_logRatioJumpLaw_sub data hdata f hf j x
  have hgabsint : Integrable (fun y => |g y|) (logRatioJumpLaw data.P j) := by
    simpa only [Real.norm_eq_abs] using hgint.norm
  have hI : Integrable ((jumpTail Y).indicator (fun _ => C)) (logRatioJumpLaw data.P j) :=
    (integrable_const C).indicator (measurable_jumpTail Y)
  have hle (y : ℝ) : |g y| ≤ (jumpTail Y).indicator (fun _ => C) y := by
    by_cases hy : y ∈ jumpTail Y
    · rw [Set.indicator_of_mem hy]
      dsimp [g]
      rw [hfx, sub_zero]
      exact hCf _
    · rw [Set.indicator_of_notMem hy]
      change ¬(Y : ℝ) < |y| at hy
      dsimp [g]
      rw [hshift y (not_lt.1 hy), hfx, sub_zero, abs_zero]
  calc
    |∫ y, (f (x + y) - f x) ∂logRatioJumpLaw data.P j| ≤ ∫ y, |g y| ∂logRatioJumpLaw data.P j := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm g (μ := logRatioJumpLaw data.P j))
    _ ≤ ∫ y, (jumpTail Y).indicator (fun _ => C) y ∂logRatioJumpLaw data.P j :=
      integral_mono hgabsint hI hle
    _ = C * (logRatioJumpLaw data.P j).real (jumpTail Y) := by
      rw [integral_indicator_const _ (measurable_jumpTail Y)]
      simp only [smul_eq_mul, mul_comm]

private theorem compoundGenerator_uniform_at_infinity_aux (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) :
    ∀ ε > 0, ∃ R : ℝ, ∀ j x, R < |x| → |compoundGenerator data j f x| ≤ ε := by
  intro ε hε
  let f₀ : C₀(ℝ, ℝ) := {
    toFun := f
    continuous_toFun := hf.1.continuous
    zero_at_infty' := hf.2.is_zero_at_infty }
  obtain ⟨B, hB⟩ := hf.2.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := f₀.isBounded_range.subset_closedBall 0
  let C' := max C 0
  let B' := max B 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hB' : 0 ≤ B' := le_max_right _ _
  have hCf (z : ℝ) : |f z| ≤ C' := by
    have hz : dist (f z) 0 ≤ C := Metric.mem_closedBall.1 (hC ⟨z, rfl⟩)
    rw [Real.dist_eq, sub_zero] at hz
    exact hz.trans (le_max_left C 0)
  have hzero {z : ℝ} (hz : B' < |z|) : f z = 0 := by
    by_contra hn
    have hzmem : z ∈ tsupport f := subset_closure hn
    have hzbound := hB hzmem
    have hdist : |z| ≤ B := by simpa [Real.dist_eq] using hzbound
    exact (not_lt_of_ge (hdist.trans (le_max_left B 0))) hz
  obtain ⟨Y, hY⟩ := exists_uniform_scaled_tail data hdata hA1
    (ε := ε / (C' + 1)) (by positivity)
  let R := (Y : ℝ) + 2 * (B' + 1)
  refine ⟨R, fun j x hx => ?_⟩
  have hxB : B' < |x| := by
    dsimp [R] at hx
    linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ))]
  have hfx : f x = 0 := hzero hxB
  have hshift (y : ℝ) (hy : |y| ≤ (Y : ℝ)) : f (x + y) = 0 := by
    apply hzero
    have htri : |x| ≤ |x + y| + |y| := by
      calc
        |x| = |(x + y) - y| := by ring_nf
        _ ≤ |x + y| + |y| := abs_sub _ _
    dsimp [R] at hx
    linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ))]
  have hI : |∫ y, (f (x + y) - f x) ∂logRatioJumpLaw data.P j| ≤
      C' * (logRatioJumpLaw data.P j).real (jumpTail Y) :=
    abs_integral_compound_le_tail data hdata f hf j x hCf hfx hshift
  have hδ := (hY j).le
  rw [scaledJumpLaw, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (hdata.2.2.1 j)] at hδ
  unfold compoundGenerator
  rw [abs_mul, abs_of_nonneg (hdata.2.2.1 j)]
  calc
    data.a j * |∫ y, (f (x + y) - f x) ∂logRatioJumpLaw data.P j| ≤
        data.a j * (C' * (logRatioJumpLaw data.P j).real (jumpTail Y)) :=
      mul_le_mul_of_nonneg_left hI (hdata.2.2.1 j)
    _ = C' * (data.a j * (logRatioJumpLaw data.P j).real (jumpTail Y)) := by ring
    _ ≤ C' * (ε / (C' + 1)) := mul_le_mul_of_nonneg_left hδ hC'
    _ ≤ ε := by
      have hCpos : 0 < C' + 1 := by positivity
      calc
        C' * (ε / (C' + 1)) = (C' / (C' + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) hε.le
        _ = ε := one_mul _

/-- The all-`n` uniform-at-infinity estimate used in the convergence proof. -/
private theorem truncatedGenerator_uniform_at_infinity_aux (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) :
    ∀ ε > 0, ∃ R : ℝ, ∀ n x, R < |x| → |truncatedGenerator data n f x| ≤ ε := by
  intro ε hε
  let f₀ : C₀(ℝ, ℝ) := {
    toFun := f
    continuous_toFun := hf.1.continuous
    zero_at_infty' := hf.2.is_zero_at_infty }
  obtain ⟨B, hB⟩ := hf.2.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := f₀.isBounded_range.subset_closedBall 0
  let C' := max C 0
  let B' := max B 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hB' : 0 ≤ B' := le_max_right _ _
  have hCf (z : ℝ) : |f z| ≤ C' := by
    have hz : dist (f z) 0 ≤ C := Metric.mem_closedBall.1 (hC ⟨z, rfl⟩)
    rw [Real.dist_eq, sub_zero] at hz
    exact hz.trans (le_max_left C 0)
  have hzero {z : ℝ} (hz : B' < |z|) : f z = 0 := by
    by_contra hn
    have hzmem : z ∈ tsupport f := subset_closure hn
    have hzbound := hB hzmem
    have hdist : |z| ≤ B := by simpa [Real.dist_eq] using hzbound
    exact (not_lt_of_ge (hdist.trans (le_max_left B 0))) hz
  obtain ⟨Y, hY⟩ := exists_uniform_scaled_tail data hdata hA1
    (ε := ε / (2 * (C' + 1))) (by positivity)
  let R := (Y : ℝ) + 2 * (B' + 1)
  refine ⟨R, fun n x hx => ?_⟩
  have hxB : B' < |x| := by
    dsimp [R] at hx
    linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ))]
  have hfx : f x = 0 := hzero hxB
  have hshift (y : ℝ) (hy : |y| ≤ (Y : ℝ)) : f (x + y) = 0 := by
    apply hzero
    have htri : |x| ≤ |x + y| + |y| := by
      calc
        |x| = |(x + y) - y| := by ring_nf
        _ ≤ |x + y| + |y| := abs_sub _ _
    dsimp [R] at hx
    linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ (Y : ℝ))]
  let j := interpFloor n x
  let q := interpFraction n x
  have hq0 : 0 ≤ q := Nat.zero_le_self_sub_floor (by positivity)
  have hq1 : q ≤ 1 := (Nat.self_sub_floor_lt_one _).le
  let w₀ := (1 - q) * if j ≤ n ^ 2 then data.a j else 0
  let w₁ := q * if j + 1 ≤ n ^ 2 then data.a (j + 1) else 0
  have hw₀ : 0 ≤ w₀ := by
    dsimp [w₀]
    apply mul_nonneg (sub_nonneg.2 hq1)
    split <;> [exact hdata.2.2.1 _; exact le_rfl]
  have hw₁ : 0 ≤ w₁ := by
    dsimp [w₁]
    apply mul_nonneg hq0
    split <;> [exact hdata.2.2.1 _; exact le_rfl]
  have hw₀_le : w₀ ≤ data.a j := by
    dsimp [w₀]
    split
    · have hprod := mul_nonneg hq0 (hdata.2.2.1 j)
      nlinarith [hdata.2.2.1 j]
    · simpa using hdata.2.2.1 j
  have hw₁_le : w₁ ≤ data.a (j + 1) := by
    dsimp [w₁]
    split
    · have hprod := mul_nonneg (sub_nonneg.2 hq1) (hdata.2.2.1 (j + 1))
      nlinarith [hdata.2.2.1 (j + 1)]
    · simpa using hdata.2.2.1 (j + 1)
  let I₀ := ∫ y, (f (x + y) - f x) ∂logRatioJumpLaw data.P j
  let I₁ := ∫ y, (f (x + y) - f x) ∂logRatioJumpLaw data.P (j + 1)
  have hI₀ : |I₀| ≤ C' * (logRatioJumpLaw data.P j).real (jumpTail Y) :=
    abs_integral_compound_le_tail data hdata f hf j x hCf hfx hshift
  have hI₁ : |I₁| ≤ C' * (logRatioJumpLaw data.P (j + 1)).real (jumpTail Y) :=
    abs_integral_compound_le_tail data hdata f hf (j + 1) x hCf hfx hshift
  have hint (k : ℕ) : Integrable (fun y => f (x + y) - f x) (logRatioJumpLaw data.P k) :=
    LogJumpApproximation.integrable_logRatioJumpLaw_sub data hdata f hf k x
  have heq : truncatedGenerator data n f x = w₀ * I₀ + w₁ * I₁ := by
    unfold truncatedGenerator
    rw [truncatedJumpKernel, integral_add_measure
      ((hint j).smul_measure ENNReal.ofReal_ne_top)
      ((hint (j + 1)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure]
    dsimp [w₀, w₁, I₀, I₁, j, q]
    rw [ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁]
  rw [heq]
  have hscale (k : ℕ) : (scaledJumpLaw data k).real (jumpTail Y) =
      data.a k * (logRatioJumpLaw data.P k).real (jumpTail Y) := by
    rw [scaledJumpLaw, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (hdata.2.2.1 k)]
  have hδ₀ := (hY j).le
  have hδ₁ := (hY (j + 1)).le
  rw [hscale j] at hδ₀
  rw [hscale (j + 1)] at hδ₁
  calc
    |w₀ * I₀ + w₁ * I₁| ≤ w₀ * |I₀| + w₁ * |I₁| := by
      calc
        _ ≤ |w₀ * I₀| + |w₁ * I₁| := abs_add_le _ _
        _ = _ := by
          rw [abs_mul w₀ I₀, abs_of_nonneg hw₀, abs_mul w₁ I₁, abs_of_nonneg hw₁]
    _ ≤ data.a j * (C' * (logRatioJumpLaw data.P j).real (jumpTail Y)) +
        data.a (j + 1) * (C' * (logRatioJumpLaw data.P (j + 1)).real (jumpTail Y)) := by
      apply add_le_add
      · exact mul_le_mul hw₀_le hI₀ (abs_nonneg _) (hdata.2.2.1 _)
      · exact mul_le_mul hw₁_le hI₁ (abs_nonneg _) (hdata.2.2.1 _)
    _ = C' * (data.a j * (logRatioJumpLaw data.P j).real (jumpTail Y) +
        data.a (j + 1) * (logRatioJumpLaw data.P (j + 1)).real (jumpTail Y)) := by ring
    _ ≤ C' * (ε / (2 * (C' + 1)) + ε / (2 * (C' + 1))) := by
      apply mul_le_mul_of_nonneg_left _ hC'
      exact add_le_add hδ₀ hδ₁
    _ ≤ ε := by
      have hCpos : 0 < C' + 1 := by positivity
      calc
        C' * (ε / (2 * (C' + 1)) + ε / (2 * (C' + 1))) =
            (C' / (C' + 1)) * ε := by field_simp; ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) hε.le
        _ = ε := one_mul _

end BGW.Probability.TimeChange
