/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.StableBallLowerBound

/-! Narrow consumer checks for the stable looptree lower dimension bound. -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees

private theorem theta_bounds : (1 : ℝ) < 3 / 2 ∧ (3 : ℝ) / 2 < 2 := by norm_num

private theorem half_bounds : (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 := by norm_num

private theorem radius_exponent : 1 / ((3 : ℝ) / 2) + 1 / 2 = 7 / 6 := by norm_num

private theorem window_exponent : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num

example :
    ∀ᵐ p ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)).prod (volume : Measure unitInterval),
      ∀ᶠ k : ℕ in atTop, ∃ T : unitInterval,
        IsLooptreeJumpBarrier p.1 p.2 T ((2 : ℝ)⁻¹ ^ k)
          (((2 : ℝ)⁻¹ ^ k) ^ (1 / 2 : ℝ)) (((2 : ℝ)⁻¹ ^ k) ^ (7 / 6 : ℝ)) := by
  simpa only [radius_exponent, window_exponent] using
    ae_eventually_dyadic_looptreeJumpBarrier theta_bounds half_bounds

private def halfMassBound (f : D 1 ℝ) (u : unitInterval) : Prop :=
  ∀ᶠ k : ℕ in atTop, looptreeBallMass f u (((2 : ℝ)⁻¹ ^ k) ^ (7 / 6 : ℝ)) ≤
    ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ k) ^ (1 / 2 : ℝ))

example :
    ∀ᵐ p ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)).prod (volume : Measure unitInterval),
      halfMassBound p.1 p.2 := by
  simpa only [halfMassBound, radius_exponent, window_exponent] using
    ae_looptreeBallMass_le_stable theta_bounds half_bounds

example :
    ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)),
      ∀ᵐ u ∂(volume : Measure unitInterval), halfMassBound f u := by
  simpa only [halfMassBound, radius_exponent, window_exponent] using
    ae_looptreeBallMass_le_stable_fibre theta_bounds half_bounds

private theorem ae_goodSet_at_one :
    ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      ∀ᵐ x ∂(looptreeMass ⟨f, hf⟩ : Measure (CodedLooptree ⟨f, hf⟩)),
        x ∈ looptreeMassGoodSet ⟨f, hf⟩ (Real.toNNReal 1) := by
  have hη : (0 : ℝ) < 1 / 8 ∧ (1 : ℝ) / 8 < 1 := by norm_num
  have hslack : (↑(Real.toNNReal 1) : ℝ) * (1 / ((3 : ℝ) / 2) + 1 / 8) < 1 - 1 / 8 := by
    norm_num
  filter_upwards [ae_looptreeBallMass_le_stable_fibre theta_bounds hη] with f hfibre
  intro hf
  exact ae_mem_looptreeMassGoodSet_of_ae_dyadic ⟨f, hf⟩
    (C := 2) (by norm_num) hslack hfibre

example :
    ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), ∃ hf : IsLoopExcursion f,
      let e : LoopExcursion := ⟨f, hf⟩
      (∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)),
        x ∈ looptreeMassGoodSet e (Real.toNNReal 1)) ∧
      (looptreeMass e : Measure (CodedLooptree e)) univ = 1 := by
  have hη : (0 : ℝ) < 1 / 8 ∧ (1 : ℝ) / 8 < 1 := by norm_num
  have hslack : (↑(Real.toNNReal 1) : ℝ) * (1 / ((3 : ℝ) / 2) + 1 / 8) < 1 - 1 / 8 := by
    norm_num
  have hvalid : ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), IsLoopExcursion f := by
    have h := (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
      (levyExcLaw_goodLoopExcursions theta_bounds)
    filter_upwards [h] with f hf
    exact hf.1
  filter_upwards [ae_looptreeBallMass_le_stable_fibre theta_bounds hη, hvalid]
    with f hfibre hf
  let e : LoopExcursion := ⟨f, hf⟩
  have hgood : ∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)),
      x ∈ looptreeMassGoodSet e (Real.toNNReal 1) :=
    ae_mem_looptreeMassGoodSet_of_ae_dyadic e (C := 2) (by norm_num) hslack hfibre
  exact ⟨hf, hgood, measure_univ⟩

example : ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), IsLoopExcursion f := by
  have h := (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
    (levyExcLaw_goodLoopExcursions theta_bounds)
  filter_upwards [h] with f hf
  exact hf.1

example :
    ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      1 ≤ dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) := by
  filter_upwards [ae_goodSet_at_one] with f hgood
  intro hf
  let e : LoopExcursion := ⟨f, hf⟩
  suffices (↑(Real.toNNReal 1) : ℝ≥0∞) ≤ dimH (univ : Set (CodedLooptree e)) by
    simpa using this
  apply BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound
    (μ := (looptreeMass e : Measure (CodedLooptree e)))
  · simpa only [Measure.restrict_univ, looptreeMassGoodSet, mem_ofPred_eq] using hgood hf
  · rw [measure_univ]
    exact zero_lt_one

private noncomputable def δseq (n : ℕ) : ℝ := (3 / 2) / ((n : ℝ) + 2)

example : δseq 0 = 3 / 4 := by norm_num [δseq]

private theorem δseq_bounds (n : ℕ) : 0 < δseq n ∧ δseq n < 3 / 2 := by
  dsimp [δseq]
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

example :
    ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      ENNReal.ofReal (3 / 2) ≤ dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) := by
  have hcount := ae_all_iff.mpr fun n => ae_le_dimH_codedLooptree_stable
    theta_bounds (δseq_bounds n)
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hzero : Tendsto δseq atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (3 : ℝ) / 2)).div_atTop hden
  have hlim : Tendsto (fun n => (3 : ℝ) / 2 - δseq n) atTop (𝓝 (3 / 2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  filter_upwards [hcount] with f hf
  intro hvalid
  exact le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal hlim) tendsto_const_nhds
    (fun n => hf n hvalid)

example :
    ∀ᵐ f ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      ENNReal.ofReal (3 / 2) ≤ dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) :=
  ae_stableLooptree_dimH_ge theta_bounds

end BGW.Looptrees
