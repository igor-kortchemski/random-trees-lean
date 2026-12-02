/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.NongenericAttachedForestAuxJump
import BGW.LocallyFinite.FiniteTreeDecode
import BGW.LocallyFinite.NongenericAttachedForest
import BGW.LocallyFinite.NongenericFluctuations
import BGW.StableTrees.StableJumpCompensationAux
import BGW.StableTrees.StablePositivity
import BGW.Analysis.RegularVariation.Karamata
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Specification for non-generic attached-forest fluctuations

This standalone consumer proves the checks for the attached-forest interface, including all four
non-generic offspring fixtures and the terminal reversal/jump example.
-/

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators Classical ENNReal
open BGW.Probability.WordStatistics
open BGW.Skorokhod (D maxJump realStepPath reverseIncrements bddAbove_maxJump
  reverseIncrements_apply)
open BGW.Probability.BridgeConvergence (driftPath)
open BGW.Analysis.RegularVariation (SlowlyVarying)
open BGW.StableTrees (stableProcessLaw)
open BGW.StableTrees.Attraction (IsStableAttracted norming)
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open BGW.Looptrees (finiteTreeOrLeaf measurable_finiteTreeOrLeaf)
noncomputable section
variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ} {B : ℕ → ℝ}
/-! ## Test specification -/
private def acceptanceTwoBranches : PlaneTree := .node [.leaf, .leaf]
private def acceptanceTiedChain : PlaneTree := .node [.node [.leaf]]
private def acceptanceUnequalBranches : PlaneTree := .node [.leaf, .node [.leaf]]
private def acceptanceReverseBranches : PlaneTree := .node [.node [.leaf], .leaf]
private theorem acceptance_fringe_eq_self (t : PlaneTree)
    (h : t.degreeAt [] = t.maxDegree) : t.maxDegreeFringe = t := by
  have hv : [] = t.maxDegreeVertex := by
    apply PlaneTree.maxDegreeVertex_unique (PlaneTree.isVertex_nil t) h
    intro v _ _
    cases v with
    | nil => exact le_rfl
    | cons j v => exact (show ([] : List ℕ) < j :: v from List.Lex.nil).le
  have hf := t.fringe_maxDegreeVertex
  rw [← hv, PlaneTree.fringe?_nil] at hf
  exact (Option.some.inj hf).symm
private theorem acceptance_attached_sizes :
    PlaneTree.attachedForest PlaneTree.leaf = [] ∧
      attachedSizeSum PlaneTree.leaf 0 = 0 ∧
      attachedSizeMax PlaneTree.leaf = 0 ∧
      (PlaneTree.attachedForest acceptanceTwoBranches).map PlaneTree.size = [1, 1] ∧
      attachedSizeSum acceptanceTwoBranches 0 = 0 ∧
      attachedSizeSum acceptanceTwoBranches 1 = 1 ∧
      attachedSizeSum acceptanceTwoBranches 2 = 2 ∧
      attachedSizeMax acceptanceTwoBranches = 1 ∧
      attachedSizeMax acceptanceTiedChain = 2 := by
  have hl := acceptance_fringe_eq_self PlaneTree.leaf (by decide)
  have hb := acceptance_fringe_eq_self acceptanceTwoBranches (by decide)
  have hc := acceptance_fringe_eq_self acceptanceTiedChain (by decide)
  simp only [attachedSizeSum, attachedSizeMax, PlaneTree.attachedForest, hl, hb, hc]
  decide
private theorem acceptance_attached_path_values :
    attachedSizeProcess (1 / 2) 1 acceptanceTwoBranches ⟨0, by norm_num⟩ = 0 ∧
      attachedSizeProcess (1 / 2) 1 acceptanceTwoBranches ⟨1 / 4, by norm_num⟩ = -1 ∧
      attachedSizeProcess (1 / 2) 1 acceptanceTwoBranches ⟨1 / 2, by norm_num⟩ = -1 ∧
      attachedSizeProcess (1 / 2) 1 acceptanceTwoBranches ⟨1, by norm_num⟩ = -2 := by
  have hb := acceptance_fringe_eq_self acceptanceTwoBranches (by decide)
  have hforest : acceptanceTwoBranches.attachedForest = [.leaf, .leaf] :=
    congrArg PlaneTree.children hb
  have hd : acceptanceTwoBranches.maxDegree = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [attachedSizeProcess_apply, hd] <;>
    norm_num [attachedSizeSum, hforest, PlaneForest.size, PlaneTree.size_node, PlaneTree.leaf]
private theorem acceptancePathMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) (A : Set (D 1 ℝ)) (hA : MeasurableSet A) :
    attachedSizeProcessLaw μ γ B n A =
      ((bienaymeLaw μ)[|sizeEvent n])
        ((fun T => attachedSizeProcess γ (B n) (finiteTreeOrLeaf T)) ⁻¹' A) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  have hF : Measurable (fun T => attachedSizeProcess γ (B n) (finiteTreeOrLeaf T)) :=
    (measurable_of_countable (attachedSizeProcess γ (B n))).comp measurable_finiteTreeOrLeaf
  rw [attachedSizeProcessLaw_eq_map]
  exact Measure.map_apply hF hA
private theorem acceptanceNullPathMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) (A : Set (D 1 ℝ)) (hA : MeasurableSet A) :
    attachedSizeProcessLaw μ γ B 0 A = 0 := by
  rw [acceptancePathMeasure μ γ B 0 A hA, cond_sizeEvent_eq_zero μ (by simp [sizeEvent_zero])]
  simp
private theorem acceptanceNonnullPathMeasure (γ : ℝ) (B : ℕ → ℝ) :
    attachedSizeProcessLaw (Measure.dirac (0 : ℕ)) γ B 1 Set.univ = 1 := by
  apply attachedSizeProcessLaw_mass_one
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]
  exact ⟨PlaneTree.leaf, rfl, by simp⟩
private theorem acceptance_reversal_and_terminal_jump :
    attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches ⟨1 / 4, by norm_num⟩ = -1 ∧
      attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches ⟨1 / 2, by norm_num⟩ = -1 ∧
      attachedSizeProcess (1 / 2) 1 acceptanceReverseBranches ⟨1 / 2, by norm_num⟩ = 0 ∧
      maxJump (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches) = 2 ∧
      reverseIncrements (show (0 : ℝ) ≤ 1 by norm_num)
          (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches) ⟨0, by norm_num⟩ = 2 ∧
      reverseIncrements (show (0 : ℝ) ≤ 1 by norm_num)
          (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches) ⟨1, by norm_num⟩ = -1 := by
  have hf := acceptance_fringe_eq_self acceptanceUnequalBranches (by decide)
  have hr := acceptance_fringe_eq_self acceptanceReverseBranches (by decide)
  have hforest : acceptanceUnequalBranches.attachedForest = [.leaf, .node [.leaf]] :=
    congrArg PlaneTree.children hf
  have hforest' : acceptanceReverseBranches.attachedForest = [.node [.leaf], .leaf] :=
    congrArg PlaneTree.children hr
  have hd : acceptanceUnequalBranches.maxDegree = 2 := by decide
  have hd' : acceptanceReverseBranches.maxDegree = 2 := by decide
  have hleft : Function.leftLim (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches)
      ⟨1, by norm_num⟩ = -3 := by
    let _ : (𝓝[<] (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨⟨0, by norm_num⟩, by
        change (0 : ℝ) < 1
        norm_num⟩
    apply leftLim_eq_of_tendsto
    let t : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have hc : ContinuousWithinAt (fun s : Set.Icc (0 : ℝ) 1 => 1 - 4 * (s : ℝ))
        (Set.Iio t) t := by fun_prop
    have hv : 1 - 4 * (t : ℝ) = -3 := by norm_num [t]
    have hlim := hc.tendsto
    rw [hv] at hlim
    apply hlim.congr'
    have hmid : (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) < ⟨1, by norm_num⟩ := by
      change (1 / 2 : ℝ) < 1
      norm_num
    filter_upwards [Ioo_mem_nhdsLT hmid] with s hs
    rw [attachedSizeProcess_apply, hd]
    have hlo : (1 / 2 : ℝ) < (s : ℝ) := hs.1
    have hhi : (s : ℝ) < 1 := hs.2
    have hfloor : ⌊((2 : ℕ) : ℝ) * (s : ℝ)⌋₊ = 1 := by
      apply (Nat.floor_eq_iff (by positivity)).2
      simp only [Nat.cast_one, Nat.cast_ofNat]
      constructor <;> linarith only [hlo, hhi]
    rw [hfloor]
    norm_num [attachedSizeSum, hforest, PlaneForest.size, PlaneTree.size_node, PlaneTree.leaf]
    ring
  have hzero : attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches
      ⟨0, by norm_num⟩ = 0 := by
    rw [attachedSizeProcess_apply, hd]
    norm_num [attachedSizeSum, hforest, PlaneForest.size, PlaneTree.size_node, PlaneTree.leaf]
  have hone : attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches
      ⟨1, by norm_num⟩ = -1 := by
    rw [attachedSizeProcess_apply, hd]
    norm_num [attachedSizeSum, hforest, PlaneForest.size, PlaneTree.size_node, PlaneTree.leaf]
  have hquarter : attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches
      ⟨1 / 4, by norm_num⟩ = -1 := by
    rw [attachedSizeProcess_apply, hd]
    norm_num [attachedSizeSum, hforest, PlaneForest.size, PlaneTree.size_node, PlaneTree.leaf]
  have hhalf : attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches
      ⟨1 / 2, by norm_num⟩ = -1 := by
    rw [attachedSizeProcess_apply, hd]
    norm_num [attachedSizeSum, hforest, PlaneForest.size, PlaneTree.size_node, PlaneTree.leaf]
  have hreverse : attachedSizeProcess (1 / 2) 1 acceptanceReverseBranches
      ⟨1 / 2, by norm_num⟩ = 0 := by
    rw [attachedSizeProcess_apply, hd']
    norm_num [attachedSizeSum, hforest', PlaneForest.size, PlaneTree.size_node, PlaneTree.leaf]
  refine ⟨hquarter, hhalf, hreverse, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [attachedSizeProcess, hd,
        NongenericAttachedForest.maxJump_driftPath]
      apply (NongenericAttachedForest.realStepPath_jump_le_iff zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
        zero_lt_one (by norm_num : 0 < 2) _).2
      intro j hj
      norm_num at hj
      interval_cases j <;>
        norm_num [attachedSize, hforest, PlaneTree.size_node, PlaneTree.leaf]
    · have hj := (le_max_left (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches
          ⟨1, by norm_num⟩ - Function.leftLim
            (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches) ⟨1, by norm_num⟩) 0).trans
        (le_ciSup (bddAbove_maxJump (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches))
          ⟨1, by norm_num⟩)
      rw [hone, hleft] at hj
      norm_num at hj ⊢
      exact hj
  · rw [reverseIncrements_apply]
    simp only [sub_zero, hone, hleft]
    norm_num
  · rw [reverseIncrements_apply]
    have hz : Function.leftLim (attachedSizeProcess (1 / 2) 1 acceptanceUnequalBranches)
        ⟨0, by norm_num⟩ = 0 := by
      have hbot : IsBot (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := fun s => s.2.1
      rw [leftLim_eq_of_isBot hbot, hzero]
    simp only [sub_self, hone, hz, sub_zero]
private theorem acceptance_shifted_rpow_sum_le (s : ℝ) (hs : 0 < s) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 1) ≤ 1 + 1 / s := by
  apply Real.tsum_le_of_sum_range_le (fun j => Real.rpow_nonneg (by positivity) _)
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
      have hshift : ∀ M : ℕ,
          (∑ j ∈ Finset.range M, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1)) =
            ∑ q ∈ Finset.Ioc 1 (M + 1), (q : ℝ) ^ (-s - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (by omega : 1 ≤ M + 1)]
      calc
        (∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-s - 1)) =
            ((0 : ℝ) + 1) ^ (-s - 1) +
              ∑ j ∈ Finset.range N, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1) := by
          rw [Finset.sum_range_succ', add_comm (((0 : ℝ) + 1) ^ (-s - 1))]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro j _
            congr 2
            push_cast
            ring
          · norm_num
        _ = 1 + ∑ q ∈ Finset.Ioc 1 (N + 1), (q : ℝ) ^ (-s - 1) := by
          rw [hshift]
          norm_num
        _ ≤ 1 + (1 : ℝ) ^ (-s) / s := by
          simpa only [Nat.cast_one] using add_le_add (le_refl (1 : ℝ))
            (BGW.Analysis.RegularVariation.sum_Ioc_rpow_neg_le hs le_rfl (N + 1))
        _ = 1 + 1 / s := by norm_num
private def acceptanceLaw (zeroMass : ℝ) (w : ℝ → ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ =>
    (if k = 0 then ENNReal.ofReal zeroMass else ENNReal.ofReal (w k)) • Measure.dirac k
private def acceptancePowerLaw (p c : ℝ) : Measure ℕ :=
  acceptanceLaw (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    (fun k : ℝ => k ^ (-p) / c)
private theorem acceptance_shifted_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-p)) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-p)) 1).2 hs).congr
    (fun j => by simp only [Nat.cast_add, Nat.cast_one])
private theorem acceptancePowerLaw_tsum_tail {p c : ℝ} (hp : 1 < p) :
    ∑' k : ℕ, (k : ℝ) ^ (-p) / c = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hg : Summable g := Summable.div_const
    (Real.summable_nat_rpow.mpr (by linarith)) c
  have hshift := hg.sum_add_tsum_nat_add 1
  change (∑' k : ℕ, g k) = _
  rw [← hshift]
  have hzero : (0 : ℝ) ^ (-p) / c = 0 := by
    rw [Real.zero_rpow (by linarith : -p ≠ 0), zero_div]
  simp only [g, Finset.sum_range_one, Nat.cast_zero, hzero, zero_add, Nat.cast_add,
    Nat.cast_one, tsum_div_const]
private theorem acceptanceLaw_apply (zeroMass : ℝ) (w : ℝ → ℝ) (k : ℕ) :
    acceptanceLaw zeroMass w {k} = ENNReal.ofReal (if k = 0 then zeroMass else w k) := by
  classical
  simp only [acceptanceLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i =>
    (if i = 0 then ENNReal.ofReal zeroMass else ENNReal.ofReal (w i)) * if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (if k = 0 then zeroMass else w k)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by dsimp only [f]; simp only [ite_true, mul_one]; split_ifs <;> rfl
private theorem acceptancePowerLaw_apply (p c : ℝ) (k : ℕ) :
    acceptancePowerLaw p c {k} = ENNReal.ofReal (if k = 0 then
      1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) := by
  simpa only [acceptancePowerLaw] using
    (acceptanceLaw_apply (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
      (fun k : ℝ => k ^ (-p) / c) k)
private theorem acceptancePowerLaw_probability {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    IsProbabilityMeasure (acceptancePowerLaw p c) := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  let w : ℕ → ℝ := fun k => if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else g k
  have hg : Summable g := Summable.div_const (Real.summable_nat_rpow.mpr (by linarith)) c
  have hw : Summable w := by
    apply (summable_nat_add_iff (f := w) 1).1
    exact ((summable_nat_add_iff (f := g) 1).2 hg).congr (fun k => by simp [w])
  have hwnn (k : ℕ) : 0 ≤ w k := by
    by_cases hk : k = 0
    · simp [w, hk, hbound]
    · simp only [w, hk, ↓reduceIte, g]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) hc.le
  have hwt : ∑' k, w k = 1 := by
    have hw0 := hw.tsum_eq_add_tsum_ite 0
    have hg0 := hg.tsum_eq_add_tsum_ite 0
    calc
      ∑' k, w k = w 0 + ∑' k, if k = 0 then 0 else w k := hw0
      _ = w 0 + ∑' k, g k := by
        congr 1
        calc
          (∑' k, if k = 0 then 0 else w k) = g 0 + ∑' k, if k = 0 then 0 else g k := by
            rw [show g 0 = 0 by simp [g, Real.zero_rpow (by linarith : -p ≠ 0)], zero_add]
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [w, hk]
          _ = ∑' k, g k := hg0.symm
      _ = 1 := by rw [acceptancePowerLaw_tsum_tail hp]; simp [w]
  refine ⟨?_⟩
  rw [acceptancePowerLaw, acceptanceLaw]
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  calc
    _ = ∑' k, ENNReal.ofReal (w k) := by
      apply tsum_congr
      intro k
      simp only [w, g]
      split_ifs <;> rfl
    _ = ENNReal.ofReal (1) := by rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one
private theorem acceptancePowerLaw_integral {p c : ℝ} (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c = ∑' k : ℕ, (k : ℝ) *
      (if k = 0 then 1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c
        else (k : ℝ) ^ (-p) / c) := by
  classical
  rw [acceptancePowerLaw, acceptanceLaw, integral_sum_dirac (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) (f := fun k : ℕ => (k : ℝ))
    (x := fun k : ℕ => k) (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le)]
    ring
private theorem acceptancePowerLaw_mean {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1)) / c := by
  rw [acceptancePowerLaw_integral hc hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    have hs' : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p + 1) / c) :=
      (acceptance_shifted_summable (p := p - 1) (by linarith)).div_const c |>.congr
        (fun k => by rw [show -(p - 1) = -p + 1 by ring])
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    exact hs'.congr (fun k => by
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring)
  have hshift := hterm.sum_add_tsum_nat_add 1
  calc
    ∑' k : ℕ, (k : ℝ) * (if k = 0 then
        1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) =
        ∑' k : ℕ, (k : ℝ) * g k := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [hk, g]
    _ = ∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1) / c := by
      rw [← hshift]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      apply tsum_congr
      intro j
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    _ = _ := tsum_div_const
private theorem acceptancePowerLaw_real_apply_ne_zero {p c : ℝ} {k : ℕ} (hc : 0 < c)
    (hk : k ≠ 0) : (acceptancePowerLaw p c).real {k} = (k : ℝ) ^ (-p) / c := by
  rw [measureReal_def, acceptancePowerLaw_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le
private def acceptanceOffspringA : Measure ℕ := acceptancePowerLaw (5 / 2) 4
private def acceptanceOffspringB : Measure ℕ := acceptancePowerLaw 4 2
private def acceptanceOffspringC : Measure ℕ := acceptancePowerLaw 3 4
private def acceptanceSlowD (x : ℝ) : ℝ := 1 / (4 * Real.log (x + 2) ^ 2)
private def acceptanceOffspringD : Measure ℕ :=
  acceptanceLaw (1 - ∑' j : ℕ,
    ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1))
    (fun k : ℝ => k ^ (-(3 : ℝ)) * acceptanceSlowD k)
private theorem acceptanceSlowD_nonneg (x : ℝ) : 0 ≤ acceptanceSlowD x := by
  unfold acceptanceSlowD
  positivity
private theorem acceptanceSlowD_pos {x : ℝ} (hx : 0 ≤ x) : 0 < acceptanceSlowD x := by
  have hlog : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  unfold acceptanceSlowD
  positivity
private theorem acceptanceSlowD_le_one_div_four {k : ℕ} (hk : k ≠ 0) :
    acceptanceSlowD k ≤ 1 / 4 := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk3 : (3 : ℝ) ≤ k + 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith
  have hlog : 1 < Real.log ((k : ℝ) + 2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 (Real.exp_one_lt_three.trans_le hk3)
  apply div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 4)
  nlinarith [sq_nonneg (Real.log ((k : ℝ) + 2))]
private theorem acceptanceD_rpow_le {p : ℝ} {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) ^ (-p) * acceptanceSlowD k ≤ (k : ℝ) ^ (-p) / 4 := by
  calc
    (k : ℝ) ^ (-p) * acceptanceSlowD k ≤ (k : ℝ) ^ (-p) * (1 / 4) :=
      mul_le_mul_of_nonneg_left (acceptanceSlowD_le_one_div_four hk)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (k : ℝ) ^ (-p) / 4 := by ring
private theorem acceptanceD_summable_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => (k : ℝ) ^ (-p) * acceptanceSlowD k) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow.mpr (show -p < -1 by linarith)).div_const 4) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (acceptanceSlowD_nonneg k))]
  exact acceptanceD_rpow_le (p := p) (k := k) (Nat.ne_of_gt hk)
private theorem acceptanceD_tail_sum_le {p : ℝ} (hp : 1 < p) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (-p) * acceptanceSlowD ((j : ℝ) + 1) ≤
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / 4 := by
  rw [← tsum_div_const]
  have hsmall : Summable (fun j : ℕ =>
      ((j : ℝ) + 1) ^ (-p) * acceptanceSlowD ((j : ℝ) + 1)) := by
    apply (summable_nat_add_iff (f := fun k : ℕ =>
      (k : ℝ) ^ (-p) * acceptanceSlowD k) 1).2 (acceptanceD_summable_rpow hp) |>.congr
    intro j
    simp only [Nat.cast_add, Nat.cast_one]
  exact hsmall.tsum_le_tsum (fun j => by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (acceptanceD_rpow_le (p := p) (k := j + 1) (by omega)))
    ((acceptance_shifted_summable hp).div_const 4)
private theorem acceptance_log_mul_add_div_log_add_atTop {a : ℝ}
    (ha : 0 < a) (b d : ℝ) :
    Tendsto (fun x : ℝ => Real.log (a * x + b) / Real.log (x + d)) atTop (𝓝 1) := by
  have hax : Tendsto (fun x : ℝ => a * x) atTop atTop := tendsto_id.const_mul_atTop ha
  have hxd : Tendsto (fun x : ℝ => x + d) atTop atTop :=
    tendsto_atTop_add_const_right _ d tendsto_id
  have hlogden : Tendsto (fun x : ℝ => Real.log (x + d)) atTop atTop :=
    Real.tendsto_log_atTop.comp hxd
  have h₁ : Tendsto (fun x : ℝ => Real.log (a * x + b) - Real.log (a * x))
      atTop (𝓝 0) := (Real.tendsto_log_comp_add_sub_log b).comp hax
  have h₂ : Tendsto (fun x : ℝ => Real.log (a * x) - Real.log x)
      atTop (𝓝 (Real.log a)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_mul ha.ne' hx.ne']
    ring
  have h₃ : Tendsto (fun x : ℝ => Real.log x - Real.log (x + d))
      atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using (Real.tendsto_log_comp_add_sub_log d).neg
  have hraw := (h₁.add h₂).add h₃
  have hraw' : Tendsto (fun x : ℝ =>
      (Real.log (a * x + b) - Real.log (a * x)) +
        (Real.log (a * x) - Real.log x) + (Real.log x - Real.log (x + d)))
      atTop (𝓝 (Real.log a)) := by simpa only [zero_add, add_zero] using hraw
  have hsub : Tendsto (fun x : ℝ => Real.log (a * x + b) - Real.log (x + d))
      atTop (𝓝 (Real.log a)) := by
    apply hraw'.congr'
    filter_upwards [] with x
    ring
  have htrend := (tendsto_const_nhds (x := (1 : ℝ))).add (hsub.div_atTop hlogden)
  have hfinal : Tendsto (fun x : ℝ => Real.log (a * x + b) / Real.log (x + d))
      atTop (𝓝 (1 + 0)) := by
    apply htrend.congr'
    filter_upwards [hxd.eventually_gt_atTop 1] with x hx
    have hlog : Real.log (x + d) ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hlog]
    ring
  simpa using hfinal
private theorem acceptanceSlowD_slowlyVarying : SlowlyVarying acceptanceSlowD := by
  intro a ha
  have hlog := (acceptance_log_mul_add_div_log_add_atTop ha 2 2).inv₀ one_ne_zero
  have hpow := hlog.pow 2
  have heq : (fun x : ℝ => acceptanceSlowD (a * x) / acceptanceSlowD x) =ᶠ[atTop]
      (fun x : ℝ => (Real.log (a * x + 2) / Real.log (x + 2))⁻¹ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h₁ := acceptanceSlowD_pos (mul_pos ha hx).le
    have h₂ := acceptanceSlowD_pos hx.le
    dsimp only [acceptanceSlowD]
    field_simp [h₁.ne', h₂.ne']
  simpa only [inv_one, one_pow] using hpow.congr' heq.symm
private theorem acceptanceOffspringD_apply (k : ℕ) :
    acceptanceOffspringD {k} = ENNReal.ofReal (if k = 0 then
      1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)
      else (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k) := by
  simpa only [acceptanceOffspringD] using
    (acceptanceLaw_apply (1 - ∑' j : ℕ,
      ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1))
      (fun k : ℝ => k ^ (-(3 : ℝ)) * acceptanceSlowD k) k)
private theorem acceptanceOffspringD_real_apply_ne_zero {k : ℕ} (hk : k ≠ 0) :
    acceptanceOffspringD.real {k} = (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k := by
  rw [measureReal_def, acceptanceOffspringD_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (acceptanceSlowD_nonneg k)
private theorem acceptanceOffspringD_probability
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1) : IsProbabilityMeasure acceptanceOffspringD := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k
  let w : ℕ → ℝ := fun k => if k = 0 then 1 - ∑' j : ℕ,
    ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) else g k
  have hg : Summable g := acceptanceD_summable_rpow (by norm_num)
  have hw : Summable w := by
    apply (summable_nat_add_iff (f := w) 1).1
    exact ((summable_nat_add_iff (f := g) 1).2 hg).congr (fun k => by simp [w, g])
  have hwnn (k : ℕ) : 0 ≤ w k := by
    by_cases hk : k = 0
    · simp only [w, hk, ↓reduceIte]
      exact sub_nonneg.mpr hbound
    · simp only [w, hk, ↓reduceIte, g]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (acceptanceSlowD_nonneg k)
  have hwt : ∑' k, w k = 1 := by
    have hw0 := hw.tsum_eq_add_tsum_ite 0
    have hg0 := hg.tsum_eq_add_tsum_ite 0
    calc
      ∑' k, w k = w 0 + ∑' k, if k = 0 then 0 else w k := hw0
      _ = w 0 + ∑' k, g k := by
        congr 1
        calc
          (∑' k, if k = 0 then 0 else w k) = g 0 + ∑' k, if k = 0 then 0 else g k := by
            rw [show g 0 = 0 by simp [g], zero_add]
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [w, hk]
          _ = ∑' k, g k := hg0.symm
      _ = 1 := by
        have hshift := hg.sum_add_tsum_nat_add 1
        simp only [g, Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow
          (by norm_num : -(3 : ℝ) ≠ 0), zero_mul, zero_add, Nat.cast_add,
          Nat.cast_one] at hshift
        rw [← hshift]
        simp [w, g]
  refine ⟨?_⟩
  rw [acceptanceOffspringD, acceptanceLaw]
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  calc
    _ = ∑' k, ENNReal.ofReal (w k) := by
      apply tsum_congr
      intro k
      simp only [w, g]
      split_ifs <;> rfl
    _ = ENNReal.ofReal (1) := by rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one
private local instance acceptanceOffspringA_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringA := by
  change IsProbabilityMeasure (acceptancePowerLaw (5 / 2) 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
private local instance acceptanceOffspringB_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringB := by
  change IsProbabilityMeasure (acceptancePowerLaw 4 2)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
private local instance acceptanceOffspringC_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringC := by
  change IsProbabilityMeasure (acceptancePowerLaw 3 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
private local instance acceptanceOffspringD_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringD := by
  apply acceptanceOffspringD_probability
  have hle := acceptanceD_tail_sum_le (p := 3) (by norm_num)
  have hbound := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  norm_num at hle hbound ⊢
  linarith
private theorem acceptanceOffspringA_isNongeneric :
    IsNongenericLaw acceptanceOffspringA (3 / 2) (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw (5 / 2) 4) = _
    simpa only [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 5 / 2) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (1 / 2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringA := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw (5 / 2) 4).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 / 2 : ℝ) = 5 / 2 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith
private theorem acceptanceOffspringB_isNongeneric :
    IsNongenericLaw acceptanceOffspringB 3 (fun _ => 1 / 2) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 2 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw 4 2) = _
    simpa only [show -(4 : ℝ) + 1 = -(3 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 4) (c := 2) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringB := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw 4 2).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 : ℝ) = 4 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith
private theorem acceptanceOffspringC_isNongeneric :
    IsNongenericLaw acceptanceOffspringC 2 (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringC =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw 3 4) = _
    simpa only [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 3) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (1 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringC := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw 3 4).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (2 : ℝ) = 3 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith
private theorem acceptanceOffspringD_integral
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptanceOffspringD = ∑' k : ℕ, (k : ℝ) * (if k = 0 then
      1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)
      else (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k) := by
  classical
  rw [acceptanceOffspringD, acceptanceLaw, integral_sum_dirac (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
        acceptanceSlowD ((j : ℝ) + 1))
    else ENNReal.ofReal ((k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k))
    (f := fun k : ℕ => (k : ℝ)) (x := fun k : ℕ => k)
    (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (acceptanceSlowD_nonneg k))]
    ring
private theorem acceptanceOffspringD_mean
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptanceOffspringD = ∑' j : ℕ,
      ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) := by
  rw [acceptanceOffspringD_integral hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    have hs' : Summable (fun j : ℕ =>
        ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)) := by
      apply (summable_nat_add_iff (f := fun k : ℕ =>
        (k : ℝ) ^ (-(2 : ℝ)) * acceptanceSlowD k) 1).2
        (acceptanceD_summable_rpow (by norm_num)) |>.congr
      intro j
      simp only [Nat.cast_add, Nat.cast_one]
    exact hs'.congr (fun k => by
      dsimp only [g]
      push_cast
      rw [show -(2 : ℝ) = 1 + -(3 : ℝ) by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one]
      ring)
  have hshift := hterm.sum_add_tsum_nat_add 1
  calc
    ∑' k : ℕ, (k : ℝ) * (if k = 0 then
        1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)
        else (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k) = ∑' k : ℕ, (k : ℝ) * g k := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [hk, g]
    _ = ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) := by
      rw [← hshift]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      apply tsum_congr
      intro j
      dsimp only [g]
      push_cast
      rw [show -(2 : ℝ) = 1 + -(3 : ℝ) by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one]
      ring
private theorem acceptanceD_second_summable :
    Summable (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ)) * acceptanceSlowD k) := by
  let f : ℝ → ℝ := fun x => x⁻¹ / Real.log x ^ 2
  have hanti : AntitoneOn f (Set.Ici 3) := by
    intro x hx y hy hxy
    have hxpos : 0 < x := by linarith [show (3 : ℝ) ≤ x from hx]
    have hypos : 0 < y := by linarith [show (3 : ℝ) ≤ y from hy]
    have hxone : 1 < x := by linarith [show (3 : ℝ) ≤ x from hx]
    have hyone : 1 < y := by linarith [show (3 : ℝ) ≤ y from hy]
    have hxlog : 0 < Real.log x := Real.log_pos hxone
    have hylog : 0 < Real.log y := Real.log_pos hyone
    dsimp only [f]
    rw [← one_div x, ← one_div y, div_div, div_div]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hxpos (sq_pos_of_pos hxlog))
    apply mul_le_mul hxy
    · exact (sq_le_sq₀ hxlog.le hylog.le).2 (Real.log_le_log hxpos hxy)
    · exact sq_nonneg _
    · exact hypos.le
  have hreal : Summable (fun n : ℕ => f n) :=
    AntitoneOn.summable_of_integrableOn_Ioi (f := f) (N := 3) hanti
      (integrableOn_inv_div_log_sq_Ioi (by norm_num : (1 : ℝ) < 3))
      (fun x hx => by
        have hxpos : 0 < x := by linarith [show (3 : ℝ) < x from hx]
        exact div_nonneg (inv_nonneg.mpr hxpos.le) (sq_nonneg _))
  apply (hreal.div_const 4).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 3] with k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkone : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hkone
  have hlogshift : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  have hsquare : Real.log (k : ℝ) ^ 2 ≤ Real.log ((k : ℝ) + 2) ^ 2 :=
    (sq_le_sq₀ hlog.le hlogshift.le).2 (Real.log_le_log hkpos (by linarith))
  have heq1 : (k : ℝ) ^ (-(1 : ℝ)) * acceptanceSlowD k =
      1 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 2) ^ 2) := by
    dsimp only [acceptanceSlowD]
    rw [Real.rpow_neg hkpos.le, Real.rpow_one]
    field_simp [hlogshift.ne']
  have heq2 : f k / 4 = 1 / (4 * (k : ℝ) * Real.log (k : ℝ) ^ 2) := by
    dsimp only [f]
    field_simp [hlog.ne', hkpos.ne']
  rw [heq1, heq2]
  have hnorm : 0 ≤ 1 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 2) ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnorm]
  apply one_div_le_one_div_of_le (by positivity : 0 < 4 * (k : ℝ) * Real.log (k : ℝ) ^ 2)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ 4 * (k : ℝ) by positivity)
private theorem acceptanceOffspringD_isNongeneric :
    IsNongenericLaw acceptanceOffspringD 2 acceptanceSlowD := by
  have hle3 := acceptanceD_tail_sum_le (p := 3) (by norm_num)
  have hc3 := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1 := by
    norm_num at hle3 hc3 ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringD = ∑' j : ℕ,
      ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) :=
    acceptanceOffspringD_mean hprob
  have hs : Summable (fun j : ℕ =>
      ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)) := by
    apply (summable_nat_add_iff (f := fun k : ℕ =>
      (k : ℝ) ^ (-(2 : ℝ)) * acceptanceSlowD k) 1).2
      (acceptanceD_summable_rpow (by norm_num)) |>.congr
    intro j
    simp only [Nat.cast_add, Nat.cast_one]
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringD := by
    rw [hmean]
    exact hs.tsum_pos (fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (acceptanceSlowD_nonneg _)) 0 (by
        norm_num only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul]
        exact acceptanceSlowD_pos zero_le_one)
  refine ⟨by norm_num, ?_, acceptanceSlowD_slowlyVarying, ?_, ?_, ?_, hmfirst, ?_⟩
  · unfold acceptanceSlowD
    fun_prop
  · intro x hx
    exact acceptanceSlowD_nonneg x
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact acceptanceSlowD_pos hx
  · intro k hk
    rw [acceptanceOffspringD_real_apply_ne_zero (by omega : k ≠ 0),
      show 1 + (2 : ℝ) = 3 by norm_num, Real.rpow_neg (by positivity)]
    dsimp only [acceptanceSlowD]
    ring
  · rw [hmean]
    have hle2 := acceptanceD_tail_sum_le (p := 2) (by norm_num)
    have hc2 := acceptance_shifted_rpow_sum_le (1 : ℝ) (by norm_num)
    norm_num at hle2 hc2 ⊢
    linarith
private theorem acceptance_variance_cases_at_two :
    ¬ MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringC ∧
      MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringD := by
  constructor
  · intro hvar
    have hi := hvar.integrable_sq
    rw [← Measure.sum_smul_dirac acceptanceOffspringC] at hi
    have hs := hi.summable_of_dirac
    have hsreal : Summable (fun k : ℕ => (k : ℝ) ^ 2 * acceptanceOffspringC.real {k}) := by
      simpa only [id_eq, Real.norm_of_nonneg (sq_nonneg _), Measure.real, mul_comm] using hs
    have hs' : Summable (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ)) / 4) :=
      hsreal.congr (fun k => by
        by_cases hk : k = 0
        · simp [hk]
        · change (k : ℝ) ^ 2 * (acceptancePowerLaw 3 4).real {k} = _
          rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) hk]
          have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
          have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 : ℝ)) = (k : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_two, ← Real.rpow_add hkR]
            norm_num
          calc
            (k : ℝ) ^ 2 * ((k : ℝ) ^ (-(3 : ℝ)) / 4) =
                ((k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 : ℝ))) / 4 := by ring
            _ = (k : ℝ) ^ (-(1 : ℝ)) / 4 := by rw [hpow])
    have hdiv : ¬ Summable (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ))) := by
      intro hsum
      have h := Real.summable_nat_rpow.mp hsum
      norm_num at h
    apply hdiv
    exact (hs'.mul_left 4).congr (fun k => by ring)
  · have hs : Summable (fun k : ℕ => (k : ℝ) ^ 2 * acceptanceOffspringD.real {k}) :=
      acceptanceD_second_summable.congr (fun k => by
        by_cases hk : k = 0
        · simp [hk]
        · rw [acceptanceOffspringD_real_apply_ne_zero hk]
          have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
          have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 : ℝ)) = (k : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_two, ← Real.rpow_add hkR]
            norm_num
          rw [← hpow]
          ring)
    apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    rw [← Measure.sum_smul_dirac acceptanceOffspringD]
    apply integrable_sum_dirac (fun k => measure_ne_top _ _)
    simpa only [measureReal_def, Real.norm_of_nonneg (sq_nonneg _), mul_comm] using hs
private theorem acceptanceOffspringA_attached_fluctuations :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    let B := norming (incrementLaw acceptanceOffspringA) (min (3 / 2) 2)
    (∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f x ∂attachedSizeProcessLaw acceptanceOffspringA γ B n)
        atTop (𝓝 (∫ x, f x ∂attachedSizeLimitLaw (3 / 2) γ))) ∧
    ∀ u : ℝ, 0 < u → Tendsto (fun n : ℕ =>
      ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => (attachedSizeMax t : ℝ) / B n ≤ u)) atTop
      (𝓝 (Real.exp ((1 / (γ ^ (3 / 2 : ℝ) * Real.Gamma (1 - (3 / 2 : ℝ)))) *
        u ^ (-(3 / 2 : ℝ))))) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) := by ring
  have hB := acceptanceOffspringA_isNongeneric.isStableAttracted_norming hγ
  exact ⟨nongeneric_attachedSizeProcess_tendsto acceptanceOffspringA_isNongeneric hγ hB,
    fun u hu => nongeneric_attachedSizeMax_frechet acceptanceOffspringA_isNongeneric hγ
      (by norm_num) hB hu⟩
private theorem acceptanceOffspringB_attached_fluctuations :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    let B := norming (incrementLaw acceptanceOffspringB) (min 3 2)
    (∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f x ∂attachedSizeProcessLaw acceptanceOffspringB γ B n)
        atTop (𝓝 (∫ x, f x ∂attachedSizeLimitLaw 3 γ))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((bienaymeLaw acceptanceOffspringB)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => ε < (attachedSizeMax t : ℝ) / B n))
      atTop (𝓝 0) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB) := by ring
  have hB := acceptanceOffspringB_isNongeneric.isStableAttracted_norming hγ
  exact ⟨nongeneric_attachedSizeProcess_tendsto acceptanceOffspringB_isNongeneric hγ hB,
    fun _ hε => nongeneric_attachedSizeMax_tendsto_zero acceptanceOffspringB_isNongeneric hγ
      (by norm_num) hB hε⟩
private theorem acceptanceOffspringC_attached_fluctuations :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringC
    let B := norming (incrementLaw acceptanceOffspringC) (min 2 2)
    (∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f x ∂attachedSizeProcessLaw acceptanceOffspringC γ B n)
        atTop (𝓝 (∫ x, f x ∂attachedSizeLimitLaw 2 γ))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((bienaymeLaw acceptanceOffspringC)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => ε < (attachedSizeMax t : ℝ) / B n))
      atTop (𝓝 0) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringC =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringC) := by ring
  have hB := acceptanceOffspringC_isNongeneric.isStableAttracted_norming hγ
  exact ⟨nongeneric_attachedSizeProcess_tendsto acceptanceOffspringC_isNongeneric hγ hB,
    fun _ hε => nongeneric_attachedSizeMax_tendsto_zero acceptanceOffspringC_isNongeneric hγ
      le_rfl hB hε⟩
private theorem acceptanceOffspringD_attached_fluctuations :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD
    let B := norming (incrementLaw acceptanceOffspringD) (min 2 2)
    (∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f x ∂attachedSizeProcessLaw acceptanceOffspringD γ B n)
        atTop (𝓝 (∫ x, f x ∂attachedSizeLimitLaw 2 γ))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((bienaymeLaw acceptanceOffspringD)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => ε < (attachedSizeMax t : ℝ) / B n))
      atTop (𝓝 0) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringD =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD) := by ring
  have hB := acceptanceOffspringD_isNongeneric.isStableAttracted_norming hγ
  exact ⟨nongeneric_attachedSizeProcess_tendsto acceptanceOffspringD_isNongeneric hγ hB,
    fun _ hε => nongeneric_attachedSizeMax_tendsto_zero acceptanceOffspringD_isNongeneric hγ
      le_rfl hB hε⟩
private theorem acceptance_progeny_attraction_and_clock_ratios :
    let γA : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    let BA := norming (incrementLaw acceptanceOffspringA) (min (3 / 2) 2)
    let γB : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    let BB := norming (incrementLaw acceptanceOffspringB) (min 3 2)
    let γC : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringC
    let BC := norming (incrementLaw acceptanceOffspringC) (min 2 2)
    let γD : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD
    let BD := norming (incrementLaw acceptanceOffspringD) (min 2 2)
    IsStableAttracted (totalProgenyLaw acceptanceOffspringA) (min (3 / 2) 2) (1 / γA)
        (subcriticalTotalProgenyNorming γA BA) ∧
      Tendsto (fun n : ℕ => subcriticalTotalProgenyNorming γA BA ⌊γA * (n : ℝ)⌋₊ / BA n)
        atTop (𝓝 (1 / γA)) ∧
      IsStableAttracted (totalProgenyLaw acceptanceOffspringB) (min 3 2) (1 / γB)
        (subcriticalTotalProgenyNorming γB BB) ∧
      Tendsto (fun n : ℕ => subcriticalTotalProgenyNorming γB BB ⌊γB * (n : ℝ)⌋₊ / BB n)
        atTop (𝓝 (1 / γB)) ∧
      IsStableAttracted (totalProgenyLaw acceptanceOffspringC) (min 2 2) (1 / γC)
        (subcriticalTotalProgenyNorming γC BC) ∧
      Tendsto (fun n : ℕ => subcriticalTotalProgenyNorming γC BC ⌊γC * (n : ℝ)⌋₊ / BC n)
        atTop (𝓝 (1 / γC)) ∧
      IsStableAttracted (totalProgenyLaw acceptanceOffspringD) (min 2 2) (1 / γD)
        (subcriticalTotalProgenyNorming γD BD) ∧
      Tendsto (fun n : ℕ => subcriticalTotalProgenyNorming γD BD ⌊γD * (n : ℝ)⌋₊ / BD n)
        atTop (𝓝 (1 / γD)) := by
  dsimp only
  have hγA : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) := by ring
  have hγB : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB) := by ring
  have hγC : ∫ k, (k : ℝ) ∂acceptanceOffspringC =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringC) := by ring
  have hγD : ∫ k, (k : ℝ) ∂acceptanceOffspringD =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD) := by ring
  have hBA := acceptanceOffspringA_isNongeneric.isStableAttracted_norming hγA
  have hBB := acceptanceOffspringB_isNongeneric.isStableAttracted_norming hγB
  have hBC := acceptanceOffspringC_isNongeneric.isStableAttracted_norming hγC
  have hBD := acceptanceOffspringD_isNongeneric.isStableAttracted_norming hγD
  exact ⟨subcriticalTotalProgeny_isStableAttracted acceptanceOffspringA_isNongeneric hBA,
    subcriticalTotalProgeny_norming_ratio acceptanceOffspringA_isNongeneric hBA,
    subcriticalTotalProgeny_isStableAttracted acceptanceOffspringB_isNongeneric hBB,
    subcriticalTotalProgeny_norming_ratio acceptanceOffspringB_isNongeneric hBB,
    subcriticalTotalProgeny_isStableAttracted acceptanceOffspringC_isNongeneric hBC,
    subcriticalTotalProgeny_norming_ratio acceptanceOffspringC_isNongeneric hBC,
    subcriticalTotalProgeny_isStableAttracted acceptanceOffspringD_isNongeneric hBD,
    subcriticalTotalProgeny_norming_ratio acceptanceOffspringD_isNongeneric hBD⟩
private theorem acceptance_progeny_finite_variance :
    let γB : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    let γD : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD
    BGW.Probability.RandomWalk.variance (totalProgenyLaw acceptanceOffspringB) =
        ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) acceptanceOffspringB / γB ^ 3 ∧
      BGW.Probability.RandomWalk.variance (totalProgenyLaw acceptanceOffspringD) =
        ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) acceptanceOffspringD / γD ^ 3 := by
  dsimp only
  have hγB : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB) := by ring
  have hγD : ∫ k, (k : ℝ) ∂acceptanceOffspringD =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD) := by ring
  exact ⟨subcriticalTotalProgeny_variance acceptanceOffspringB_isNongeneric hγB
      (acceptanceOffspringB_isNongeneric.memLp_two_of_two_lt (by norm_num)),
    subcriticalTotalProgeny_variance acceptanceOffspringD_isNongeneric hγD
      acceptance_variance_cases_at_two.2⟩
end
end BGW.LocallyFinite
