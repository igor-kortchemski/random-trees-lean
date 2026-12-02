/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.OrdinaryVervaat
import all BGW.Multitype.TwoType.ExceptionalRootTransferConstructionAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import all BGW.Multitype.TwoType.OrdinaryVervaatAuxClock
import all BGW.Multitype.TwoType.JointBridgeLimit
import all BGW.Multitype.TwoType.JointBridgeLimitCoreAux
import BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
import all BGW.Skorokhod.VervaatStep
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussian
import Mathlib.Probability.Distributions.Geometric

/-! # Ordinary two-type Vervaat consumer checks -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.Multitype.TwoType

open BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD
open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge (Bridge normalizer)
open JointBridgeLimitAux JointBridgeLimitPrefixAux

private theorem index_three : vervaatIndex [-1, 1, -1] = 1 := by
  have h := (vervaatIndex_spec [-1, 1, -1] (by decide)).1
  apply le_antisymm _ h
  apply Nat.sInf_le
  refine ⟨le_rfl, by decide, ?_⟩
  intro j h₁ h₃
  change j ≤ 3 at h₃
  interval_cases j <;> decide

private theorem index_two : vervaatIndex [0, -1] = 2 := by
  obtain ⟨h₁, h₂, hm⟩ := vervaatIndex_spec [0, -1] (by decide)
  have h : 2 ≤ vervaatIndex [0, -1] := by
    by_contra! hn
    have he : vervaatIndex [0, -1] = 1 := by omega
    have hh := hm 2 (by decide) (by decide)
    rw [he] at hh
    norm_num at hh
  exact le_antisymm h₂ h

private def samplePair (i : ℕ) : ℕ × ℕ :=
  if i = 0 then (2, 0) else if i = 1 then (0, 2) else (1, 0)

example : ([-1, 1, -1] : List ℤ).sum = -1 := by decide

example (d : ℝ) :
    jointVervaatStep 3 d 3 samplePair = pairedPath (stepPath [1, -1, -1] d)
      (stepPath [0, 1, 2] 3) := by
  have hr : ordinaryResidualIncrements 3 samplePair = [-1, 1, -1] := by decide
  have hc : ordinaryClockIncrements 3 samplePair = [2, 0, 1] := by decide
  rw [jointVervaatStep, hr, hc, index_three]
  rfl

example (d : ℝ) (hd : 0 < d) : vervaatD (stepPath [0, -1] d) = stepPath [0, -1] d := by
  rw [vervaatD_stepPath ⟨2, by decide, by decide, by decide⟩ hd, index_two]
  rfl

example (d : ℝ) (hd : 0 < d) : vervaatD (stepPath [0, -1] d) 1 = -1 / d := by
  rw [vervaatD_stepPath ⟨2, by decide, by decide, by decide⟩ hd, index_two]
  change stepPath [0, -1] d 1 = _
  norm_num [stepPath]

example : vervaatIndex [] = 0 := by
  unfold vervaatIndex
  rw [show {i | 1 ≤ i ∧ i ≤ ([] : List ℤ).length ∧
      ∀ j, 1 ≤ j → j ≤ ([] : List ℤ).length →
        (([] : List ℤ).take i).sum ≤ (([] : List ℤ).take j).sum} = ∅ by
    ext i
    simp
    omega]
  simp

example (f : D 1 ℝ) :
    zeroPad f ⟨1 / 2, by norm_num, by norm_num⟩ = 0 :=
  zeroPad_apply_of_lt f (by norm_num)

example (f : D 1 ℝ) : zeroPad f ⟨1, by norm_num, by norm_num⟩ = f 0 := by
  rw [zeroPad_apply_of_one_le f le_rfl]
  congr 1
  apply Subtype.ext
  norm_num [Set.projIcc]

example (f : D 1 ℝ) :
    zeroPad f ⟨5 / 4, by norm_num, by norm_num⟩ = f ⟨1 / 4, by norm_num, by norm_num⟩ := by
  rw [zeroPad_apply_of_one_le f (by norm_num)]
  congr 1
  apply Subtype.ext
  norm_num [Set.projIcc]

example : Real.sqrt (1 + (1 : ℝ) ^ 2) = Real.sqrt 2 := by norm_num

example : (bridgeD 1).map vervaatD = brownianExcursionLaw := map_vervaatD_bridgeD

private def unitWeights (_ : VertexType) (_ : ℕ) : ℝ≥0 := 1

private def chainThree : BGW.PlaneTree := .node [.node [.leaf]]
private def chainFour : BGW.PlaneTree := .node [.node [.node [.leaf]]]

example : blackIncrements chainThree = [0, -1] := by decide
example : blackIncrements chainFour = [0, -1] := by decide

example : whiteChildPrefixClock chainThree 1 = stepPath [1, 0] 1 := by
  unfold whiteChildPrefixClock
  rw [Nat.cast_one]
  rfl
example : whiteChildPrefixClock chainFour 2 = stepPath [1, 1] 2 := rfl

private theorem twoStepFloor_first (t : unitInterval) (ht : (t : ℝ) < 1 / 2) :
    ⌊2 * (t : ℝ)⌋₊ = 0 := by
  apply (Nat.floor_eq_iff (mul_nonneg (by norm_num) t.2.1)).mpr
  constructor <;> norm_num <;> linarith [t.2.1]

private theorem twoStepFloor_second (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ))
    (ht' : (t : ℝ) < 1) : ⌊2 * (t : ℝ)⌋₊ = 1 := by
  apply (Nat.floor_eq_iff (mul_nonneg (by norm_num) t.2.1)).mpr
  rw [Nat.cast_one]
  constructor
  · change (1 : ℝ) ≤ 2 * (t : ℝ)
    linarith only [ht]
  · change 2 * (t : ℝ) < (1 : ℝ) + 1
    linarith only [ht']

private theorem twoStepError (K : ℝ) (t : unitInterval) :
    stepPath [1, 1] K t = (⌊2 * (t : ℝ)⌋₊ : ℝ) / K := by
  have hle : ⌊2 * (t : ℝ)⌋₊ ≤ 2 :=
    Nat.floor_le_of_le (by norm_num; linarith [t.2.2])
  change ((([1, 1] : List ℤ).take ⌊(2 : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / K = _
  interval_cases h : ⌊2 * (t : ℝ)⌋₊ <;> norm_num [h]

example : whiteChildPrefixClockError chainFour 2 = 1 / 2 := by
  change ordinaryVervaatPathError (stepPath [1, 1] 2) = 1 / 2
  apply le_antisymm
  · apply ciSup_le
    intro t
    rw [twoStepError]
    rcases lt_or_ge (t : ℝ) (1 / 2) with ht | ht
    · rw [twoStepFloor_first t ht]
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg t.2.1]
      exact ht.le
    · rcases lt_or_eq_of_le t.2.2 with ht' | ht'
      · rw [twoStepFloor_second t ht ht', Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr ht)]
        linarith
      · rw [ht']
        norm_num
  · by_contra! h
    let q := ordinaryVervaatPathError (stepPath [1, 1] 2)
    have hq : 0 ≤ q := ordinaryVervaatPathError_nonneg _
    let t : unitInterval := ⟨(q + 1 / 2) / 2, by positivity, by dsimp [q] at *; linarith⟩
    have ht : (t : ℝ) < 1 / 2 := by change (q + 1 / 2) / 2 < 1 / 2; linarith
    have hb := ordinaryVervaat_le_pathError (stepPath [1, 1] 2) t
    rw [twoStepError, twoStepFloor_first t ht] at hb
    simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg t.2.1] at hb
    change (q + 1 / 2) / 2 ≤ q at hb
    linarith

private def constantClock (_ : ℕ) : ℕ × ℕ := (1, 0)

example : clockError 2 1 constantClock = 1 := by
  rw [← ordinaryVervaat_stepPath_clock]
  rw [Nat.cast_one]
  change ordinaryVervaatPathError (stepPath [1, 1] 1) = 1
  apply le_antisymm
  · apply ciSup_le
    intro t
    rw [twoStepError]
    rcases lt_or_ge (t : ℝ) (1 / 2) with ht | ht
    · rw [twoStepFloor_first t ht]
      simpa [abs_of_nonneg t.2.1] using t.2.2
    · rcases lt_or_eq_of_le t.2.2 with ht' | ht'
      · rw [twoStepFloor_second t ht ht', Nat.cast_one, div_one,
          abs_of_nonneg (sub_nonneg.mpr t.2.2)]
        linarith [t.2.1]
      · rw [ht']
        norm_num
  · have hb := ordinaryVervaat_le_pathError (stepPath [1, 1] 1) 1
    rw [twoStepError] at hb
    norm_num at hb
    exact hb

private theorem unitNormalizer_bridge :
    twoCoordinateNormalizer unitWeights 2 1 1 = 2 := by
  classical
  let e : BGW.Probability.WeightedBridge.Bridge 2 1 ≃ Fin 2 :=
    { toFun := fun p => ⟨p.1 0, by
        have h := p.2
        simp [Fin.sum_univ_two] at h
        omega⟩
      invFun := fun i => ⟨![i.1, 1 - i.1], by
        simp [Fin.sum_univ_two]
        omega⟩
      left_inv := by
        intro p
        apply Subtype.ext
        funext i
        have h := p.2
        simp [Fin.sum_univ_two] at h
        fin_cases i
        · rfl
        · change 1 - p.1 0 = p.1 1
          omega
      right_inv := fun _ => rfl }
  let _ : Unique (BGW.Probability.WeightedBridge.Bridge 1 1) :=
    { default := ⟨fun _ => 1, by simp⟩
      uniq := fun p => Subtype.ext (by
        funext i
        fin_cases i
        simpa using p.2) }
  rw [twoCoordinateNormalizer_eq_mul]
  simp [BGW.Probability.WeightedBridge.normalizer, BGW.Probability.WeightedBridge.weight,
    unitWeights, Fintype.card_congr e]

private theorem unitNormalizer_tree :
    countNormalizer unitWeights .even 2 1 = 1 := by
  have h := natCast_mul_countNormalizer_eq_twoCoordinateNormalizer unitWeights 1
    (N := 2) (by decide)
  rw [unitNormalizer_bridge] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ≥0) ≠ 0) (by simpa using h)

example : countNormalizer unitWeights .even 0 0 = 0 ∧
    twoCoordinateNormalizer unitWeights 0 0 0 = 1 := by
  refine ⟨le_antisymm (le_of_not_gt fun h => ?_) bot_le, twoCoordinateNormalizer_empty _⟩
  exact Nat.lt_irrefl 0 (count_pos_of_countNormalizer_pos unitWeights h)

example (d : ℝ) (hd : 0 < d) :
    ordinaryResidualPathLaw unitWeights 2 1 (by rw [unitNormalizer_tree]; norm_num) d =
      (ordinaryResidualLaw (fun _ => unitWeights) (fun _ => 2) (fun _ => 1) (fun _ => d) 0
        (by decide) (by rw [unitNormalizer_bridge]; norm_num)).map vervaatD :=
  ordinaryTreeLaw_vervaat unitWeights 2 1 (by rw [unitNormalizer_tree]; norm_num) d hd

example (d : ℝ) :
    let _ : MeasurableSpace (CountCell .even 2 1) := ⊤
    let _ : MeasurableSpace (TwoCoordinateBridge 2 1 1) := ⊤
    (countPMF unitWeights .even 2 1 (by rw [unitNormalizer_tree]; norm_num)).toMeasure.map
      (fun t => pairedPath (blackResidualPath t.1.tree d) (whiteChildPrefixClock t.1.tree 1)) =
    (twoCoordinateLaw unitWeights 2 1 1 (by rw [unitNormalizer_bridge]; norm_num)).toMeasure.map
      (fun p => jointVervaatStep 2 d 1 fun i =>
        (extendIncrements (fun k => (p.val k).1) i, extendIncrements (fun k => (p.val k).2) i)) :=
  jointBridgeLaw_vervaat unitWeights 2 1 (by rw [unitNormalizer_tree]; norm_num) d

private noncomputable def acceptanceGeometricWeights
    (_n : ℕ) (_t : VertexType) (k : ℕ) : ℝ≥0 :=
  (1 / 2 : ℝ≥0) ^ (k + 1)

private def acceptanceGeometricK (j : ℕ) : ℕ := j + 1

private def acceptanceGeometricN (j : ℕ) : ℕ := acceptanceGeometricK j + 1

private def acceptanceGeometricSize (j : ℕ) : ℕ := 2 * acceptanceGeometricK j + 1

private noncomputable def acceptanceGeometricScale (j : ℕ) : ℝ :=
  Real.sqrt (2 * (j : ℝ))

private noncomputable def acceptanceGeometricDbullet (j : ℕ) : ℝ :=
  acceptanceGeometricScale (acceptanceGeometricN j)

private noncomputable def acceptanceGeometricDcirc (j : ℕ) : ℝ :=
  acceptanceGeometricScale (acceptanceGeometricK j)

private theorem acceptanceGeometricDbullet_pos (j : ℕ) :
    0 < acceptanceGeometricDbullet j := by
  unfold acceptanceGeometricDbullet acceptanceGeometricScale
  apply Real.sqrt_pos.mpr
  simp only [acceptanceGeometricN, acceptanceGeometricK, Nat.cast_add, Nat.cast_one]
  positivity

private theorem acceptanceGeometricDcirc_pos (j : ℕ) :
    0 < acceptanceGeometricDcirc j := by
  unfold acceptanceGeometricDcirc acceptanceGeometricScale
  apply Real.sqrt_pos.mpr
  simp only [acceptanceGeometricK, Nat.cast_add, Nat.cast_one]
  positivity

private theorem ordinaryExcursionClock_boundedCell_acceptance_geometric
    (C n₀ : ℕ)
    (hc : ∀ (n : Set.Ici n₀) (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer (acceptanceGeometricWeights n.1) .even
        (acceptanceGeometricN n.1 - 1 - V) (acceptanceGeometricN n.1 - a - U))
    (hbridge : ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
      Tendsto (fun n : Set.Ici n₀ => jointBridgeLaw
        acceptanceGeometricWeights
        (fun m => acceptanceGeometricN m - 1 - V)
        (fun m => acceptanceGeometricN m - a - U)
        acceptanceGeometricDbullet acceptanceGeometricDcirc n
        (count_pos_of_countNormalizer_pos (acceptanceGeometricWeights n.1)
          (hc n a U V ha hU hV))
        (twoCoordinateNormalizer_pos_of_countNormalizer_pos
          (acceptanceGeometricWeights n.1) (hc n a U V ha hU hV))) atTop
        (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : ∀ (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C → Tendsto
      (fun n : Set.Ici n₀ => ((acceptanceGeometricN n.1 - 1 - V : ℕ) : ℝ) *
        acceptanceGeometricDbullet n.1 /
        (((acceptanceGeometricN n.1 - a - U : ℕ) : ℝ) * acceptanceGeometricDcirc n.1))
      atTop (𝓝 1))
    (hDbK : ∀ (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C → Tendsto
      (fun n : Set.Ici n₀ => acceptanceGeometricDbullet n.1 /
        (((acceptanceGeometricN n.1 - a - U : ℕ) - 1 : ℕ) : ℝ)) atTop (𝓝 0))
    (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C) :
    (Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw
      (acceptanceGeometricWeights n.1) (acceptanceGeometricN n.1 - 1 - V)
      (acceptanceGeometricN n.1 - a - U) (hc n a U V ha hU hV)
      (acceptanceGeometricDcirc n.1)) atTop (𝓝 (ordinaryExcursionLimitLaw 1))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici n₀ =>
      ENNReal.toReal (PMF.toOuterMeasure
        (countPMF (acceptanceGeometricWeights n.1) .even
          (acceptanceGeometricN n.1 - 1 - V) (acceptanceGeometricN n.1 - a - U)
          (hc n a U V ha hU hV))
        {s | ε ≤ whiteChildPrefixClockError s.1.tree
          (acceptanceGeometricN n.1 - a - U)})) atTop (𝓝 0) := by
  have hA : Tendsto acceptanceGeometricN atTop atTop := by
    convert tendsto_add_atTop_nat 2 using 1
    ext j
    simp [acceptanceGeometricN, acceptanceGeometricK, Nat.add_assoc]
  refine ordinaryExcursionClock_boundedCell
    acceptanceGeometricWeights acceptanceGeometricN acceptanceGeometricN
    acceptanceGeometricDbullet acceptanceGeometricDcirc 1 C n₀ hc hA
    hbridge hα hDbK ?_ ?_ a U V ha hU hV
  · intro a' U' V' ha' hU' hV'
    exact Eventually.of_forall fun n => acceptanceGeometricDbullet_pos n.1
  · intro a' U' V' ha' hU' hV'
    exact Eventually.of_forall fun n => acceptanceGeometricDcirc_pos n.1

private theorem geometricBox_pos (n : Set.Ici (3 : ℕ)) (a U V : ℕ)
    (ha : a ≤ 1) (hU : U ≤ 1) (hV : V ≤ 1) :
    0 < countNormalizer (acceptanceGeometricWeights n.1) .even
      (acceptanceGeometricN n.1 - 1 - V) (acceptanceGeometricN n.1 - a - U) := by
  have hn := n.2
  change 3 ≤ n.1 at hn
  apply countNormalizer_pos_of_pos
  · unfold acceptanceGeometricN acceptanceGeometricK
    omega
  · unfold acceptanceGeometricN acceptanceGeometricK
    omega
  · intro c k
    simp only [acceptanceGeometricWeights]
    positivity

private theorem geometricK_atTop {b : ℕ} :
    Tendsto (fun n : Set.Ici b => acceptanceGeometricK n.1) atTop atTop :=
  (tendsto_add_atTop_nat 1).comp (tendsto_comp_val_Ici_atTop.mpr tendsto_id)

private theorem geometricCount_ratio {b : ℕ} (s : ℕ) :
    Tendsto (fun n : Set.Ici b =>
      ((acceptanceGeometricN n.1 - s : ℕ) : ℝ) / (acceptanceGeometricK n.1 : ℝ))
      atTop (𝓝 1) := by
  have h := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (geometricK_atTop (b := b)))
  have ht := (h.const_mul ((1 : ℝ) - s)).const_add (1 : ℝ)
  rw [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [(geometricK_atTop (b := b)).eventually_ge_atTop s] with n hn
  have hd : (acceptanceGeometricK n.1 : ℝ) ≠ 0 := by
    unfold acceptanceGeometricK
    positivity
  have hle : s ≤ acceptanceGeometricN n.1 := hn.trans (Nat.le_succ _)
  change 1 + (1 - (s : ℝ)) * (acceptanceGeometricK n.1 : ℝ)⁻¹ = _
  rw [Nat.cast_sub hle]
  unfold acceptanceGeometricN
  push_cast
  field_simp
  ring

private theorem geometricScales_ratio {b : ℕ} :
    Tendsto (fun n : Set.Ici b =>
      acceptanceGeometricDbullet n.1 / acceptanceGeometricDcirc n.1) atTop (𝓝 1) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (geometricCount_ratio (b := b) 0)
  rw [Real.sqrt_one] at ht
  apply ht.congr
  intro n
  simp only [Function.comp_apply, Nat.sub_zero, acceptanceGeometricDbullet,
    acceptanceGeometricDcirc, acceptanceGeometricScale]
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  have h : (acceptanceGeometricK n.1 : ℝ) ≠ 0 := by unfold acceptanceGeometricK; positivity
  field_simp

private theorem geometricBox_alpha {b : ℕ} (a U V : ℕ) :
    Tendsto (fun n : Set.Ici b => ((acceptanceGeometricN n.1 - 1 - V : ℕ) : ℝ) *
      acceptanceGeometricDbullet n.1 /
      (((acceptanceGeometricN n.1 - a - U : ℕ) : ℝ) * acceptanceGeometricDcirc n.1))
      atTop (𝓝 1) := by
  have ht := ((geometricCount_ratio (b := b) (1 + V)).div
    (geometricCount_ratio (b := b) (a + U)) one_ne_zero).mul (geometricScales_ratio (b := b))
  simp only [div_one, one_mul] at ht
  apply ht.congr
  intro n
  have hK : (acceptanceGeometricK n.1 : ℝ) ≠ 0 := by
    unfold acceptanceGeometricK
    positivity
  simp only [Pi.div_apply, Nat.sub_sub, div_div_div_cancel_right₀ hK, div_mul_div_comm]

private theorem geometricBox_DbK {b : ℕ} (a U : ℕ) :
    Tendsto (fun n : Set.Ici b => acceptanceGeometricDbullet n.1 /
      (((acceptanceGeometricN n.1 - a - U : ℕ) - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hdc : Tendsto (fun n : Set.Ici b => acceptanceGeometricDcirc n.1) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (geometricK_atTop (b := b))).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  have ht := ((geometricScales_ratio (b := b)).mul
    ((tendsto_inv_atTop_zero.comp hdc).const_mul (2 : ℝ))).div
      (geometricCount_ratio (b := b) (a + U + 1)) one_ne_zero
  simp only [mul_zero, div_one] at ht
  apply ht.congr
  intro n
  have hK : (acceptanceGeometricK n.1 : ℝ) ≠ 0 := by
    unfold acceptanceGeometricK
    positivity
  have hd := (acceptanceGeometricDcirc_pos n.1).ne'
  have hsq : acceptanceGeometricDcirc n.1 ^ 2 = 2 * (acceptanceGeometricK n.1 : ℝ) :=
    Real.sq_sqrt (by positivity)
  have he : acceptanceGeometricDbullet n.1 / acceptanceGeometricDcirc n.1 *
      (2 * (acceptanceGeometricDcirc n.1)⁻¹) =
        acceptanceGeometricDbullet n.1 / (acceptanceGeometricK n.1 : ℝ) := by
    calc
      _ = acceptanceGeometricDbullet n.1 * (2 / acceptanceGeometricDcirc n.1 ^ 2) := by
        field_simp
      _ = _ := by rw [hsq]; field_simp
  simp only [Pi.div_apply, Function.comp_apply, he, div_div_div_cancel_right₀ hK, Nat.sub_sub]

private noncomputable def geometricHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def geometricRow : PMF ℕ := (geometricMeasure geometricHalf).toPMF

private theorem geometricRow_apply (k : ℕ) :
    geometricRow k = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  have h : geometricHalf ≠ 0 := by
    intro he
    have hh := congrArg Subtype.val he
    norm_num [geometricHalf] at hh
  rw [geometricRow, Measure.toPMF_apply, geometricMeasure_singleton h, pow_succ]
  norm_num [geometricHalf]

private theorem geometricRow_real (k : ℕ) :
    (geometricRow k).toReal = (1 / 2 : ℝ) ^ k * (1 / 2) := by
  rw [geometricRow_apply, ENNReal.toReal_ofReal (by positivity), pow_succ]

private theorem geometricRow_ne_zero (k : ℕ) : geometricRow k ≠ 0 := by
  rw [geometricRow_apply]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private theorem geometricRow_weights (j : ℕ) (c : VertexType) :
    acceptanceGeometricWeights j c = stepWeights geometricRow := by
  funext k
  change ((1 / 2 : ℝ≥0) ^ (k + 1) : ℝ≥0) = (geometricRow k).toNNReal
  apply NNReal.coe_injective
  change (((1 / 2 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) = (geometricRow k).toReal
  rw [geometricRow_real, NNReal.coe_pow, pow_succ]
  norm_num

private theorem geometricRow_mean : stepMean geometricRow = 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
  norm_num at h
  have h' : HasSum (fun k : ℕ => (k : ℝ) * (geometricRow k).toReal) 1 := by
    convert h using 1
    funext k
    rw [geometricRow_real]
    ring
  exact h'.tsum_eq

private theorem geometricRow_variance : stepVariance geometricRow = Real.sqrt 2 ^ 2 := by
  have h := (hasSum_sq_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
  norm_num at h
  have h' : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * (geometricRow k).toReal) 3 := by
    convert h using 1
    funext k
    rw [geometricRow_real]
    ring
  rw [stepVariance, geometricRow_mean, show stepSecondMoment geometricRow = 3 from h'.tsum_eq,
    Real.sq_sqrt (by norm_num)]
  norm_num

private theorem geometricRow_exp :
    ∃ a : ℝ, HasExponentialMomentNeighborhood geometricRow a := by
  refine ⟨Real.log 2 / 2, ⟨by positivity, ?_⟩⟩
  intro θ hθ
  have hθ' : θ < Real.log 2 := by linarith [hθ.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hexp : Real.exp θ < 2 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hθ'
  have hs := (summable_geometric_of_lt_one (r := Real.exp θ * (1 / 2))
    (by positivity) (by linarith)).mul_right (1 / 2)
  convert hs using 1
  funext k
  rw [geometricRow_real, mul_comm θ, Real.exp_nat_mul, mul_pow, mul_assoc]

private theorem geometricRow_zero_sum (n : ℕ) :
    Summable (fun k : ℕ => Real.exp ((fun _ : ℕ => (0 : ℝ)) n * (k : ℝ)) *
      (geometricRow k).toReal) := by
  obtain ⟨a, ha, hs⟩ := geometricRow_exp
  exact hs 0 ⟨by linarith, ha.le⟩

private theorem geometricRow_normalizer (j m : ℕ) (hj : 0 < j) :
    0 < BGW.Probability.WeightedBridge.normalizer (stepWeights geometricRow) j m := by
  classical
  let i₀ : Fin j := ⟨0, hj⟩
  let b : BGW.Probability.WeightedBridge.Bridge j m :=
    ⟨fun i => if i = i₀ then m else 0, by simp⟩
  apply bot_lt_iff_ne_bot.mpr
  change _ ≠ 0
  intro he
  have hz := (BGW.Probability.WeightedBridge.normalizer_eq_zero_iff _ _ _).mp he b
  have hp : 0 < BGW.Probability.WeightedBridge.weight (stepWeights geometricRow) b := by
    unfold BGW.Probability.WeightedBridge.weight
    exact Finset.prod_pos fun i _ =>
      ENNReal.toNNReal_pos (geometricRow_ne_zero _) (PMF.apply_ne_top _ _)
  exact hp.ne' hz

private def geometricEndpoint (l e n : ℕ) : ℕ := if n = 0 then 0 else n + e - l

private theorem geometricEndpoint_pos (l e n : ℕ) :
    0 < BGW.Probability.WeightedBridge.normalizer (stepWeights geometricRow) n
      (geometricEndpoint l e n) := by
  cases n with
  | zero => simp [geometricEndpoint]
  | succ n => exact geometricRow_normalizer _ _ n.succ_pos

private theorem geometricScalar_atTop (l e : ℕ) :
    Tendsto (fun n => movingBridgeLaw geometricRow (geometricEndpoint l e)
      acceptanceGeometricScale n (geometricEndpoint_pos l e n)) atTop (𝓝 (bridgeD 1)) := by
  have hbulk : bulkNorm (Real.sqrt 2) = acceptanceGeometricScale := by
    funext n
    simp [bulkNorm, acceptanceGeometricScale, Real.sq_sqrt, mul_comm]
  rw [← hbulk]
  apply bulkMovingBridge_tendsto geometricRow (fun _ => 0) _ (geometricRow_ne_zero 0)
    (geometricRow_ne_zero 1) geometricRow_exp tendsto_const_nhds geometricRow_zero_sum
    (lambda := 0) (by positivity) geometricRow_variance ?_ (geometricEndpoint_pos l e)
  have ht := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul ((e : ℝ) - l)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (max 1 l)] with n hn
  have hn₁ := (le_max_left 1 l).trans hn
  have hnl := (le_max_right 1 l).trans hn
  rw [movingStepLaw, tiltedStepLaw_zero geometricRow (geometricRow_zero_sum n),
    geometricRow_mean]
  unfold geometricEndpoint
  rw [ite_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_add, mul_one, div_eq_mul_inv]
  simp only [Function.comp_apply]
  ring

private theorem affineCount_ratio (k₀ : ℕ) :
    Tendsto (fun k : ℕ => ((k + k₀ : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have ht := (h.const_mul ((k₀ : ℝ) - 1)).const_add (1 : ℝ)
  rw [mul_zero, add_zero] at ht
  apply ht.congr
  intro k
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  push_cast at *
  field_simp
  ring

private theorem geometricScalar_shift (l e d : ℕ) (hl : 0 < l) (hd : 0 < d) :
    Tendsto (fun k : ℕ => movingBridgeLaw geometricRow (fun _ => k + e)
      (fun _ => acceptanceGeometricScale (k + d)) (k + l)
      (geometricRow_normalizer _ _ (by omega))) atTop (𝓝 (bridgeD 1)) := by
  have ht := (geometricScalar_atTop l e).comp (tendsto_add_atTop_nat l)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((affineCount_ratio l).div (affineCount_ratio d) one_ne_zero)
  simp only [div_one, Real.sqrt_one] at hs
  have hs' : Tendsto (fun k : ℕ =>
      acceptanceGeometricScale (k + l) / acceptanceGeometricScale (k + d)) atTop (𝓝 1) := by
    apply hs.congr
    intro k
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkd : 0 < ((k + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + d by omega)
    simp only [Function.comp_apply, Pi.div_apply, div_div_div_cancel_right₀ hk,
      acceptanceGeometricScale]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  apply (tendsto_map_mulPath ht hs').congr
  intro k
  have hk : 0 < (k + l : ℕ) := by omega
  have hm : geometricEndpoint l e (k + l) = k + e := by
    unfold geometricEndpoint
    rw [ite_eq_right hk.ne']
    omega
  have hB : acceptanceGeometricScale (k + l) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  refine (movingBridgeLaw_map_mulPath geometricRow (geometricEndpoint l e)
    acceptanceGeometricScale (fun _ => acceptanceGeometricScale (k + d))
    (geometricEndpoint_pos l e (k + l)) hB).trans ?_
  calc
    _ = movingBridgeLaw geometricRow (fun _ => geometricEndpoint l e (k + l))
          (fun _ => acceptanceGeometricScale (k + d)) (k + l)
          (geometricEndpoint_pos l e (k + l)) := by
        unfold movingBridgeLaw
        rfl
    _ = _ := by simp only [hm]

private theorem bind_prod_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y] (p : PMF X) (r : PMF Y) :
    (p.bind fun x => r.map (Prod.mk x)).toMeasure = p.toMeasure.prod r.toMeasure := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [PMF.toMeasure_bind_apply _ _ _ (hs.prod ht), PMF.toMeasure_apply_eq_tsum p s,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (hs.prod ht)]
  by_cases hx : x ∈ s
  · rw [show Prod.mk x ⁻¹' (s ×ˢ t) = t by ext y; simp [hx], Set.indicator_of_mem hx]
  · rw [show Prod.mk x ⁻¹' (s ×ˢ t) = ∅ by ext y; simp [hx], Set.indicator_of_notMem hx]
    simp

private theorem geometricBridge_of_scalars
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ) (Db Dc : ℕ → ℝ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hp : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hw : ∀ n c, w n c = stepWeights geometricRow)
    (hDb : ∀ n, 0 < Db n) (hDc : Tendsto Dc atTop atTop)
    (hDbA : Tendsto (fun n => Db n / (A n : ℝ)) atTop (𝓝 0))
    (hH : Tendsto (fun n => movingBridgeLaw geometricRow (fun _ => A n) (fun _ => Db n)
      (N n) (geometricRow_normalizer _ _ (hN n))) atTop (𝓝 (bridgeD 1)))
    (hW : Tendsto (fun n => movingBridgeLaw geometricRow (fun _ => N n - 1) (fun _ => Dc n)
      (A n) (geometricRow_normalizer _ _ (hA n))) atTop (𝓝 (bridgeD 1))) :
    Tendsto (fun n => jointBridgeLaw w N A Db Dc n (hN n) (hp n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  let B n := Bridge (N n) (A n)
  let W n := Bridge (A n) (N n - 1)
  let R n := B n × W n
  let C := Σ n, R n
  let _ (n : ℕ) : MeasurableSpace (B n) := ⊤
  let _ (n : ℕ) : MeasurableSpace (W n) := ⊤
  let _ : MeasurableSpace C := ⊤
  let p n : PMF (B n) :=
    BGW.Probability.WeightedBridge.law (stepWeights geometricRow) _ _
      (geometricRow_normalizer _ _ (hN n))
  let q n : PMF (W n) :=
    BGW.Probability.WeightedBridge.law (stepWeights geometricRow) _ _
      (geometricRow_normalizer _ _ (hA n))
  let L n : PMF (R n) := (p n).bind (fun b => (q n).map (Prod.mk b))
  let O n : ProbabilityMeasure C := ⟨((L n).map (Sigma.mk n)).toMeasure, inferInstance⟩
  let H n (b : B n) := movingWalkPath (A n) (Db n) (N n) (extendIncrements b.val)
  let G n (c : W n) := movingWalkPath (N n - 1) (Dc n) (A n) (extendIncrements c.val)
  let grouped n (z : R n) :=
    groupedPairIncrements (extendIncrements z.1.val, extendIncrements z.2.val)
  let J n := jointCenteredPath (N n) (A n) (Db n) (Dc n)
  let dec n (x : C) : Option (R n) := if h : x.1 = n then some (h ▸ x.2) else none
  let U n (x : C) : D 1 ℝ × D 1 ℝ :=
    (dec n x).elim (zeroPath, zeroPath) fun z => (H n z.1, G n z.2)
  let V n (x : C) : D 1 (ℝ × ℝ) :=
    (dec n x).elim (pairedPath zeroPath zeroPath) (J n ∘ grouped n)
  let F (x : D 1 ℝ × D 1 ℝ) := pairedPath x.1 x.2
  have hm (n : ℕ) (z : R n) : dec n (Sigma.mk n z) = some z := by simp [dec]
  have hUrow (n : ℕ) : (O n).map (U n) =
      (movingBridgeLaw geometricRow (fun _ => A n) (fun _ => Db n) (N n)
        (geometricRow_normalizer _ _ (hN n))).prod
      (movingBridgeLaw geometricRow (fun _ => N n - 1) (fun _ => Dc n) (A n)
        (geometricRow_normalizer _ _ (hA n))) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map (U n) ((L n).map (Sigma.mk n)).toMeasure =
      ((p n).toMeasure.map (H n)).prod ((q n).toMeasure.map (G n))
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_map Measurable.of_discrete (measurable_of_countable _)]
    change Measure.map (U n ∘ Sigma.mk n) ((p n).bind fun b => (q n).map (Prod.mk b)).toMeasure =
      _
    rw [bind_prod_measure, Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext z
    cases z
    simp [U, hm, Prod.map]
  have hVrow (n : ℕ) :
      (O n).map (V n) = jointBridgeLaw w N A Db Dc n (hN n) (hp n) := by
    let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
    have hL : (L n).map (grouped n) =
        (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) (hp n)).map
          extendTwoCoordinateIncrements := by
      rw [twoCoordinateLaw_map_extend_eq_grouped_scalar_bridges (w n) (N n) (A n) (N n - 1)
        (hp n) ((hw n .even).symm ▸ geometricRow_normalizer _ _ (hN n))
        ((hw n .odd).symm ▸ geometricRow_normalizer _ _ (hA n))]
      simp only [L, PMF.map_bind, PMF.map_comp, p, q, grouped]
      congr 1
      · exact scalar_bridge_law_congr (hw n .even).symm _ _
      · funext b
        exact congrArg (PMF.map _) (scalar_bridge_law_congr (hw n .odd).symm _ _)
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, jointBridgeLaw_eq_map]
    change Measure.map (V n) ((L n).map (Sigma.mk n)).toMeasure =
      Measure.map (J n ∘ extendTwoCoordinateIncrements)
        (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) (hp n)).toMeasure
    have hJ := measurable_jointCenteredPath (N n) (A n) (Db n) (Dc n)
    have hmap := congrArg (fun P : PMF (ℕ → ℕ × ℕ) => P.toMeasure) hL
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable (grouped n)),
      ← PMF.toMeasure_map _ _ (Measurable.of_discrete (f := extendTwoCoordinateIncrements))]
      at hmap
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable (Sigma.mk n)),
      Measure.map_map Measurable.of_discrete (measurable_of_countable _),
      ← Measure.map_map hJ (Measurable.of_discrete (f := extendTwoCoordinateIncrements)),
      ← hmap,
      Measure.map_map hJ (measurable_of_countable _)]
    congr 1
    funext z
    simp [V, hm, J]
  have hU : Tendsto (fun n => (O n).map (U n)) atTop (𝓝 ((bridgeD 1).prod (bridgeD 1))) :=
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hH.prodMk_nhds hW)).congr
      (fun n => (hUrow n).symm)
  rw [show (fun n => jointBridgeLaw w N A Db Dc n (hN n) (hp n)) =
    (fun n => (O n).map (V n)) from funext fun n => (hVrow n).symm]
  apply tendsto_from_countable_observations O measurable_pairedPath hU
    (good := fun p => Continuous p.1 ∧ Continuous p.2)
  · rw [ProbabilityMeasure.toMeasure_prod]
    have h₁ := (measurePreserving_fst (μ := (bridgeD 1 : Measure (D 1 ℝ)))
      (ν := (bridgeD 1 : Measure (D 1 ℝ)))).quasiMeasurePreserving.ae
        (ae_mem_range_ofContinuous_bridgeD 1)
    have h₂ := (measurePreserving_snd (μ := (bridgeD 1 : Measure (D 1 ℝ)))
      (ν := (bridgeD 1 : Measure (D 1 ℝ)))).quasiMeasurePreserving.ae
        (ae_mem_range_ofContinuous_bridgeD 1)
    filter_upwards [h₁, h₂] with z ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨hf ▸ f.continuous, hg ▸ g.continuous⟩
  · intro z v hv hz
    let f n := (U n (z n)).1
    let g n := (U n (z n)).2
    have hf : Tendsto f atTop (𝓝 v.1) := continuous_fst.continuousAt.tendsto.comp hz
    have hg : Tendsto g atTop (𝓝 v.2) := continuous_snd.continuousAt.tendsto.comp hz
    have hfv := tendsto_iSup_dist_of_tendsto_ofContinuous (f := ⟨v.1, hv.1⟩) hf
    have hgv := tendsto_iSup_dist_of_tendsto_ofContinuous (f := ⟨v.2, hv.2⟩) hg
    have hDf : Tendsto (fun n => |Db n / (A n : ℝ)| * dist (f n) zeroPath) atTop (𝓝 0) := by
      simpa using hDbA.abs.mul ((continuous_id.dist continuous_const).continuousAt.tendsto.comp hf)
    have hDi := tendsto_inv_atTop_zero.comp hDc
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hε₄ : 0 < ε / 4 := by positivity
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hv.2) (ε / 4) hε₄
    filter_upwards [hDc.eventually_ge_atTop 1, hDf.eventually (Iio_mem_nhds hδ),
      hDi.eventually (Iio_mem_nhds hε₄), hfv.eventually (Iio_mem_nhds hε₄),
      hgv.eventually (Iio_mem_nhds hε₄)] with n hdc hd hdi hfa hga
    have hfb (t : unitInterval) : dist (f n t) (v.1 t) < ε / 4 :=
      (le_ciSup (bddAbove_range_dist (f n) v.1 (OrderIso.refl _)) t).trans_lt hfa
    have hgb (t : unitInterval) : dist (g n t) (v.2 t) < ε / 4 :=
      (le_ciSup (bddAbove_range_dist (g n) v.2 (OrderIso.refl _)) t).trans_lt hga
    refine (dist_le_iSup_dist _ _).trans_lt (lt_of_le_of_lt (b := 3 * (ε / 4)) ?_ (by linarith))
    apply ciSup_le
    intro t
    change dist (V n (z n) t) (pairedPath v.1 v.2 t) ≤ _
    cases he : dec n (z n) with
    | none =>
      have hfa' := hfb t
      have hga' := hgb t
      simp only [f, g, U, he, Option.elim_none] at hfa' hga'
      simp only [V, he, Option.elim_none, pairedPath_apply, Prod.dist_eq]
      exact max_le (by linarith) (by linarith)
    | some r =>
      obtain ⟨s, htime, heval⟩ := grouped_terminal_eval (hN n) (hA n) (hDb n).ne'
        r.1 r.2 t (Dc := Dc n)
      change (s : ℝ) - (t : ℝ) = Db n / A n * H n r.1 t at htime
      have hf' (u : unitInterval) : f n u = H n r.1 u := by simp [f, U, he]
      have hg' (u : unitInterval) : g n u = G n r.2 u := by simp [g, U, he]
      have hclose : dist s t < δ := by
        have ha : |f n t| ≤ dist (f n) zeroPath := by
          rw [dist_zeroPath]
          exact le_ciSup
            ((isBounded_range (D.postcomp ⟨abs, continuous_abs⟩ (f n))).bddAbove) t
        rw [Subtype.dist_eq, Real.dist_eq, htime, ← hf', abs_mul]
        exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_lt hd
      let m := ⌊(N n : ℝ) * (t : ℝ)⌋₊
      have hgap₀ : 0 ≤ (N n : ℝ) * (t : ℝ) - m :=
        sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1))
      have hgap₁ : (N n : ℝ) * (t : ℝ) - m < 1 := by
        have hh := Nat.lt_floor_add_one ((N n : ℝ) * (t : ℝ))
        change (N n : ℝ) * (t : ℝ) < (m : ℝ) + 1 at hh
        linarith
      have herr : |((N n : ℝ) * (t : ℝ) - m - (s : ℝ)) / Dc n| < ε / 4 := by
        rw [abs_div, abs_of_nonneg (zero_le_one.trans hdc), div_eq_mul_inv]
        have hb : |(N n : ℝ) * (t : ℝ) - m - (s : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (zero_le_one.trans hdc)) hb).trans_lt hdi
      simp only [V, he, Option.elim_some, Function.comp_apply, pairedPath_apply, Prod.dist_eq]
      change max (dist (H n r.1 t) (v.1 t))
        (dist (residualCenteredPath (N n) (A n) (Db n) (Dc n) (grouped n r) t) (v.2 t)) ≤ _
      rw [← hf', heval, ← hg']
      apply max_le (by linarith [hfb t])
      calc
        _ ≤ dist (g n s + (((N n : ℝ) * (t : ℝ) - m - (s : ℝ)) / Dc n)) (g n s) +
            dist (g n s) (v.2 s) + dist (v.2 s) (v.2 t) := dist_triangle4 _ _ _ _
        _ ≤ _ := by rw [Real.dist_eq, add_sub_cancel_left]; linarith [hgb s, huc hclose]

private theorem affineScale_atTop (d : ℕ) :
    Tendsto (fun k => acceptanceGeometricScale (k + d)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat d)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))

private theorem affineScale_div_count (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    Tendsto (fun k => acceptanceGeometricScale (k + d) / ((k + e : ℕ) : ℝ)) atTop (𝓝 0) := by
  have ht := ((tendsto_inv_atTop_zero.comp (affineScale_atTop d)).const_mul (2 : ℝ)).mul
    ((affineCount_ratio d).div (affineCount_ratio e) one_ne_zero)
  simp only [mul_zero, div_one, zero_mul] at ht
  apply ht.congr
  intro k
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_div_div_cancel_right₀ hk]
  have hpos : 0 < ((k + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + d by omega)
  have hepos : 0 < ((k + e : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + e by omega)
  have hD : 0 < acceptanceGeometricScale (k + d) := Real.sqrt_pos.2 (by positivity)
  have hs : acceptanceGeometricScale (k + d) ^ 2 = 2 * ((k + d : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  field_simp
  nlinarith

private theorem geometricAffine_pos (l e : ℕ) (hl : 0 < l) (he : 0 < e) (k : ℕ) :
    0 < countNormalizer (acceptanceGeometricWeights k) .even (k + l) (k + e) :=
  countNormalizer_pos_of_pos _ _ _ (by omega) (by omega) (fun _ _ => by
    unfold acceptanceGeometricWeights
    positivity)

private theorem geometricBridge_affine (l e b d : ℕ)
    (hl : 0 < l) (he : 0 < e) (hb : 0 < b) (hd : 0 < d) :
    Tendsto (fun k => jointBridgeLaw acceptanceGeometricWeights (fun k => k + l)
      (fun k => k + e) (fun k => acceptanceGeometricScale (k + b))
      (fun k => acceptanceGeometricScale (k + d)) k (by omega)
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (geometricAffine_pos l e hl he k)))
      atTop (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  apply geometricBridge_of_scalars _ _ _ _ _ (fun n => by omega)
    (fun n => by omega) _ geometricRow_weights (fun n => Real.sqrt_pos.2 (by positivity))
    (affineScale_atTop d) (affineScale_div_count b e hb he)
  · exact geometricScalar_shift l e b hl hb
  · apply (geometricScalar_shift e (l - 1) d he hd).congr
    intro k
    have h : k + (l - 1) = k + l - 1 := by omega
    rw [h]

private theorem jointBridgeLaw_fixed (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Db Dc : ℕ → ℝ) (n : ℕ)
    (hN : 0 < N n) (hp : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    jointBridgeLaw w N A Db Dc n hN hp =
      jointBridgeLaw (fun _ => w n) (fun _ => N n) (fun _ => A n)
        (fun _ => Db n) (fun _ => Dc n) 0 hN hp := by
  rfl

private theorem geometricBox_bridge (a U V : ℕ) (ha : a ≤ 1) (hU : U ≤ 1) (hV : V ≤ 1) :
    Tendsto (fun n : Set.Ici (3 : ℕ) => jointBridgeLaw acceptanceGeometricWeights
      (fun m => acceptanceGeometricN m - 1 - V) (fun m => acceptanceGeometricN m - a - U)
      acceptanceGeometricDbullet acceptanceGeometricDcirc n
      (count_pos_of_countNormalizer_pos _ (geometricBox_pos n a U V ha hU hV))
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
        (geometricBox_pos n a U V ha hU hV))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  have htail : Tendsto (fun n : Set.Ici (3 : ℕ) => n.1 - 3) atTop atTop :=
    (tendsto_sub_atTop_nat 3).comp (tendsto_comp_val_Ici_atTop.mpr tendsto_id)
  have h := (geometricBridge_affine (4 - V) (5 - a - U) 5 4
    (by omega) (by omega) (by decide) (by decide)).comp htail
  apply h.congr
  intro n
  have hn : 3 ≤ n.1 := n.2
  have hN : (n.1 - 3) + (4 - V) = acceptanceGeometricN n.1 - 1 - V := by
    unfold acceptanceGeometricN acceptanceGeometricK
    omega
  have hA : (n.1 - 3) + (5 - a - U) = acceptanceGeometricN n.1 - a - U := by
    unfold acceptanceGeometricN acceptanceGeometricK
    omega
  have hb : n.1 - 3 + 5 = acceptanceGeometricN n.1 := by
    unfold acceptanceGeometricN acceptanceGeometricK
    omega
  have hd : n.1 - 3 + 4 = acceptanceGeometricK n.1 := by
    unfold acceptanceGeometricK
    omega
  simp only [Function.comp_apply]
  rw [jointBridgeLaw_fixed _ _ _ _ _ (n.1 - 3) _ _,
    jointBridgeLaw_fixed _ _ _ _ _ n.1 _ _]
  simp only [hN, hA, hb, hd, acceptanceGeometricDbullet,
    acceptanceGeometricDcirc]
  rfl

example (a U V : ℕ) (ha : a ≤ 1) (hU : U ≤ 1) (hV : V ≤ 1) :
    (Tendsto (fun n : Set.Ici (3 : ℕ) => ordinaryResidualPathLaw
      (acceptanceGeometricWeights n.1) (acceptanceGeometricN n.1 - 1 - V)
      (acceptanceGeometricN n.1 - a - U) (geometricBox_pos n a U V ha hU hV)
      (acceptanceGeometricDcirc n.1)) atTop (𝓝 (ordinaryExcursionLimitLaw 1))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici (3 : ℕ) =>
      ENNReal.toReal (PMF.toOuterMeasure
        (countPMF (acceptanceGeometricWeights n.1) .even (acceptanceGeometricN n.1 - 1 - V)
          (acceptanceGeometricN n.1 - a - U) (geometricBox_pos n a U V ha hU hV))
        {s | ε ≤ whiteChildPrefixClockError s.1.tree
          (acceptanceGeometricN n.1 - a - U)})) atTop (𝓝 0) :=
  ordinaryExcursionClock_boundedCell_acceptance_geometric 1 3 geometricBox_pos
    geometricBox_bridge (fun a U V _ _ _ => geometricBox_alpha a U V)
    (fun a U _ _ _ _ => geometricBox_DbK a U) a U V ha hU hV

example : Tendsto (fun j => ordinaryTreeExcursionClockLaw (acceptanceGeometricWeights j)
    (acceptanceGeometricN j) (acceptanceGeometricN j)
    (geometricAffine_pos 2 2 (by decide) (by decide) j) (acceptanceGeometricDcirc j)) atTop
      (𝓝 ((paddedOrdinaryExcursionLimitLaw 1).prod (diracProba (0 : ℝ)))) := by
  apply tendsto_ordinaryTreeExcursionLaw acceptanceGeometricWeights
    acceptanceGeometricN acceptanceGeometricN acceptanceGeometricK
    acceptanceGeometricDbullet acceptanceGeometricDcirc 1
    (geometricAffine_pos 2 2 (by decide) (by decide)) (Eventually.of_forall (fun _ => rfl))
    (tendsto_add_atTop_nat 1) (Eventually.of_forall acceptanceGeometricDbullet_pos)
    (affineScale_div_count 2 1 (by decide) (by decide))
    (Eventually.of_forall acceptanceGeometricDcirc_pos)
    (geometricBridge_affine 2 2 2 1 (by decide) (by decide) (by decide) (by decide))
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (affineCount_ratio 2)
  rw [Real.sqrt_one] at h
  apply h.congr
  intro j
  have hN : (acceptanceGeometricN j : ℝ) ≠ 0 := by
    change ((j + 2 : ℕ) : ℝ) ≠ 0
    positivity
  have hK : (acceptanceGeometricK j : ℝ) ≠ 0 := by
    change ((j + 1 : ℕ) : ℝ) ≠ 0
    positivity
  change √((acceptanceGeometricN j : ℝ) / (acceptanceGeometricK j : ℝ)) =
    (acceptanceGeometricN j : ℝ) * acceptanceGeometricDbullet j /
      ((acceptanceGeometricN j : ℝ) * acceptanceGeometricDcirc j)
  rw [mul_div_mul_left _ _ hN]
  unfold acceptanceGeometricDbullet acceptanceGeometricDcirc acceptanceGeometricScale
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

example (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ) (Dcirc : ℕ → ℝ)
    (hc : ∀ n, 0 < countNormalizer (w n) .even (N n) (A n))
    (hs : ∀ n, 0 < rootCountNormalizer
      (Function.update (w n) .even (degreeShift (w n .even))) (w n) .even (N n) (A n))
    (L : ProbabilityMeasure (D 2 ℝ))
    (hP : Tendsto (fun n => (ordinaryResidualPathLaw (w n) (N n) (A n) (hc n)
      (Dcirc n)).map zeroPad) atTop (𝓝 L))
    (hPQ : Tendsto (fun n => tvDist
      ((ordinaryResidualPathLaw (w n) (N n) (A n) (hc n) (Dcirc n)).map zeroPad).toMeasure
      ((shiftedResidualPathLaw (w n) (N n) (A n) (hs n) (Dcirc n)).map zeroPad).toMeasure)
      atTop (𝓝 0)) :
    Tendsto (fun n => (shiftedResidualPathLaw (w n) (N n) (A n) (hs n)
      (Dcirc n)).map zeroPad) atTop (𝓝 L) :=
  tendsto_shiftedRootExcursionLaw_of_tv _ _ L hP hPQ

example (j : ℕ) : acceptanceGeometricSize j =
    acceptanceGeometricN j + acceptanceGeometricK j := by
  unfold acceptanceGeometricSize acceptanceGeometricN
  omega

example (j : ℕ) : Real.sqrt (1 + (1 : ℝ) ^ 2) * acceptanceGeometricDcirc j =
    Real.sqrt 2 * acceptanceGeometricDcirc j := by norm_num

end BGW.Multitype.TwoType
