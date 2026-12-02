/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitMarkedLaw
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitStoppedData
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitDataOKAux
import Mathlib.Probability.Kernel.CondDistrib

/-! # Disintegration after restriction to an observation event -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk

private theorem ae_markedPosition_ne_start {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      ∀ n : ℕ, criticalMarkedPosition x m (n + 1) ≠ x := by
  let μ := criticalPositiveMarkedFieldLaw x
  let inc := criticalMarkedIncrements x
  let Q := μ.map inc
  have hinc : Measurable inc := Measurable.of_eval fun n =>
    (measurable_markedPosition x (n + 1)).sub (measurable_markedPosition x n)
  have htransition := criticalPositiveMarkedFieldLaw_walkTransition hx
  rw [ae_all_iff]
  intro n
  suffices ∀ᵐ ξ ∂Q, walkPositions x ξ (n + 1) ≠ x by
    filter_upwards [ae_of_ae_map hinc.aemeasurable this] with m hm
    rw [← CriticalBinaryInverseSpineRealization.criticalMarkedPath_apply,
      ← congrFun (walkPositions_criticalMarkedIncrements x m) (n + 1)]
    exact hm
  let V := Fin (n + 1) → ℝ
  let path : (ℕ → ℝ) → V := fun ξ i => walkPositions x ξ i.val
  let A : Set (V × ℝ) := Prod.snd ⁻¹' {x}
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton _)
  let κ : Kernel V ℝ := ⟨fun v => criticalPositiveWalkKernel (v (Fin.last n)),
    measurable_criticalPositiveWalkKernel.comp (measurable_pi_apply _)⟩
  let _ : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun v => by
    change criticalPositiveWalkKernel (v (Fin.last n)) Set.univ ≤ 1
    by_cases hv : 0 ≤ v (Fin.last n)
    · let _ := criticalPositiveWalkKernel_probability hv
      rw [measure_univ]
    · simp [criticalPositiveWalkKernel, hv]⟩⟩
  let G : V × ℝ → V × ℝ := fun p => (p.1, p.1 (Fin.last n) + p.2)
  have hG : Measurable G :=
    measurable_fst.prodMk (((measurable_pi_apply _).comp measurable_fst).add measurable_snd)
  have hmap : Measurable (fun v : V => (κ v).map (fun z => G (v, z))) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have happly (v : V) :
        (κ v).map (fun z => G (v, z)) B = κ v (Prod.mk v ⁻¹' (G ⁻¹' B)) :=
      Measure.map_apply (hG.comp measurable_prodMk_left) hB
    simp_rw [happly]
    exact Kernel.measurable_kernel_prodMk_left (hG hB)
  have hnull (y z : ℝ) : criticalPositiveWalkKernel y {z} = 0 := by
    have hstep : criticalBinaryStepLaw {z} = 0 := by
      rw [binary_density]
      exact withDensity_absolutelyContinuous _ _ (measure_singleton z)
    unfold criticalPositiveWalkKernel
    split_ifs
    · exact withDensity_absolutelyContinuous _ _ hstep
    · simp
  have hjoint := htransition.2.2 n
  change Q.map (fun ξ => (path ξ, walkPositions x ξ (n + 1))) =
    (Q.map path).bind (fun v => (κ v).map (fun z => G (v, z))) at hjoint
  rw [ae_iff]
  simp only [not_not]
  have hm : Measurable (fun ξ => (path ξ, walkPositions x ξ (n + 1))) :=
    (show Measurable path from Measurable.of_eval
      fun i : Fin (n + 1) => measurable_walkPositions x i.val).prodMk
      (measurable_walkPositions x (n + 1))
  change Q ((fun ξ => (path ξ, walkPositions x ξ (n + 1))) ⁻¹' A) = 0
  rw [← Measure.map_apply hm hA, hjoint, Measure.bind_apply hA hmap.aemeasurable]
  calc
    _ = ∫⁻ _ : V, (0 : ℝ≥0∞) ∂Q.map path := by
      apply lintegral_congr
      intro v
      have hmeas : Measurable (fun z => G (v, z)) := hG.comp measurable_prodMk_left
      rw [Measure.map_apply hmeas hA]
      have hset : (fun z => G (v, z)) ⁻¹' A = {x - v (Fin.last n)} := by
        ext z
        change (v (Fin.last n) + z = x) ↔ z = x - v (Fin.last n)
        constructor <;> intro h <;> linarith
      rw [hset]
      exact hnull _ _
    _ = 0 := lintegral_zero

private def retainedHistoryObservation (L x : ℝ) (K : ℕ) (hK : K ≠ 0) :
    Set (ℝ × (Fin K → ℝ)) :=
  let i : Fin K := ⟨K - 1, by omega⟩
  {z | 0 < z.1 ∧ 0 < z.2 i ∧ z.2 i ≠ L + z.1 - x}

private theorem measurableSet_retainedHistoryObservation (L x : ℝ) (K : ℕ) (hK : K ≠ 0) :
    MeasurableSet (retainedHistoryObservation L x K hK) := by
  let i : Fin K := ⟨K - 1, by omega⟩
  have hi : Measurable (fun z : ℝ × (Fin K → ℝ) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const hi).inter
      (measurableSet_eq_fun hi ((measurable_const.add measurable_fst).sub_const x)).compl)

private theorem historyEvent_ae_eq_observation_preimage {x : ℝ} (hx : 0 ≤ x)
    (L : ℝ) (K : ℕ) (hK : K ≠ 0) :
    markedStrictAboveHistoryEvent L x K =ᵐ[criticalPositiveMarkedFieldLaw x]
      markedStrictAboveReverseExit L x K ⁻¹' retainedHistoryObservation L x K hK := by
  let B := max L x + 1
  have hxB : x < B := (le_max_right L x).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hLB : L ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [ae_criticalPositiveMarkedFieldLaw_crossing hx hxB,
    ae_markedPosition_ne_start hx] with m hm hne
  have hcross : ∃ n, L < criticalMarkedPosition x m n :=
    ⟨hm.choose, hLB.trans_lt hm.choose_spec⟩
  let τ := criticalUpperSpineTime L x m
  have hhit : firstStrictAbove L (criticalMarkedPath x m) = (τ : ℕ∞) :=
    firstStrictAbove_eq_upperSpineTime_of_cross m hcross
  have htop : (τ : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
  have hexit : L < criticalMarkedPosition x m τ := Nat.sInf_mem (Set.nonempty_def.mpr hcross)
  have hbefore {k : ℕ} (hk : k < τ) : criticalMarkedPosition x m k ≤ L :=
    not_lt.mp (Nat.notMem_of_lt_sInf (s := {n : ℕ | L < criticalMarkedPosition x m n}) hk)
  let i : Fin K := ⟨K - 1, by omega⟩
  have hi : i.val + 1 = K := by dsimp [i]; omega
  let o := criticalMarkedPosition x m τ - L
  have ho : 0 < o := sub_pos.mpr hexit
  have hfst : (markedStrictAboveReverseExit L x K m).1 = o := by
    rw [markedStrictAboveReverseExit_def]
    simp [pathStrictAboveOvershoot_def, hhit, htop, o, CriticalBinaryInverseSpineRealization.criticalMarkedPath_apply]
  have hsnd : (markedStrictAboveReverseExit L x K m).2 i =
      if K ≤ τ then criticalMarkedPosition x m τ - criticalMarkedPosition x m (τ - K)
      else 0 := by
    rw [markedStrictAboveReverseExit_def]
    simp only [pathReversedStrictAboveIncrements_def, hhit, htop, ENat.toNat_natCast,
      hi, ↓reduceIte, CriticalBinaryInverseSpineRealization.criticalMarkedPath_apply]
  apply propext
  show m ∈ markedStrictAboveHistoryEvent L x K ↔
    m ∈ markedStrictAboveReverseExit L x K ⁻¹' retainedHistoryObservation L x K hK
  rw [mem_markedStrictAboveHistoryEvent, Set.mem_preimage]
  change ((K : ℕ∞) < firstStrictAbove L (criticalMarkedPath x m)) ↔
    0 < (markedStrictAboveReverseExit L x K m).1 ∧
    0 < (markedStrictAboveReverseExit L x K m).2 i ∧
    (markedStrictAboveReverseExit L x K m).2 i ≠
      L + (markedStrictAboveReverseExit L x K m).1 - x
  rw [hhit, ENat.natCast_lt_natCast, hfst, hsnd]
  by_cases hle : K ≤ τ
  · rw [ite_eq_left hle]
    constructor
    · intro hlt
      have hidx : τ - K - 1 + 1 = τ - K := by omega
      have hne' : criticalMarkedPosition x m (τ - K) ≠ x := hidx ▸ hne (τ - K - 1)
      refine ⟨ho, sub_pos.mpr ((hbefore (by omega)).trans_lt hexit), ?_⟩
      intro h
      apply hne'
      dsimp only [o] at h
      linarith
    · intro hz
      by_contra! hle'
      have hzero : τ - K = 0 := by omega
      apply hz.2.2
      rw [hzero]
      change criticalMarkedPosition x m τ - position x m.1 [] = _
      rw [position_nil]
      dsimp only [o]
      ring
  · have hnot : ¬K < τ := fun h => hle h.le
    simp [hle, hnot]

end BGW.BranchingRandomWalk
