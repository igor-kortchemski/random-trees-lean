/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Kernel.Composition.WithDensity
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveKernel
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs

/-!
# Finite-prefix density of the positive marked-litter trajectory

The density of a finite prefix telescopes to the terminal renewal ratio on paths that
remain nonnegative.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability

private local instance binarySpinalPrefixBaseRowProbability : IsProbabilityMeasure binarySpinalMarkedStepLaw :=
  binarySpinalMarkedStepLaw_probability

private local instance binarySpinalPrefixHistoryMarkov (x : ℝ) (n : ℕ) :
    IsMarkovKernel (binarySpinalPositiveHistoryKernel x n) :=
  binarySpinalPositiveHistoryIsMarkov x n

private theorem binarySpinal_map_withDensity_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (P.withDensity (w ∘ f)).map f = (P.map f).withDensity w := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hf hB, withDensity_apply _ (hf hB),
    withDensity_apply _ hB, Measure.restrict_map hf hB]
  exact (lintegral_map hw hf).symm

private theorem binarySpinal_walkPositions_congr {ξ η : ℕ → ℝ} (x : ℝ) (n : ℕ)
    (h : ∀ i < n, ξ i = η i) : walkPositions x ξ n = walkPositions x η n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkPositions_succ, walkPositions_succ, ih (fun i hi => h i (hi.trans n.lt_succ_self)),
      h n n.lt_succ_self]

private abbrev BinarySpinalHistory (n : ℕ) := Finset.Iic n → BinarySpinalMarkedStep

private def binarySpinalHistoryIncrements (n : ℕ) (h : BinarySpinalHistory n) (k : ℕ) : ℝ :=
  if hk : k ∈ Finset.Iic n then binarySpinalMarkedIncrement (h ⟨k, hk⟩) else 0

private theorem measurable_binarySpinalHistoryIncrements (n : ℕ) :
    Measurable (binarySpinalHistoryIncrements n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [binarySpinalHistoryIncrements, dite_eq_left hk]
    exact measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n))
  · simp only [binarySpinalHistoryIncrements, dite_eq_right hk]
    exact measurable_const

private theorem binarySpinalHistory_walkPositions (x : ℝ) (n k : ℕ) (hk : k ≤ n + 1)
    (ξ : ℕ → BinarySpinalMarkedStep) :
    walkPositions x (binarySpinalHistoryIncrements n (frestrictLe n ξ)) k =
      walkPositions x (fun j => binarySpinalMarkedIncrement (ξ j)) k := by
  apply binarySpinal_walkPositions_congr
  intro i hi
  have hm : i ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
  simp only [binarySpinalHistoryIncrements, dite_eq_left hm, frestrictLe_apply]

private def binarySpinalHistoryWeight (x : ℝ) (n : ℕ) (h : BinarySpinalHistory n) : ℝ≥0∞ :=
  binarySpinalPositivePrefixWeight x (n + 1) (binarySpinalHistoryIncrements n h)

private theorem measurable_binarySpinalHistoryWeight (x : ℝ) (n : ℕ) :
    Measurable (binarySpinalHistoryWeight x n) := by
  unfold binarySpinalHistoryWeight binarySpinalPositivePrefixWeight
  have hpos (k : ℕ) : Measurable (fun h : BinarySpinalHistory n =>
      walkPositions x (binarySpinalHistoryIncrements n h) k) :=
    (measurable_walkPositions x k).comp (measurable_binarySpinalHistoryIncrements n)
  have hs : MeasurableSet {h : BinarySpinalHistory n |
      ∀ k ≤ n + 1, 0 ≤ walkPositions x (binarySpinalHistoryIncrements n h) k} := by
    rw [show {h : BinarySpinalHistory n |
        ∀ k ≤ n + 1, 0 ≤ walkPositions x (binarySpinalHistoryIncrements n h) k} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1),
        {h : BinarySpinalHistory n | 0 ≤ walkPositions x (binarySpinalHistoryIncrements n h) k} by
      ext h; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hpos k)
  exact Measurable.ite hs (ENNReal.measurable_ofReal.comp
    ((binarySpinal_measurable_walkWeight.comp (hpos (n + 1))).div measurable_const))
    measurable_const

private theorem binarySpinalHistoryWeight_prefix (x : ℝ) (n : ℕ) (ξ : ℕ → BinarySpinalMarkedStep) :
    binarySpinalHistoryWeight x n (frestrictLe n ξ) =
      binarySpinalPositivePrefixWeight x (n + 1) (fun j => binarySpinalMarkedIncrement (ξ j)) := by
  unfold binarySpinalHistoryWeight binarySpinalPositivePrefixWeight
  have h (k : ℕ) (hk : k ≤ n + 1) := binarySpinalHistory_walkPositions x n k hk ξ
  have he : (∀ k ≤ n + 1, 0 ≤ walkPositions x
      (binarySpinalHistoryIncrements n (frestrictLe n ξ)) k) ↔
        ∀ k ≤ n + 1, 0 ≤ walkPositions x (fun j => binarySpinalMarkedIncrement (ξ j)) k := by
    constructor <;> intro hs k hk
    · simpa only [h k hk] using hs k hk
    · rw [h k hk]
      exact hs k hk
  rw [h (n + 1) le_rfl]
  exact if_congr he rfl rfl

private theorem binarySpinalMarkedHistoryPosition_prefix (x : ℝ) (n : ℕ)
    (ξ : ℕ → BinarySpinalMarkedStep) :
    binarySpinalMarkedHistoryPosition x (frestrictLe n ξ) =
      walkPositions x (fun j => binarySpinalMarkedIncrement (ξ j)) (n + 1) := by
  rw [binarySpinalMarkedHistoryPosition, walkPositions_eq]
  congr 1
  unfold BGW.Probability.RealWalk.partialSum
  rw [Nat.range_succ_eq_Iic]
  exact Finset.sum_coe_sort (Finset.Iic n) (fun i => binarySpinalMarkedIncrement (ξ i))

private def binarySpinalCompletedRatio (x : ℝ) (n : ℕ) (h : BinarySpinalHistory n) (p : BinarySpinalMarkedStep) :
    ℝ≥0∞ :=
  if 0 ≤ binarySpinalMarkedHistoryPosition x h then
    binarySpinalPositiveRatio (binarySpinalMarkedHistoryPosition x h) (binarySpinalMarkedIncrement p) else 1

private theorem measurable_binarySpinalCompletedRatio (x : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (binarySpinalCompletedRatio x n)) := by
  have hy := (measurable_binarySpinalMarkedHistoryPosition x n).comp
    (measurable_fst : Measurable (Prod.fst : BinarySpinalHistory n × BinarySpinalMarkedStep → _))
  exact Measurable.ite (measurableSet_le measurable_const hy)
    (measurable_binarySpinalPositiveRatio.comp (hy.prodMk
      (measurable_binarySpinalMarkedIncrement.comp measurable_snd))) measurable_const

private theorem binarySpinalPositiveHistoryKernel_eq (x : ℝ) (n : ℕ) :
    binarySpinalPositiveHistoryKernel x n =
      (Kernel.const _ binarySpinalMarkedStepLaw).withDensity (binarySpinalCompletedRatio x n) := by
  apply Kernel.ext
  intro h
  rw [Kernel.withDensity_apply _ (measurable_binarySpinalCompletedRatio x n), Kernel.const_apply]
  change binarySpinalPositiveMarkedStepLaw (binarySpinalMarkedHistoryPosition x h) =
    binarySpinalMarkedStepLaw.withDensity (fun p => if 0 ≤ binarySpinalMarkedHistoryPosition x h then
      binarySpinalPositiveRatio (binarySpinalMarkedHistoryPosition x h) (binarySpinalMarkedIncrement p) else 1)
  by_cases hy : 0 ≤ binarySpinalMarkedHistoryPosition x h
  · simp only [binarySpinalPositiveMarkedStepLaw, ite_eq_left hy]
  · simp only [binarySpinalPositiveMarkedStepLaw, ite_eq_right hy]
    exact (withDensity_one (μ := binarySpinalMarkedStepLaw)).symm

private def binarySpinalHistoryAppend (n : ℕ) :
    BinarySpinalHistory n × BinarySpinalMarkedStep ≃ᵐ BinarySpinalHistory (n + 1) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton (X := fun _ =>
    BinarySpinalMarkedStep) n)).trans (MeasurableEquiv.IicProdIoc
      (X := fun _ : ℕ => BinarySpinalMarkedStep) (Nat.le_succ n))

private theorem binarySpinalHistoryAppend_prefix (n : ℕ) (ξ : ℕ → BinarySpinalMarkedStep) :
    binarySpinalHistoryAppend n (frestrictLe n ξ, ξ (n + 1)) = frestrictLe (n + 1) ξ := by
  funext i
  have hi := Finset.mem_Iic.mp i.property
  by_cases hn : i.val ≤ n
  · simp [binarySpinalHistoryAppend, MeasurableEquiv.IicProdIoc, hn, frestrictLe_apply]
    rfl
  · have hie : i.val = n + 1 := by omega
    simp [binarySpinalHistoryAppend, MeasurableEquiv.IicProdIoc, MeasurableEquiv.piSingleton,
      frestrictLe_apply, hie]
    rfl

private theorem binarySpinalHistoryWeight_append {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (c : BinarySpinalHistory n × BinarySpinalMarkedStep) :
    binarySpinalHistoryWeight x (n + 1) (binarySpinalHistoryAppend n c) =
      binarySpinalHistoryWeight x n c.1 * binarySpinalCompletedRatio x n c.1 c.2 := by
  let ξ (k : ℕ) : BinarySpinalMarkedStep := if hk : k ∈ Finset.Iic n then c.1 ⟨k, hk⟩ else c.2
  have hOld : frestrictLe n ξ = c.1 := by
    funext i
    simp only [frestrictLe_apply, ξ, dite_eq_left i.property]
  have hNew : ξ (n + 1) = c.2 := by simp [ξ]
  have hc : (frestrictLe n ξ, ξ (n + 1)) = c := Prod.ext hOld hNew
  rw [← hc]
  rw [binarySpinalHistoryAppend_prefix, binarySpinalHistoryWeight_prefix, binarySpinalHistoryWeight_prefix,
    binarySpinalCompletedRatio, binarySpinalMarkedHistoryPosition_prefix]
  exact binarySpinalPositivePrefixWeight_succ hx (n + 1) (fun j => binarySpinalMarkedIncrement (ξ j))

private theorem binarySpinal_traj_prefix_zero (μ : Measure BinarySpinalMarkedStep)
    (κ : (n : ℕ) → Kernel (BinarySpinalHistory n) BinarySpinalMarkedStep)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep) μ κ).map (frestrictLe 0) =
      μ.map (MeasurableEquiv.piUnique _).symm := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  simp

private theorem binarySpinal_iid_trajMeasure :
    Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw) =
      Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep) binarySpinalMarkedStepLaw
        (fun _ => Kernel.const _ binarySpinalMarkedStepLaw) := by
  calc
    _ = Measure.infinitePiNat (fun _ : ℕ => binarySpinalMarkedStepLaw) :=
      (Measure.isProjectiveLimit_infinitePi _).unique (Measure.isProjectiveLimit_infinitePiNat _)
    _ = _ := by
      rw [Measure.infinitePiNat, Kernel.trajMeasure]
      congr 1
      exact (measurePreserving_piUnique (fun _ : Finset.Iic (0 : ℕ) =>
        binarySpinalMarkedStepLaw)).symm.map_eq.symm

private theorem binarySpinal_positive_prefix_density {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (binarySpinalPositiveSequenceLaw x).map (frestrictLe n) =
      ((Measure.infinitePi fun _ : ℕ => binarySpinalMarkedStepLaw).map (frestrictLe n)).withDensity
        (binarySpinalHistoryWeight x n) := by
  let _ := binarySpinalPositiveMarkedStepLaw_probability x
  induction n with
  | zero =>
    rw [binarySpinalPositiveSequenceLaw, binarySpinal_iid_trajMeasure,
      binarySpinal_traj_prefix_zero, binarySpinal_traj_prefix_zero, binarySpinalPositiveMarkedStepLaw, ite_eq_left hx]
    rw [← binarySpinal_map_withDensity_comp _ (MeasurableEquiv.piUnique _).symm.measurable
      (measurable_binarySpinalHistoryWeight x 0)]
    have hD (p : BinarySpinalMarkedStep) :
        binarySpinalHistoryWeight x 0 ((MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          BinarySpinalMarkedStep)).symm p) = binarySpinalPositiveRatio x (binarySpinalMarkedIncrement p) := by
      let ξ : ℕ → BinarySpinalMarkedStep := fun _ => p
      have hprefix : (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          BinarySpinalMarkedStep)).symm p = frestrictLe 0 ξ := rfl
      rw [hprefix, binarySpinalHistoryWeight_prefix]
      have hguard : (∀ k ≤ 1, 0 ≤ walkPositions x
          (fun _ => binarySpinalMarkedIncrement p) k) ↔ 0 ≤ x + binarySpinalMarkedIncrement p := by
        constructor
        · intro h
          simpa using h 1 le_rfl
        · intro h k hk
          interval_cases k
          · simpa using hx
          · simpa using h
      unfold binarySpinalPositivePrefixWeight binarySpinalPositiveRatio
      by_cases hq : 0 ≤ x + binarySpinalMarkedIncrement p
      · rw [ite_eq_left (hguard.mpr hq), ite_eq_left hq]
        simp [ξ]
      · rw [ite_eq_right (fun h => hq (hguard.mp h)), ite_eq_right hq, ENNReal.ofReal_zero]
    rw [show (binarySpinalHistoryWeight x 0 ∘ (MeasurableEquiv.piUnique _).symm) =
      (fun p => binarySpinalPositiveRatio x (binarySpinalMarkedIncrement p)) from funext hD]
  | succ n ih =>
    let f (ξ : ℕ → BinarySpinalMarkedStep) := (frestrictLe n ξ, ξ (n + 1))
    have hf : Measurable f := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    let e := binarySpinalHistoryAppend n
    have he : (frestrictLe (π := fun _ => BinarySpinalMarkedStep) (n + 1)) = e ∘ f :=
      funext fun ξ => (binarySpinalHistoryAppend_prefix n ξ).symm
    have hP := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => BinarySpinalMarkedStep) (μ₀ := binarySpinalPositiveMarkedStepLaw x)
      (κ := binarySpinalPositiveHistoryKernel x) (a := n)
    have hI := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => BinarySpinalMarkedStep) (μ₀ := binarySpinalMarkedStepLaw)
      (κ := fun _ => Kernel.const _ binarySpinalMarkedStepLaw) (a := n)
    change (binarySpinalPositiveSequenceLaw x).map (frestrictLe n) ⊗ₘ
      binarySpinalPositiveHistoryKernel x n = (binarySpinalPositiveSequenceLaw x).map f at hP
    rw [← binarySpinal_iid_trajMeasure] at hI
    let P := Measure.infinitePi (fun _ : ℕ => binarySpinalMarkedStepLaw)
    change P.map (frestrictLe n) ⊗ₘ Kernel.const _ binarySpinalMarkedStepLaw = P.map f at hI
    rw [he, ← Measure.map_map e.measurable hf, ← Measure.map_map e.measurable hf,
      ← hP, ← hI, ih, binarySpinalPositiveHistoryKernel_eq]
    let _ : IsSFiniteKernel ((Kernel.const (BinarySpinalHistory n) binarySpinalMarkedStepLaw).withDensity
      (binarySpinalCompletedRatio x n)) := by
      rw [← binarySpinalPositiveHistoryKernel_eq]
      infer_instance
    rw [Measure.withDensity_compProd_withDensity (measurable_binarySpinalHistoryWeight x n)
      (measurable_binarySpinalCompletedRatio x n), ← binarySpinal_map_withDensity_comp _
      e.measurable (measurable_binarySpinalHistoryWeight x (n + 1))]
    have hW : (fun c => binarySpinalHistoryWeight x n c.1 * binarySpinalCompletedRatio x n c.1 c.2) =
        binarySpinalHistoryWeight x (n + 1) ∘ e :=
      funext fun c => (binarySpinalHistoryWeight_append hx n c).symm
    rw [hW]

end BGW.BranchingRandomWalk
