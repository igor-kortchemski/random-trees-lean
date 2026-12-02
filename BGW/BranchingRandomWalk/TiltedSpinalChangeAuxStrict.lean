/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxStopped

/-!
# Strict upper-barrier selection for tilted spinal changes

A weight that is strictly killed-harmonic for the reflected tilted step law gives a Doob
transform of the marked-litter sequence. Its finite-prefix densities are the normalized weights
of the reflected walk, killed as soon as a prefix reaches the barrier. Grafting the transformed
litters along the selected ray gives strict upper-barrier spine selection.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance tscStrictAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance tscStrictAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ} {H : ℝ → ℝ}

/-- The strictly killed harmonic interface, stated for a raw step law. -/
private def TscStrictHarmonic (μ : Measure ℝ) (H : ℝ → ℝ) : Prop :=
  Measurable H ∧ (∀ y, 0 < y → 0 < H y) ∧
    ∀ y, 0 < y →
      (∫⁻ z, ENNReal.ofReal (if 0 < y + z then H (y + z) else 0) ∂μ) =
        ENNReal.ofReal (H y)

private instance tscMarkedStepLaw_sFinite : SFinite (tscMarkedStepLaw R ρ) := by
  unfold tscMarkedStepLaw
  infer_instance

private def tscStrictRatio (H : ℝ → ℝ) (y z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < y + z then H (y + z) / H y else 0)

private theorem measurable_tscStrictRatio (hhm : Measurable H) :
    Measurable (fun p : ℝ × ℝ => tscStrictRatio H p.1 p.2) := by
  apply ENNReal.measurable_ofReal.comp
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  exact Measurable.ite (measurableSet_lt measurable_const hadd)
    ((hhm.comp hadd).div (hhm.comp measurable_fst)) measurable_const

/-- The normalization of the strict-gap Doob factor under the tilted step law. -/
private def TscStrictNorm (R : Measure Reproduction) [IsProbabilityMeasure R] (ρ : ℝ)
    (H : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → ∫⁻ z, tscStrictRatio H y (-z) ∂tiltedStepLaw R ρ = 1

/-- Strict harmonicity for the reflected step law is exactly the strict-gap normalization. -/
private theorem tscStrict_norm
    (hh : TscStrictHarmonic ((tiltedStepLaw R ρ).map (fun z => -z)) H) :
    TscStrictNorm R ρ H := by
  intro y hy
  have hpos := hh.2.1 y hy
  have hmeas : Measurable (fun z : ℝ =>
      ENNReal.ofReal (if 0 < y + z then H (y + z) else 0)) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite
      (measurableSet_lt measurable_const (measurable_const.add measurable_id))
      (hh.1.comp (measurable_const.add measurable_id)) measurable_const)
  have hstep : ∫⁻ z, ENNReal.ofReal (if 0 < y + -z then H (y + -z) else 0)
      ∂tiltedStepLaw R ρ = ENNReal.ofReal (H y) :=
    (lintegral_map hmeas measurable_neg).symm.trans (hh.2.2 y hy)
  have hpt (z : ℝ) : tscStrictRatio H y (-z) =
      ENNReal.ofReal (if 0 < y + -z then H (y + -z) else 0) * (ENNReal.ofReal (H y))⁻¹ := by
    unfold tscStrictRatio
    split_ifs with hz
    · rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
    · simp
  have hne : ENNReal.ofReal (H y) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  simp_rw [hpt]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hne), hstep]
  exact ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top

/-! ### The transformed marked-litter sequence -/

private def tscStrictMarkedStepLaw (R : Measure Reproduction) (ρ : ℝ) (H : ℝ → ℝ)
    (y : ℝ) : Measure TscMarkedStep :=
  if 0 < y then (tscMarkedStepLaw R ρ).withDensity (fun p => tscStrictRatio H y
    (-tscMarkedIncrement p)) else tscMarkedStepLaw R ρ

private theorem measurable_tscStrictMarkedStepLaw (hhm : Measurable H) :
    Measurable (tscStrictMarkedStepLaw R ρ H) := by
  unfold tscStrictMarkedStepLaw
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
  apply measurable_tsc_withDensity
  exact (measurable_tscStrictRatio hhm).comp
    (measurable_fst.prodMk (measurable_tscMarkedIncrement.comp measurable_snd).neg)

set_option linter.deprecated false in
private theorem tscStrictMarkedStepLaw_probability (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hnorm : TscStrictNorm R ρ H) (y : ℝ) :
    IsProbabilityMeasure (tscStrictMarkedStepLaw R ρ H y) := by
  let _ := tscMarkedStepLaw_probability hI
  by_cases hy : 0 < y
  · refine ⟨?_⟩
    rw [tscStrictMarkedStepLaw, if_pos hy, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hw : Measurable (fun z => tscStrictRatio H y (-z)) :=
      (measurable_tscStrictRatio hhm).comp (measurable_const.prodMk measurable_neg)
    rw [← lintegral_map hw measurable_tscMarkedIncrement, tscMarkedStepLaw_map_increment hI]
    exact hnorm y hy
  · simpa only [tscStrictMarkedStepLaw, if_neg hy] using tscMarkedStepLaw_probability hI

private def tscStrictHistoryPosition (x : ℝ) {n : ℕ}
    (η : Finset.Iic n → TscMarkedStep) : ℝ :=
  x + ∑ i : Finset.Iic n, -tscMarkedIncrement (η i)

private theorem measurable_tscStrictHistoryPosition (x : ℝ) (n : ℕ) :
    Measurable (tscStrictHistoryPosition x (n := n)) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_tscMarkedIncrement.comp (measurable_pi_apply i)).neg)

private def tscStrictHistoryKernel (R : Measure Reproduction) [IsProbabilityMeasure R] (ρ : ℝ)
    (H : ℝ → ℝ)
    (hhm : Measurable H) (x : ℝ) (n : ℕ) :
    Kernel (Finset.Iic n → TscMarkedStep) TscMarkedStep :=
  ⟨fun η => tscStrictMarkedStepLaw R ρ H (tscStrictHistoryPosition x η),
    (measurable_tscStrictMarkedStepLaw hhm).comp (measurable_tscStrictHistoryPosition x n)⟩

private theorem tscStrictHistoryIsMarkov (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hnorm : TscStrictNorm R ρ H) (x : ℝ) (n : ℕ) :
    IsMarkovKernel (tscStrictHistoryKernel R ρ H hhm x n) :=
  ⟨fun η => tscStrictMarkedStepLaw_probability hI hhm hnorm (tscStrictHistoryPosition x η)⟩

private def tscStrictSequenceLaw (R : Measure Reproduction) [IsProbabilityMeasure R] (ρ : ℝ)
    (H : ℝ → ℝ) (hI : exponentialIntensity R ρ = 1) (hhm : Measurable H)
    (hnorm : TscStrictNorm R ρ H) (x : ℝ) : Measure (ℕ → TscMarkedStep) :=
  let _ := tscStrictMarkedStepLaw_probability hI hhm hnorm x
  let _ : ∀ n, IsMarkovKernel (tscStrictHistoryKernel R ρ H hhm x n) :=
    fun n => tscStrictHistoryIsMarkov hI hhm hnorm x n
  Kernel.trajMeasure (X := fun _ => TscMarkedStep) (tscStrictMarkedStepLaw R ρ H x)
    (tscStrictHistoryKernel R ρ H hhm x)

private theorem tscStrictSequenceLaw_probability (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hnorm : TscStrictNorm R ρ H) (x : ℝ) :
    IsProbabilityMeasure (tscStrictSequenceLaw R ρ H hI hhm hnorm x) := by
  let _ := tscStrictMarkedStepLaw_probability hI hhm hnorm x
  let _ : ∀ n, IsMarkovKernel (tscStrictHistoryKernel R ρ H hhm x n) :=
    fun n => tscStrictHistoryIsMarkov hI hhm hnorm x n
  change IsProbabilityMeasure (Kernel.trajMeasure (X := fun _ => TscMarkedStep)
    (tscStrictMarkedStepLaw R ρ H x) (tscStrictHistoryKernel R ρ H hhm x))
  infer_instance

private def tscStrictPrefixWeight (H : ℝ → ℝ) (x : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ≥0∞ :=
  if ∀ k ≤ n, 0 < walkPositions x w k then
    ENNReal.ofReal (H (walkPositions x w n) / H x) else 0

set_option linter.deprecated false in
private theorem tscStrictPrefixWeight_succ (hhpos : ∀ y, 0 < y → 0 < H y) {x : ℝ}
    (hx : 0 < x) (n : ℕ) (w : ℕ → ℝ) :
    tscStrictPrefixWeight H x (n + 1) w =
      tscStrictPrefixWeight H x n w *
        (if 0 < walkPositions x w n then tscStrictRatio H (walkPositions x w n) (w n)
          else 1) := by
  have hiff : (∀ k ≤ n + 1, 0 < walkPositions x w k) ↔
      (∀ k ≤ n, 0 < walkPositions x w k) ∧ 0 < walkPositions x w (n + 1) := by
    constructor
    · exact fun h => ⟨fun k hk => h k (hk.trans (Nat.le_succ n)), h _ le_rfl⟩
    · intro h k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact h.2
      · exact h.1 k (Nat.le_of_lt_succ hlt)
  by_cases hn : ∀ k ≤ n, 0 < walkPositions x w k
  · have hnow := hn n le_rfl
    by_cases hnext : 0 < walkPositions x w (n + 1)
    · have hbefore : tscStrictPrefixWeight H x n w =
          ENNReal.ofReal (H (walkPositions x w n) / H x) := by
        rw [tscStrictPrefixWeight, if_pos hn]
      have hafter : tscStrictPrefixWeight H x (n + 1) w =
          ENNReal.ofReal (H (walkPositions x w (n + 1)) / H x) := by
        rw [tscStrictPrefixWeight, if_pos (hiff.mpr ⟨hn, hnext⟩)]
      rw [hbefore, hafter, if_pos hnow, tscStrictRatio, ← walkPositions_succ,
        if_pos hnext]
      have hR (a : ℝ) (ha : 0 < a) : 0 < H a := hhpos a ha
      rw [← ENNReal.ofReal_mul (div_nonneg (hR _ hnow).le (hR _ hx).le)]
      congr 1
      field_simp [(hR _ hnow).ne', (hR _ hx).ne']
    · simp [tscStrictPrefixWeight, hiff, hn, hnext, tscStrictRatio, ← walkPositions_succ]
  · simp [tscStrictPrefixWeight, hiff, hn]

private theorem tscStrict_map_withDensity_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (P.withDensity (w ∘ f)).map f = (P.map f).withDensity w := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hf hB, withDensity_apply _ (hf hB),
    withDensity_apply _ hB, Measure.restrict_map hf hB]
  exact (lintegral_map hw hf).symm

private theorem tscStrict_walkPositions_congr {ξ η : ℕ → ℝ} (x : ℝ) (n : ℕ)
    (h : ∀ i < n, ξ i = η i) : walkPositions x ξ n = walkPositions x η n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkPositions_succ, walkPositions_succ, ih (fun i hi => h i (hi.trans n.lt_succ_self)),
      h n n.lt_succ_self]

private abbrev TscStrictHistory (n : ℕ) := Finset.Iic n → TscMarkedStep

private def tscStrictHistoryIncrements (n : ℕ) (η : TscStrictHistory n) (k : ℕ) : ℝ :=
  if hk : k ∈ Finset.Iic n then -tscMarkedIncrement (η ⟨k, hk⟩) else 0

private theorem measurable_tscStrictHistoryIncrements (n : ℕ) :
    Measurable (tscStrictHistoryIncrements n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [tscStrictHistoryIncrements, dite_eq_left hk]
    exact (measurable_tscMarkedIncrement.comp
      (measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n))).neg
  · simp only [tscStrictHistoryIncrements, dite_eq_right hk]
    exact measurable_const

private theorem tscStrictHistory_walkPositions (x : ℝ) (n k : ℕ) (hk : k ≤ n + 1)
    (ξ : ℕ → TscMarkedStep) :
    walkPositions x (tscStrictHistoryIncrements n (frestrictLe n ξ)) k =
      walkPositions x (fun j => -tscMarkedIncrement (ξ j)) k := by
  apply tscStrict_walkPositions_congr
  intro i hi
  have hm : i ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
  simp only [tscStrictHistoryIncrements, dite_eq_left hm, frestrictLe_apply]

private def tscStrictHistoryWeight (H : ℝ → ℝ) (x : ℝ) (n : ℕ) (η : TscStrictHistory n) :
    ℝ≥0∞ :=
  tscStrictPrefixWeight H x (n + 1) (tscStrictHistoryIncrements n η)

private theorem measurable_tscStrictHistoryWeight (hhm : Measurable H) (x : ℝ) (n : ℕ) :
    Measurable (tscStrictHistoryWeight H x n) := by
  unfold tscStrictHistoryWeight tscStrictPrefixWeight
  have hpos (k : ℕ) : Measurable (fun η : TscStrictHistory n =>
      walkPositions x (tscStrictHistoryIncrements n η) k) :=
    (measurable_walkPositions x k).comp (measurable_tscStrictHistoryIncrements n)
  have hs : MeasurableSet {η : TscStrictHistory n |
      ∀ k ≤ n + 1, 0 < walkPositions x (tscStrictHistoryIncrements n η) k} := by
    rw [show {η : TscStrictHistory n |
        ∀ k ≤ n + 1, 0 < walkPositions x (tscStrictHistoryIncrements n η) k} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1),
        {η : TscStrictHistory n | 0 < walkPositions x (tscStrictHistoryIncrements n η) k} by
      ext η; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hpos k)
  exact Measurable.ite hs (ENNReal.measurable_ofReal.comp
    ((hhm.comp (hpos (n + 1))).div measurable_const)) measurable_const

private theorem tscStrictHistoryWeight_prefix (x : ℝ) (n : ℕ) (ξ : ℕ → TscMarkedStep) :
    tscStrictHistoryWeight H x n (frestrictLe n ξ) =
      tscStrictPrefixWeight H x (n + 1) (fun j => -tscMarkedIncrement (ξ j)) := by
  unfold tscStrictHistoryWeight tscStrictPrefixWeight
  have h (k : ℕ) (hk : k ≤ n + 1) := tscStrictHistory_walkPositions x n k hk ξ
  have he : (∀ k ≤ n + 1, 0 < walkPositions x
      (tscStrictHistoryIncrements n (frestrictLe n ξ)) k) ↔
        ∀ k ≤ n + 1, 0 < walkPositions x (fun j => -tscMarkedIncrement (ξ j)) k := by
    constructor <;> intro hs k hk
    · simpa only [h k hk] using hs k hk
    · rw [h k hk]
      exact hs k hk
  rw [h (n + 1) le_rfl]
  exact if_congr he rfl rfl

private theorem tscStrictHistoryPosition_prefix (x : ℝ) (n : ℕ)
    (ξ : ℕ → TscMarkedStep) :
    tscStrictHistoryPosition x (frestrictLe n ξ) =
      walkPositions x (fun j => -tscMarkedIncrement (ξ j)) (n + 1) := by
  rw [tscStrictHistoryPosition, walkPositions_eq]
  congr 1
  unfold BGW.Probability.RealWalk.partialSum
  rw [Nat.range_succ_eq_Iic]
  exact Finset.sum_coe_sort (Finset.Iic n) (fun i => -tscMarkedIncrement (ξ i))

private def tscStrictCompletedRatio (H : ℝ → ℝ) (x : ℝ) (n : ℕ)
    (η : TscStrictHistory n) (p : TscMarkedStep) : ℝ≥0∞ :=
  if 0 < tscStrictHistoryPosition x η then
    tscStrictRatio H (tscStrictHistoryPosition x η) (-tscMarkedIncrement p) else 1

private theorem measurable_tscStrictCompletedRatio (hhm : Measurable H) (x : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (tscStrictCompletedRatio H x n)) := by
  have hy := (measurable_tscStrictHistoryPosition x n).comp
    (measurable_fst : Measurable (Prod.fst : TscStrictHistory n × TscMarkedStep → _))
  exact Measurable.ite (measurableSet_lt measurable_const hy)
    ((measurable_tscStrictRatio hhm).comp (hy.prodMk
      (measurable_tscMarkedIncrement.comp measurable_snd).neg)) measurable_const

set_option linter.deprecated false in
private theorem tscStrictHistoryKernel_eq (hhm : Measurable H) (x : ℝ) (n : ℕ) :
    tscStrictHistoryKernel R ρ H hhm x n =
      (Kernel.const _ (tscMarkedStepLaw R ρ)).withDensity (tscStrictCompletedRatio H x n) := by
  apply Kernel.ext
  intro η
  rw [Kernel.withDensity_apply _ (measurable_tscStrictCompletedRatio hhm x n),
    Kernel.const_apply]
  change tscStrictMarkedStepLaw R ρ H (tscStrictHistoryPosition x η) =
    (tscMarkedStepLaw R ρ).withDensity (fun p => if 0 < tscStrictHistoryPosition x η then
      tscStrictRatio H (tscStrictHistoryPosition x η) (-tscMarkedIncrement p) else 1)
  by_cases hy : 0 < tscStrictHistoryPosition x η
  · simp only [tscStrictMarkedStepLaw, if_pos hy]
  · simp only [tscStrictMarkedStepLaw, if_neg hy]
    exact (withDensity_one (μ := tscMarkedStepLaw R ρ)).symm

private def tscStrictHistoryAppend (n : ℕ) :
    TscStrictHistory n × TscMarkedStep ≃ᵐ TscStrictHistory (n + 1) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton (X := fun _ =>
    TscMarkedStep) n)).trans (MeasurableEquiv.IicProdIoc
      (X := fun _ : ℕ => TscMarkedStep) (Nat.le_succ n))

private theorem tscStrictHistoryAppend_prefix (n : ℕ) (ξ : ℕ → TscMarkedStep) :
    tscStrictHistoryAppend n (frestrictLe n ξ, ξ (n + 1)) = frestrictLe (n + 1) ξ := by
  funext i
  have hi := Finset.mem_Iic.mp i.property
  by_cases hn : i.val ≤ n
  · simp [tscStrictHistoryAppend, MeasurableEquiv.IicProdIoc, hn, frestrictLe_apply]
    rfl
  · have hie : i.val = n + 1 := by omega
    simp [tscStrictHistoryAppend, MeasurableEquiv.IicProdIoc, MeasurableEquiv.piSingleton,
      frestrictLe_apply, hie]
    rfl

private theorem tscStrictHistoryWeight_append (hhpos : ∀ y, 0 < y → 0 < H y) {x : ℝ}
    (hx : 0 < x) (n : ℕ) (c : TscStrictHistory n × TscMarkedStep) :
    tscStrictHistoryWeight H x (n + 1) (tscStrictHistoryAppend n c) =
      tscStrictHistoryWeight H x n c.1 * tscStrictCompletedRatio H x n c.1 c.2 := by
  let ξ (k : ℕ) : TscMarkedStep := if hk : k ∈ Finset.Iic n then c.1 ⟨k, hk⟩ else c.2
  have hOld : frestrictLe n ξ = c.1 := by
    funext i
    simp only [frestrictLe_apply, ξ, dite_eq_left i.property]
  have hNew : ξ (n + 1) = c.2 := by simp [ξ]
  have hc : (frestrictLe n ξ, ξ (n + 1)) = c := Prod.ext hOld hNew
  rw [← hc]
  rw [tscStrictHistoryAppend_prefix, tscStrictHistoryWeight_prefix,
    tscStrictHistoryWeight_prefix,
    tscStrictCompletedRatio, tscStrictHistoryPosition_prefix]
  exact tscStrictPrefixWeight_succ hhpos hx (n + 1) (fun j => -tscMarkedIncrement (ξ j))

private theorem tscStrict_traj_prefix_zero (μ : Measure TscMarkedStep)
    (κ : (n : ℕ) → Kernel (TscStrictHistory n) TscMarkedStep)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => TscMarkedStep) μ κ).map (frestrictLe 0) =
      μ.map (MeasurableEquiv.piUnique _).symm := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  simp

omit [IsProbabilityMeasure R] in
private theorem tscStrict_iid_trajMeasure [IsProbabilityMeasure (tscMarkedStepLaw R ρ)] :
    Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ) =
      Kernel.trajMeasure (X := fun _ => TscMarkedStep) (tscMarkedStepLaw R ρ)
        (fun _ => Kernel.const _ (tscMarkedStepLaw R ρ)) := by
  calc
    _ = Measure.infinitePiNat (fun _ : ℕ => tscMarkedStepLaw R ρ) :=
      (Measure.isProjectiveLimit_infinitePi _).unique (Measure.isProjectiveLimit_infinitePiNat _)
    _ = _ := by
      rw [Measure.infinitePiNat, Kernel.trajMeasure]
      congr 1
      exact (measurePreserving_piUnique (fun _ : Finset.Iic (0 : ℕ) =>
        tscMarkedStepLaw R ρ)).symm.map_eq.symm

set_option linter.deprecated false in
private theorem tscStrict_prefix_density [IsProbabilityMeasure (tscMarkedStepLaw R ρ)]
    (hI : exponentialIntensity R ρ = 1) (hhm : Measurable H)
    (hhpos : ∀ y, 0 < y → 0 < H y) (hnorm : TscStrictNorm R ρ H) {x : ℝ} (hx : 0 < x)
    (n : ℕ) :
    (tscStrictSequenceLaw R ρ H hI hhm hnorm x).map (frestrictLe n) =
      ((Measure.infinitePi fun _ : ℕ => tscMarkedStepLaw R ρ).map (frestrictLe n)).withDensity
        (tscStrictHistoryWeight H x n) := by
  let _ := tscStrictMarkedStepLaw_probability hI hhm hnorm x
  let _ : ∀ n, IsMarkovKernel (tscStrictHistoryKernel R ρ H hhm x n) :=
    fun n => tscStrictHistoryIsMarkov hI hhm hnorm x n
  induction n with
  | zero =>
    change (Kernel.trajMeasure (X := fun _ => TscMarkedStep) (tscStrictMarkedStepLaw R ρ H x)
      (tscStrictHistoryKernel R ρ H hhm x)).map (frestrictLe 0) = _
    rw [tscStrict_iid_trajMeasure, tscStrict_traj_prefix_zero, tscStrict_traj_prefix_zero,
      tscStrictMarkedStepLaw, if_pos hx]
    rw [← tscStrict_map_withDensity_comp _ (MeasurableEquiv.piUnique _).symm.measurable
      (measurable_tscStrictHistoryWeight hhm x 0)]
    have hD (p : TscMarkedStep) :
        tscStrictHistoryWeight H x 0 ((MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          TscMarkedStep)).symm p) = tscStrictRatio H x (-tscMarkedIncrement p) := by
      let ξ : ℕ → TscMarkedStep := fun _ => p
      have hprefix : (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          TscMarkedStep)).symm p = frestrictLe 0 ξ := rfl
      rw [hprefix, tscStrictHistoryWeight_prefix]
      have hguard : (∀ k ≤ 1, 0 < walkPositions x
          (fun _ => -tscMarkedIncrement p) k) ↔ 0 < x + -tscMarkedIncrement p := by
        constructor
        · intro h
          simpa using h 1 le_rfl
        · intro h k hk
          interval_cases k
          · simpa using hx
          · simpa using h
      unfold tscStrictPrefixWeight tscStrictRatio
      by_cases hq : 0 < x + -tscMarkedIncrement p
      · rw [if_pos (hguard.mpr hq), if_pos hq]
        simp [ξ]
      · rw [if_neg (fun h => hq (hguard.mp h)), if_neg hq, ENNReal.ofReal_zero]
    rw [show (tscStrictHistoryWeight H x 0 ∘ (MeasurableEquiv.piUnique _).symm) =
      (fun p => tscStrictRatio H x (-tscMarkedIncrement p)) from funext hD]
  | succ n ih =>
    let f (ξ : ℕ → TscMarkedStep) := (frestrictLe n ξ, ξ (n + 1))
    have hf : Measurable f := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    let e := tscStrictHistoryAppend n
    have he : (frestrictLe (π := fun _ => TscMarkedStep) (n + 1)) = e ∘ f :=
      funext fun ξ => (tscStrictHistoryAppend_prefix n ξ).symm
    have hP := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => TscMarkedStep) (μ₀ := tscStrictMarkedStepLaw R ρ H x)
      (κ := tscStrictHistoryKernel R ρ H hhm x) (a := n)
    have hJ := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => TscMarkedStep) (μ₀ := tscMarkedStepLaw R ρ)
      (κ := fun _ => Kernel.const _ (tscMarkedStepLaw R ρ)) (a := n)
    change (tscStrictSequenceLaw R ρ H hI hhm hnorm x).map (frestrictLe n) ⊗ₘ
      tscStrictHistoryKernel R ρ H hhm x n =
        (tscStrictSequenceLaw R ρ H hI hhm hnorm x).map f at hP
    rw [← tscStrict_iid_trajMeasure] at hJ
    let P := Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)
    change P.map (frestrictLe n) ⊗ₘ Kernel.const _ (tscMarkedStepLaw R ρ) = P.map f at hJ
    rw [he, ← Measure.map_map e.measurable hf, ← Measure.map_map e.measurable hf,
      ← hP, ← hJ, ih, tscStrictHistoryKernel_eq]
    let _ : IsSFiniteKernel ((Kernel.const (TscStrictHistory n) (tscMarkedStepLaw R ρ)).withDensity
      (tscStrictCompletedRatio H x n)) := by
      rw [← tscStrictHistoryKernel_eq hhm]
      infer_instance
    rw [Measure.withDensity_compProd_withDensity (measurable_tscStrictHistoryWeight hhm x n)
      (measurable_tscStrictCompletedRatio hhm x n), ← tscStrict_map_withDensity_comp _
      e.measurable (measurable_tscStrictHistoryWeight hhm x (n + 1))]
    have hW : (fun c => tscStrictHistoryWeight H x n c.1 * tscStrictCompletedRatio H x n c.1 c.2) =
        tscStrictHistoryWeight H x (n + 1) ∘ e :=
      funext fun c => (tscStrictHistoryWeight_append hhpos hx n c).symm
    rw [hW]

/-! ### Assembly of the transformed litters -/

private def tscStrictMarkSequenceIncrements (ξ : ℕ → TscMarkedStep) (n : ℕ) : ℝ :=
  -tscMarkedIncrement (ξ n)

private def tscStrictAssembledLaw (R : Measure Reproduction) [IsProbabilityMeasure R] (ρ : ℝ)
    (H : ℝ → ℝ) (hI : exponentialIntensity R ρ = 1) (hhm : Measurable H)
    (hnorm : TscStrictNorm R ρ H) (x : ℝ) : Measure CriticalMarkedField :=
  ((tscStrictSequenceLaw R ρ H hI hhm hnorm x).prod (fieldLaw R)).map tscAssemble

private theorem tscStrictAssembledLaw_probability (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hnorm : TscStrictNorm R ρ H) (x : ℝ) :
    IsProbabilityMeasure (tscStrictAssembledLaw R ρ H hI hhm hnorm x) := by
  let _ := tscStrictSequenceLaw_probability hI hhm hnorm x
  unfold tscStrictAssembledLaw
  infer_instance

private def tscStrictFillHistory (n : ℕ) (η : TscStrictHistory n) (k : ℕ) : TscMarkedStep :=
  if hk : k ∈ Finset.Iic n then η ⟨k, hk⟩ else ((0, fun _ => 0), 0)

private theorem measurable_tscStrictFillHistory (n : ℕ) :
    Measurable (tscStrictFillHistory n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [tscStrictFillHistory, dite_eq_left hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n)
  · simp only [tscStrictFillHistory, dite_eq_right hk]
    exact measurable_const

private theorem tsc_outsideAssembly_congr {u : Address} {ξ η : ℕ → TscMarkedStep}
    (hξ : criticalSpineAddress (fun j => (ξ j).2) u.length = u)
    (hη : criticalSpineAddress (fun j => (η j).2) u.length = u)
    (heq : ∀ k < u.length, ξ k = η k) (ω : ReproductionField) :
    tscOutsideField u (tscSpinalField ξ ω) = tscOutsideField u (tscSpinalField η ω) := by
  funext v
  change tscSpinalField ξ ω v.val = tscSpinalField η ω v.val
  by_cases hp : ∃ k : Fin u.length, tscAncestor u k = v.val
  · obtain ⟨k, hk⟩ := hp
    rw [← hk, tsc_spinalField_ancestor ξ ω hξ k, tsc_spinalField_ancestor η ω hη k,
      heq k k.isLt]
  · have hn (k : Fin u.length) : tscAncestor u k ≠ v.val := fun h => hp ⟨k, h⟩
    rw [tsc_spinalField_off_ancestors ξ ω hξ v.property hn,
      tsc_spinalField_off_ancestors η ω hη v.property hn]

private def tscStrictOutsideSelectionEvent (u : Address)
    (B : Set (TscOutside u → Reproduction)) : Set CriticalMarkedField :=
  {m | tscOutsideField u m.1 ∈ B ∧ criticalSpineAddress m.2 u.length = u}

private theorem measurableSet_tscStrictOutsideSelectionEvent (u : Address)
    {B : Set (TscOutside u → Reproduction)} (hB : MeasurableSet B) :
    MeasurableSet (tscStrictOutsideSelectionEvent u B) :=
  ((measurable_tscOutsideField u).comp measurable_fst hB).inter
    (measurableSet_eq_fun ((measurable_tscSpineAddress u.length).comp measurable_snd)
      measurable_const)

private def tscStrictHistoryBackground (n : ℕ)
    (z : (ℕ → TscMarkedStep) × ReproductionField) : TscStrictHistory n × ReproductionField :=
  (frestrictLe n z.1, z.2)

private theorem measurable_tscStrictHistoryBackground (n : ℕ) :
    Measurable (tscStrictHistoryBackground n) :=
  ((measurable_frestrictLe n).comp measurable_fst).prodMk measurable_snd

private def tscStrictHistoryAssemble (n : ℕ) (p : TscStrictHistory n × ReproductionField) :
    CriticalMarkedField :=
  tscAssemble (tscStrictFillHistory n p.1, p.2)

private theorem measurable_tscStrictHistoryAssemble (n : ℕ) :
    Measurable (tscStrictHistoryAssemble n) :=
  measurable_tscAssemble.comp (((measurable_tscStrictFillHistory n).comp measurable_fst).prodMk
    measurable_snd)

private theorem tscStrictOutsideSelectionEvent_prefix (u : Address) (n : ℕ)
    (hu : u.length = n + 1) (B : Set (TscOutside u → Reproduction)) :
    tscAssemble ⁻¹' tscStrictOutsideSelectionEvent u B =
      tscStrictHistoryBackground n ⁻¹'
        (tscStrictHistoryAssemble n ⁻¹' tscStrictOutsideSelectionEvent u B) := by
  ext ⟨ξ, ω⟩
  let η := tscStrictFillHistory n (frestrictLe n ξ)
  have hη (k : ℕ) (hk : k < u.length) : η k = ξ k := by
    have hi : k ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
    simp only [η, tscStrictFillHistory, dite_eq_left hi, frestrictLe_apply]
  have hdir :
      criticalSpineAddress (fun j => (ξ j).2) u.length = u ↔
        criticalSpineAddress (fun j => (η j).2) u.length = u := by
    rw [tsc_spineAddress_eq_iff, tsc_spineAddress_eq_iff]
    exact forall_congr' fun k => by rw [hη k k.isLt]
  change (tscOutsideField u (tscSpinalField ξ ω) ∈ B ∧
    criticalSpineAddress (fun j => (ξ j).2) u.length = u) ↔
    (tscOutsideField u (tscSpinalField η ω) ∈ B ∧
      criticalSpineAddress (fun j => (η j).2) u.length = u)
  constructor
  · rintro ⟨hBξ, hξ⟩
    have hEq := tsc_outsideAssembly_congr hξ (hdir.mp hξ) (fun k hk => (hη k hk).symm) ω
    exact ⟨hEq ▸ hBξ, hdir.mp hξ⟩
  · rintro ⟨hBη, hη'⟩
    have hEq := tsc_outsideAssembly_congr (hdir.mpr hη') hη'
      (fun k hk => (hη k hk).symm) ω
    exact ⟨hEq.symm ▸ hBη, hdir.mpr hη'⟩

private theorem tscStrict_outsideSelection_prefixWeight
    [IsProbabilityMeasure (tscMarkedStepLaw R ρ)] (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hhpos : ∀ y, 0 < y → 0 < H y) (hnorm : TscStrictNorm R ρ H)
    {x : ℝ} (hx : 0 < x) (u : Address) (n : ℕ) (hu : u.length = n + 1)
    (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
    tscStrictAssembledLaw R ρ H hI hhm hnorm x (tscStrictOutsideSelectionEvent u B) =
      ∫⁻ z in tscAssemble ⁻¹' tscStrictOutsideSelectionEvent u B,
        tscStrictPrefixWeight H x u.length (tscStrictMarkSequenceIncrements z.1)
        ∂(Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod (fieldLaw R) := by
  let μ := fieldLaw R
  let T := Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)
  let P := tscStrictSequenceLaw R ρ H hI hhm hnorm x
  let _ := tscStrictSequenceLaw_probability hI hhm hnorm x
  let f := tscStrictHistoryBackground n
  let C := tscStrictHistoryAssemble n ⁻¹' tscStrictOutsideSelectionEvent u B
  have hC : MeasurableSet C := (measurableSet_tscStrictOutsideSelectionEvent u hB).preimage
    (measurable_tscStrictHistoryAssemble n)
  have hf := measurable_tscStrictHistoryBackground n
  have hmap (S : Measure (ℕ → TscMarkedStep)) :
      (S.prod μ).map f = (S.map (frestrictLe n)).prod μ := by
    change (S.prod μ).map (Prod.map (frestrictLe n) id) = _
    simpa only [Measure.map_id] using
      (Measure.map_prod_map S μ (measurable_frestrictLe n) measurable_id).symm
  unfold tscStrictAssembledLaw
  rw [Measure.map_apply measurable_tscAssemble
    (measurableSet_tscStrictOutsideSelectionEvent u hB),
    tscStrictOutsideSelectionEvent_prefix u n hu B]
  change (P.prod μ) (f ⁻¹' C) =
    ∫⁻ z in f ⁻¹' C, tscStrictPrefixWeight H x u.length
      (tscStrictMarkSequenceIncrements z.1) ∂T.prod μ
  have hw : Measurable (fun η : TscStrictHistory n × ReproductionField =>
      tscStrictHistoryWeight H x n η.1) :=
    (measurable_tscStrictHistoryWeight hhm x n).comp measurable_fst
  rw [← Measure.map_apply hf hC, hmap, tscStrict_prefix_density hI hhm hhpos hnorm hx n,
    prod_withDensity_left (measurable_tscStrictHistoryWeight hhm x n),
    withDensity_apply _ hC, ← hmap, Measure.restrict_map hf hC,
    lintegral_map hw hf]
  apply lintegral_congr
  intro z
  rw [hu]
  exact tscStrictHistoryWeight_prefix x n z.1

private def tscStrictFieldRatio (H : ℝ → ℝ) (a : ℝ) (u : Address) (ω : ReproductionField) :
    ℝ≥0∞ :=
  if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
    ENNReal.ofReal (H (a - position 0 ω u) / H a) else 0

private theorem measurable_tscStrictFieldRatio (hhm : Measurable H) (a : ℝ) (u : Address) :
    Measurable (tscStrictFieldRatio H a u) := by
  have hm : MeasurableSet {ω | ∀ k ≤ u.length, position 0 ω (u.take k) < a} := by
    have heq : {ω | ∀ k ≤ u.length, position 0 ω (u.take k) < a} =
        ⋂ k : Fin (u.length + 1), {ω | position 0 ω (u.take k.val) < a} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i
        exact h i.val (Nat.le_of_lt_succ i.isLt)
      · intro h k hk
        exact h ⟨k, Nat.lt_succ_of_le hk⟩
    rw [heq]
    exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_position 0 _) measurable_const
  exact Measurable.ite hm (ENNReal.measurable_ofReal.comp
    ((hhm.comp (measurable_const.sub (measurable_position 0 u))).div measurable_const))
    measurable_const

private theorem tscStrictFieldRatio_extendOutside (a : ℝ) (u : Address)
    (ω : ReproductionField) :
    tscStrictFieldRatio H a u (tscExtendOutside u (tscOutsideField u ω)) =
      tscStrictFieldRatio H a u ω := by
  have hu (k : Fin u.length) : ¬ u <+: tscAncestor u k :=
    fun h => (not_le_of_gt k.isLt) (by simpa only [tscAncestor_length] using h.length_le)
  have hp (k : ℕ) :
      position 0 (tscExtendOutside u (tscOutsideField u ω)) (u.take k) =
        position 0 ω (u.take k) := tsc_path_congr_prefix_extendOutside u u ω hu k 0
  unfold tscStrictFieldRatio
  rw [(tsc_path_congr_extendOutside u u ω hu).2 0]
  exact if_congr (by simp only [hp]) rfl rfl

private theorem tscStrict_walkPositions_neg (a : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions a (fun k => -ξ k) n = a - walkPositions 0 ξ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [walkPositions_succ, walkPositions_succ, ih]; ring

private theorem tscStrictFieldRatio_assemble {a : ℝ} {u : Address}
    (z : (ℕ → TscMarkedStep) × ReproductionField)
    (hu : criticalSpineAddress (fun j => (z.1 j).2) u.length = u) :
    tscStrictFieldRatio H a u (tscAssemble z).1 =
      tscStrictPrefixWeight H a u.length (tscStrictMarkSequenceIncrements z.1) := by
  have hpre (k : ℕ) (hk : k ≤ u.length) :
      a - position 0 (tscAssemble z).1 (u.take k) =
        walkPositions a (tscStrictMarkSequenceIncrements z.1) k := by
    change a - position 0 (tscSpinalField z.1 z.2) (u.take k) =
      walkPositions a (fun j => -tscMarkedIncrement (z.1 j)) k
    rw [← hu, take_criticalSpineAddress _ hk, tscStrict_walkPositions_neg,
      tsc_position_spine]
  have hs : (∀ k ≤ u.length, position 0 (tscAssemble z).1 (u.take k) < a) ↔
      ∀ k ≤ u.length, 0 < walkPositions a (tscStrictMarkSequenceIncrements z.1) k := by
    constructor <;> intro h k hk
    · have hp := hpre k hk
      rw [← hp]
      exact sub_pos.mpr (h k hk)
    · have hp := hpre k hk
      exact sub_pos.mp (hp ▸ h k hk)
  have hend := hpre u.length le_rfl
  rw [List.take_of_length_le le_rfl] at hend
  unfold tscStrictFieldRatio tscStrictPrefixWeight
  rw [← hend]
  exact if_congr hs rfl rfl

private theorem tscStrict_tiltedLaw_outside_selected_measure
    (hI : exponentialIntensity R ρ = 1) (u : Address) :
    let E : Set CriticalMarkedField := {m | criticalSpineAddress m.2 u.length = u}
    ((tscTiltedLaw R ρ hI).restrict E).map (tscOutsideField u ∘ Prod.fst) =
      ((fieldLaw R).withDensity
        (fun ω => tscVertexWeight ρ 0 u.length ω u)).map (tscOutsideField u) := by
  intro E
  refine Measure.ext fun B hB => ?_
  have hout := measurable_tscOutsideField u
  rw [Measure.map_apply (hout.comp measurable_fst) hB,
    Measure.restrict_apply ((hout.comp measurable_fst) hB),
    Measure.map_apply hout hB, withDensity_apply _ (hout hB)]
  exact tsc_tiltedLaw_selection_outside hI 0 u B hB

private theorem tscStrict_outside_raw (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hhpos : ∀ y, 0 < y → 0 < H y) (hnorm : TscStrictNorm R ρ H)
    {x : ℝ} (hx : 0 < x) (u : Address) (n : ℕ)
    (hu : u.length = n + 1) (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
    tscStrictAssembledLaw R ρ H hI hhm hnorm x (tscStrictOutsideSelectionEvent u B) =
      ∫⁻ ω in tscOutsideField u ⁻¹' B,
        tscVertexWeight ρ 0 u.length ω u * tscStrictFieldRatio H x u ω ∂fieldLaw R := by
  let _ := tscMarkedStepLaw_probability hI
  let μ := fieldLaw R
  let T := (Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod μ
  let E : Set CriticalMarkedField := {m | criticalSpineAddress m.2 u.length = u}
  let g : CriticalMarkedField → TscOutside u → Reproduction := tscOutsideField u ∘ Prod.fst
  let w := tscStrictFieldRatio H x u ∘ tscExtendOutside u
  have hg : Measurable g := (measurable_tscOutsideField u).comp measurable_fst
  have hw : Measurable w :=
    (measurable_tscStrictFieldRatio hhm x u).comp (measurable_tscExtendOutside u)
  let F := tscStrictOutsideSelectionEvent u B
  have hF : MeasurableSet F := measurableSet_tscStrictOutsideSelectionEvent u hB
  calc
    _ = ∫⁻ z in tscAssemble ⁻¹' F,
        tscStrictPrefixWeight H x u.length (tscStrictMarkSequenceIncrements z.1) ∂T :=
      tscStrict_outsideSelection_prefixWeight hI hhm hhpos hnorm hx u n hu B hB
    _ = ∫⁻ z in tscAssemble ⁻¹' F, (w ∘ g) (tscAssemble z) ∂T := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_tscAssemble hF)] with z hz
      have he : criticalSpineAddress (fun j => (z.1 j).2) u.length = u := hz.2
      exact (tscStrictFieldRatio_assemble z he).symm.trans
        (tscStrictFieldRatio_extendOutside x u (tscAssemble z).1).symm
    _ = ∫⁻ m in F, (w ∘ g) m ∂tscTiltedLaw R ρ hI := by
      rw [tscTiltedLaw, Measure.restrict_map measurable_tscAssemble hF,
        lintegral_map (hw.comp hg) measurable_tscAssemble]
    _ = ∫⁻ b in B, w b ∂((tscTiltedLaw R ρ hI).restrict E).map g := by
      have hF' : F = g ⁻¹' B ∩ E := rfl
      rw [hF', ← Measure.restrict_restrict (hg hB), Measure.restrict_map hg hB,
        lintegral_map hw hg]
      rfl
    _ = ∫⁻ b in B, w b ∂(μ.withDensity
          (fun ω => tscVertexWeight ρ 0 u.length ω u)).map (tscOutsideField u) := by
      rw [tscStrict_tiltedLaw_outside_selected_measure hI u]
    _ = _ := by
      rw [Measure.restrict_map (measurable_tscOutsideField u) hB,
        lintegral_map hw (measurable_tscOutsideField u), restrict_withDensity
          (measurable_tscOutsideField u hB)]
      have hTilt : Measurable (fun ω => tscVertexWeight ρ 0 u.length ω u) := by
        unfold tscVertexWeight
        apply Measurable.ite
        · simpa using (measurableSet_present u).preimage measurable_tree
        · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul ((measurable_position 0 u).sub_const 0)))
        · exact measurable_const
      have hW : Measurable (fun ω => w (tscOutsideField u ω)) :=
        hw.comp (measurable_tscOutsideField u)
      rw [lintegral_withDensity_eq_lintegral_mul _ hTilt hW]
      exact lintegral_congr fun ω => congrArg (_ * ·) (tscStrictFieldRatio_extendOutside x u ω)

private theorem tscStrict_selection_outside (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hhpos : ∀ y, 0 < y → 0 < H y) (hnorm : TscStrictNorm R ρ H)
    {a : ℝ} (ha : 0 < a) (u : Address)
    (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
    tscStrictAssembledLaw R ρ H hI hhm hnorm a (tscStrictOutsideSelectionEvent u B) =
      ∫⁻ ω in tscOutsideField u ⁻¹' B,
        tscVertexWeight ρ 0 u.length ω u * tscStrictFieldRatio H a u ω ∂fieldLaw R := by
  cases u with
  | nil =>
    change tscStrictAssembledLaw R ρ H hI hhm hnorm a (tscStrictOutsideSelectionEvent [] B) =
      ∫⁻ ω in tscOutsideField [] ⁻¹' B, tscVertexWeight ρ 0 0 ω [] *
        tscStrictFieldRatio H a [] ω ∂fieldLaw R
    let _ := tscStrictAssembledLaw_probability hI hhm hnorm a
    let b : TscOutside ([] : Address) → Reproduction := tscOutsideField [] criticalEmptyField
    have hb (ω : ReproductionField) : tscOutsideField [] ω = b := by
      funext v
      exact (v.property List.nil_prefix).elim
    have hW : (fun ω : ReproductionField => tscVertexWeight ρ 0 0 ω [] *
        tscStrictFieldRatio H a [] ω) = 1 := by
      funext ω
      have hR := hhpos a ha
      simp [tscVertexWeight, tscStrictFieldRatio, ha, hR.ne']
    rw [hW]
    by_cases h : b ∈ B
    · have hpre : tscOutsideField ([] : Address) ⁻¹' B = Set.univ := by
        ext ω
        change tscOutsideField [] ω ∈ B ↔ True
        simpa only [hb] using iff_true_intro h
      rw [hpre]
      simp [tscStrictOutsideSelectionEvent, hb, h, criticalSpineAddress, Pi.one_def]
    · have hpre : tscOutsideField ([] : Address) ⁻¹' B = ∅ := by
        ext ω
        change tscOutsideField [] ω ∈ B ↔ False
        simpa only [hb] using iff_false_intro h
      rw [hpre]
      simp [tscStrictOutsideSelectionEvent, hb, h, criticalSpineAddress]
  | cons j u =>
    exact tscStrict_outside_raw hI hhm hhpos hnorm ha (j :: u) u.length List.length_cons B hB

private theorem tscStrict_generation_selection (hI : exponentialIntensity R ρ = 1)
    (hhm : Measurable H) (hhpos : ∀ y, 0 < y → 0 < H y) (hnorm : TscStrictNorm R ρ H)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    tscStrictAssembledLaw R ρ H hI hhm hnorm a
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, tscVertexWeight ρ 0 n ω u *
        (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
          ENNReal.ofReal (H (a - position 0 ω u) / H a) else 0) ∂fieldLaw R := by
  by_cases hu : u.length = n
  · subst n
    obtain ⟨B, hB, rfl⟩ := hA
    let g := criticalGenerationRestriction u.length ∘ tscExtendOutside u
    have hg : Measurable g := (measurable_tscGenerationRestriction u.length).comp
      (measurable_tscExtendOutside u)
    have hpre : tscOutsideField u ⁻¹' (g ⁻¹' B) =
        criticalGenerationRestriction u.length ⁻¹' B := by
      ext ω
      change criticalGenerationRestriction u.length
        (tscExtendOutside u (tscOutsideField u ω)) ∈ B ↔ _
      rw [tsc_generationRestriction_extendOutside]
      rfl
    have h := tscStrict_selection_outside hI hhm hhpos hnorm ha u (g ⁻¹' B) (hg hB)
    simp only [tscStrictOutsideSelectionEvent, ← Set.mem_preimage (f := tscOutsideField u),
      hpre] at h
    simpa only [tscVertexWeight, tscStrictFieldRatio] using h
  · have hset : {m : CriticalMarkedField |
        m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hm⟩
      exact hu (hm ▸ length_criticalSpineAddress m.2 n)
    simp [hset, hu, tscVertexWeight]

/-- Strict upper-barrier selection from a strictly killed harmonic reflected weight. -/
private theorem tsc_exists_strictUpper (hI : exponentialIntensity R ρ = 1)
    (hh : TscStrictHarmonic ((tiltedStepLaw R ρ).map (fun z => -z)) H) (a : ℝ) (ha : 0 < a) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[criticalGenerationMeasurableSpace n] A →
        Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
          ∫⁻ ω in A, tscVertexWeight ρ 0 n ω u *
            (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
              ENNReal.ofReal (H (a - position 0 ω u) / H a) else 0) ∂fieldLaw R := by
  have hnorm : TscStrictNorm R ρ H := tscStrict_norm hh
  exact ⟨tscStrictAssembledLaw R ρ H hI hh.1 hnorm a,
    tscStrictAssembledLaw_probability hI hh.1 hnorm a,
    fun n u A hA => tscStrict_generation_selection hI hh.1 hh.2.1 hnorm ha n u A hA⟩

end BGW.BranchingRandomWalk
