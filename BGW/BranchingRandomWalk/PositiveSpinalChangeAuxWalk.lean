/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.TiltedSpinalChange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase

/-!
# Killed Doob walks

A weight, positive on `[0, ∞)`, that normalizes the killed Doob ratio of a step law biases every
step taken from a nonnegative position. The Ionescu-Tulcea trajectory of the biased steps has
finite-prefix densities equal to the normalized terminal weight on nonnegative paths. They give
the harmonic transform, the finite-history transition and the transformed crossing of the walk.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability

variable {S : Type*} [MeasurableSpace S]

/-! ### The killed Doob ratio -/

private def pscRatio (h : ℝ → ℝ) (y z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 ≤ y + z then h (y + z) / h y else 0)

private theorem measurable_pscRatio {h : ℝ → ℝ} (hhm : Measurable h) :
    Measurable (fun p : ℝ × ℝ => pscRatio h p.1 p.2) := by
  apply ENNReal.measurable_ofReal.comp
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  exact Measurable.ite (measurableSet_le measurable_const hadd)
    ((hhm.comp hadd).div (hhm.comp measurable_fst)) measurable_const

/-- The killed integral identity of a killed-harmonic weight normalizes the Doob ratio. -/
private theorem psc_norm {μ : Measure ℝ} {h : ℝ → ℝ} (hh : IsKilledHarmonic μ h) {y : ℝ}
    (hy : 0 ≤ y) : ∫⁻ z, pscRatio h y z ∂μ = 1 := by
  have hpos := hh.2.2.1 y hy
  have hpt (z : ℝ) : pscRatio h y z =
      ENNReal.ofReal (if 0 ≤ y + z then h (y + z) else 0) * (ENNReal.ofReal (h y))⁻¹ := by
    unfold pscRatio
    split_ifs with hz
    · rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
    · simp
  have hne : ENNReal.ofReal (h y) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  simp_rw [hpt]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hne), hh.2.2.2.1 y hy]
  exact ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top

/-- The killed Doob increment kernel, with the same body as `positiveWalkKernel`. -/
private def pscWalkKernel (μ : Measure ℝ) (h : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  if 0 ≤ y then μ.withDensity fun z => ENNReal.ofReal
    (if 0 ≤ y + z then h (y + z) / h y else 0) else 0

private theorem psc_measurable_walkKernel (μ : Measure ℝ) [SFinite μ] {h : ℝ → ℝ}
    (hhm : Measurable h) : Measurable (pscWalkKernel μ h) := by
  unfold pscWalkKernel
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) _ measurable_const
  apply measurable_tsc_withDensity
  exact measurable_pscRatio hhm

/-- A killed Doob walk: a probability law of steps with a measurable increment, and a weight which
is positive on `[0, ∞)` and normalizes the killed Doob ratio of the increment law there. -/
private structure PscData (S : Type*) [MeasurableSpace S] where
  ν : Measure S
  prob : IsProbabilityMeasure ν
  inc : S → ℝ
  measurable_inc : Measurable inc
  h : ℝ → ℝ
  measurable_h : Measurable h
  pos : ∀ y, 0 ≤ y → 0 < h y
  norm : ∀ y, 0 ≤ y → ∫⁻ z, pscRatio h y z ∂ν.map inc = 1

private local instance pscData_prob (D : PscData S) : IsProbabilityMeasure D.ν := D.prob

/-- The killed Doob walk with real steps driven by a killed-harmonic weight. -/
private def pscRealData (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ → ℝ)
    (hh : IsKilledHarmonic μ h) : PscData ℝ where
  ν := μ
  prob := inferInstance
  inc := id
  measurable_inc := measurable_id
  h := h
  measurable_h := hh.1
  pos := hh.2.2.1
  norm := fun y hy => by rw [Measure.map_id]; exact psc_norm hh hy

/-! ### The biased steps and their trajectory -/

private def pscStepLaw (D : PscData S) (y : ℝ) : Measure S :=
  if 0 ≤ y then D.ν.withDensity (fun p => pscRatio D.h y (D.inc p)) else D.ν

private theorem measurable_pscRatio_left (D : PscData S) (y : ℝ) :
    Measurable (pscRatio D.h y) :=
  (measurable_pscRatio D.measurable_h).comp (measurable_const.prodMk measurable_id)

private theorem measurable_pscStepLaw (D : PscData S) : Measurable (pscStepLaw D) := by
  unfold pscStepLaw
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) _ measurable_const
  apply measurable_tsc_withDensity
  exact (measurable_pscRatio D.measurable_h).comp
    (measurable_fst.prodMk (D.measurable_inc.comp measurable_snd))

private theorem pscStepLaw_map_increment (D : PscData S) {y : ℝ} (hy : 0 ≤ y) :
    (pscStepLaw D y).map D.inc = pscWalkKernel (D.ν.map D.inc) D.h y := by
  refine Measure.ext fun A hA => ?_
  have hw := measurable_pscRatio_left D y
  rw [pscWalkKernel, ite_eq_left hy, pscStepLaw, ite_eq_left hy,
    Measure.map_apply D.measurable_inc hA,
    withDensity_apply _ (D.measurable_inc hA), withDensity_apply _ hA,
    ← lintegral_map hw D.measurable_inc, ← Measure.restrict_map D.measurable_inc hA]
  rfl

private theorem pscStepLaw_probability (D : PscData S) (y : ℝ) :
    IsProbabilityMeasure (pscStepLaw D y) := by
  by_cases hy : 0 ≤ y
  · refine ⟨?_⟩
    rw [pscStepLaw, ite_eq_left hy, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_map (measurable_pscRatio_left D y) D.measurable_inc]
    exact D.norm y hy
  · rw [pscStepLaw, ite_eq_right hy]
    exact D.prob

private def pscHistoryPosition (D : PscData S) (x : ℝ) {n : ℕ} (η : Finset.Iic n → S) : ℝ :=
  x + ∑ i : Finset.Iic n, D.inc (η i)

private theorem measurable_pscHistoryPosition (D : PscData S) (x : ℝ) (n : ℕ) :
    Measurable (pscHistoryPosition D x (n := n)) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    D.measurable_inc.comp (measurable_pi_apply i))

private def pscHistoryKernel (D : PscData S) (x : ℝ) (n : ℕ) :
    Kernel (Finset.Iic n → S) S :=
  ⟨fun η => pscStepLaw D (pscHistoryPosition D x η),
    (measurable_pscStepLaw D).comp (measurable_pscHistoryPosition D x n)⟩

private local instance pscHistoryIsMarkov (D : PscData S) (x : ℝ) (n : ℕ) :
    IsMarkovKernel (pscHistoryKernel D x n) :=
  ⟨fun η => pscStepLaw_probability D (pscHistoryPosition D x η)⟩

private def pscSequenceLaw (D : PscData S) (x : ℝ) : Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ => S) (pscStepLaw D x) (pscHistoryKernel D x)

private theorem pscSequenceLaw_probability (D : PscData S) (x : ℝ) :
    IsProbabilityMeasure (pscSequenceLaw D x) := by
  let _ := pscStepLaw_probability D x
  unfold pscSequenceLaw
  infer_instance

/-! ### Finite-prefix densities -/

private def pscPrefixWeight (h : ℝ → ℝ) (x : ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ≥0∞ :=
  if ∀ k ≤ n, 0 ≤ walkPositions x w k then ENNReal.ofReal (h (walkPositions x w n) / h x)
  else 0

set_option linter.deprecated false in
private theorem pscPrefixWeight_succ (D : PscData S) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (w : ℕ → ℝ) :
    pscPrefixWeight D.h x (n + 1) w = pscPrefixWeight D.h x n w *
      (if 0 ≤ walkPositions x w n then pscRatio D.h (walkPositions x w n) (w n) else 1) := by
  have hiff : (∀ k ≤ n + 1, 0 ≤ walkPositions x w k) ↔
      (∀ k ≤ n, 0 ≤ walkPositions x w k) ∧ 0 ≤ walkPositions x w (n + 1) := by
    constructor
    · exact fun hk => ⟨fun k hk' => hk k (hk'.trans (Nat.le_succ n)), hk _ le_rfl⟩
    · intro hk k hk'
      rcases eq_or_lt_of_le hk' with rfl | hlt
      · exact hk.2
      · exact hk.1 k (Nat.le_of_lt_succ hlt)
  by_cases hn : ∀ k ≤ n, 0 ≤ walkPositions x w k
  · have hnow := hn n le_rfl
    by_cases hnext : 0 ≤ walkPositions x w (n + 1)
    · have hbefore : pscPrefixWeight D.h x n w =
          ENNReal.ofReal (D.h (walkPositions x w n) / D.h x) := by
        rw [pscPrefixWeight, ite_eq_left hn]
      have hafter : pscPrefixWeight D.h x (n + 1) w =
          ENNReal.ofReal (D.h (walkPositions x w (n + 1)) / D.h x) := by
        rw [pscPrefixWeight, ite_eq_left (hiff.mpr ⟨hn, hnext⟩)]
      rw [hbefore, hafter, ite_eq_left hnow, pscRatio, ← walkPositions_succ, ite_eq_left hnext]
      have hR (a : ℝ) (ha : 0 ≤ a) : 0 < D.h a := D.pos a ha
      rw [← ENNReal.ofReal_mul (div_nonneg (hR _ hnow).le (hR _ hx).le)]
      congr 1
      field_simp [(hR _ hnow).ne', (hR _ hx).ne']
    · simp [pscPrefixWeight, hiff, hn, hnext, pscRatio, ← walkPositions_succ]
  · simp [pscPrefixWeight, hiff, hn]

private theorem psc_map_withDensity_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (P.withDensity (w ∘ f)).map f = (P.map f).withDensity w := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hf hB, withDensity_apply _ (hf hB),
    withDensity_apply _ hB, Measure.restrict_map hf hB]
  exact (lintegral_map hw hf).symm

private theorem psc_walkPositions_congr {ξ η : ℕ → ℝ} (x : ℝ) (n : ℕ)
    (h : ∀ i < n, ξ i = η i) : walkPositions x ξ n = walkPositions x η n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkPositions_succ, walkPositions_succ, ih (fun i hi => h i (hi.trans n.lt_succ_self)),
      h n n.lt_succ_self]

private abbrev PscHistory (S : Type*) (n : ℕ) := Finset.Iic n → S

private def pscFillIncrements (n : ℕ) (d : Finset.Iic n → ℝ) (k : ℕ) : ℝ :=
  if hk : k ∈ Finset.Iic n then d ⟨k, hk⟩ else 0

private theorem measurable_pscFillIncrements (n : ℕ) : Measurable (pscFillIncrements n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [pscFillIncrements, dite_eq_left hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n)
  · simp only [pscFillIncrements, dite_eq_right hk]
    exact measurable_const

/-- The prefix weight of a history, read from its increments only. -/
private def pscIncrementWeight (h : ℝ → ℝ) (x : ℝ) (n : ℕ) (d : Finset.Iic n → ℝ) : ℝ≥0∞ :=
  pscPrefixWeight h x (n + 1) (pscFillIncrements n d)

private theorem measurable_pscIncrementWeight {h : ℝ → ℝ} (hhm : Measurable h) (x : ℝ)
    (n : ℕ) : Measurable (pscIncrementWeight h x n) := by
  unfold pscIncrementWeight pscPrefixWeight
  have hpos (k : ℕ) : Measurable (fun d : Finset.Iic n → ℝ =>
      walkPositions x (pscFillIncrements n d) k) :=
    (measurable_walkPositions x k).comp (measurable_pscFillIncrements n)
  have hs : MeasurableSet {d : Finset.Iic n → ℝ |
      ∀ k ≤ n + 1, 0 ≤ walkPositions x (pscFillIncrements n d) k} := by
    rw [show {d : Finset.Iic n → ℝ |
        ∀ k ≤ n + 1, 0 ≤ walkPositions x (pscFillIncrements n d) k} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1),
        {d : Finset.Iic n → ℝ | 0 ≤ walkPositions x (pscFillIncrements n d) k} by
      ext d; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hpos k)
  exact Measurable.ite hs (ENNReal.measurable_ofReal.comp
    ((hhm.comp (hpos (n + 1))).div measurable_const)) measurable_const

private def pscHistoryIncrements (D : PscData S) (n : ℕ) (η : PscHistory S n) : ℕ → ℝ :=
  pscFillIncrements n (fun i => D.inc (η i))

private theorem measurable_pscHistoryIncs (D : PscData S) (n : ℕ) :
    Measurable (fun η : PscHistory S n => fun i => D.inc (η i)) :=
  Measurable.of_eval fun i => D.measurable_inc.comp (measurable_pi_apply i)

private theorem measurable_pscHistoryIncrements (D : PscData S) (n : ℕ) :
    Measurable (pscHistoryIncrements D n) :=
  (measurable_pscFillIncrements n).comp (measurable_pscHistoryIncs D n)

private theorem pscHistory_walkPositions (D : PscData S) (x : ℝ) (n k : ℕ) (hk : k ≤ n + 1)
    (ξ : ℕ → S) :
    walkPositions x (pscHistoryIncrements D n (frestrictLe n ξ)) k =
      walkPositions x (fun j => D.inc (ξ j)) k := by
  apply psc_walkPositions_congr
  intro i hi
  have hm : i ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
  simp only [pscHistoryIncrements, pscFillIncrements, dite_eq_left hm, frestrictLe_apply]

private def pscHistoryWeight (D : PscData S) (x : ℝ) (n : ℕ) (η : PscHistory S n) : ℝ≥0∞ :=
  pscIncrementWeight D.h x n (fun i => D.inc (η i))

private theorem measurable_pscHistoryWeight (D : PscData S) (x : ℝ) (n : ℕ) :
    Measurable (pscHistoryWeight D x n) :=
  (measurable_pscIncrementWeight D.measurable_h x n).comp (measurable_pscHistoryIncs D n)

private theorem pscHistoryWeight_prefix (D : PscData S) (x : ℝ) (n : ℕ) (ξ : ℕ → S) :
    pscHistoryWeight D x n (frestrictLe n ξ) =
      pscPrefixWeight D.h x (n + 1) (fun j => D.inc (ξ j)) := by
  change pscPrefixWeight D.h x (n + 1) (pscHistoryIncrements D n (frestrictLe n ξ)) = _
  unfold pscPrefixWeight
  have h (k : ℕ) (hk : k ≤ n + 1) := pscHistory_walkPositions D x n k hk ξ
  have he : (∀ k ≤ n + 1, 0 ≤ walkPositions x
      (pscHistoryIncrements D n (frestrictLe n ξ)) k) ↔
        ∀ k ≤ n + 1, 0 ≤ walkPositions x (fun j => D.inc (ξ j)) k := by
    constructor <;> intro hs k hk
    · simpa only [h k hk] using hs k hk
    · rw [h k hk]
      exact hs k hk
  rw [h (n + 1) le_rfl]
  exact if_congr he rfl rfl

private theorem pscHistoryPosition_prefix (D : PscData S) (x : ℝ) (n : ℕ) (ξ : ℕ → S) :
    pscHistoryPosition D x (frestrictLe n ξ) =
      walkPositions x (fun j => D.inc (ξ j)) (n + 1) := by
  rw [pscHistoryPosition, walkPositions_eq]
  congr 1
  unfold BGW.Probability.RealWalk.partialSum
  rw [Nat.range_succ_eq_Iic]
  exact Finset.sum_coe_sort (Finset.Iic n) (fun i => D.inc (ξ i))

private def pscCompletedRatio (D : PscData S) (x : ℝ) (n : ℕ) (η : PscHistory S n) (p : S) :
    ℝ≥0∞ :=
  if 0 ≤ pscHistoryPosition D x η then
    pscRatio D.h (pscHistoryPosition D x η) (D.inc p) else 1

private theorem measurable_pscCompletedRatio (D : PscData S) (x : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (pscCompletedRatio D x n)) := by
  have hy := (measurable_pscHistoryPosition D x n).comp
    (measurable_fst : Measurable (Prod.fst : PscHistory S n × S → _))
  exact Measurable.ite (measurableSet_le measurable_const hy)
    ((measurable_pscRatio D.measurable_h).comp (hy.prodMk
      (D.measurable_inc.comp measurable_snd))) measurable_const

set_option linter.deprecated false in
private theorem pscHistoryKernel_eq (D : PscData S) (x : ℝ) (n : ℕ) :
    pscHistoryKernel D x n =
      (Kernel.const _ D.ν).withDensity (pscCompletedRatio D x n) := by
  apply Kernel.ext
  intro η
  rw [Kernel.withDensity_apply _ (measurable_pscCompletedRatio D x n), Kernel.const_apply]
  change pscStepLaw D (pscHistoryPosition D x η) =
    D.ν.withDensity (fun p => if 0 ≤ pscHistoryPosition D x η then
      pscRatio D.h (pscHistoryPosition D x η) (D.inc p) else 1)
  by_cases hy : 0 ≤ pscHistoryPosition D x η
  · simp only [pscStepLaw, ite_eq_left hy]
  · simp only [pscStepLaw, ite_eq_right hy]
    exact (withDensity_one (μ := D.ν)).symm

private def pscHistoryAppend (S : Type*) [MeasurableSpace S] (n : ℕ) :
    PscHistory S n × S ≃ᵐ PscHistory S (n + 1) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton (X := fun _ =>
    S) n)).trans (MeasurableEquiv.IicProdIoc (X := fun _ : ℕ => S) (Nat.le_succ n))

private theorem pscHistoryAppend_prefix (n : ℕ) (ξ : ℕ → S) :
    pscHistoryAppend S n (frestrictLe n ξ, ξ (n + 1)) = frestrictLe (n + 1) ξ := by
  funext i
  have hi := Finset.mem_Iic.mp i.property
  by_cases hn : i.val ≤ n
  · simp [pscHistoryAppend, MeasurableEquiv.IicProdIoc, hn, frestrictLe_apply]
    rfl
  · have hie : i.val = n + 1 := by omega
    simp [pscHistoryAppend, MeasurableEquiv.IicProdIoc, MeasurableEquiv.piSingleton,
      frestrictLe_apply, hie]
    rfl

private theorem pscHistoryWeight_append (D : PscData S) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (c : PscHistory S n × S) :
    pscHistoryWeight D x (n + 1) (pscHistoryAppend S n c) =
      pscHistoryWeight D x n c.1 * pscCompletedRatio D x n c.1 c.2 := by
  let ξ (k : ℕ) : S := if hk : k ∈ Finset.Iic n then c.1 ⟨k, hk⟩ else c.2
  have hOld : frestrictLe n ξ = c.1 := by
    funext i
    simp only [frestrictLe_apply, ξ, dite_eq_left i.property]
  have hNew : ξ (n + 1) = c.2 := by simp [ξ]
  have hc : (frestrictLe n ξ, ξ (n + 1)) = c := Prod.ext hOld hNew
  rw [← hc]
  rw [pscHistoryAppend_prefix, pscHistoryWeight_prefix, pscHistoryWeight_prefix,
    pscCompletedRatio, pscHistoryPosition_prefix]
  exact pscPrefixWeight_succ D hx (n + 1) (fun j => D.inc (ξ j))

private theorem psc_traj_prefix_zero (μ : Measure S)
    (κ : (n : ℕ) → Kernel (PscHistory S n) S) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => S) μ κ).map (frestrictLe 0) =
      μ.map (MeasurableEquiv.piUnique _).symm := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  simp

private theorem psc_iid_trajMeasure (ν : Measure S) [IsProbabilityMeasure ν] :
    Measure.infinitePi (fun _ : ℕ => ν) =
      Kernel.trajMeasure (X := fun _ => S) ν (fun _ => Kernel.const _ ν) := by
  calc
    _ = Measure.infinitePiNat (fun _ : ℕ => ν) :=
      (Measure.isProjectiveLimit_infinitePi _).unique (Measure.isProjectiveLimit_infinitePiNat _)
    _ = _ := by
      rw [Measure.infinitePiNat, Kernel.trajMeasure]
      congr 1
      exact (measurePreserving_piUnique (fun _ : Finset.Iic (0 : ℕ) => ν)).symm.map_eq.symm

set_option linter.deprecated false in
/-- Every finite prefix of the Doob trajectory has the normalized terminal-weight density with
respect to the independent steps. -/
private theorem psc_prefix_density (D : PscData S) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (pscSequenceLaw D x).map (frestrictLe n) =
      ((Measure.infinitePi fun _ : ℕ => D.ν).map (frestrictLe n)).withDensity
        (pscHistoryWeight D x n) := by
  let _ := pscStepLaw_probability D x
  induction n with
  | zero =>
    change (Kernel.trajMeasure (X := fun _ => S) (pscStepLaw D x)
      (pscHistoryKernel D x)).map (frestrictLe 0) = _
    rw [psc_iid_trajMeasure, psc_traj_prefix_zero, psc_traj_prefix_zero,
      pscStepLaw, ite_eq_left hx]
    rw [← psc_map_withDensity_comp _ (MeasurableEquiv.piUnique _).symm.measurable
      (measurable_pscHistoryWeight D x 0)]
    have hD (p : S) :
        pscHistoryWeight D x 0 ((MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          S)).symm p) = pscRatio D.h x (D.inc p) := by
      let ξ : ℕ → S := fun _ => p
      have hprefix : (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) =>
          S)).symm p = frestrictLe 0 ξ := rfl
      rw [hprefix, pscHistoryWeight_prefix]
      have hguard : (∀ k ≤ 1, 0 ≤ walkPositions x (fun _ => D.inc p) k) ↔
          0 ≤ x + D.inc p := by
        constructor
        · intro hk
          simpa using hk 1 le_rfl
        · intro hq k hk
          interval_cases k
          · simpa using hx
          · simpa using hq
      unfold pscPrefixWeight pscRatio
      by_cases hq : 0 ≤ x + D.inc p
      · rw [ite_eq_left (hguard.mpr hq), ite_eq_left hq]
        simp [ξ]
      · rw [ite_eq_right (fun hk => hq (hguard.mp hk)), ite_eq_right hq, ENNReal.ofReal_zero]
    rw [show (pscHistoryWeight D x 0 ∘ (MeasurableEquiv.piUnique _).symm) =
      (fun p => pscRatio D.h x (D.inc p)) from funext hD]
  | succ n ih =>
    let f (ξ : ℕ → S) := (frestrictLe n ξ, ξ (n + 1))
    have hf : Measurable f := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    let e := pscHistoryAppend S n
    have he : (frestrictLe (π := fun _ => S) (n + 1)) = e ∘ f :=
      funext fun ξ => (pscHistoryAppend_prefix n ξ).symm
    have hP := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => S) (μ₀ := pscStepLaw D x) (κ := pscHistoryKernel D x) (a := n)
    have hJ := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => S) (μ₀ := D.ν) (κ := fun _ => Kernel.const _ D.ν) (a := n)
    change (pscSequenceLaw D x).map (frestrictLe n) ⊗ₘ pscHistoryKernel D x n =
        (pscSequenceLaw D x).map f at hP
    rw [← psc_iid_trajMeasure] at hJ
    let P := Measure.infinitePi (fun _ : ℕ => D.ν)
    change P.map (frestrictLe n) ⊗ₘ Kernel.const _ D.ν = P.map f at hJ
    rw [he, ← Measure.map_map e.measurable hf, ← Measure.map_map e.measurable hf,
      ← hP, ← hJ, ih, pscHistoryKernel_eq]
    let _ : IsSFiniteKernel ((Kernel.const (PscHistory S n) D.ν).withDensity
      (pscCompletedRatio D x n)) := by
      rw [← pscHistoryKernel_eq]
      infer_instance
    rw [Measure.withDensity_compProd_withDensity (measurable_pscHistoryWeight D x n)
      (measurable_pscCompletedRatio D x n), ← psc_map_withDensity_comp _
      e.measurable (measurable_pscHistoryWeight D x (n + 1))]
    have hW : (fun c => pscHistoryWeight D x n c.1 * pscCompletedRatio D x n c.1 c.2) =
        pscHistoryWeight D x (n + 1) ∘ e :=
      funext fun c => (pscHistoryWeight_append D hx n c).symm
    rw [hW]

/-! ### The harmonic transform of the increments -/

private def pscIncrementSeq (D : PscData S) (ξ : ℕ → S) (n : ℕ) : ℝ := D.inc (ξ n)

private theorem measurable_pscIncrementSeq (D : PscData S) : Measurable (pscIncrementSeq D) :=
  Measurable.of_eval fun n => D.measurable_inc.comp (measurable_pi_apply n)

private def pscIncrements (D : PscData S) (x : ℝ) : Measure (ℕ → ℝ) :=
  (pscSequenceLaw D x).map (pscIncrementSeq D)

private theorem pscIncrements_probability (D : PscData S) (x : ℝ) :
    IsProbabilityMeasure (pscIncrements D x) := by
  let _ := pscSequenceLaw_probability D x
  unfold pscIncrements
  infer_instance

private theorem pscHistoryWeight_finite (D : PscData S) (x : ℝ) (n : ℕ) (η : PscHistory S n) :
    pscHistoryWeight D x n η ≠ ⊤ := by
  unfold pscHistoryWeight pscIncrementWeight pscPrefixWeight
  split_ifs <;> simp

private theorem psc_infinitePi_increments (D : PscData S) :
    (Measure.infinitePi fun _ : ℕ => D.ν).map (pscIncrementSeq D) =
      Measure.infinitePi fun _ : ℕ => D.ν.map D.inc :=
  Measure.infinitePi_map_pi (μ := fun _ : ℕ => D.ν) (f := fun _ => D.inc)
    (fun _ => D.measurable_inc)

/-- The increments of the Doob trajectory satisfy the finite-horizon harmonic transform. -/
private theorem psc_walk_transform (D : PscData S) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : D.ν.map D.inc = μ) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) (g : (Fin (n + 1) → ℝ) → ℝ) (hg : Measurable g) :
    ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂pscIncrements D x =
      (∫ ξ, (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then D.h (walkPositions x ξ n) else 0) *
          g (fun i : Fin (n + 1) => walkPositions x ξ i.val)
        ∂Measure.infinitePi (fun _ : ℕ => μ)) / D.h x := by
  subst hμ
  let _ := pscIncrements_probability D x
  have hR : 0 < D.h x := D.pos x hx
  cases n with
  | zero =>
    simp [hx, integral_const, hR.ne']
  | succ n =>
    let F (ξ : ℕ → ℝ) : Fin (n + 2) → ℝ := fun i => walkPositions x ξ i.val
    let H (p : PscHistory S n) : ℝ := g (F (pscHistoryIncrements D n p))
    have hF : Measurable F := Measurable.of_eval fun i => measurable_walkPositions x i.val
    have hH : Measurable H := hg.comp (hF.comp (measurable_pscHistoryIncrements D n))
    have hfac (ξ : ℕ → S) :
        H (frestrictLe n ξ) = g (F (pscIncrementSeq D ξ)) := by
      change g (F (pscHistoryIncrements D n (frestrictLe n ξ))) =
        g (F (pscIncrementSeq D ξ))
      apply congrArg g
      funext i
      exact pscHistory_walkPositions D x n _ (Nat.le_of_lt_succ i.isLt) ξ
    have hmain (ξ : ℕ → ℝ) : (pscPrefixWeight D.h x (n + 1) ξ).toReal =
        (if ∀ k ≤ n + 1, 0 ≤ walkPositions x ξ k then
          D.h (walkPositions x ξ (n + 1)) else 0) / D.h x := by
      unfold pscPrefixWeight
      split_ifs with hk
      · exact ENNReal.toReal_ofReal (div_nonneg (D.pos _ (hk _ le_rfl)).le hR.le)
      · simp
    let P := Measure.infinitePi (fun _ : ℕ => D.ν)
    let μ := Measure.infinitePi (fun _ : ℕ => D.ν.map D.inc)
    let w (ξ : ℕ → ℝ) := (pscPrefixWeight D.h x (n + 1) ξ).toReal
    have hw : Measurable w := by
      unfold w pscPrefixWeight
      apply Measurable.ennreal_toReal
      have hp (k : ℕ) : Measurable (fun ξ => walkPositions x ξ k) :=
        measurable_walkPositions x k
      apply Measurable.ite
      · rw [show {ξ : ℕ → ℝ | ∀ k ≤ n + 1, 0 ≤ walkPositions x ξ k} =
          ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1), {ξ | 0 ≤ walkPositions x ξ k} by ext ξ; simp]
        exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          measurableSet_le measurable_const (hp k)
      · exact ENNReal.measurable_ofReal.comp
          ((D.measurable_h.comp (hp (n + 1))).div measurable_const)
      · exact measurable_const
    calc
      _ = ∫ ξ, g (F (pscIncrementSeq D ξ)) ∂pscSequenceLaw D x :=
        integral_map (measurable_pscIncrementSeq D).aemeasurable
          (hg.comp hF).aestronglyMeasurable
      _ = ∫ p, H p ∂(pscSequenceLaw D x).map (frestrictLe n) := by
        rw [integral_map (measurable_frestrictLe _).aemeasurable hH.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun ξ => (hfac ξ).symm)
      _ = ∫ η, (pscHistoryWeight D x n η).toReal * H η ∂P.map (frestrictLe n) := by
        rw [psc_prefix_density D hx n]
        exact integral_withDensity_eq_integral_toReal_smul (measurable_pscHistoryWeight D x n)
          (ae_of_all _ fun η => lt_top_iff_ne_top.mpr (pscHistoryWeight_finite D x n η)) _
      _ = ∫ ξ, w (pscIncrementSeq D ξ) * g (F (pscIncrementSeq D ξ)) ∂P := by
        have hm := (measurable_pscHistoryWeight D x n).ennreal_toReal.mul hH
        rw [integral_map (measurable_frestrictLe _).aemeasurable hm.aestronglyMeasurable]
        apply integral_congr_ae
        exact ae_of_all _ fun ξ => by
          change (pscHistoryWeight D x n (frestrictLe n ξ)).toReal * H (frestrictLe n ξ) =
            w (pscIncrementSeq D ξ) * g (F (pscIncrementSeq D ξ))
          rw [hfac, pscHistoryWeight_prefix]
          rfl
      _ = ∫ ξ, w ξ * g (F ξ) ∂μ := by
        rw [show μ = P.map (pscIncrementSeq D) from (psc_infinitePi_increments D).symm]
        exact (integral_map (measurable_pscIncrementSeq D).aemeasurable
          (hw.mul (hg.comp hF)).aestronglyMeasurable).symm
      _ = _ := by
        simp_rw [w, hmain, div_mul_eq_mul_div]
        rw [integral_div]

/-! ### Almost-sure properties of the trajectory -/

/-- An almost-sure property of one independent step holds at every step of the trajectory. -/
private theorem ae_pscSequenceLaw_step (D : PscData S) {x : ℝ} (hx : 0 ≤ x)
    {B : Set S} (hB : MeasurableSet B) (hν : ∀ᵐ p ∂D.ν, p ∈ B) :
    ∀ᵐ ξ ∂pscSequenceLaw D x, ∀ n, ξ n ∈ B := by
  rw [ae_all_iff]
  intro n
  let i : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have he : Measurable (fun η : PscHistory S n => η i) := measurable_pi_apply i
  have hvalid : MeasurableSet {η : PscHistory S n | η i ∈ B} := hB.preimage he
  have hrestrict : Measurable (frestrictLe n : (ℕ → S) → PscHistory S n) :=
    measurable_frestrictLe _
  let T := Measure.infinitePi (fun _ : ℕ => D.ν)
  have heval := measurePreserving_eval_infinitePi (fun _ : ℕ => D.ν) n
  have hT : ∀ᵐ ξ ∂T, ξ n ∈ B := heval.quasiMeasurePreserving.ae hν
  have hTr : ∀ᵐ η ∂T.map (frestrictLe n), η i ∈ B :=
    (ae_map_iff hrestrict.aemeasurable hvalid).mpr hT
  have hPr : ∀ᵐ η ∂(pscSequenceLaw D x).map (frestrictLe n), η i ∈ B := by
    rw [psc_prefix_density D hx n]
    exact (withDensity_absolutelyContinuous _ _) hTr
  exact (ae_map_iff hrestrict.aemeasurable hvalid).mp hPr

private theorem ae_pscSequenceLaw_nonnegative (D : PscData S) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ξ ∂pscSequenceLaw D x, ∀ n, 0 ≤ walkPositions x (pscIncrementSeq D ξ) n := by
  rw [ae_all_iff]
  intro n
  cases n with
  | zero => simp [hx]
  | succ n =>
    have hset : MeasurableSet {p : PscHistory S n |
        0 ≤ walkPositions x (pscHistoryIncrements D n p) (n + 1)} :=
      measurableSet_le measurable_const
        ((measurable_walkPositions x (n + 1)).comp (measurable_pscHistoryIncrements D n))
    have hpos : ∀ᵐ p ∂(pscSequenceLaw D x).map (frestrictLe n),
        0 ≤ walkPositions x (pscHistoryIncrements D n p) (n + 1) := by
      rw [psc_prefix_density D hx n,
        ae_withDensity_iff (measurable_pscHistoryWeight D x n)]
      filter_upwards with p hp
      by_contra hneg
      have hkill : ¬ ∀ k ≤ n + 1, 0 ≤ walkPositions x (pscHistoryIncrements D n p) k :=
        fun hk => hneg (hk _ le_rfl)
      apply hp
      rw [show pscHistoryWeight D x n p =
          pscPrefixWeight D.h x (n + 1) (pscHistoryIncrements D n p) from rfl,
        pscPrefixWeight, ite_eq_right hkill]
    filter_upwards [(ae_map_iff (measurable_frestrictLe n).aemeasurable hset).mp hpos] with ξ hξ
    have hw := pscHistory_walkPositions D x n (n + 1) le_rfl ξ
    rw [hw] at hξ
    exact hξ

/-! ### The finite-history transition -/

private def pscFillHistory (n : ℕ) (η : PscHistory S n) (k : ℕ) : S :=
  if hk : k ∈ Finset.Iic n then η ⟨k, hk⟩ else η ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩

private theorem measurable_pscFillHistory (n : ℕ) :
    Measurable (pscFillHistory (S := S) n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [pscFillHistory, dite_eq_left hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n)
  · simp only [pscFillHistory, dite_eq_right hk]
    exact measurable_pi_apply _

private def pscPositionRow (D : PscData S) (n : ℕ) (V : Fin (n + 1) → ℝ) :
    Measure ((Fin (n + 1) → ℝ) × ℝ) :=
  (pscWalkKernel (D.ν.map D.inc) D.h (V (Fin.last n))).map (fun z => (V, V (Fin.last n) + z))

private theorem pscPositionRow_measurable (D : PscData S) (n : ℕ) :
    Measurable (pscPositionRow D n) := by
  let y (V : Fin (n + 1) → ℝ) := V (Fin.last n)
  let κ : Kernel (Fin (n + 1) → ℝ) S :=
    ⟨fun V => pscStepLaw D (y V), (measurable_pscStepLaw D).comp (measurable_pi_apply _)⟩
  let _ : IsMarkovKernel κ := ⟨fun V => pscStepLaw_probability D (y V)⟩
  let f (p : (Fin (n + 1) → ℝ) × S) := (p.1, y p.1 + D.inc p.2)
  have hf : Measurable f := measurable_fst.prodMk
    (((measurable_pi_apply _).comp measurable_fst).add
      (D.measurable_inc.comp measurable_snd))
  have he : pscPositionRow D n = fun V =>
      if 0 ≤ y V then ((Kernel.id ×ₖ κ).map f) V else 0 := by
    funext V
    by_cases hV : 0 ≤ y V
    · have hg : Measurable (fun z : ℝ => (V, V (Fin.last n) + z)) :=
        measurable_const.prodMk (measurable_const.add measurable_id)
      rw [ite_eq_left hV, Kernel.map_apply _ hf, pscPositionRow,
        ← pscStepLaw_map_increment D hV, Measure.map_map hg D.measurable_inc]
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply hf hA, Kernel.id_prod_apply' κ V (hf hA), Measure.map_apply
        (hg.comp D.measurable_inc) hA]
      rfl
    · simp [pscPositionRow, pscWalkKernel, y, hV]
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply _))
    (Kernel.measurable _) measurable_const

/-- The positions of the Doob increments follow the killed Doob increment kernel. -/
private theorem psc_walk_transition (D : PscData S) {μ : Measure ℝ} (hμ : D.ν.map D.inc = μ)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (pscIncrements D x).map
        (fun ξ => (fun i : Fin (n + 1) => walkPositions x ξ i.val, walkPositions x ξ (n + 1))) =
      ((pscIncrements D x).map (fun ξ (i : Fin (n + 1)) => walkPositions x ξ i.val)).bind
        fun V => (pscWalkKernel μ D.h (V (Fin.last n))).map
          (fun z => (V, V (Fin.last n) + z)) := by
  subst hμ
  show _ = Measure.bind _ (pscPositionRow D n)
  let R := pscSequenceLaw D x
  let _ := pscSequenceLaw_probability D x
  let _ := pscStepLaw_probability D x
  let H (n : ℕ) (ξ : ℕ → ℝ) (i : Fin (n + 1)) := walkPositions x ξ i.val
  have hH (n : ℕ) : Measurable (H n) :=
    Measurable.of_eval fun i => measurable_walkPositions x i.val
  change ((R.map (pscIncrementSeq D)).map
      (fun ξ => (H n ξ, walkPositions x ξ (n + 1)))) =
    ((R.map (pscIncrementSeq D)).map (H n)).bind (pscPositionRow D n)
  rw [Measure.map_map ((hH n).prodMk (measurable_walkPositions x (n + 1)))
    (measurable_pscIncrementSeq D),
    Measure.map_map (hH n) (measurable_pscIncrementSeq D)]
  cases n with
  | zero =>
    let V : Fin 1 → ℝ := fun _ => x
    have hV : H 0 ∘ pscIncrementSeq D = fun _ => V := by
      funext ξ i
      simp [H, V]
    rw [hV, Measure.map_const, measure_univ, one_smul,
      Measure.dirac_bind (pscPositionRow_measurable D 0)]
    have h0 : R.map (fun ξ => ξ 0) = pscStepLaw D x := by
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => S)
      change R.map (e ∘ frestrictLe 0) = _
      rw [← Measure.map_map e.measurable (measurable_frestrictLe 0)]
      change ((Kernel.trajMeasure (X := fun _ => S)
        (pscStepLaw D x) (pscHistoryKernel D x)).map (frestrictLe 0)).map e = _
      rw [psc_traj_prefix_zero, Measure.map_map e.measurable e.symm.measurable,
        show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
    let g (z : ℝ) := (V, x + z)
    have hg : Measurable g := measurable_const.prodMk (measurable_const.add measurable_id)
    have hfun : (fun ξ => (H 0 ξ, walkPositions x ξ 1)) ∘ pscIncrementSeq D =
        (g ∘ D.inc) ∘ (fun ξ => ξ 0) := by
      funext ξ
      exact Prod.ext (congrFun hV ξ) (by simp [g, pscIncrementSeq])
    rw [hfun, ← Measure.map_map (hg.comp D.measurable_inc) (measurable_pi_apply 0),
      h0, ← Measure.map_map hg D.measurable_inc, pscStepLaw_map_increment D hx]
    rfl
  | succ a =>
    let V (η : PscHistory S a) := H (a + 1) (pscHistoryIncrements D a η)
    have hV : Measurable V := (hH _).comp (measurable_pscHistoryIncrements D a)
    have hVeq (ξ : ℕ → S) : V (frestrictLe a ξ) = H (a + 1) (pscIncrementSeq D ξ) :=
      funext fun i => pscHistory_walkPositions D x a i.val (Nat.le_of_lt_succ i.isLt) ξ
    have hyeq (η : PscHistory S a) : V η (Fin.last (a + 1)) = pscHistoryPosition D x η := by
      let ξ := pscFillHistory a η
      have he : frestrictLe a ξ = η := by
        funext i
        simp [ξ, pscFillHistory, frestrictLe_apply, i.property]
      rw [← he]
      exact (congrFun (hVeq ξ) (Fin.last (a + 1))).trans
        (pscHistoryPosition_prefix D x a ξ).symm
    let f (p : PscHistory S a × S) :=
      (V p.1, V p.1 (Fin.last (a + 1)) + D.inc p.2)
    have hf : Measurable f := (hV.comp measurable_fst).prodMk
      (((measurable_pi_apply _).comp (hV.comp measurable_fst)).add
        (D.measurable_inc.comp measurable_snd))
    let J (ξ : ℕ → S) := (frestrictLe a ξ, ξ (a + 1))
    have hJ : Measurable J := (measurable_frestrictLe a).prodMk (measurable_pi_apply _)
    have hcomp :
        (fun ξ => (H (a + 1) ξ, walkPositions x ξ (a + 2))) ∘ pscIncrementSeq D = f ∘ J := by
      funext ξ
      simp only [Function.comp_apply, f, J, hVeq, H, Fin.val_last, walkPositions_succ]
      rfl
    have htraj : R.map (frestrictLe a) ⊗ₘ pscHistoryKernel D x a = R.map J :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hpos : ∀ᵐ η ∂R.map (frestrictLe a), 0 ≤ V η (Fin.last (a + 1)) := by
      have hy : Measurable (fun η : PscHistory S a => V η (Fin.last (a + 1))) :=
        (measurable_pi_apply (Fin.last (a + 1))).comp hV
      have hs : MeasurableSet {η : PscHistory S a | 0 ≤ V η (Fin.last (a + 1))} :=
        measurableSet_le measurable_const hy
      refine (ae_map_iff (measurable_frestrictLe a).aemeasurable hs).mpr ?_
      filter_upwards [ae_pscSequenceLaw_nonnegative D hx] with ξ hξ
      change 0 ≤ V (frestrictLe a ξ) (Fin.last (a + 1))
      rw [hVeq]
      change 0 ≤ walkPositions x (pscIncrementSeq D ξ) (a + 1)
      exact hξ (a + 1)
    rw [hcomp, ← Measure.map_map hf hJ, ← htraj,
      show H (a + 1) ∘ pscIncrementSeq D = V ∘ frestrictLe a
        from funext fun ξ => (hVeq ξ).symm,
      ← Measure.map_map hV (measurable_frestrictLe a),
      Measure.bind_map hV.aemeasurable (pscPositionRow_measurable D _).aemeasurable]
    refine Measure.ext fun A hA => ?_
    have hrow : Measurable (fun η => pscPositionRow D (a + 1) (V η)) :=
      (pscPositionRow_measurable D _).comp hV
    rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA),
      Measure.bind_apply hA hrow.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hpos] with η hη
    change (pscStepLaw D (pscHistoryPosition D x η))
        (Prod.mk η ⁻¹' (f ⁻¹' A)) = pscPositionRow D (a + 1) (V η) A
    have hg : Measurable (fun z : ℝ => (V η, pscHistoryPosition D x η + z)) :=
      measurable_const.prodMk (measurable_const.add measurable_id)
    rw [pscPositionRow, hyeq η, ← pscStepLaw_map_increment D (hyeq η ▸ hη),
      Measure.map_map hg D.measurable_inc,
      Measure.map_apply (hg.comp D.measurable_inc) hA]
    simp only [f, Set.preimage_preimage, hyeq]
    rfl

/-! ### Transformed crossing -/

/-- Crossing of the independent walk transfers to the Doob trajectory when the weight is bounded
on `[0, L]`: on noncrossing prefixes the prefix density is at most `C / h x`. -/
private theorem ae_pscSequence_crossing (D : PscData S) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : D.ν.map D.inc = μ) {x L : ℝ} (hx : 0 ≤ x)
    (hbdd : BddAbove (D.h '' Set.Icc 0 L))
    (hcross : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => μ), ∃ n : ℕ, L < walkPositions x ξ n) :
    ∀ᵐ ξ ∂pscSequenceLaw D x, ∃ n : ℕ, L < walkPositions x (pscIncrementSeq D ξ) n := by
  subst hμ
  obtain ⟨C, hC⟩ := hbdd
  let _ := pscSequenceLaw_probability D x
  let P := Measure.infinitePi (fun _ : ℕ => D.ν)
  let Q := pscSequenceLaw D x
  let B (n : ℕ) : Set (ℕ → S) :=
    {ξ | ∀ k ≤ n + 1, walkPositions x (pscIncrementSeq D ξ) k ≤ L}
  let Cs (n : ℕ) : Set (PscHistory S n) :=
    {p | ∀ k ≤ n + 1, walkPositions x (pscHistoryIncrements D n p) k ≤ L}
  have hCs (n : ℕ) : MeasurableSet (Cs n) := by
    change MeasurableSet {p : PscHistory S n | ∀ k ≤ n + 1,
      walkPositions x (pscHistoryIncrements D n p) k ≤ L}
    rw [show {p : PscHistory S n | ∀ k ≤ n + 1,
        walkPositions x (pscHistoryIncrements D n p) k ≤ L} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1),
        {p : PscHistory S n | walkPositions x (pscHistoryIncrements D n p) k ≤ L} by
      ext p; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_walkPositions x k).comp
        (measurable_pscHistoryIncrements D n)) measurable_const
  have hpre (n : ℕ) : frestrictLe n ⁻¹' Cs n = B n := by
    ext ξ
    change (∀ k ≤ n + 1, walkPositions x
      (pscHistoryIncrements D n (frestrictLe n ξ)) k ≤ L) ↔ _
    exact forall_congr' fun k => forall_congr' fun hk =>
      Iff.of_eq (congrArg (· ≤ L) (pscHistory_walkPositions D x n k hk ξ))
  have hB (n : ℕ) : MeasurableSet (B n) :=
    hpre n ▸ (measurable_frestrictLe n) (hCs n)
  have hAnti : Antitone B := fun _ _ hab _ hk k hk' => hk k (hk'.trans (Nat.succ_le_succ hab))
  have hcrossP : ∀ᵐ ξ ∂P, ∃ n : ℕ, L < walkPositions x (pscIncrementSeq D ξ) n := by
    have hs : MeasurableSet {w : ℕ → ℝ | ∃ n : ℕ, L < walkPositions x w n} := by
      rw [show {w : ℕ → ℝ | ∃ n : ℕ, L < walkPositions x w n} =
        ⋃ n : ℕ, {w | L < walkPositions x w n} by ext w; simp]
      exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const
        (measurable_walkPositions x n)
    rw [← psc_infinitePi_increments D] at hcross
    exact (ae_map_iff (measurable_pscIncrementSeq D).aemeasurable hs).mp hcross
  have hPzero : P (⋂ n, B n) = 0 := by
    have hmiss : ∀ᵐ ξ ∂P, ξ ∉ ⋂ n, B n := by
      filter_upwards [hcrossP] with ξ ⟨n, hn⟩
      intro hmem
      exact not_lt_of_ge (Set.mem_iInter.mp hmem n n (Nat.le_succ n)) hn
    have hnull := ae_iff.mp hmiss
    exact measure_mono_null (fun ξ hξ => not_not.mpr hξ) hnull
  let c := ENNReal.ofReal (C / D.h x)
  set_option linter.deprecated false in
  have hbound (n : ℕ) : Q (B n) ≤ c * P (B n) := by
    have hmap (M : Measure (ℕ → S)) : (M.map (frestrictLe n)) (Cs n) = M (B n) :=
      (Measure.map_apply (measurable_frestrictLe n) (hCs n)).trans (congrArg M (hpre n))
    rw [← hmap Q, ← hmap P, show Q = pscSequenceLaw D x from rfl,
      psc_prefix_density D hx n, withDensity_apply _ (hCs n), ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hCs n)] with p hp
    change pscPrefixWeight D.h x (n + 1) (pscHistoryIncrements D n p) ≤ c
    unfold pscPrefixWeight
    split_ifs with hs
    · have hy : 0 ≤ walkPositions x (pscHistoryIncrements D n p) (n + 1) := hs _ le_rfl
      have hyL : walkPositions x (pscHistoryIncrements D n p) (n + 1) ≤ L := hp (n + 1) le_rfl
      have hR : D.h (walkPositions x (pscHistoryIncrements D n p) (n + 1)) ≤ C :=
        hC ⟨_, ⟨hy, hyL⟩, rfl⟩
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hR (D.pos x hx).le)
    · exact bot_le
  have hle (n : ℕ) : Q (⋂ j, B j) ≤ c * P (B n) :=
    (measure_mono (Set.iInter_subset B n)).trans (hbound n)
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hB n).nullMeasurableSet) hAnti ⟨0, measure_ne_top P _⟩
  rw [hPzero] at hlim
  have hlim' : Filter.Tendsto (fun n => c * P (B n)) Filter.atTop (𝓝 (c * 0)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hlim
  rw [mul_zero] at hlim'
  have hzero : Q (⋂ j, B j) = 0 :=
    le_antisymm (ge_of_tendsto hlim' (Filter.Eventually.of_forall hle)) bot_le
  have hmiss : ∀ᵐ ξ ∂Q, ξ ∉ ⋂ j, B j :=
    ae_iff.mpr (measure_mono_null (fun ξ (hξ : ¬ ξ ∉ ⋂ j, B j) => not_not.mp hξ) hzero)
  filter_upwards [hmiss] with ξ hξ
  by_contra hno
  push Not at hno
  exact hξ (Set.mem_iInter.mpr fun n k _ => hno k)

end BGW.BranchingRandomWalk
