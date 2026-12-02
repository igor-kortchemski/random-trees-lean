/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.JumpHold
import all BGW.Probability.Feller.Uniformization
import all BGW.Probability.Feller.UniformizationJumpHoldAuxAcceptance

/-!
# The raw path along retained ticks

On each interval between consecutive acceptances, padding transitions preserve the state.
The holding calendar uses the left-closed interval convention at every finite tick time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

private theorem minimalPathValue_eq_of_interval (z : ℕ → WithTop ℝ)
    (q : WithTop ℝ → ℝ≥0∞) (c : ℕ → ℝ) (t : ℝ) (k : ℕ)
    (hlower : JumpHold.jumpTime z q c k ≤ ENNReal.ofReal t)
    (hupper : ENNReal.ofReal t < JumpHold.jumpTime z q c (k + 1)) :
    JumpHold.minimalPathValue z q c t = z k := by
  classical
  unfold JumpHold.minimalPathValue
  let h : ∃ j, ENNReal.ofReal t < JumpHold.jumpTime z q c (j + 1) := ⟨k, hupper⟩
  rw [dite_eq_left h]
  congr 1
  refine le_antisymm (Nat.find_le hupper) (le_of_not_gt fun hk => ?_)
  have ht : JumpHold.jumpTime z q c (Nat.find h + 1) ≤ JumpHold.jumpTime z q c k := by
    unfold JumpHold.jumpTime
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  exact (not_lt_of_ge (ht.trans hlower)) (Nat.find_spec h)

private theorem retainedRawValue_eq_uniformized (q : ℝ → ℝ≥0∞)
    (r : WithTop ℝ → ℝ≥0∞) (hr : ∀ y : ℝ, r y = q y) (hq : ∀ y, q y ≠ ⊤)
    {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤) (w : RetentionSource)
    (hclock : uniformizedGoodClock w.1.2) (hfallback : ∀ n, 0 < w.2 n)
    (hpad : ∀ j, (w.1.1 (j + 1)).1 = false → (w.1.1 (j + 1)).2 = (w.1.1 j).2)
    (hzero : ∀ j, q (w.1.1 j).2 = 0 → (w.1.1 (j + 1)).1 = false)
    (haccept : ∀ j, q (w.1.1 j).2 ≠ 0 → ∃ k, j < k ∧ (w.1.1 k).1 = true)
    (t : ℝ) (ht : 0 ≤ t) :
    JumpHold.minimalPathValue (retainedSource q C w).1 r (retainedSource q C w).2 t =
      (uniformizedRawValue (fun j => (w.1.1 j).2) w.1.2 C.toNNReal t : WithTop ℝ) := by
  classical
  let z := w.1.1
  let i := retainedIndex q z
  let S (k : ℕ) := ∑ j ∈ Finset.range k, w.1.2 j
  let A (k : ℕ) := JumpHold.jumpTime (retainedSource q C w).1 r (retainedSource q C w).2 k
  have hC : 0 < C.toReal := ENNReal.toReal_pos hC₀ hCtop
  have hS (k) : 0 ≤ S k := Finset.sum_nonneg fun j _ => (hclock.1 j).le
  have hclockEq (k) : uniformizedJumpTime w.1.2 k = ENNReal.ofReal (S k) := by
    simp only [uniformizedJumpTime, RealWalk.partialSum, S]
    congr 1
    exact Finset.sum_congr rfl fun j _ => max_eq_right (hclock.1 j).le
  have hstep (k) (hk : q (z (i k)).2 ≠ 0) :
      i k < i (k + 1) ∧ ∀ j, i k < j → j < i (k + 1) → (z j).1 = false := by
    have he : ∃ j, i k < j ∧ (z j).1 = true := haccept (i k) hk
    have hi : i (k + 1) = Nat.find he := by
      change (if q (z (i k)).2 = 0 then i k else nextAccepted z (i k)) = _
      rw [ite_eq_right hk, nextAccepted, dite_eq_left he]
    rw [hi]
    exact ⟨(Nat.find_spec he).1, fun j hj hj' =>
      Bool.eq_false_iff.mpr fun h => Nat.find_min he hj' ⟨hj, h⟩⟩
  have hcal (k) (hk : ∀ j < k, q (z (i j)).2 ≠ 0) :
      A k = ENNReal.ofReal (S (i k) / C.toReal) := by
    induction k with
    | zero => simp [A, JumpHold.jumpTime, S, i, retainedIndex]
    | succ k ih =>
      have hqk := hk k (Nat.lt_succ_self k)
      have hqpos := ENNReal.toReal_pos hqk (hq _)
      let B := ∑ j ∈ Finset.Ico (i k) (i (k + 1)), w.1.2 j
      have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => (hclock.1 j).le
      have hsum : S (i k) + B = S (i (k + 1)) :=
        Finset.sum_range_add_sum_Ico _ (hstep k hqk).1.le
      change A (k + 1) = _
      rw [show A (k + 1) = A k +
        ENNReal.ofReal (if q (z (i k)).2 = 0 then w.2 k
          else (q (z (i k)).2).toReal / C.toReal * B) / q (z (i k)).2 by
        simp only [A, JumpHold.jumpTime, Finset.sum_range_succ, retainedSource, hr]
        rfl, ih (fun j hj => hk j (hj.trans (Nat.lt_succ_self k))), ite_eq_right hqk]
      have hdiv (a : ℝ) : ENNReal.ofReal a / q (z (i k)).2 =
          ENNReal.ofReal (a / (q (z (i k)).2).toReal) := by
        rw [ENNReal.ofReal_div_of_pos hqpos, ENNReal.ofReal_toReal (hq _)]
      rw [hdiv]
      rw [show (q (z (i k)).2).toReal / C.toReal * B / (q (z (i k)).2).toReal =
        B / C.toReal by field_simp]
      rw [← ENNReal.ofReal_add (div_nonneg (hS _) hC.le) (div_nonneg hB hC.le),
        ← add_div, hsum]
  obtain ⟨m, hmlo, hmhi⟩ : ∃ m,
      uniformizedJumpTime w.1.2 m ≤ ENNReal.ofReal (C.toReal * t) ∧
      ENNReal.ofReal (C.toReal * t) < uniformizedJumpTime w.1.2 (m + 1) := by
    have he := exists_uniformizedRawIndex w.1.2 hclock C.toNNReal t
    exact ⟨Nat.find he, uniformizedJumpTime_find_le he, Nat.find_spec he⟩
  have hex : ∃ k, q (z (i k)).2 = 0 ∨ m < i (k + 1) := by
    by_contra hn
    push Not at hn
    have hbound (k : ℕ) : k ≤ i k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hstep k (hn k).1).1)
    exact (Nat.not_succ_le_self m) ((hbound (m + 1)).trans (hn m).2)
  let k := Nat.find hex
  have hgood (j) (hj : j < k) : q (z (i j)).2 ≠ 0 ∧ i (j + 1) ≤ m := by
    simpa only [not_or, not_lt] using Nat.find_min hex hj
  have hki : i k ≤ m := by
    cases hk : k with
    | zero => exact Nat.zero_le _
    | succ j => exact (hgood j (by omega)).2
  have hqk := Nat.find_spec hex
  have hle (a : ℕ) (ha : a ≤ m) : ENNReal.ofReal (S a / C.toReal) ≤ ENNReal.ofReal t := by
    have h := (monotone_uniformizedJumpTime w.1.2 ha).trans hmlo
    rw [hclockEq] at h
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hC).mpr (by
      rw [mul_comm]; exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le ht)).mp h))
  have hlower : A k ≤ ENNReal.ofReal t := (hcal k fun j hj => (hgood j hj).1) ▸ hle _ hki
  have hupper : ENNReal.ofReal t < A (k + 1) := by
    by_cases hz : q (z (i k)).2 = 0
    · have hAtop : A (k + 1) = ⊤ := by
        have hdiv : ENNReal.ofReal (w.2 k) / 0 = ⊤ :=
          ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (hfallback k))
        simp [A, JumpHold.jumpTime, Finset.sum_range_succ, retainedSource, hr, hz, i, z, hdiv]
      rw [hAtop]
      exact ENNReal.ofReal_lt_top
    · have hj := hqk.resolve_left hz
      rw [hcal (k + 1) fun j hj' => (lt_or_eq_of_le (Nat.le_of_lt_succ hj')).elim
        (fun hj'' => (hgood j hj'').1) (fun hj'' => hj'' ▸ hz)]
      have h := hmhi.trans_le (monotone_uniformizedJumpTime w.1.2 (Nat.succ_le_of_lt hj))
      rw [hclockEq] at h
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).2
      apply (lt_div_iff₀ hC).2
      rw [mul_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hC.le ht)).mp h
  have hstate (j : ℕ) (hj : i k ≤ j) (hjm : j ≤ m) : (z j).2 = (z (i k)).2 := by
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero hj]
    | succ j ih =>
      rcases eq_or_lt_of_le hj with he | he
      · rw [he]
      have hij := Nat.le_of_lt_succ he
      have hjm' := (Nat.le_succ j).trans hjm
      have hh := ih hij hjm'
      have hfalse : (z (j + 1)).1 = false := by
        by_cases hz : q (z (i k)).2 = 0
        · exact hzero j (hh ▸ hz)
        · exact (hstep k hz).2 _ he (hjm.trans_lt (hqk.resolve_left hz))
      exact (hpad j hfalse).trans hh
  rw [minimalPathValue_eq_of_interval _ _ _ _ k hlower hupper,
    uniformizedRawValue_eq_chain _ _ _ _ m hmlo hmhi]
  exact congrArg (fun y : ℝ => (y : WithTop ℝ)) (hstate m hki le_rfl).symm

private noncomputable def markedRetentionLaw (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] : Measure RetentionSource :=
  (markedSourceLaw J C x).prod uniformizedClockLaw

private theorem isProbabilityMeasure_markedRetentionLaw (J : Kernel ℝ ℝ) (C : ℝ≥0∞)
    (x : ℝ) [IsMarkovKernel (markedKernel J C)] :
    IsProbabilityMeasure (markedRetentionLaw J C x) := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  let : ∀ n, IsMarkovKernel (JumpHold.lastStateKernel (markedStateKernel J C) n) := by
    intro n
    unfold JumpHold.lastStateKernel
    infer_instance
  unfold markedRetentionLaw markedSourceLaw markedChainLaw
  infer_instance

private theorem ae_retainedSource_initial (J : Kernel ℝ ℝ) (C : ℝ≥0∞)
    (x : ℝ) [IsMarkovKernel (markedKernel J C)] :
    ∀ᵐ w ∂markedRetentionLaw J C x,
      (retainedSource (fun y => J y univ) C w).1 0 = (x : WithTop ℝ) := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  have h := (Measure.quasiMeasurePreserving_fst
    (μ := markedSourceLaw J C x) (ν := uniformizedClockLaw)).ae
    ((Measure.quasiMeasurePreserving_fst
      (μ := markedChainLaw J C x) (ν := uniformizedClockLaw)).ae (ae_markedChain_initial J C x))
  filter_upwards [h] with w hw
  exact congrArg (fun p : Bool × ℝ => (p.2 : WithTop ℝ)) hw

private theorem map_markedRetentionProjection
    (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    [IsMarkovKernel (markedKernel J C)] (x : ℝ)
    (hK : ∀ y, K y = C⁻¹ • J y + (1 - C⁻¹ * J y Set.univ) • Measure.dirac y) :
    (markedRetentionLaw J C x).map (markedSourceProjection ∘ Prod.fst) =
      uniformizedSourceLaw K x := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  rw [← Measure.map_map measurable_markedSourceProjection measurable_fst,
    markedRetentionLaw, Measure.map_fst_prod, measure_univ, one_smul]
  exact map_markedSourceProjection J C K x hK

private theorem ae_retainedRawValue (J : Kernel ℝ ℝ) (r : WithTop ℝ → ℝ≥0∞)
    (hr : ∀ y : ℝ, r y = J y Set.univ) {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ y, J y Set.univ ≤ C) [IsMarkovKernel (markedKernel J C)] (x : ℝ) :
    ∀ᵐ w ∂markedRetentionLaw J C x, ∀ t : ℝ, 0 ≤ t →
      JumpHold.minimalPathValue (retainedSource (fun y => J y Set.univ) C w).1 r
          (retainedSource (fun y => J y Set.univ) C w).2 t =
        (uniformizedRawValue (fun j => (w.1.1 j).2) w.1.2 C.toNNReal t : WithTop ℝ) := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  let Q := markedChainLaw J C x
  let ν := uniformizedClockLaw
  have hfst : QuasiMeasurePreserving Prod.fst (markedRetentionLaw J C x) (Q.prod ν) :=
    Measure.quasiMeasurePreserving_fst
  have hchain : QuasiMeasurePreserving (fun w : RetentionSource => w.1.1)
      (markedRetentionLaw J C x) Q := Measure.quasiMeasurePreserving_fst.comp hfst
  have hclock : QuasiMeasurePreserving (fun w : RetentionSource => w.1.2)
      (markedRetentionLaw J C x) ν := Measure.quasiMeasurePreserving_snd.comp hfst
  have hfallback : QuasiMeasurePreserving Prod.snd (markedRetentionLaw J C x) ν :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hchain.ae (ae_markedChain_padding J C x),
    hchain.ae (ae_markedChain_accept J C hCtop x), hclock.ae ae_goodClock,
    hfallback.ae ae_clock_pos] with w hmark ha hc hf
  exact retainedRawValue_eq_uniformized _ r hr (fun y => ne_top_of_le_ne_top hCtop (hq y))
    hC₀ hCtop w hc hf (fun j => (hmark j).1) (fun j => (hmark j).2) ha

end BGW.Probability.Feller.UniformizationJumpHoldAux
