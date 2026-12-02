/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationJumpHoldAuxBlock
import all BGW.Probability.Feller.UniformizationJumpHoldAuxRetain
import all BGW.Probability.Feller.UniformizationJumpHoldAuxPairs
import BGW.Probability.RealWalk

/-!
# History through the current retained tick

On the event that the current retained index is `i`, the retained history depends only on the
marked chain through `i`, the primary clocks below `i` and the fallback clocks below its length.
-/

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.RealWalk

private def fillMarked {i : ℕ} (u : MarkedPrefix i) (j : ℕ) : Bool × ℝ :=
  if hj : j ≤ i then u ⟨j, by simpa using hj⟩ else (true, 0)

private theorem measurable_fillMarked (i : ℕ) : Measurable (fillMarked (i := i)) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ≤ i
  · simpa only [fillMarked, dite_eq_left hj] using
      (measurable_pi_apply (⟨j, by simpa using hj⟩ : Finset.Iic i))
  · simpa only [fillMarked, dite_eq_right hj] using measurable_const (a := (true, (0 : ℝ)))

private theorem le_nextAccepted (z : ℕ → Bool × ℝ) (j : ℕ) : j ≤ nextAccepted z j := by
  classical
  unfold nextAccepted
  split
  · rename_i h
    exact (Nat.find_spec h).1.le
  · exact le_rfl

private theorem monotone_retainedIndex (q : ℝ → ℝ≥0∞) (z : ℕ → Bool × ℝ) :
    Monotone (retainedIndex q z) := by
  apply monotone_nat_of_le_succ
  intro n
  change retainedIndex q z n ≤
    (if q (z (retainedIndex q z n)).2 = 0 then retainedIndex q z n
      else nextAccepted z (retainedIndex q z n))
  split
  · exact le_rfl
  · exact le_nextAccepted _ _

private theorem nextAccepted_eq_of_first {z : ℕ → Bool × ℝ} {j k : ℕ}
    (hjk : j < k) (ht : (z k).1 = true)
    (hf : ∀ l, j < l → l < k → (z l).1 = false) : nextAccepted z j = k := by
  classical
  have he : ∃ l, j < l ∧ (z l).1 = true := ⟨k, hjk, ht⟩
  rw [nextAccepted, dite_eq_left he]
  refine le_antisymm (Nat.find_le ⟨hjk, ht⟩) (le_of_not_gt fun hl => ?_)
  have hs := Nat.find_spec he
  exact Bool.noConfusion ((hf _ hs.1 hl).symm.trans hs.2)

private theorem nextAccepted_first {z : ℕ → Bool × ℝ} {j : ℕ}
    (he : ∃ l, j < l ∧ (z l).1 = true) :
    j < nextAccepted z j ∧ (z (nextAccepted z j)).1 = true ∧
      ∀ l, j < l → l < nextAccepted z j → (z l).1 = false := by
  classical
  rw [nextAccepted, dite_eq_left he]
  refine ⟨(Nat.find_spec he).1, (Nat.find_spec he).2, ?_⟩
  intro l hj hl
  exact Bool.eq_false_iff.mpr fun ht => (not_lt_of_ge (Nat.find_le ⟨hj, ht⟩)) hl

private theorem retainedIndex_fill (q : ℝ → ℝ≥0∞) (z : ℕ → Bool × ℝ)
    (haccept : ∀ j, q (z j).2 ≠ 0 → ∃ k, j < k ∧ (z k).1 = true) (i n : ℕ) :
    let u := fillMarked (frestrictLe i z)
    (retainedIndex q z n ≤ i ↔ retainedIndex q u n ≤ i) ∧
      (retainedIndex q z n ≤ i → retainedIndex q u n = retainedIndex q z n) := by
  let u := fillMarked (frestrictLe i z)
  have hu (j : ℕ) (hj : j ≤ i) : u j = z j := by simp [u, fillMarked, hj]
  change (_ ↔ retainedIndex q u n ≤ i) ∧ (_ → retainedIndex q u n = _)
  induction n with
  | zero => simp [retainedIndex]
  | succ n ih =>
    let j := retainedIndex q z n
    by_cases hj : j ≤ i
    · have hj' : retainedIndex q u n = j := ih.2 hj
      change ((if q (z j).2 = 0 then j else nextAccepted z j) ≤ i ↔
        (if q (u (retainedIndex q u n)).2 = 0 then retainedIndex q u n
          else nextAccepted u (retainedIndex q u n)) ≤ i) ∧ (_ → _)
      have hzj : retainedIndex q z n = j := rfl
      simp only [retainedIndex, hzj, hj', hu j hj]
      by_cases hq : q (z j).2 = 0
      · simp [hq]
      · simp only [ite_eq_right hq]
        obtain ⟨hjk, ht, hf⟩ := nextAccepted_first (haccept j hq)
        by_cases hk : nextAccepted z j ≤ i
        · have he : nextAccepted u j = nextAccepted z j := by
            apply nextAccepted_eq_of_first hjk
            · rwa [hu _ hk]
            · intro l hl hlk
              rw [hu l (hlk.le.trans hk)]
              exact hf l hl hlk
          simp [he]
        · have he : nextAccepted u j = i + 1 := by
            apply nextAccepted_eq_of_first (Nat.lt_succ_of_le hj)
            · simp [u, fillMarked]
            · intro l hl hli
              rw [hu l (Nat.le_of_lt_succ hli)]
              exact hf l hl (hli.trans_le (Nat.succ_le_of_lt (lt_of_not_ge hk)))
          simp [he, hk]
    · have hu' : ¬retainedIndex q u n ≤ i := fun h => hj (ih.1.mpr h)
      have hz' : ¬retainedIndex q z (n + 1) ≤ i := fun h =>
        hj ((monotone_retainedIndex q z n.le_succ).trans h)
      have hu'' : ¬retainedIndex q u (n + 1) ≤ i := fun h =>
        hu' ((monotone_retainedIndex q u n.le_succ).trans h)
      simp [hz', hu'']

private def fillClock {i : ℕ} (c : Fin i → ℝ) (j : ℕ) : ℝ :=
  if hj : j < i then c ⟨j, hj⟩ else 0

private theorem measurable_fillClock (i : ℕ) : Measurable (fillClock (i := i)) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < i
  · simpa only [fillClock, dite_eq_left hj] using (measurable_pi_apply (⟨j, hj⟩ : Fin i))
  · simpa only [fillClock, dite_eq_right hj] using measurable_const (a := (0 : ℝ))

private abbrev RetainedHistory (n : ℕ) := Finset.Iic n → ℝ × WithTop ℝ

private noncomputable def tickHistory (q : ℝ → ℝ≥0∞) (C : ℝ≥0∞) {n i : ℕ}
    (u : MarkedPrefix i) (c : Fin i → ℝ) (f : Fin n → ℝ) : RetainedHistory n :=
  frestrictLe n (unitPairs (retainedSource q C ((fillMarked u, fillClock c), fillClock f)))

private theorem measurable_tickHistory {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (C : ℝ≥0∞) (n i : ℕ) :
    Measurable (fun p : MarkedPrefix i × (Fin i → ℝ) × (Fin n → ℝ) =>
      tickHistory q C p.1 p.2.1 p.2.2) :=
  (measurable_frestrictLe _).comp (measurable_unitPairs.comp
    ((measurable_retainedSource hq C).comp
      ((((measurable_fillMarked _).comp measurable_fst).prodMk
        ((measurable_fillClock _).comp (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_fillClock _).comp (measurable_snd.comp measurable_snd)))))

private theorem tickHistory_eq (q : ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    (w : RetentionSource) (n i : ℕ) (hi : retainedIndex q w.1.1 n ≤ i)
    (ha : ∀ j, q (w.1.1 j).2 ≠ 0 → ∃ k, j < k ∧ (w.1.1 k).1 = true) :
    tickHistory q C (frestrictLe i w.1.1) (prefixVec i w.1.2) (prefixVec n w.2) =
      frestrictLe n (unitPairs (retainedSource q C w)) := by
  let z := w.1.1
  let u := fillMarked (frestrictLe i z)
  have hle (m : ℕ) (hm : m ≤ n) : retainedIndex q z m ≤ i :=
    (monotone_retainedIndex q z hm).trans hi
  have he (m : ℕ) (hm : m ≤ n) : retainedIndex q u m = retainedIndex q z m :=
    (retainedIndex_fill q z ha i m).2 (hle m hm)
  have hs (m : ℕ) (hm : m ≤ n) : u (retainedIndex q u m) = z (retainedIndex q z m) := by
    rw [he m hm]
    simp [u, fillMarked, hle m hm]
  funext j
  have hj : (j : ℕ) ≤ n := Finset.mem_Iic.mp j.2
  rcases j with ⟨_ | m, hj'⟩
  · change (0, ((u (retainedIndex q u 0)).2 : WithTop ℝ)) =
      (0, ((z (retainedIndex q z 0)).2 : WithTop ℝ))
    rw [hs 0 (Nat.zero_le _)]
  · change (if q (u (retainedIndex q u m)).2 = 0 then fillClock (prefixVec n w.2) m
      else (q (u (retainedIndex q u m)).2).toReal / C.toReal *
        ∑ l ∈ Finset.Ico (retainedIndex q u m) (retainedIndex q u (m + 1)),
          fillClock (prefixVec i w.1.2) l,
      ((u (retainedIndex q u (m + 1))).2 : WithTop ℝ)) = _
    have hm : m + 1 ≤ n := hj
    rw [hs m (Nat.le_of_succ_le hm), hs (m + 1) hm, he m (Nat.le_of_succ_le hm), he (m + 1) hm]
    have hsums : (∑ l ∈ Finset.Ico (retainedIndex q z m) (retainedIndex q z (m + 1)),
        fillClock (prefixVec i w.1.2) l) =
        ∑ l ∈ Finset.Ico (retainedIndex q z m) (retainedIndex q z (m + 1)), w.1.2 l := by
      apply Finset.sum_congr rfl
      intro l hl
      have hli := (Finset.mem_Ico.mp hl).2.trans_le (hle (m + 1) hm)
      simp [fillClock, prefixVec, hli]
    have hf : fillClock (prefixVec n w.2) m = w.2 m := by
      simp [fillClock, prefixVec, Nat.lt_of_succ_le hm]
    rw [hsums, hf]
    rfl

private noncomputable def unitClock : ProbabilityMeasure ℝ :=
  ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩

private theorem measure_prod_prefix_inter_shift {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (i : ℕ)
    (S : Set ((Fin i → ℝ) × α)) (hS : MeasurableSet S)
    (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
    (uniformizedClockLaw.prod μ) {p | (prefixVec i p.1, p.2) ∈ S ∧ shift i p.1 ∈ A} =
    (uniformizedClockLaw.prod μ) {p | (prefixVec i p.1, p.2) ∈ S} * uniformizedClockLaw A := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  have hpre : Measurable (fun p : (ℕ → ℝ) × α => (prefixVec i p.1, p.2)) :=
    ((measurable_prefixVec _).comp measurable_fst).prodMk measurable_snd
  have hshift : Measurable (fun p : (ℕ → ℝ) × α => shift i p.1) :=
    (measurable_shift _).comp measurable_fst
  change (uniformizedClockLaw.prod μ)
    ((fun p : (ℕ → ℝ) × α => (prefixVec i p.1, p.2)) ⁻¹' S ∩
      (fun p => shift i p.1) ⁻¹' A) =
    (uniformizedClockLaw.prod μ) ((fun p => (prefixVec i p.1, p.2)) ⁻¹' S) * _
  rw [Measure.prod_apply_symm ((hS.preimage hpre).inter (hA.preimage hshift)),
    Measure.prod_apply_symm (hS.preimage hpre)]
  rw [← lintegral_mul_const _ (measurable_measure_prodMk_right (hS.preimage hpre))]
  apply lintegral_congr
  intro a
  exact measure_prefix_inter_shift unitClock i (hS.preimage measurable_prodMk_right) hA

end BGW.Probability.Feller.UniformizationJumpHoldAux
