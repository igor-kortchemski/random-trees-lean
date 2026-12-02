/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.Uniformization

/-!
# Retaining the accepted ticks

The retained index advances on acceptance marks, including marks on self-draws.
At a zero-rate state, unused independent unit clocks provide the canonical continuation.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

private abbrev RetentionSource := ((ℕ → Bool × ℝ) × (ℕ → ℝ)) × (ℕ → ℝ)

private noncomputable def nextAccepted (z : ℕ → Bool × ℝ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, i < k ∧ (z k).1 = true then Nat.find h else i

private theorem measurable_nextAccepted (i : ℕ) :
    Measurable (fun z => nextAccepted z i) := by
  classical
  let A : Set (ℕ → Bool × ℝ) := {z | ∃ k, i < k ∧ (z k).1 = true}
  have hm (k : ℕ) : MeasurableSet {z : ℕ → Bool × ℝ | i < k ∧ (z k).1 = true} :=
    (MeasurableSet.const (i < k)).inter
      ((measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton true))
  have hA : MeasurableSet A := by
    rw [show A = ⋃ k, {z | i < k ∧ (z k).1 = true} by ext z; simp [A]]
    exact MeasurableSet.iUnion hm
  apply measurable_of_restrict_of_restrict_compl hA
  · have he : A.domRestrict (fun z => nextAccepted z i) =
        (fun z : A => Nat.find z.2) := by
      funext z
      exact dite_eq_left z.2
    rw [he]
    exact measurable_find (fun z : A => z.2)
      (fun k => (hm k).preimage measurable_subtype_coe)
  · have he : Aᶜ.domRestrict (fun z => nextAccepted z i) = (fun _ => i) := by
      funext z
      exact dite_eq_right z.2
    rw [he]
    exact measurable_const

private noncomputable def retainedIndex (q : ℝ → ℝ≥0∞)
    (z : ℕ → Bool × ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let i := retainedIndex q z n
    if q (z i).2 = 0 then i else nextAccepted z i

private theorem measurable_retainedIndex {q : ℝ → ℝ≥0∞} (hq : Measurable q) (n : ℕ) :
    Measurable (fun z => retainedIndex q z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hstep (i : ℕ) : Measurable (fun z : ℕ → Bool × ℝ =>
        if q (z i).2 = 0 then i else nextAccepted z i) :=
      Measurable.ite
        ((hq.comp (measurable_snd.comp (measurable_pi_apply i)))
          (measurableSet_singleton 0))
        measurable_const (measurable_nextAccepted i)
    exact (measurable_from_prod_countable_right
      (f := fun p : ℕ × (ℕ → Bool × ℝ) =>
        if q (p.2 p.1).2 = 0 then p.1 else nextAccepted p.2 p.1) hstep).comp
      (ih.prodMk measurable_id)

private noncomputable def retainedSource (q : ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    (w : RetentionSource) : (ℕ → WithTop ℝ) × (ℕ → ℝ) :=
  let i := retainedIndex q w.1.1
  let y (n : ℕ) := (w.1.1 (i n)).2
  (fun n => (y n : WithTop ℝ), fun n =>
    if q (y n) = 0 then w.2 n
    else (q (y n)).toReal / C.toReal * ∑ k ∈ Finset.Ico (i n) (i (n + 1)), w.1.2 k)

private theorem measurable_retainedSource {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (C : ℝ≥0∞) : Measurable (retainedSource q C) := by
  let i (n : ℕ) (w : RetentionSource) := retainedIndex q w.1.1 n
  let y (n : ℕ) (w : RetentionSource) := (w.1.1 (i n w)).2
  have hi (n : ℕ) : Measurable (i n) :=
    (measurable_retainedIndex hq n).comp (measurable_fst.comp measurable_fst)
  have hy (n : ℕ) : Measurable (y n) := by
    exact (measurable_from_prod_countable_right
      (f := fun p : ℕ × (ℕ → Bool × ℝ) => (p.2 p.1).2)
      (fun k => measurable_snd.comp (measurable_pi_apply k))).comp
      ((hi n).prodMk (measurable_fst.comp measurable_fst))
  have hsum (j k : ℕ) : Measurable (fun w : RetentionSource =>
      ∑ l ∈ Finset.Ico j k, w.1.2 l) :=
    Finset.measurable_fun_sum _ fun l _ =>
      (measurable_pi_apply l).comp (measurable_snd.comp measurable_fst)
  have hblock (n : ℕ) : Measurable (fun w : RetentionSource =>
      ∑ l ∈ Finset.Ico (i n w) (i (n + 1) w), w.1.2 l) := by
    exact (measurable_from_prod_countable_right
      (f := fun p : (ℕ × ℕ) × RetentionSource =>
        ∑ l ∈ Finset.Ico p.1.1 p.1.2, p.2.1.2 l)
      (fun p => hsum p.1 p.2)).comp
      (((hi n).prodMk (hi (n + 1))).prodMk measurable_id)
  apply Measurable.prodMk
  · exact Measurable.of_eval fun n => WithTop.measurable_coe.comp (hy n)
  · apply Measurable.of_eval
    intro n
    exact Measurable.ite ((hq.comp (hy n)) (measurableSet_singleton 0))
      ((measurable_pi_apply n).comp measurable_snd)
      (((ENNReal.measurable_toReal.comp (hq.comp (hy n))).div_const _).mul (hblock n))

private theorem retainedIndex_one_of_mark {q : ℝ → ℝ≥0∞} {z : ℕ → Bool × ℝ}
    (hq : q (z 0).2 ≠ 0) (hz : (z 1).1 = true) : retainedIndex q z 1 = 1 := by
  classical
  have he : ∃ k, 0 < k ∧ (z k).1 = true := ⟨1, Nat.zero_lt_one, hz⟩
  change (if q (z 0).2 = 0 then 0 else nextAccepted z 0) = 1
  rw [ite_eq_right hq, nextAccepted, dite_eq_left he]
  exact le_antisymm (Nat.find_le ⟨Nat.zero_lt_one, hz⟩) (Nat.find_spec he).1

end BGW.Probability.Feller.UniformizationJumpHoldAux
