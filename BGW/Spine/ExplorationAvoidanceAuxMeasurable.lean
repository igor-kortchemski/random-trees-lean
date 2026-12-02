/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Spine.ExplorationAvoidanceAux
import all BGW.Spine.OneEnded

/-!
# Measurable monotone-path events

Finite outward prefixes with monotone successive labels form a locally finite subtree. Kőnig's
infinity lemma, already available for locally finite trees, therefore expresses the existence of
a monotone ray by measurability of finiteness. Arbitrary injective paths reduce to outward tails.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped Topology unitInterval

namespace BGW.Spine

private def markedSubtree (u : Address) (x : EdgeMarkedTree ℝ) : EdgeMarkedTree ℝ :=
  (subtree x.1 u, fun v => x.2 (u ++ v))

private def MonotoneAddress (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (u : Address) : Prop :=
  Present x.1 u ∧ ∀ i, i + 2 ≤ u.length →
    if increasing then x.2 (u.take (i + 1)) < x.2 (u.take (i + 2))
      else x.2 (u.take (i + 2)) < x.2 (u.take (i + 1))

private theorem monotoneAddress_present {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {u : Address} (h : MonotoneAddress increasing x u) : Present x.1 u := h.1

private theorem monotoneAddress_prefix {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {u : Address} {j : ℕ} (h : MonotoneAddress increasing x (u ++ [j])) :
    MonotoneAddress increasing x u := by
  refine ⟨((present_append x.1 u [j]).mp h.1).1, fun i hi => ?_⟩
  have h' := h.2 i (by simp only [List.length_append, List.length_singleton]; omega)
  have hi1 : i + 1 ≤ u.length := by omega
  have hi2 : i + 2 ≤ u.length := hi
  rwa [List.take_append_of_le_length hi1, List.take_append_of_le_length hi2] at h'

private def monotoneTree (increasing : Bool) (x : EdgeMarkedTree ℝ) : Tree := by
  classical
  exact ⟨fun u => if MonotoneAddress increasing x u then x.1.val u else 0, by
    intro u j hj
    by_cases h : MonotoneAddress increasing x (u ++ [j])
    · exfalso
      apply hj
      have hp := monotoneAddress_present h
      have hv := ((present_append x.1 u [j]).mp hp).2
      change 1 ≤ j ∧ j ≤ if MonotoneAddress increasing x u then x.1.val u else 0
      rw [ite_eq_left (monotoneAddress_prefix h)]
      exact ⟨hv.1, by simpa only [degree, subtree, List.append_nil] using hv.2.1⟩
    · exact ite_eq_right h⟩

private theorem monotoneAddress_of_monotoneTree_ray {increasing : Bool}
    {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hr : IsInfiniteRay (monotoneTree increasing x) r) (n : ℕ) :
    MonotoneAddress increasing x (rayAddress r n) := by
  by_contra h
  have hp := hr (n + 1)
  rw [rayAddress, present_append] at hp
  have hv := hp.2
  simp only [present_cons, degree, subtree] at hv
  have hv' : r n ≤ (monotoneTree increasing x).val (rayAddress r n) := by
    simpa only [List.append_nil] using hv.2.1
  have hpos : 0 < (monotoneTree increasing x).val (rayAddress r n) := by omega
  simp [monotoneTree, h] at hpos

private theorem monotoneTree_ray {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {r : ℕ → ℕ} (hr : IsInfiniteRay x.1 r)
    (h : ∀ n, MonotoneAddress increasing x (rayAddress r n)) :
    IsInfiniteRay (monotoneTree increasing x) r := by
  intro n
  induction n with
  | zero => exact present_nil _
  | succ n ih =>
      rw [rayAddress, present_append]
      refine ⟨ih, ?_⟩
      have hv := hr (n + 1)
      rw [rayAddress, present_append] at hv
      have hv' := hv.2
      simp only [present_cons, degree, subtree] at hv'
      simp only [present_cons, degree, subtree]
      refine ⟨hv'.1, ?_, trivial⟩
      simpa [monotoneTree, h n] using hv'.2.1

private theorem take_rayAddress (r : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    (rayAddress r n).take m = rayAddress r m := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst m
      rfl
  | succ n ih =>
      by_cases hm : m = n + 1
      · subst m
        rw [List.take_eq_self_iff, rayAddress_length]
      · have hmn : m ≤ n := by omega
        rw [rayAddress, List.take_append_of_le_length (by
          simp only [rayAddress_length]
          exact hmn), ih hmn]

private theorem monotoneAddress_ray_comparison {increasing : Bool}
    {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (h : ∀ n, MonotoneAddress increasing x (rayAddress r n)) (n : ℕ) :
    if increasing then x.2 (rayAddress r (n + 1)) < x.2 (rayAddress r (n + 2))
      else x.2 (rayAddress r (n + 2)) < x.2 (rayAddress r (n + 1)) := by
  have h' := (h (n + 2)).2 n (Nat.le_of_eq (rayAddress_length r (n + 2)).symm)
  rwa [take_rayAddress r (by omega : n + 1 ≤ n + 2),
    take_rayAddress r (by omega : n + 2 ≤ n + 2)] at h'

private theorem present_of_isInfiniteRay_subtree {T : Tree} {u : Address}
    {r : ℕ → ℕ} (hr : IsInfiniteRay (subtree T u) r) : Present T u := by
  by_contra hu
  have hz := not_present_offspring_zero T u hu
  have hp := hr 1
  simp only [rayAddress, List.nil_append, present_cons, degree, subtree] at hp
  have hp' : r 0 ≤ T.val u := by
    simpa only [List.append_nil] using hp.2.1
  rw [hz] at hp'
  omega

private theorem badPath_iff_exists_monotone_subtree (increasing : Bool)
    (x : EdgeMarkedTree ℝ) :
    (∃ p : ℕ → Address, Function.Injective p ∧ ∀ n,
      TreeAdjacent x.1 (p n) (p (n + 1)) ∧
        (if increasing then
          edgeLabel x (p n) (p (n + 1)) < edgeLabel x (p (n + 1)) (p (n + 2))
        else edgeLabel x (p (n + 1)) (p (n + 2)) < edgeLabel x (p n) (p (n + 1)))) ↔
      ∃ u, ¬FiniteVertices (monotoneTree increasing (markedSubtree u x)) := by
  constructor
  · rintro ⟨p, hp, hpath⟩
    obtain ⟨a, hup⟩ := exists_upward_tail hp (fun n => (hpath n).1)
    obtain ⟨s, hs, hdecomp⟩ := exists_outwardRay (fun n => (hpath n).1) hup
    have hroot : Present x.1 (p a) := (hpath a).1.1
    have hglobal : IsInfiniteRay x.1 (prependRay (p a) s) :=
      isInfiniteRay_prependRay hroot hs
    refine ⟨p a, (exists_infiniteRay_iff_not_finiteVertices _).mp ⟨s, ?_⟩⟩
    apply monotoneTree_ray hs
    intro n
    refine ⟨hs n, fun i hi => ?_⟩
    have hc := (hpath (a + i)).2
    rw [show a + i + 1 = a + (i + 1) by omega,
      show a + i + 2 = a + (i + 2) by omega, hdecomp i, hdecomp (i + 1),
      hdecomp (i + 2)] at hc
    have he (i : ℕ) :
        edgeLabel x (p a ++ rayAddress s i) (p a ++ rayAddress s (i + 1)) =
          x.2 (p a ++ rayAddress s (i + 1)) := by
      rw [← rayAddress_prependRay_add (p a) s i,
        ← rayAddress_prependRay_add (p a) s (i + 1)]
      exact edgeLabel_ray hglobal ((p a).length + i)
    simp only [markedSubtree]
    rw [take_rayAddress s (by simp only [rayAddress_length] at hi ⊢; omega),
      take_rayAddress s (by simp only [rayAddress_length] at hi ⊢; omega)]
    cases increasing
    · simpa only [Bool.false_eq_true, ↓reduceIte, he i, he (i + 1)] using hc
    · simpa only [↓reduceIte, he i, he (i + 1)] using hc
  · rintro ⟨u, hu⟩
    obtain ⟨s, hs⟩ := (exists_infiniteRay_iff_not_finiteVertices _).mpr hu
    have hQ := monotoneAddress_of_monotoneTree_ray hs
    have hs' : IsInfiniteRay (subtree x.1 u) s := fun n => monotoneAddress_present (hQ n)
    have hu' : Present x.1 u := present_of_isInfiniteRay_subtree hs'
    have hglobal : IsInfiniteRay x.1 (prependRay u s) := isInfiniteRay_prependRay hu' hs'
    let p : ℕ → Address := fun n => rayAddress (prependRay u s) (u.length + n)
    refine ⟨p, ?_, fun n => ⟨treeAdjacent_ray hglobal (u.length + n), ?_⟩⟩
    · intro m n hmn
      have hl := congrArg List.length hmn
      simp only [p, rayAddress_length] at hl
      omega
    · have hc := monotoneAddress_ray_comparison hQ n
      simp only [markedSubtree] at hc
      have he (n : ℕ) :
          edgeLabel x (u ++ rayAddress s n) (u ++ rayAddress s (n + 1)) =
            x.2 (u ++ rayAddress s (n + 1)) := by
        rw [← rayAddress_prependRay_add u s n, ← rayAddress_prependRay_add u s (n + 1)]
        exact edgeLabel_ray hglobal (u.length + n)
      simp only [p, rayAddress_prependRay_add]
      cases increasing
      · simpa only [Bool.false_eq_true, ↓reduceIte, he n, he (n + 1)] using hc
      · simpa only [↓reduceIte, he n, he (n + 1)] using hc

private theorem measurableSet_monotoneAddress (increasing : Bool) (u : Address) :
    MeasurableSet {x : EdgeMarkedTree ℝ | MonotoneAddress increasing x u} := by
  have hp : MeasurableSet {x : EdgeMarkedTree ℝ | Present x.1 u} :=
    (measurableSet_present u).preimage measurable_fst
  unfold MonotoneAddress
  cases increasing <;> measurability

private theorem measurable_markedSubtree (u : Address) :
    Measurable (markedSubtree u) := by
  apply Measurable.prodMk (measurable_subtree u |>.comp measurable_fst)
  exact measurable_pi_iff.mpr fun v => (measurable_pi_apply (u ++ v)).comp measurable_snd

private theorem measurable_monotoneTree (increasing : Bool) :
    Measurable (monotoneTree increasing) := by
  classical
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro u
  change Measurable (fun x : EdgeMarkedTree ℝ =>
    if MonotoneAddress increasing x u then x.1.val u else 0)
  exact Measurable.ite (measurableSet_monotoneAddress increasing u)
    ((continuous_offspring u).measurable.comp measurable_fst) measurable_const

private theorem measurableSet_badPath (increasing : Bool) :
    MeasurableSet {x : EdgeMarkedTree ℝ | ∃ u,
      ¬FiniteVertices (monotoneTree increasing (markedSubtree u x))} := by
  rw [show {x : EdgeMarkedTree ℝ | ∃ u,
      ¬FiniteVertices (monotoneTree increasing (markedSubtree u x))} =
    ⋃ u : Address, {x : EdgeMarkedTree ℝ |
      ¬FiniteVertices (monotoneTree increasing (markedSubtree u x))} by ext; simp]
  apply MeasurableSet.iUnion
  intro u
  exact measurableSet_finiteVertices.compl.preimage
    ((measurable_monotoneTree increasing).comp (measurable_markedSubtree u))

private theorem measurableSet_noInfiniteIncreasingPath :
    MeasurableSet {x : EdgeMarkedTree ℝ | NoInfiniteIncreasingPath x} := by
  have h := (measurableSet_badPath true).compl
  apply h.congr
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, NoInfiniteIncreasingPath]
  exact not_congr (badPath_iff_exists_monotone_subtree true x).symm

private theorem measurableSet_noInfiniteDecreasingPath :
    MeasurableSet {x : EdgeMarkedTree ℝ | NoInfiniteDecreasingPath x} := by
  have h := (measurableSet_badPath false).compl
  apply h.congr
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, NoInfiniteDecreasingPath]
  exact not_congr (badPath_iff_exists_monotone_subtree false x).symm

private theorem measurableSet_rawGenuineLabelsDistinct :
    MeasurableSet {x : EdgeMarkedTree ℝ | GenuineLabelsDistinct x} := by
  have hp (u : Address) : MeasurableSet {x : EdgeMarkedTree ℝ | Present x.1 u} :=
    (measurableSet_present u).preimage measurable_fst
  unfold GenuineLabelsDistinct
  measurability

end BGW.Spine

end
