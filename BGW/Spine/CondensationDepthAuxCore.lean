/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.CondensationTree
import all BGW.Spine.CondensationTree

/-! Private deterministic helpers for maximum-degree depth through a condensation tree. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal
open BGW
open BGW.LocallyFinite

namespace BGW.Spine.CondensationDepthAux

theorem length_condensationSpineAddress (z : CondensationInput) (n : ℕ) :
    (condensationSpineAddress z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (spineAddress z.steps (n + 1)).length = n + 1
      rw [spineAddress, List.length_append]
      simp only [List.length_singleton]
      change (spineAddress z.steps n).length = n at ih
      omega

private theorem ne_top_subtree_ofTree {T : LocallyFinite.Tree} (u : Address) :
    (Extended.ofTree T).val u ≠ ⊤ := by
  simp

private theorem eq_spine_suffix_of_present_top (z : CondensationInput) :
    ∀ (u : Address) (n : ℕ) (_ : n ≤ z.depth),
      Extended.Present (condensationTree z) (condensationSpineAddress z n ++ u) →
      (condensationTree z).val (condensationSpineAddress z n ++ u) = ⊤ →
      condensationSpineAddress z n ++ u = condensationSpineAddress z z.depth
  | [], n, hn, hp, ht => by
      have hdeg := degree_condensationSpineAddress z n hn
      simp only [Extended.degree, Extended.subtree_offspring, List.append_nil] at hdeg
      have ht' : (condensationTree z).val (condensationSpineAddress z n) = ⊤ := by
        simpa only [List.append_nil] using ht
      rw [ht'] at hdeg
      split_ifs at hdeg with hlt
      · simp at hdeg
      · simp at hlt
        have hnd : n = z.depth := by omega
        simp [hnd]
  | j :: u, n, hn, hp, ht => by
      have hp0 := hp
      rw [extended_present_append] at hp0
      have hj := (Extended.present_cons _ j u).mp hp0.2
      by_cases hlt : n < z.depth
      · have hsp : j = (z.steps n).1.2 := by
          by_contra hne
          have hvalid : 1 ≤ j ∧ j ≤ (z.steps n).1.1 := by
            have hdeg := degree_condensationSpineAddress z n hn
            simp only [hlt, ite_true] at hdeg
            refine ⟨hj.1, ?_⟩
            have hjdeg := hj.2.1
            rw [hdeg] at hjdeg
            exact_mod_cast hjdeg
          have hoff := subtree_condensationTree_off z n hlt j hvalid hne
          have hval := congrArg (fun S : Extended.Tree => S.val u) hoff
          simp only [Extended.subtree_offspring, List.append_assoc,
            List.singleton_append] at hval
          rw [ht] at hval
          exact (ne_top_subtree_ofTree u hval.symm).elim
        subst j
        have hnext : n + 1 ≤ z.depth := by omega
        have hrec := eq_spine_suffix_of_present_top z u (n + 1) hnext (by
          simpa only [condensationSpineAddress, spineAddress, List.append_assoc,
            List.singleton_append] using hp) (by
          simpa only [condensationSpineAddress, spineAddress, List.append_assoc,
            List.singleton_append] using ht)
        simpa only [condensationSpineAddress, spineAddress, List.append_assoc,
          List.singleton_append] using hrec
      · have hnd : n = z.depth := by omega
        have hterm := subtree_condensationTree_terminal z j hj.1
        rw [← hnd] at hterm
        have hval := congrArg (fun S : Extended.Tree => S.val u) hterm
        simp only [Extended.subtree_offspring, List.append_assoc,
          List.singleton_append] at hval
        rw [ht] at hval
        exact (ne_top_subtree_ofTree u hval.symm).elim

theorem eq_condensation_terminal_of_isTerminal (z : CondensationInput) (u : Address)
    (hu : Extended.Present (condensationTree z) u ∧ (condensationTree z).val u = ⊤) :
    u = condensationSpineAddress z z.depth := by
  simpa only [condensationSpineAddress, spineAddress, List.nil_append] using
    eq_spine_suffix_of_present_top z u 0 (Nat.zero_le _) (by
      simpa only [condensationSpineAddress, spineAddress, List.nil_append] using hu.1) (by
      simpa only [condensationSpineAddress, spineAddress, List.nil_append] using hu.2)

end BGW.Spine.CondensationDepthAux
