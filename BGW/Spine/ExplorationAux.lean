/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.PointedShape

/-!
# Generic tree-walk helpers for greedy exploration

Closed-walk exclusion from distinct successive labels and finiteness of one address's
parent/child neighbourhood. These lemmas do not depend on the greedy automaton.
-/

@[expose] public section

noncomputable section

open BGW BGW.LocallyFinite

namespace BGW.Spine

/-- Genuine adjacency is symmetric. -/
private theorem treeAdjacent_comm {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) : TreeAdjacent T v u := by
  obtain ⟨hu, hv, huv⟩ := h
  exact ⟨hv, hu, huv.symm⟩

/-- Genuine adjacency excludes loops. -/
private theorem treeAdjacent_ne {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) : u ≠ v := by
  intro heq
  subst v
  rcases h.2.2 with h | h
  · have hlen := congrArg List.length h.2
    have hpos : 0 < u.length := List.length_pos_iff.mpr h.1
    simp only [List.length_dropLast] at hlen
    omega
  · have hlen := congrArg List.length h.2
    have hpos : 0 < u.length := List.length_pos_iff.mpr h.1
    simp only [List.length_dropLast] at hlen
    omega

/-- At a maximum-depth vertex of an adjacency path, each neighbour is its parent. -/
private theorem eq_dropLast_of_treeAdjacent_of_length_le {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) (hlen : v.length ≤ u.length) :
    u ≠ [] ∧ v = u.dropLast := by
  rcases h.2.2 with huv | hvu
  · exact ⟨huv.1, huv.2.symm⟩
  · exfalso
    have hlen' := congrArg List.length hvu.2
    have hpos : 0 < v.length := List.length_pos_iff.mpr hvu.1
    simp only [List.length_dropLast] at hlen'
    omega

/-- A path whose distinct steps have distinct labels cannot repeat a vertex in a tree. -/
private theorem injective_of_treeAdjacent_of_injective_label {T : Tree}
    {ℓ : Address → Address → ℝ}
    {p : ℕ → Address} (hcomm : ∀ {u v}, TreeAdjacent T u v → ℓ u v = ℓ v u)
    (hadj : ∀ n, TreeAdjacent T (p n) (p (n + 1)))
    (hstep : Function.Injective (fun n => ℓ (p n) (p (n + 1)))) :
    Function.Injective p := by
  intro i j hij
  by_contra hijidx
  wlog hijlt : i < j generalizing i j with H
  · have hji : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hijlt) (Ne.symm hijidx)
    exact H hij.symm (Ne.symm hijidx) hji
  have hIJ : i + 2 ≤ j := by
    have hne : i + 1 ≠ j := by
      intro heq
      have hself := hadj i
      rw [heq, ← hij] at hself
      exact treeAdjacent_ne hself rfl
    omega
  have hnonempty : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hijlt⟩⟩
  obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image (Finset.Ico i j)
    (fun n => (p n).length) hnonempty
  have hdi : i ≤ d ∧ d < j := Finset.mem_Ico.mp hd
  have hid : i ≤ d := hdi.1
  have hdj : d < j := hdi.2
  let prev := if d = i then j - 1 else d - 1
  let next := if d + 1 = j then i else d + 1
  have hprev_mem : prev ∈ Finset.Ico i j := by
    apply Finset.mem_Ico.mpr
    by_cases hdeq : d = i <;> simp only [prev, hdeq, ite_true, ite_false] <;> omega
  have hnext_mem : next ∈ Finset.Ico i j := by
    apply Finset.mem_Ico.mpr
    by_cases hdeq : d + 1 = j <;> simp only [next, hdeq, ite_true, ite_false] <;> omega
  have hprev_succ : p (prev + 1) = p d := by
    by_cases hdeq : d = i
    · have hprevj : prev + 1 = j := by simp only [prev, hdeq, ite_true]; omega
      rw [hprevj, ← hij, hdeq]
    · have hprevj : prev + 1 = d := by simp only [prev, hdeq, ite_false]; omega
      exact congrArg p hprevj
  have hnext_succ : p (d + 1) = p next := by
    by_cases hdeq : d + 1 = j
    · rw [hdeq, ← hij]
      simp only [next, hdeq, ite_true]
    · simp only [next, hdeq, ite_false]
  have hadjprev : TreeAdjacent T (p prev) (p d) := by
    simpa only [hprev_succ] using hadj prev
  have hadjnext : TreeAdjacent T (p d) (p next) := by
    simpa only [hnext_succ] using hadj d
  have hprev := eq_dropLast_of_treeAdjacent_of_length_le (treeAdjacent_comm hadjprev)
    (hdmax prev hprev_mem)
  have hnext := eq_dropLast_of_treeAdjacent_of_length_le hadjnext
    (hdmax next hnext_mem)
  have hpn : p next = p prev := hnext.2.trans hprev.2.symm
  have hlabels : ℓ (p prev) (p d) = ℓ (p d) (p next) := by
    calc
      ℓ (p prev) (p d) = ℓ (p d) (p prev) :=
        hcomm hadjprev
      _ = ℓ (p d) (p next) := by rw [hpn]
  have hprevd : prev ≠ d := by
    by_cases hdeq : d = i <;> simp only [prev, hdeq, ite_true, ite_false] <;> omega
  apply hprevd
  apply hstep
  change ℓ (p prev) (p (prev + 1)) = ℓ (p d) (p (d + 1))
  rw [hprev_succ, hnext_succ]
  exact hlabels

/-- Presence at a one-step extension is computed by the offspring count. -/
private theorem present_append_singleton_iff' (T : Tree) (v : Address) (j : ℕ) :
    Present T (v ++ [j]) ↔ Present T v ∧ 1 ≤ j ∧ j ≤ T.val v := by
  induction v generalizing T with
  | nil => simp [present_cons, degree]
  | cons i v ih =>
    simp only [List.cons_append, present_cons, ih (child T i), child_offspring]
    tauto

/-- A nonempty address is an extension of its parent. -/
private theorem exists_eq_append_singleton_of_dropLast_eq {u v : Address}
    (hv : v ≠ []) (h : u = v.dropLast) : ∃ j, v = u ++ [j] := by
  obtain ⟨w, j, rfl⟩ := v.eq_nil_or_concat.resolve_left hv
  refine ⟨j, ?_⟩
  have hw : u = w := by
    rw [List.concat_eq_append, List.dropLast_concat] at h
    exact h
  simpa only [List.concat_eq_append] using congrArg (· ++ [j]) hw.symm

/-- The set of addresses adjacent to one address is finite. -/
private theorem finite_treeAdjacents (T : Tree) (v : Address) :
    {w | TreeAdjacent T v w}.Finite := by
  classical
  have hfin : ((fun j => v ++ [j]) '' Set.Iic (T.val v)).Finite :=
    Set.Finite.image _ (Set.finite_Iic _)
  apply ((Set.finite_singleton v.dropLast).union hfin).subset
  intro w hw
  rcases hw.2.2 with hvw | hwv
  · exact Or.inl hvw.2.symm
  · obtain ⟨j, rfl⟩ := exists_eq_append_singleton_of_dropLast_eq hwv.1 hwv.2.symm
    have hp := (present_append_singleton_iff' T v j).mp hw.2.1
    exact Or.inr ⟨j, hp.2.2, rfl⟩


end BGW.Spine

end
