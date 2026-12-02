/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Tree.Height
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fin.Basic
import BGW.Combinatorics.Dissection.Basic

/-!
# Auxiliary clock intervals for noncrossing trees

A rank on depth-first addresses whose child values satisfy the left-corner recurrence has
contiguous sibling blocks. In particular, such a rank is injective on vertex addresses.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossingTree

open BGW

private def clockLeftSize (l : List ℕ → ℕ) (t : PlaneTree) (u : List ℕ) : ℕ :=
  ((((t.fringe? u).getD PlaneTree.leaf).children.take (l u)).map PlaneTree.size).sum

private def clockBefore (ts : List PlaneTree) (a : ℕ) : ℕ :=
  ((ts.take a).map PlaneTree.size).sum

private def clockFoldBit (l : List ℕ → ℕ) (u : List ℕ) (a : ℕ) : ℕ :=
  if a + 1 ≤ l u then 1 else 0

private def ClockSteps (l : List ℕ → ℕ) (t : PlaneTree) (r : List ℕ → ℤ) : Prop :=
  ∀ u ts a, t.fringe? u = some (PlaneTree.node ts) → a < ts.length →
    r (u ++ [a]) + (clockLeftSize l t u : ℤ) + (clockFoldBit l u a : ℤ) =
      r u + 1 + (clockBefore ts a : ℤ) + (clockLeftSize l t (u ++ [a]) : ℤ)

private theorem clockLeftSize_cons (l : List ℕ → ℕ) (ts : List PlaneTree) (a : ℕ)
    (u : List ℕ) (ha : a < ts.length) :
    clockLeftSize (fun v => l (a :: v)) ts[a] u =
      clockLeftSize l (PlaneTree.node ts) (a :: u) := by
  unfold clockLeftSize
  simp [List.getElem?_eq_getElem ha]

private theorem clockSteps_cons {l : List ℕ → ℕ} {ts : List PlaneTree} {r : List ℕ → ℤ}
    (h : ClockSteps l (PlaneTree.node ts) r) (a : ℕ) (ha : a < ts.length) :
    ClockSteps (fun v => l (a :: v)) ts[a] (fun v => r (a :: v)) := by
  intro u us b hu hb
  have hh := h (a :: u) us b (by
    simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hu) hb
  simpa only [List.cons_append, clockLeftSize_cons, clockFoldBit] using hh

private theorem clockBefore_mono {ts : List PlaneTree} {a b : ℕ} (h : a ≤ b) :
    clockBefore ts a ≤ clockBefore ts b := by
  obtain ⟨rest, hr⟩ := (List.take_prefix_take_left h).map PlaneTree.size
  rw [clockBefore, clockBefore, ← hr, List.sum_append]
  omega

private theorem clockBefore_succ {ts : List PlaneTree} {a : ℕ} (ha : a < ts.length) :
    clockBefore ts (a + 1) = clockBefore ts a + ts[a].size := by
  rw [clockBefore, clockBefore, List.take_succ_eq_append_getElem ha, List.map_append,
    List.sum_append]
  simp

private theorem clockFoldBit_mono {l : List ℕ → ℕ} {u : List ℕ} {a b : ℕ} (h : a ≤ b) :
    clockFoldBit l u b ≤ clockFoldBit l u a := by
  unfold clockFoldBit
  split_ifs <;> omega

private theorem clockFoldBit_le_one (l : List ℕ → ℕ) (u : List ℕ) (a : ℕ) :
    clockFoldBit l u a ≤ 1 := by
  unfold clockFoldBit
  split_ifs <;> omega

private theorem clockLeftSize_root (l : List ℕ → ℕ) (ts : List PlaneTree) :
    clockLeftSize l (PlaneTree.node ts) [] = clockBefore ts (l []) := by
  simp only [clockLeftSize, PlaneTree.fringe?_nil, Option.getD_some,
    PlaneTree.children_node, clockBefore]

private theorem clockBefore_le_sum (ts : List PlaneTree) (a : ℕ) :
    clockBefore ts a ≤ (ts.map PlaneTree.size).sum := by
  obtain ⟨rest, hr⟩ := (List.take_prefix a ts).map PlaneTree.size
  rw [clockBefore, ← hr, List.sum_append]
  omega

private theorem clock_fringe_interval (t : PlaneTree) (l : List ℕ → ℕ) (r : List ℕ → ℤ)
    (hsteps : ClockSteps l t r) :
    ∀ {u v : List ℕ} {s q : PlaneTree}, t.fringe? u = some s → t.fringe? v = some q →
      u <+: v → r u - (clockLeftSize l t u : ℤ) ≤ r v ∧
        r v < r u - (clockLeftSize l t u : ℤ) + s.size := by
  induction t generalizing l r with
  | node ts ih =>
    intro u v s q hu hv huv
    cases u with
    | nil =>
      have hs : PlaneTree.node ts = s := by simpa using hu
      subst s
      cases v with
      | nil =>
        have hleft : clockLeftSize l (PlaneTree.node ts) [] ≤
            (ts.map PlaneTree.size).sum := by
          rw [clockLeftSize_root]
          exact clockBefore_le_sum ts (l [])
        simp only [PlaneTree.size_node]
        constructor
        · omega
        · have := PlaneTree.size_pos (PlaneTree.node ts)
          simp only [PlaneTree.size_node] at this ⊢
          omega
      | cons a v =>
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hv
        have hsp := hsteps [] ts a (by simp) ha
        have hchild := ih ts[a] (List.getElem_mem ha) (fun w => l (a :: w)) (fun w => r (a :: w))
          (clockSteps_cons hsteps a ha) (u := []) (v := v) (q := q)
          (by rfl)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv)
          (by simp)
        have hbefore : clockBefore ts a + ts[a].size ≤
            (ts.map PlaneTree.size).sum := by
          rw [← clockBefore_succ ha]
          exact clockBefore_le_sum ts (a + 1)
        simp only [PlaneTree.size_node]
        simp only [clockLeftSize_cons] at hchild
        simp only [List.nil_append] at hsp
        have hbit := clockFoldBit_le_one l [] a
        omega
    | cons a u =>
      cases v with
      | nil => simp at huv
      | cons b v =>
        have htail : u <+: v := (List.cons_prefix_cons.mp huv).2
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp huv
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hu
        have hh := ih ts[a] (List.getElem_mem ha) (fun w => l (a :: w)) (fun w => r (a :: w))
          (clockSteps_cons hsteps a ha) (u := u) (v := v) (q := q)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hu)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv)
          htail
        simpa only [clockLeftSize_cons] using hh

private theorem clock_child_interval {ts : List PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ}
    (hsteps : ClockSteps l (PlaneTree.node ts) r) {a : ℕ} {v : List ℕ} {q : PlaneTree}
    (ha : a < ts.length) (hv : (PlaneTree.node ts).fringe? (a :: v) = some q) :
    r [] + 1 + (clockBefore ts a : ℤ) - (clockLeftSize l (PlaneTree.node ts) [] : ℤ) -
          (clockFoldBit l [] a : ℤ) ≤ r (a :: v) ∧
      r (a :: v) < r [] + 1 + (clockBefore ts a : ℤ) -
          (clockLeftSize l (PlaneTree.node ts) [] : ℤ) - (clockFoldBit l [] a : ℤ) +
        ts[a].size := by
  have hsp := hsteps [] ts a (by simp) ha
  have hchild := clock_fringe_interval ts[a] (fun w => l (a :: w)) (fun w => r (a :: w))
    (clockSteps_cons hsteps a ha) (u := []) (v := v) (q := q)
    (by rfl)
    (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv) (by simp)
  simp only [clockLeftSize_cons, List.nil_append] at hsp hchild
  omega

private theorem clock_fringe_block (t : PlaneTree) (l : List ℕ → ℕ) (r : List ℕ → ℤ)
    (hsteps : ClockSteps l t r) :
    ∀ {u v : List ℕ} {s q : PlaneTree}, t.fringe? u = some s → t.fringe? v = some q →
      u <+: v → r u - (clockLeftSize l t u : ℤ) ≤
          r v - (clockLeftSize l t v : ℤ) ∧
        r v - (clockLeftSize l t v : ℤ) + q.size ≤
          r u - (clockLeftSize l t u : ℤ) + s.size := by
  induction t generalizing l r with
  | node ts ih =>
    intro u v s q hu hv huv
    cases u with
    | nil =>
      have hs : PlaneTree.node ts = s := by simpa using hu
      subst s
      cases v with
      | nil =>
        have hq : PlaneTree.node ts = q := by simpa using hv
        subst q
        exact ⟨le_rfl, le_rfl⟩
      | cons a v =>
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hv
        have hsp := hsteps [] ts a (by simp) ha
        have hchild := ih ts[a] (List.getElem_mem ha) (fun w => l (a :: w))
          (fun w => r (a :: w)) (clockSteps_cons hsteps a ha)
          (u := []) (v := v) (q := q) (by rfl)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv) (by simp)
        have hbefore : clockBefore ts a + ts[a].size ≤
            (ts.map PlaneTree.size).sum := by
          rw [← clockBefore_succ ha]
          exact clockBefore_le_sum ts (a + 1)
        simp only [PlaneTree.size_node]
        simp only [clockLeftSize_cons] at hchild
        simp only [List.nil_append] at hsp
        have hbit := clockFoldBit_le_one l [] a
        omega
    | cons a u =>
      cases v with
      | nil => simp at huv
      | cons b v =>
        have htail : u <+: v := (List.cons_prefix_cons.mp huv).2
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp huv
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hu
        have hh := ih ts[a] (List.getElem_mem ha) (fun w => l (a :: w))
          (fun w => r (a :: w)) (clockSteps_cons hsteps a ha)
          (u := u) (v := v) (q := q)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hu)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv) htail
        simpa only [clockLeftSize_cons] using hh

private theorem clock_child_block {ts : List PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ}
    (hsteps : ClockSteps l (PlaneTree.node ts) r) {a : ℕ} {v : List ℕ} {q : PlaneTree}
    (ha : a < ts.length) (hv : (PlaneTree.node ts).fringe? (a :: v) = some q) :
    r [] + 1 + (clockBefore ts a : ℤ) - (clockLeftSize l (PlaneTree.node ts) [] : ℤ) -
          (clockFoldBit l [] a : ℤ) ≤ r (a :: v) -
          (clockLeftSize l (PlaneTree.node ts) (a :: v) : ℤ) ∧
      r (a :: v) - (clockLeftSize l (PlaneTree.node ts) (a :: v) : ℤ) + q.size ≤
        r [] + 1 + (clockBefore ts a : ℤ) - (clockLeftSize l (PlaneTree.node ts) [] : ℤ) -
          (clockFoldBit l [] a : ℤ) + ts[a].size := by
  have hsp := hsteps [] ts a (by simp) ha
  have hchild := clock_fringe_block ts[a] (fun w => l (a :: w)) (fun w => r (a :: w))
    (clockSteps_cons hsteps a ha) (u := []) (v := v) (q := q)
    (by rfl)
    (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv) (by simp)
  simp only [clockLeftSize_cons, List.nil_append] at hsp hchild
  omega

private theorem clock_child_ne_root {ts : List PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ}
    (hsteps : ClockSteps l (PlaneTree.node ts) r) {a : ℕ} {v : List ℕ} {q : PlaneTree}
    (ha : a < ts.length) (hv : (PlaneTree.node ts).fringe? (a :: v) = some q) :
    r (a :: v) ≠ r [] := by
  have hh := clock_child_interval hsteps ha hv
  by_cases hsel : a + 1 ≤ l []
  · have hmono := clockBefore_mono (ts := ts) hsel
    rw [clockBefore_succ ha] at hmono
    rw [← clockLeftSize_root] at hmono
    simp only [clockFoldBit, hsel, ↓reduceIte, Int.natCast_one] at hh
    omega
  · have hle : l [] ≤ a := by omega
    have hmono := clockBefore_mono (ts := ts) hle
    simp only [clockFoldBit, hsel, ↓reduceIte, Int.natCast_zero] at hh
    rw [← clockLeftSize_root] at hmono
    omega

private theorem clock_root_outside_block {ts : List PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ} (hsteps : ClockSteps l (PlaneTree.node ts) r)
    {a : ℕ} {v : List ℕ} {q : PlaneTree} (ha : a < ts.length)
    (hv : (PlaneTree.node ts).fringe? (a :: v) = some q) :
    r [] < r (a :: v) - (clockLeftSize l (PlaneTree.node ts) (a :: v) : ℤ) ∨
      r (a :: v) - (clockLeftSize l (PlaneTree.node ts) (a :: v) : ℤ) + q.size ≤ r [] := by
  have hh := clock_child_block hsteps ha hv
  by_cases hsel : a + 1 ≤ l []
  · have hmono := clockBefore_mono (ts := ts) hsel
    rw [clockBefore_succ ha] at hmono
    rw [← clockLeftSize_root] at hmono
    simp only [clockFoldBit, hsel, ↓reduceIte, Int.natCast_one] at hh
    right
    omega
  · have hle : l [] ≤ a := by omega
    have hmono := clockBefore_mono (ts := ts) hle
    simp only [clockFoldBit, hsel, ↓reduceIte, Int.natCast_zero] at hh
    rw [← clockLeftSize_root] at hmono
    left
    omega

private theorem clock_strict_ancestor_outside (t : PlaneTree) (l : List ℕ → ℕ)
    (r : List ℕ → ℤ) (hsteps : ClockSteps l t r) :
    ∀ {u v : List ℕ} {s q : PlaneTree}, t.fringe? u = some s → t.fringe? v = some q →
      u <+: v → u ≠ v → r u < r v - (clockLeftSize l t v : ℤ) ∨
        r v - (clockLeftSize l t v : ℤ) + q.size ≤ r u := by
  induction t generalizing l r with
  | node ts ih =>
    intro u v s q hu hv huv hne
    cases u with
    | nil =>
      cases v with
      | nil => exact (hne rfl).elim
      | cons a v =>
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hv
        exact clock_root_outside_block hsteps ha hv
    | cons a u =>
      cases v with
      | nil => simp at huv
      | cons b v =>
        have htail : u <+: v := (List.cons_prefix_cons.mp huv).2
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp huv
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hu
        have hh := ih ts[a] (List.getElem_mem ha) (fun w => l (a :: w))
          (fun w => r (a :: w)) (clockSteps_cons hsteps a ha)
          (u := u) (v := v) (q := q)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hu)
          (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv) htail (by
            intro heq
            apply hne
            rw [heq])
        simpa only [clockLeftSize_cons] using hh

private theorem clock_injective_of_steps (t : PlaneTree) (l : List ℕ → ℕ)
    (r : List ℕ → ℤ)
    (hsteps : ClockSteps l t r) :
    ∀ {u v : List ℕ} {s q : PlaneTree}, t.fringe? u = some s → t.fringe? v = some q →
      r u = r v → u = v := by
  induction t generalizing l r with
  | node ts ih =>
    intro u v s q hu hv heq
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons b v =>
        have hb : b < ts.length := by
          by_contra hb
          have hn : ts[b]? = none := List.getElem?_eq_none (by simpa using hb)
          simp [hn] at hv
        exact (clock_child_ne_root hsteps hb hv heq.symm).elim
    | cons a u =>
      cases v with
      | nil =>
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hu
        exact (clock_child_ne_root hsteps ha hu heq).elim
      | cons b v =>
        have ha : a < ts.length := by
          by_contra ha
          have hn : ts[a]? = none := List.getElem?_eq_none (by simpa using ha)
          simp [hn] at hu
        have hb : b < ts.length := by
          by_contra hb
          have hn : ts[b]? = none := List.getElem?_eq_none (by simpa using hb)
          simp [hn] at hv
        by_cases hab : a = b
        · subst b
          congr 1
          exact ih ts[a] (List.getElem_mem ha) (fun w => l (a :: w)) (fun w => r (a :: w))
            (clockSteps_cons hsteps a ha)
            (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hu)
            (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem ha] using hv) heq
        · have hau := clock_child_interval hsteps ha hu
          have hbv := clock_child_interval hsteps hb hv
          have hab' : a < b ∨ b < a := by omega
          rcases hab' with hab' | hab'
          · have hmono := clockBefore_mono (ts := ts) (show a + 1 ≤ b by omega)
            rw [clockBefore_succ ha] at hmono
            have hbit := clockFoldBit_mono (l := l) (u := []) (show a ≤ b by omega)
            omega
          · have hmono := clockBefore_mono (ts := ts) (show b + 1 ≤ a by omega)
            rw [clockBefore_succ hb] at hmono
            have hbit := clockFoldBit_mono (l := l) (u := []) (show b ≤ a by omega)
            omega

private def RankCross (e f : Sym2 ℤ) : Prop :=
  ∃ a b c d : ℤ, a < b ∧ b < c ∧ c < d ∧
    ((e = s(a,c) ∧ f = s(b,d)) ∨ (e = s(b,d) ∧ f = s(a,c)))

private theorem rankCross_symm {e f : Sym2 ℤ} (h : RankCross e f) : RankCross f e := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hh⟩ := h
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  exact hh.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)

private def rankBetween (x y z : ℤ) : Prop := min x y < z ∧ z < max x y

private theorem not_rankBetween_of_lt {x y z : ℤ} (hx : z < x) (hy : z < y) :
    ¬rankBetween x y z := by
  intro h
  exact (not_lt_of_ge (le_min hx.le hy.le)) h.1

private theorem not_rankBetween_of_gt {x y z : ℤ} (hx : x < z) (hy : y < z) :
    ¬rankBetween x y z := by
  intro h
  exact (not_lt_of_ge (max_le hx.le hy.le)) h.2

private theorem rankCross_between {p c q d : ℤ}
    (h : RankCross s(p,c) s(q,d)) : rankBetween q d p ∨ rankBetween q d c := by
  obtain ⟨a, b, x, y, hab, hbx, hxy, hh⟩ := h
  rcases hh with hh | hh
  · rcases Sym2.eq_iff.mp hh.1 with hp | hp <;>
      rcases Sym2.eq_iff.mp hh.2 with hq | hq <;>
      simp only [rankBetween] <;> omega
  · rcases Sym2.eq_iff.mp hh.1 with hp | hp <;>
      rcases Sym2.eq_iff.mp hh.2 with hq | hq <;>
      simp only [rankBetween] <;> omega

private theorem rankCross_disjoint {p c q d : ℤ} (h : RankCross s(p,c) s(q,d)) :
    p ≠ q ∧ p ≠ d ∧ c ≠ q ∧ c ≠ d := by
  obtain ⟨a, b, x, y, hab, hbx, hxy, hh⟩ := h
  rcases hh with hh | hh
  · rcases Sym2.eq_iff.mp hh.1 with hp | hp <;>
      rcases Sym2.eq_iff.mp hh.2 with hq | hq <;> omega
  · rcases Sym2.eq_iff.mp hh.1 with hp | hp <;>
      rcases Sym2.eq_iff.mp hh.2 with hq | hq <;> omega

private theorem fringe_child {t : PlaneTree} {u : List ℕ} {ts : List PlaneTree} {a : ℕ}
    (hu : t.fringe? u = some (PlaneTree.node ts)) (ha : a < ts.length) :
    t.fringe? (u ++ [a]) = some ts[a] := by
  rw [PlaneTree.fringe?_append, hu]
  simp [List.getElem?_eq_getElem ha]

private theorem clock_root_noncrossing (ts : List PlaneTree) (l : List ℕ → ℕ)
    (r : List ℕ → ℤ) (hsteps : ClockSteps l (PlaneTree.node ts) r)
    {a : ℕ} (ha : a < ts.length) {v : List ℕ} {us : List PlaneTree} {b : ℕ}
    (hv : (PlaneTree.node ts).fringe? v = some (PlaneTree.node us)) (hb : b < us.length) :
    ¬RankCross s(r [a], r []) s(r (v ++ [b]), r v) := by
  cases v with
  | nil =>
    intro h
    have hd := rankCross_disjoint h
    exact hd.2.2.2 rfl
  | cons c v =>
    have hc : c < ts.length := by
      by_contra hc
      have hn : ts[c]? = none := List.getElem?_eq_none (by simpa using hc)
      simp [hn] at hv
    have hac := fringe_child (t := PlaneTree.node ts) (u := []) (by simp) ha
    have hvc := fringe_child hv hb
    have hA := clock_child_interval hsteps ha (v := []) (q := ts[a]) (by exact hac)
    have hP := clock_child_interval hsteps hc hv
    have hC := clock_child_interval hsteps hc (v := v ++ [b]) (q := us[b]) hvc
    have hroot := clock_root_outside_block hsteps hc hv
    have hlocal := clock_fringe_interval (PlaneTree.node ts) l r hsteps hv hvc
      (List.prefix_append (c :: v) [b])
    have hparent := clock_fringe_interval (PlaneTree.node ts) l r hsteps hv hv
      (List.prefix_refl (c :: v))
    simp only [List.cons_append] at hA hP hC hlocal hparent ⊢
    by_cases hac' : a = c
    · subst c
      cases v with
      | nil =>
        intro h
        exact (rankCross_disjoint h).2.1 rfl
      | cons d v =>
        have hpref : [a] <+: a :: d :: v := by simp
        have hout := clock_strict_ancestor_outside (PlaneTree.node ts) l r hsteps
          (u := [a]) (v := a :: d :: v) (q := PlaneTree.node us)
          (by exact hac) hv hpref (by simp)
        simp only [List.cons_append] at hlocal
        intro h
        have hbetween := rankCross_between h
        have hr : ¬rankBetween (r ((a :: d :: v) ++ [b])) (r (a :: d :: v)) (r []) := by
          simp only [rankBetween, List.cons_append]
          rcases hroot with hroot | hroot <;> omega
        have haout : ¬rankBetween (r ((a :: d :: v) ++ [b])) (r (a :: d :: v)) (r [a]) := by
          simp only [rankBetween, List.cons_append]
          rcases hout with hout | hout <;> omega
        exact hbetween.elim haout hr
    · intro h
      have hbetween := rankCross_between h
      have hr : ¬rankBetween (r ((c :: v) ++ [b])) (r (c :: v)) (r []) := by
        simp only [rankBetween, List.cons_append]
        rcases hroot with hroot | hroot <;> omega
      have haout : ¬rankBetween (r ((c :: v) ++ [b])) (r (c :: v)) (r [a]) := by
        simp only [List.cons_append]
        have hord : a < c ∨ c < a := by omega
        rcases hord with hord | hord
        · have hmono := clockBefore_mono (ts := ts) (show a + 1 ≤ c by omega)
          rw [clockBefore_succ ha] at hmono
          have hbit := clockFoldBit_mono (l := l) (u := []) (show a ≤ c by omega)
          apply not_rankBetween_of_lt <;> omega
        · have hmono := clockBefore_mono (ts := ts) (show c + 1 ≤ a by omega)
          rw [clockBefore_succ hc] at hmono
          have hbit := clockFoldBit_mono (l := l) (u := []) (show c ≤ a by omega)
          apply not_rankBetween_of_gt <;> omega
      exact hbetween.elim haout hr

private theorem clock_noncrossing_of_steps (t : PlaneTree) (l : List ℕ → ℕ)
    (r : List ℕ → ℤ) (hsteps : ClockSteps l t r) :
    ∀ {u v : List ℕ} {ts us : List PlaneTree} {a b : ℕ},
      t.fringe? u = some (PlaneTree.node ts) → t.fringe? v = some (PlaneTree.node us) →
      a < ts.length → b < us.length →
      ¬RankCross s(r (u ++ [a]), r u) s(r (v ++ [b]), r v) := by
  induction t generalizing l r with
  | node forest ih =>
    intro u v ts us a b hu hv ha hb
    cases u with
    | nil =>
      have hua : ts = forest := by simpa using hu.symm
      subst ts
      cases v with
      | nil =>
        have hvb : us = forest := by simpa using hv.symm
        subst us
        intro h
        exact (rankCross_disjoint h).2.2.2 rfl
      | cons c v =>
        exact clock_root_noncrossing forest l r hsteps ha hv hb
    | cons c u =>
      cases v with
      | nil =>
        have hvb : us = forest := by simpa using hv.symm
        subst us
        exact fun h => clock_root_noncrossing forest l r hsteps hb hu ha (rankCross_symm h)
      | cons d v =>
        have hc : c < forest.length := by
          by_contra hc
          have hn : forest[c]? = none := List.getElem?_eq_none (by simpa using hc)
          simp [hn] at hu
        have hd : d < forest.length := by
          by_contra hd
          have hn : forest[d]? = none := List.getElem?_eq_none (by simpa using hd)
          simp [hn] at hv
        by_cases hcd : c = d
        · subst d
          exact ih forest[c] (List.getElem_mem hc) (fun w => l (c :: w))
            (fun w => r (c :: w)) (clockSteps_cons hsteps c hc)
            (by simpa [PlaneTree.fringe?_node_cons, List.cons_append,
              List.getElem?_eq_getElem hc] using hu)
            (by simpa [PlaneTree.fringe?_node_cons, List.cons_append,
              List.getElem?_eq_getElem hc] using hv) ha hb
        · have huc := fringe_child hu ha
          have hvc := fringe_child hv hb
          have hP := clock_child_interval hsteps hc
            (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hc] using hu)
          have hC := clock_child_interval hsteps hc huc
          have hQ := clock_child_interval hsteps hd
            (by simpa [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hd] using hv)
          have hD := clock_child_interval hsteps hd hvc
          simp only [List.cons_append, List.append_eq_has_append] at hP hC hQ hD ⊢
          intro h
          have hbetween := rankCross_between h
          have hp : ¬rankBetween (r ((d :: v) ++ [b])) (r (d :: v)) (r (c :: u)) := by
            simp only [List.cons_append]
            have hord : c < d ∨ d < c := by omega
            rcases hord with hord | hord
            · have hmono := clockBefore_mono (ts := forest) (show c + 1 ≤ d by omega)
              rw [clockBefore_succ hc] at hmono
              have hbit := clockFoldBit_mono (l := l) (u := []) (show c ≤ d by omega)
              apply not_rankBetween_of_lt <;> omega
            · have hmono := clockBefore_mono (ts := forest) (show d + 1 ≤ c by omega)
              rw [clockBefore_succ hd] at hmono
              have hbit := clockFoldBit_mono (l := l) (u := []) (show d ≤ c by omega)
              apply not_rankBetween_of_gt <;> omega
          have hc' : ¬rankBetween (r ((d :: v) ++ [b])) (r (d :: v))
              (r ((c :: u) ++ [a])) := by
            simp only [List.cons_append]
            have hord : c < d ∨ d < c := by omega
            rcases hord with hord | hord
            · have hmono := clockBefore_mono (ts := forest) (show c + 1 ≤ d by omega)
              rw [clockBefore_succ hc] at hmono
              have hbit := clockFoldBit_mono (l := l) (u := []) (show c ≤ d by omega)
              apply not_rankBetween_of_lt <;> omega
            · have hmono := clockBefore_mono (ts := forest) (show d + 1 ≤ c by omega)
              rw [clockBefore_succ hd] at hmono
              have hbit := clockFoldBit_mono (l := l) (u := []) (show d ≤ c by omega)
              apply not_rankBetween_of_gt <;> omega
          exact hbetween.elim hc' hp

/-- Relative ranks inside a fringe use the same clock recurrence. -/
private theorem clockSteps_fringe {t s : PlaneTree} {l : List ℕ → ℕ} {r : List ℕ → ℤ}
    (h : ClockSteps l t r) {u : List ℕ} (hu : t.fringe? u = some s) :
    ClockSteps (fun v => l (u ++ v)) s (fun v => r (u ++ v)) := by
  have hf (v : List ℕ) : t.fringe? (u ++ v) = s.fringe? v := by
    rw [PlaneTree.fringe?_append, hu, Option.bind_some]
  intro v ts a hv ha
  have he := h (u ++ v) ts a ((hf v).trans hv) ha
  have heq : t.fringe? (u ++ v ++ [a]) = s.fringe? (v ++ [a]) := by
    simpa only [List.append_assoc] using hf (v ++ [a])
  simpa only [← List.append_assoc, clockLeftSize, hf, heq, clockFoldBit] using he

private theorem fringe_child_index {ts : List PlaneTree} {a : ℕ} {v : List ℕ} {s : PlaneTree}
    (h : (PlaneTree.node ts).fringe? (a :: v) = some s) : a < ts.length := by
  by_contra ha
  have hn : ts[a]? = none := List.getElem?_eq_none (by omega)
  simp [hn] at h

private theorem clock_side_of_child {ts : List PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ}
    (h : ClockSteps l (PlaneTree.node ts) r)
    {a : ℕ} {v : List ℕ} {s : PlaneTree}
    (hv : (PlaneTree.node ts).fringe? (a :: v) = some s) :
    (r (a :: v) < r [] ↔ a < l []) ∧ r (a :: v) ≠ r [] := by
  have ha := fringe_child_index hv
  have hh := clock_child_interval h ha hv
  refine ⟨?_, clock_child_ne_root h ha hv⟩
  by_cases hsel : a + 1 ≤ l []
  · have hm := clockBefore_mono (ts := ts) hsel
    rw [clockBefore_succ ha, ← clockLeftSize_root] at hm
    simp only [clockFoldBit, hsel, ↓reduceIte, Int.natCast_one] at hh
    omega
  · have hm := clockBefore_mono (ts := ts) (show l [] ≤ a by omega)
    rw [← clockLeftSize_root] at hm
    simp only [clockFoldBit, hsel, ↓reduceIte, Int.natCast_zero] at hh
    omega

private theorem clock_lt_of_siblings {ts : List PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ} (h : ClockSteps l (PlaneTree.node ts) r)
    {a b : ℕ} {v w : List ℕ} {s q : PlaneTree}
    (hv : (PlaneTree.node ts).fringe? (a :: v) = some s)
    (hw : (PlaneTree.node ts).fringe? (b :: w) = some q) (hab : a < b) :
    r (a :: v) < r (b :: w) := by
  have ha := fringe_child_index hv
  have hav := clock_child_interval h ha hv
  have hbw := clock_child_interval h (fringe_child_index hw) hw
  have hm := clockBefore_mono (ts := ts) (show a + 1 ≤ b by omega)
  rw [clockBefore_succ ha] at hm
  have hf := clockFoldBit_mono (l := l) (u := []) hab.le
  omega

/-- A labelling respects the left-corner order if each child block is on the prescribed
side of the parent and the child blocks are increasing. -/
private def ClockFringeOrder (t : PlaneTree) (l : List ℕ → ℕ) (r : List ℕ → ℤ) : Prop :=
  (∀ u a v, t.IsVertex (u ++ a :: v) →
    (r (u ++ a :: v) < r u ↔ a < l u) ∧ r (u ++ a :: v) ≠ r u) ∧
  ∀ u a b v w, t.IsVertex (u ++ a :: v) → t.IsVertex (u ++ b :: w) → a < b →
    r (u ++ a :: v) < r (u ++ b :: w)

private theorem clockFringeOrder_of_steps {t : PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ} (h : ClockSteps l t r) : ClockFringeOrder t l r := by
  have sub {u : List ℕ} (hu : t.IsVertex u) :
      ∃ ts, t.fringe? u = some (PlaneTree.node ts) := by
    obtain ⟨q, hq⟩ := hu
    exact ⟨q.children, by simpa only [PlaneTree.node_children] using hq⟩
  have valid {u : List ℕ} {ts : List PlaneTree} {a : ℕ} {v : List ℕ}
      (hu : t.fringe? u = some (PlaneTree.node ts)) (hv : t.IsVertex (u ++ a :: v)) :
      ∃ q, (PlaneTree.node ts).fringe? (a :: v) = some q := by
    simpa [PlaneTree.IsVertex, PlaneTree.fringe?_append, hu] using hv
  constructor
  · intro u a v hv
    obtain ⟨ts, hu⟩ := sub (hv.prefix)
    obtain ⟨q, hq⟩ := valid hu hv
    simpa using clock_side_of_child (clockSteps_fringe h hu) hq
  · intro u a b v w hv hw hab
    obtain ⟨ts, hu⟩ := sub (hv.prefix)
    obtain ⟨q, hq⟩ := valid hu hv
    obtain ⟨s, hs⟩ := valid hu hw
    exact clock_lt_of_siblings (clockSteps_fringe h hu) hq hs hab

private theorem clockFringeOrder_child {ts : List PlaneTree} {l : List ℕ → ℕ}
    {r : List ℕ → ℤ} (h : ClockFringeOrder (PlaneTree.node ts) l r)
    (a : ℕ) (ha : a < ts.length) :
    ClockFringeOrder ts[a] (fun v => l (a :: v)) (fun v => r (a :: v)) := by
  have hv (u : List ℕ) (hu : ts[a].IsVertex u) : (PlaneTree.node ts).IsVertex (a :: u) := by
    simpa [PlaneTree.IsVertex, List.getElem?_eq_getElem ha] using hu
  exact ⟨fun u b v huv => h.1 (a :: u) b v (hv _ huv),
    fun u b c v w huv huw hbc => h.2 (a :: u) b c v w (hv _ huv) (hv _ huw) hbc⟩

private theorem clockFringeOrder_compare {t : PlaneTree} {l : List ℕ → ℕ}
    {r s : List ℕ → ℤ} (hr : ClockFringeOrder t l r) (hs : ClockFringeOrder t l s)
    {v w : List ℕ} (hv : t.IsVertex v) (hw : t.IsVertex w) :
    r v < r w ↔ s v < s w := by
  induction t generalizing l r s v w with
  | node ts ih =>
    cases v with
    | nil =>
      cases w with
      | nil => simp
      | cons b w =>
        have h₁ := hr.1 [] b w hw
        have h₂ := hs.1 [] b w hw
        simp only [List.nil_append] at h₁ h₂
        omega
    | cons a v =>
      cases w with
      | nil => exact (hr.1 [] a v hv).1.trans (hs.1 [] a v hv).1.symm
      | cons b w =>
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact iff_of_true (hr.2 [] a b v w hv hw hab) (hs.2 [] a b v w hv hw hab)
        · have ⟨q, hq⟩ := hv
          have ha := fringe_child_index hq
          exact ih ts[a] (List.getElem_mem ha)
            (clockFringeOrder_child hr a ha) (clockFringeOrder_child hs a ha)
            (by simpa [PlaneTree.IsVertex, List.getElem?_eq_getElem ha] using hv)
            (by simpa [PlaneTree.IsVertex, List.getElem?_eq_getElem ha] using hw)
        · exact iff_of_false (not_lt_of_gt (hr.2 [] b a w v hw hv hba))
            (not_lt_of_gt (hs.2 [] b a w v hw hv hba))

private theorem cyclic_lt_of_same_side {n : ℕ} {p i j : Fin n} (hij : i < j)
    (h : p < i ∨ j < p) : 0 < (i - p).1 ∧ (i - p).1 < (j - p).1 := by
  suffices 0 < ((i - p).1 : ℤ) ∧ ((i - p).1 : ℤ) < ((j - p).1 : ℤ) by
    exact ⟨Int.ofNat_lt.mp this.1, Int.ofNat_lt.mp this.2⟩
  simp only [Fin.intCast_val_sub_eq_sub_add_ite]
  simp only [Fin.le_def, Fin.lt_def] at *
  rcases h with h | h
  · have hi : p.1 ≤ i.1 := by omega
    have hj : p.1 ≤ j.1 := by omega
    simp only [hi, hj, ↓reduceIte]
    omega
  · have hi : ¬p.1 ≤ i.1 := by omega
    have hj : ¬p.1 ≤ j.1 := by omega
    simp only [hi, hj, ↓reduceIte]
    have hp := p.2
    omega

private theorem rankCross_of_cross {n : ℕ} {a b c d : Fin (n + 1)}
    (h : BGW.Combinatorics.Dissection.Cross s(a, b) s(c, d)) :
    RankCross s((a.1 : ℤ), (b.1 : ℤ)) s((c.1 : ℤ), (d.1 : ℤ)) := by
  obtain ⟨x, y, z, w, hxyz, hcross⟩ :=
    BGW.Combinatorics.Dissection.cross_iff_strictlyAlternating.mp h
  have hmap {x y z w : Fin (n + 1)} (h : s(x, y) = s(z, w)) :
      s((x.1 : ℤ), (y.1 : ℤ)) = s((z.1 : ℤ), (w.1 : ℤ)) := by
    simpa using congrArg (Sym2.map fun q : Fin (n + 1) => (q.1 : ℤ)) h
  exact ⟨x.1, y.1, z.1, w.1, Int.ofNat_lt.mpr hxyz.1, Int.ofNat_lt.mpr hxyz.2.1,
    Int.ofNat_lt.mpr hxyz.2.2,
    hcross.imp (fun h => ⟨hmap h.1, hmap h.2⟩) (fun h => ⟨hmap h.1, hmap h.2⟩)⟩

end BGW.Combinatorics.NonCrossingTree
