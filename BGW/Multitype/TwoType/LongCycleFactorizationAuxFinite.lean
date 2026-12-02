/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.CountConditioning

/-!
# Finite four-vertex fixtures for [FerayKortchemski2018]

There are five plane trees with four vertices. Exactly three have two vertices of each colour
for the root-black colouring. This module gives their elementary classification and evaluates the
unit-Borel shifted-root normalizer.
-/

@[expose] public section

namespace BGW.Multitype.TwoType.LongCycleFactorization.LongCycleFactorizationAuxFinite

open BGW BGW.PlaneTree
open scoped BigOperators ENNReal NNReal BGW.Multitype.TwoType

private theorem forest_eq_nil_of_sizes_sum_zero (ts : List PlaneTree)
    (h : (ts.map PlaneTree.size).sum = 0) : ts = [] := by
  have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
    simpa only [List.length_map] using List.length_le_sum_of_one_le (ts.map PlaneTree.size)
      (by
        intro m hm
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
        exact PlaneTree.size_pos s)
  rw [h] at hle
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem eq_leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) : t = .leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hzero : (ts.map PlaneTree.size).sum = 0 := by omega
    rw [forest_eq_nil_of_sizes_sum_zero ts hzero]
    rfl

private theorem eq_chain_of_size_two {t : PlaneTree} (ht : t.size = 2) :
    t = .node [.node []] := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    cases ts with
    | nil => simp at ht
    | cons s ts =>
      have hs : s.size = 1 := by
        simp only [List.map_cons, List.sum_cons] at ht
        have := PlaneTree.size_pos s
        have := PlaneTree.size_pos (t := .node ts)
        omega
      have hzero : (ts.map PlaneTree.size).sum = 0 := by
        simp only [List.map_cons, List.sum_cons, hs] at ht
        omega
      rw [forest_eq_nil_of_sizes_sum_zero ts hzero, eq_leaf_of_size_one hs]
      rfl

private theorem size_three_cases {t : PlaneTree} (ht : t.size = 3) :
    t = .node [.node [.node []]] ∨ t = .node [.node [], .node []] := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using List.length_le_sum_of_one_le (ts.map PlaneTree.size)
        (by
          intro m hm
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
          exact PlaneTree.size_pos s)
    cases ts with
    | nil => simp at ht
    | cons s ts =>
      cases ts with
      | nil =>
        left
        have hs : s.size = 2 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
          omega
        rw [eq_chain_of_size_two hs]
      | cons r ts =>
        cases ts with
        | nil =>
          right
          have hs : s.size = 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
            have := PlaneTree.size_pos s
            have := PlaneTree.size_pos r
            omega
          have hr : r.size = 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs] at ht
            have := PlaneTree.size_pos r
            omega
          rw [eq_leaf_of_size_one hs, eq_leaf_of_size_one hr]
          rfl
        | cons q ts =>
          simp only [List.length_cons] at hle
          omega

/-- The path on four vertices. -/
def pathFour : PlaneTree := .node [.node [.node [.node []]]]

/-- The four-vertex tree whose depth-two fork precedes its depth-one leaf. -/
def forkLeftFour : PlaneTree := .node [.node [.node []], .node []]

/-- The four-vertex tree whose depth-one leaf precedes its depth-two fork. -/
def forkRightFour : PlaneTree := .node [.node [], .node [.node []]]

/-- Every root-black four-vertex tree with two black and two white vertices is one of three. -/
theorem tree_four_of_counts {t : PlaneTree} (ht : t.size = 4)
    (hb : count (⟨t, .even⟩ : TwoTypeTree) .even = 2)
    (hw : count (⟨t, .even⟩ : TwoTypeTree) .odd = 2) :
    t = pathFour ∨ t = forkLeftFour ∨ t = forkRightFour := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using List.length_le_sum_of_one_le (ts.map PlaneTree.size)
        (by
          intro m hm
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
          exact PlaneTree.size_pos s)
    cases ts with
    | nil => simp at ht
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 3 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
          omega
        rcases size_three_cases hs with rfl | rfl
        · left; rfl
        · simp [count, parityDegrees] at hb
      | cons r ts =>
        cases ts with
        | nil =>
          have hsum : s.size + r.size = 3 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
            omega
          have hs := PlaneTree.size_pos s
          have hr := PlaneTree.size_pos r
          by_cases hr' : r.size = 1
          · have hs2 : s.size = 2 := by omega
            rw [eq_leaf_of_size_one hr', eq_chain_of_size_two hs2]
            simp [pathFour, forkLeftFour, forkRightFour, PlaneTree.leaf]
          · have hr2 : r.size = 2 := by omega
            have hs1 : s.size = 1 := by omega
            rw [eq_leaf_of_size_one hs1, eq_chain_of_size_two hr2]
            simp [pathFour, forkLeftFour, forkRightFour, PlaneTree.leaf]
        | cons q ts =>
          cases ts with
          | nil =>
            have hs : s.size = 1 := by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
              have := PlaneTree.size_pos s
              have := PlaneTree.size_pos r
              have := PlaneTree.size_pos q
              omega
            have hr : r.size = 1 := by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs] at ht
              have := PlaneTree.size_pos r
              have := PlaneTree.size_pos q
              omega
            have hq : q.size = 1 := by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs, hr] at ht
              have := PlaneTree.size_pos q
              omega
            rw [eq_leaf_of_size_one hs, eq_leaf_of_size_one hr,
              eq_leaf_of_size_one hq] at hb ⊢
            simp [count, parityDegrees, PlaneTree.leaf] at hb
          | cons u ts =>
            simp only [List.length_cons] at hle
            omega

/-- The three root-black `(2,2)` cells. -/
def pathCell : CountCell .even 2 2 := ⟨⟨pathFour, .even⟩, rfl, by decide, by decide⟩

/-- The left-fork root-black `(2,2)` cell. -/
def forkLeftCell : CountCell .even 2 2 :=
  ⟨⟨forkLeftFour, .even⟩, rfl, by decide, by decide⟩

/-- The right-fork root-black `(2,2)` cell. -/
def forkRightCell : CountCell .even 2 2 :=
  ⟨⟨forkRightFour, .even⟩, rfl, by decide, by decide⟩

/-- A cell with counts `(2,2)` is one of the three explicit cells. -/
theorem cell_two_two_cases (t : CountCell .even 2 2) :
    t = pathCell ∨ t = forkLeftCell ∨ t = forkRightCell := by
  have ht : t.1.tree.size = 4 := by
    have ht := countCell_size t
    change t.1.tree.size = 4 at ht
    exact ht
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  have hb : count (⟨t.1.tree, .even⟩ : TwoTypeTree) .even = 2 := by
    rw [htroot]
    exact t.2.2.1
  have hw : count (⟨t.1.tree, .even⟩ : TwoTypeTree) .odd = 2 := by
    rw [htroot]
    exact t.2.2.2
  rcases tree_four_of_counts ht hb hw with h | h | h
  · left; apply Subtype.ext; exact TwoTypeTree.ext h t.2.1
  · right; left; apply Subtype.ext; exact TwoTypeTree.ext h t.2.1
  · right; right; apply Subtype.ext; exact TwoTypeTree.ext h t.2.1

/-- The finite `(2,2)` cell is equivalent to `Fin 3`. -/
noncomputable def cellTwoTwoEquiv : CountCell .even 2 2 ≃ Fin 3 := by
  classical
  exact
    { toFun := fun t => if t = pathCell then 0 else if t = forkLeftCell then 1 else 2
      invFun := fun i => ![pathCell, forkLeftCell, forkRightCell] i
      left_inv := by
        intro t
        rcases cell_two_two_cases t with rfl | rfl | rfl <;>
          simp [pathCell, forkLeftCell, forkRightCell, pathFour, forkLeftFour,
            forkRightFour]
      right_inv := by
        intro i
        fin_cases i <;>
          simp [pathCell, forkLeftCell, forkRightCell, pathFour, forkLeftFour,
            forkRightFour] }

/-- The `(2,2)` cell has cardinality three. -/
theorem card_cell_two_two : Fintype.card (CountCell .even 2 2) = 3 := by
  simpa using Fintype.card_congr cellTwoTwoEquiv

/-- Evaluation of a mapped finite probability mass function along an injective map. -/
theorem map_apply_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (p : PMF α) (a : α) : p.map f (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    have hne : f a ≠ f b := by
      intro h
      exact hb (hf h).symm
    simp [hne]

end BGW.Multitype.TwoType.LongCycleFactorization.LongCycleFactorizationAuxFinite
