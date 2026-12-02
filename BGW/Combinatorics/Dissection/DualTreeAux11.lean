/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux10

/-!
# Leaf intervals of a plane tree

Number the leaves from left to right. Every fringe subtree occupies a consecutive interval,
whose endpoints can be obtained by adding the leaf counts of preceding siblings.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

/-- The number of leaves, counted in the depth-first degree sequence. -/
def leafNumber (t : BGW.PlaneTree) : ℕ := t.degrees.count 0

/-- The outdegree sequence has no unary vertex. -/
def UnaryFree (t : BGW.PlaneTree) : Prop := t.degrees.count 1 = 0

private theorem leafNumber_node_cons (s : BGW.PlaneTree) (ss : List BGW.PlaneTree) :
    leafNumber (node (s :: ss)) = leafNumber s + (ss.map leafNumber).sum := by
  simp [leafNumber, List.count_flatten, List.map_map, Function.comp_def]
  rfl

/-- A finite plane tree has a leaf. -/
theorem leafNumber_pos (t : BGW.PlaneTree) : 0 < leafNumber t := by
  induction t with
  | node ts ih =>
    cases ts with
    | nil => decide
    | cons s ss =>
      rw [leafNumber_node_cons]
      have h := ih s (List.mem_cons_self ..)
      omega

/-- A nonleaf partitions its leaves among its children. -/
theorem leafNumber_eq_sum_children {t : BGW.PlaneTree} (h : 0 < t.rootDegree) :
    leafNumber t = (t.children.map leafNumber).sum := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at h
    | cons s ss => simp [leafNumber_node_cons]

/-- A unary-free tree has no unary root. -/
theorem rootDegree_ne_one (t : BGW.PlaneTree) (h : UnaryFree t) : t.rootDegree ≠ 1 := by
  cases t with
  | node ts =>
    intro he
    have hlen : ts.length = 1 := by simpa using he
    simp [UnaryFree, hlen] at h

/-- A child of a unary-free tree is unary-free. -/
theorem unaryFree_child {t s : BGW.PlaneTree} (h : UnaryFree t) (hs : s ∈ t.children) :
    UnaryFree s := by
  cases t with
  | node ts =>
    have ht : 1 ∉ (node ts).degrees := List.count_eq_zero.mp h
    apply List.count_eq_zero.mpr
    intro hs'
    apply ht
    rw [degrees_node]
    apply List.mem_cons_of_mem
    rw [List.mem_flatten]
    exact ⟨s.degrees, List.mem_map.mpr ⟨s, by simpa using hs, rfl⟩, hs'⟩

/-- Number of leaves before the child at index `i`. -/
def precedingLeaves (t : BGW.PlaneTree) (i : ℕ) : ℕ :=
  ((t.children.take i).map leafNumber).sum

private theorem sum_take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  have h := congrArg List.sum (List.take_append_drop i l)
  rw [List.sum_append] at h
  omega

/-- Prefix leaf counts are monotone in the child index. -/
theorem precedingLeaves_mono (t : BGW.PlaneTree) : Monotone (precedingLeaves t) := by
  intro i j hij
  simp only [precedingLeaves, List.map_take]
  simpa [List.take_take, min_eq_left hij] using sum_take_le ((t.children.map leafNumber).take j) i

/-- The next breakpoint is the current breakpoint plus that child's leaf count. -/
theorem precedingLeaves_succ {t s : BGW.PlaneTree} {i : ℕ}
    (hi : t.children[i]? = some s) :
    precedingLeaves t (i+1) = precedingLeaves t i + leafNumber s := by
  obtain ⟨hil, hs⟩ := List.getElem?_eq_some_iff.mp hi
  simp [precedingLeaves, List.take_succ_eq_append_getElem hil, hs]

/-- The right endpoint of a child's interval is within its parent's interval. -/
theorem child_right_le {t s : BGW.PlaneTree} {i : ℕ} (hi : t.children[i]? = some s) :
    precedingLeaves t i + leafNumber s ≤ leafNumber t := by
  obtain ⟨hil, _⟩ := List.getElem?_eq_some_iff.mp hi
  have hpos : 0 < t.rootDegree := lt_of_le_of_lt (Nat.zero_le i) hil
  rw [← precedingLeaves_succ hi, leafNumber_eq_sum_children hpos, precedingLeaves, List.map_take]
  exact sum_take_le _ _

/-- Distinct siblings occupy disjoint intervals in sibling order. -/
theorem child_interval_before {t s : BGW.PlaneTree} {i j : ℕ}
    (hi : t.children[i]? = some s) (hij : i < j) :
    precedingLeaves t i + leafNumber s ≤ precedingLeaves t j := by
  rw [← precedingLeaves_succ hi]
  exact precedingLeaves_mono t hij

/-- Each child of a unary-free tree has strictly fewer leaves than its parent. -/
theorem leafNumber_child_lt {t s : BGW.PlaneTree} (ht : UnaryFree t) {i : ℕ}
    (hi : t.children[i]? = some s) : leafNumber s < leafNumber t := by
  obtain ⟨hi', _⟩ := List.getElem?_eq_some_iff.mp hi
  have hne : t.children.length ≠ 1 := rootDegree_ne_one t ht
  have htwo : 2 ≤ t.children.length := by omega
  by_cases h0 : i = 0
  · let r : BGW.PlaneTree := t.children[1]'(by omega)
    have hr : t.children[1]? = some r := List.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩
    have hb := child_interval_before hi (show i < 1 by omega)
    have he := child_right_le hr
    have hp := leafNumber_pos r
    omega
  · let r : BGW.PlaneTree := t.children[0]'(by omega)
    have hr : t.children[0]? = some r := List.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩
    have hb := child_interval_before hr (show 0 < i by omega)
    have he := child_right_le hi
    have hp := leafNumber_pos r
    omega

/-- Locate a fringe subtree and the start of its leaf interval. -/
def locate (t : BGW.PlaneTree) (l : ℕ) : List ℕ → Option (ℕ × BGW.PlaneTree)
  | [] => some (l,t)
  | i :: a => t.children[i]?.bind (fun s => locate s (l + precedingLeaves t i) a)

/-- Forgetting the offset gives ordinary fringe lookup. -/
theorem locate_map_tree (t : BGW.PlaneTree) (l : ℕ) (a : List ℕ) :
    (locate t l a).map Prod.snd = t.fringe? a := by
  induction a generalizing t l with
  | nil => rfl
  | cons i a ih =>
    simp only [locate, fringe?_cons]
    cases hc : t.children[i]? <;> simp [ih]

/-- A unary-free tree has unary-free fringe subtrees. -/
theorem locate_unaryFree {t r : BGW.PlaneTree} {l x : ℕ} {a : List ℕ}
    (ht : UnaryFree t) (h : locate t l a = some (x,r)) : UnaryFree r := by
  induction a generalizing t l with
  | nil =>
    have he := congrArg Prod.snd (Option.some.inj h)
    change t = r at he
    exact he ▸ ht
  | cons i a ih =>
    obtain ⟨s, hs, ha⟩ := Option.bind_eq_some_iff.mp h
    exact ih (unaryFree_child ht (List.mem_of_getElem? hs)) ha

/-- A fringe interval is contained in the full interval at the root. -/
theorem locate_bounds {t r : BGW.PlaneTree} {l x : ℕ} {a : List ℕ}
    (h : locate t l a = some (x,r)) : l ≤ x ∧ x + leafNumber r ≤ l + leafNumber t := by
  induction a generalizing t l with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨le_rfl,le_rfl⟩
  | cons i a ih =>
    obtain ⟨s, hs, ha⟩ := Option.bind_eq_some_iff.mp h
    have hb := ih ha
    have hc := child_right_le hs
    omega

/-- At a proper descendant of a unary-free tree the leaf interval is narrower. -/
theorem locate_leafNumber_lt {t r : BGW.PlaneTree} {l x : ℕ} {a : List ℕ}
    (ht : UnaryFree t) (hn : a ≠ []) (h : locate t l a = some (x,r)) :
    leafNumber r < leafNumber t := by
  cases a with
  | nil => exact (hn rfl).elim
  | cons i a =>
    obtain ⟨s, hs, ha⟩ := Option.bind_eq_some_iff.mp h
    have hb := locate_bounds ha
    have hc := leafNumber_child_lt ht hs
    omega

/-- To locate an extended address, first locate its prefix. -/
theorem locate_append (t : BGW.PlaneTree) (l : ℕ) (a b : List ℕ) :
    locate t l (a ++ b) = (locate t l a).bind (fun z => locate z.2 z.1 b) := by
  induction a generalizing t l with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, locate, Option.bind_assoc]
    congr 1
    funext s
    exact ih s _

/-- Two fringe intervals are related by ancestry or are disjoint in sibling order. -/
theorem locate_compare {t r s : BGW.PlaneTree} {l x y : ℕ} {a b : List ℕ}
    (ha : locate t l a = some (x,r)) (hb : locate t l b = some (y,s)) :
    a <+: b ∨ b <+: a ∨ x + leafNumber r ≤ y ∨ y + leafNumber s ≤ x := by
  induction a generalizing t l b with
  | nil => exact Or.inl List.nil_prefix
  | cons i a ih =>
    cases b with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons j b =>
      obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨q, hq, hb⟩ := Option.bind_eq_some_iff.mp hb
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have hpq := child_interval_before hp hlt
        have hx := locate_bounds ha
        have hy := locate_bounds hb
        exact Or.inr (Or.inr (Or.inl (by omega)))
      · subst j
        have he : p = q := Option.some.inj (hp.symm.trans hq)
        subst q
        rcases ih ha hb with hab | hba | hdis
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hab⟩)
        · exact Or.inr (Or.inl (List.cons_prefix_cons.mpr ⟨rfl,hba⟩))
        · exact Or.inr (Or.inr hdis)
      · have hpq := child_interval_before hq hgt
        have hx := locate_bounds ha
        have hy := locate_bounds hb
        exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Containment of fringe intervals is equivalent to prefix ancestry in a unary-free tree. -/
theorem locate_inside_iff {t r s : BGW.PlaneTree} {l x y : ℕ} {a b : List ℕ}
    (ht : UnaryFree t) (ha : locate t l a = some (x,r)) (hb : locate t l b = some (y,s)) :
    (x ≤ y ∧ y + leafNumber s ≤ x + leafNumber r) ↔ a <+: b := by
  constructor
  · intro hin
    rcases locate_compare ha hb with hab | hba | h | h
    · exact hab
    · obtain ⟨c, hc⟩ := hba
      cases c with
      | nil =>
        have he : b = a := by simpa using hc
        rw [he]
      | cons i c =>
        have hs := locate_unaryFree ht hb
        rw [← hc, locate_append, hb, Option.bind_some] at ha
        have hlt := locate_leafNumber_lt hs (List.cons_ne_nil _ _) ha
        omega
    · have hp := leafNumber_pos r
      have hq := leafNumber_pos s
      omega
    · have hq := leafNumber_pos s
      omega
  · rintro ⟨c, rfl⟩
    rw [locate_append, ha, Option.bind_some] at hb
    exact locate_bounds hb

end BGW.Combinatorics.Dissection.Internal
