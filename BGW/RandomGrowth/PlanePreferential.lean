/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Discrete
public import BGW.Tree.Fringe
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
Plane preferential attachment from the half-edge seed. A planted plane tree carries a
half-edge at its root, and a vertex `u` has `childCount u + 1` corners. A step grafts a new
leaf in a uniformly chosen corner, starting from the one-vertex seed. The corners are the
edges of the multigraph of the planted looptree. This module gives the corners, the graft,
the ends of the corners, the one-step kernel and the finite history laws.
-/

@[expose] public section

namespace BGW.RandomGrowth

open BGW.Looptrees
open scoped ENNReal

/-- Corners of a planted plane tree: corner `j` of `u` precedes its child `j`, the last one
follows its last child; the parent edge (the half-edge at the root) closes the cyclic order. -/
def PlaneCorner (t : PlaneTree) : Type :=
  Σ u : t.Vertex, Fin (childCount t u.1 + 1)

/-- A planted plane tree has finitely many corners. -/
noncomputable instance PlaneCorner.instFintype (t : PlaneTree) : Fintype (PlaneCorner t) :=
  inferInstanceAs (Fintype (Σ u : t.Vertex, Fin (childCount t u.1 + 1)))

/-- Every planted plane tree has a corner at its root. -/
instance PlaneCorner.instNonempty (t : PlaneTree) : Nonempty (PlaneCorner t) :=
  ⟨⟨⟨[], PlaneTree.isVertex_nil t⟩, 0⟩⟩

private theorem sum_size_insertIdx (l : List PlaneTree) (j : ℕ) (hj : j ≤ l.length) :
    ((l.insertIdx j PlaneTree.leaf).map PlaneTree.size).sum =
      1 + (l.map PlaneTree.size).sum := by
  induction l generalizing j with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hj
    subst j
    rfl
  | cons t l ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.insertIdx_succ_cons, List.map_cons, List.sum_cons]
      rw [ih j (by simpa using hj)]
      omega

/-- A planted plane tree with `N` vertices has `2N - 1` corners. -/
@[simp] theorem card_planeCorner (t : PlaneTree) :
    Fintype.card (PlaneCorner t) = 2 * t.size - 1 := by
  classical
  change Fintype.card (Σ u : t.Vertex, Fin (childCount t u.1 + 1)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∑ u : t.Vertex, childCount t u.1 = t.degrees.sum := by
    calc
      (∑ u : t.Vertex, childCount t u.1) =
          ∑ i : Fin t.size,
            t.degrees[i.1]'(by simpa only [PlaneTree.length_degrees] using i.2) := by
        symm
        apply Fintype.sum_equiv t.dfsEquiv
        intro i
        exact (childCount_dfsEquiv t i).symm
      _ = t.degrees.sum := by
        let e : Fin t.size ≃ Fin t.degrees.length :=
          finCongr (PlaneTree.length_degrees t).symm
        calc
          _ = ∑ i : Fin t.degrees.length, t.degrees[i.1] := by
            apply Fintype.sum_equiv e
            intro i
            simp [e]
          _ = _ := Fin.sum_univ_getElem t.degrees
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
    BGW.ContinuumTrees.FiniteTree.card_vertex]
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one]
  have h := PlaneTree.sum_degrees_add_one t
  have ht := PlaneTree.size_pos t
  omega

/-- Graft a new leaf in the corner `⟨u, j⟩`: the fringe subtree at `u` gets a new leaf inserted
in its child list at position `j`, so the new leaf is child `j` of `u` and the old children
`j, j + 1, …` move up by one. Since `j ≤ childCount t u`, the insertion always takes
place. -/
def planeGraft (t : PlaneTree) (c : PlaneCorner t) : PlaneTree :=
  t.graft c.1.1 (PlaneTree.node
    (((t.fringe? c.1.1).get (Option.isSome_iff_exists.mpr c.1.2)).children.insertIdx (c.2 : ℕ)
      PlaneTree.leaf))

/-- Grafting in a corner adds one vertex. -/
@[simp] theorem size_planeGraft (t : PlaneTree) (c : PlaneCorner t) :
    (planeGraft t c).size = t.size + 1 := by
  let r := (t.fringe? c.1.1).get (Option.isSome_iff_exists.mpr c.1.2)
  have hr : t.fringe? c.1.1 = some r := (Option.some_get _).symm
  have hle : (c.2 : ℕ) ≤ r.children.length := by
    have hc := c.2.isLt
    simpa [childCount, hr, PlaneTree.rootDegree] using Nat.le_of_lt_succ hc
  have hnew : (PlaneTree.node (r.children.insertIdx (c.2 : ℕ) PlaneTree.leaf)).size =
      r.size + 1 := by
    have hinsert := sum_size_insertIdx r.children (c.2 : ℕ) hle
    simp only [PlaneTree.size_node]
    have hrsize := PlaneTree.size_node r.children
    rw [PlaneTree.node_children] at hrsize
    rw [hrsize]
    change 1 + ((r.children.insertIdx (c.2 : ℕ) PlaneTree.leaf).map
      PlaneTree.size).sum = (1 + (r.children.map PlaneTree.size).sum) + 1
    rw [hinsert]
    omega
  have hsize := PlaneTree.size_graft_add hr
    (PlaneTree.node (r.children.insertIdx (c.2 : ℕ) PlaneTree.leaf))
  change (t.graft c.1.1 (PlaneTree.node
    (r.children.insertIdx (c.2 : ℕ) PlaneTree.leaf))).size = t.size + 1
  rw [hnew] at hsize
  omega

/-- The grafted vertex is the leaf at address `u ++ [j]`. -/
theorem isLeaf_planeGraft (t : PlaneTree) (c : PlaneCorner t) :
    (planeGraft t c).IsLeaf (c.1.1 ++ [(c.2 : ℕ)]) := by
  let r := (t.fringe? c.1.1).get (Option.isSome_iff_exists.mpr c.1.2)
  have hr : t.fringe? c.1.1 = some r := (Option.some_get _).symm
  have hle : (c.2 : ℕ) ≤ r.children.length := by
    have hc := c.2.isLt
    simpa [childCount, hr, PlaneTree.rootDegree] using Nat.le_of_lt_succ hc
  change (t.graft c.1.1 (PlaneTree.node
    (r.children.insertIdx (c.2 : ℕ) PlaneTree.leaf))).IsLeaf (c.1.1 ++ [(c.2 : ℕ)])
  rw [PlaneTree.IsLeaf, PlaneTree.fringe?_append,
    PlaneTree.fringe?_graft c.1.2]
  change (PlaneTree.node (r.children.insertIdx (c.2 : ℕ) PlaneTree.leaf)).fringe?
    [(c.2 : ℕ)] = some PlaneTree.leaf
  rw [PlaneTree.fringe?_node_cons, List.getElem?_insertIdx_self]
  simp [hle]

/-- The address of an old vertex `v` after a new child is inserted at position `j` below `u`:
`u ++ i :: w` with `j ≤ i` becomes `u ++ (i + 1) :: w`; every other address is
unchanged. -/
def shiftAddress (u : List ℕ) (j : ℕ) (v : List ℕ) : List ℕ :=
  match v.drop u.length with
  | i :: w => if u <+: v ∧ j ≤ i then u ++ (i + 1) :: w else v
  | [] => v

private theorem shiftAddress_cons_self (a j : ℕ) (u w : List ℕ) :
    shiftAddress (a :: u) j (a :: w) = a :: shiftAddress u j w := by
  unfold shiftAddress
  simp only [List.length_cons, List.drop_succ_cons, List.cons_append]
  cases hw : w.drop u.length with
  | nil => rfl
  | cons i l =>
    by_cases hp : u <+: w <;> by_cases hji : j ≤ i <;>
      simp [hp, hji, List.cons_prefix_cons]

private theorem shiftAddress_of_not_prefix {u v : List ℕ} (h : ¬u <+: v) (j : ℕ) :
    shiftAddress u j v = v := by
  unfold shiftAddress
  split <;> simp [h]

private theorem fringe_graft_insert_shift {t r : PlaneTree} {u : List ℕ} {j : ℕ}
    (hr : t.fringe? u = some r) {v : List ℕ}
    (hv : v ≠ u) :
    ((t.graft u (PlaneTree.node (r.children.insertIdx j PlaneTree.leaf))).fringe?
      (shiftAddress u j v)).map PlaneTree.rootDegree = (t.fringe? v).map PlaneTree.rootDegree := by
  induction u generalizing t v with
  | nil =>
    have htr : t = r := by simpa using hr
    subst t
    cases v with
    | nil => exact (hv rfl).elim
    | cons i w =>
      simp only [PlaneTree.graft_nil, shiftAddress, List.length_nil, List.drop_zero,
        List.nil_prefix, true_and, List.nil_append]
      rw [PlaneTree.fringe?_cons]
      by_cases hji : j ≤ i
      · simp only [hji, ite_true, PlaneTree.fringe?_cons]
        have hlt : ¬i + 1 < j := by omega
        have heq : ¬i + 1 = j := by omega
        simp only [PlaneTree.children_node, List.getElem?_insertIdx, hlt, heq, ↓reduceIte,
          Nat.add_sub_cancel]
      · simp only [hji, ite_false, PlaneTree.fringe?_cons]
        have hlt : i < j := by omega
        simp only [PlaneTree.children_node, List.getElem?_insertIdx, hlt, ↓reduceIte]
  | cons a u ih =>
    rw [PlaneTree.fringe?_cons] at hr
    cases ha : t.children[a]? with
    | none => simp [ha] at hr
    | some b =>
      have hbr : b.fringe? u = some r := by simpa [ha] using hr
      cases v with
      | nil => simp [PlaneTree.graft_cons, shiftAddress, PlaneTree.rootDegree]
      | cons i w =>
        by_cases hai : i = a
        · subst i
          rw [shiftAddress_cons_self, PlaneTree.graft_cons,
            PlaneTree.fringe?_node_cons, List.getElem?_modify_eq, ha,
            PlaneTree.fringe?_cons, ha]
          exact ih hbr (fun h => hv (congrArg (a :: ·) h))
        · have hp : ¬(a :: u) <+: (i :: w) := by
            intro hp
            obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hp
            exact hai rfl
          rw [shiftAddress_of_not_prefix hp, PlaneTree.graft_cons,
            PlaneTree.fringe?_node_cons, List.getElem?_modify_ne _ _ (Ne.symm hai),
            PlaneTree.fringe?_cons]

/-- An old vertex is a vertex of the grafted tree, at its shifted address. -/
theorem isVertex_planeGraft_shiftAddress (t : PlaneTree) (c : PlaneCorner t) {v : List ℕ}
    (hv : t.IsVertex v) : (planeGraft t c).IsVertex (shiftAddress c.1.1 c.2 v) := by
  let r := (t.fringe? c.1.1).get (Option.isSome_iff_exists.mpr c.1.2)
  have hr : t.fringe? c.1.1 = some r := (Option.some_get _).symm
  by_cases he : v = c.1.1
  · subst v
    have hs : shiftAddress c.1.1 c.2 c.1.1 = c.1.1 := by
      simp [shiftAddress]
    rw [hs]
    exact ⟨_, PlaneTree.fringe?_graft c.1.2 (PlaneTree.node
      (r.children.insertIdx c.2 PlaneTree.leaf))⟩
  · have hs := congrArg Option.isSome (fringe_graft_insert_shift (j := c.2.val) hr he)
    apply Option.isSome_iff_exists.mp
    simp only [Option.isSome_map] at hs
    exact hs.trans (Option.isSome_iff_exists.mpr hv)

namespace PlanePreferential

/-- The insertion address is fixed by the map of old addresses. -/
theorem shiftAddress_self (u : List ℕ) (j : ℕ) : shiftAddress u j u = u := by
  simp [shiftAddress]

private theorem shiftAddress_nil (u : List ℕ) (j : ℕ) : shiftAddress u j [] = [] := by
  simp [shiftAddress]

private theorem shiftAddress_root_cons (j i : ℕ) (v : List ℕ) :
    shiftAddress [] j (i :: v) = (if j ≤ i then i + 1 else i) :: v := by
  by_cases h : j ≤ i <;> simp [shiftAddress, h]

private theorem shiftAddress_cons_ne {a b j : ℕ} {u v : List ℕ} (h : a ≠ b) :
    shiftAddress (a :: u) j (b :: v) = b :: v :=
  shiftAddress_of_not_prefix (fun hp => h (List.cons_prefix_cons.mp hp).1) j

/-- An insertion preserves distinct old addresses. -/
theorem shiftAddress_injective (u : List ℕ) (j : ℕ) :
    Function.Injective (shiftAddress u j) := by
  induction u with
  | nil =>
    intro v w h
    cases v with
    | nil =>
      cases w with
      | nil => rfl
      | cons b w => rw [shiftAddress_nil, shiftAddress_root_cons] at h; cases h
    | cons a v =>
      cases w with
      | nil => rw [shiftAddress_nil, shiftAddress_root_cons] at h; cases h
      | cons b w =>
        simp only [shiftAddress_root_cons, List.cons.injEq] at h
        obtain ⟨hab, rfl⟩ := h
        have : a = b := by split_ifs at hab <;> omega
        rw [this]
  | cons a u ih =>
    intro v w h
    cases v with
    | nil =>
      cases w with
      | nil => rfl
      | cons d w =>
        by_cases hda : a = d
        · subst d
          rw [shiftAddress_nil, shiftAddress_cons_self] at h
          cases h
        · rw [shiftAddress_nil, shiftAddress_cons_ne hda] at h; cases h
    | cons b v =>
      cases w with
      | nil =>
        by_cases hba : a = b
        · subst b
          rw [shiftAddress_nil, shiftAddress_cons_self] at h
          cases h
        · rw [shiftAddress_nil, shiftAddress_cons_ne hba] at h; cases h
      | cons d w =>
        by_cases hba : a = b
        · subst b
          by_cases hda : a = d
          · subst d
            simp only [shiftAddress_cons_self, List.cons.injEq, true_and] at h
            rw [ih h]
          · simp [shiftAddress_cons_self, shiftAddress_cons_ne hda, hda] at h
        · by_cases hda : a = d
          · subst d
            simp [shiftAddress_cons_ne hba, shiftAddress_cons_self, Ne.symm hba] at h
          · simpa only [shiftAddress_cons_ne hba, shiftAddress_cons_ne hda] using h

/-- The inserted leaf's address is outside the range of the old addresses. -/
theorem shiftAddress_ne_insert (u : List ℕ) (j : ℕ) (v : List ℕ) :
    shiftAddress u j v ≠ u ++ [j] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [shiftAddress]
    | cons i v =>
      simp only [shiftAddress_root_cons, List.nil_append]
      intro h
      have he := (List.cons.inj h).1
      split_ifs at he <;> omega
  | cons a u ih =>
    cases v with
    | nil => simp [shiftAddress]
    | cons b v =>
      by_cases h : a = b
      · subst b
        simpa [shiftAddress_cons_self] using ih v
      · simp [shiftAddress_cons_ne h, Ne.symm h]

/-- The old children at the insertion address shift according to their indices. -/
theorem shiftAddress_child (u : List ℕ) (j i : ℕ) :
    shiftAddress u j (u ++ [i]) = u ++ [if j ≤ i then i + 1 else i] := by
  by_cases h : j ≤ i <;> simp [shiftAddress, h]

/-- Off the insertion address an old vertex and each child shift together. -/
theorem shiftAddress_append_child {u v : List ℕ} (h : v ≠ u) (j i : ℕ) :
    shiftAddress u j (v ++ [i]) = shiftAddress u j v ++ [i] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (h rfl).elim
    | cons a v => simp [shiftAddress_root_cons]
  | cons a u ih =>
    cases v with
    | nil => simp [shiftAddress, List.drop_eq_nil_of_le]
    | cons b v =>
      by_cases hab : a = b
      · subst b
        simp [shiftAddress_cons_self, ih (fun e => h (congrArg (a :: ·) e))]
      · simp [shiftAddress_cons_ne hab]

/-- Insertion raises the number of children at the selected vertex by one. -/
theorem childCount_planeGraft_center (t : PlaneTree) (c : PlaneCorner t) :
    childCount (planeGraft t c) c.1.1 = childCount t c.1.1 + 1 := by
  let r := (t.fringe? c.1.1).get (Option.isSome_iff_exists.mpr c.1.2)
  have hr : t.fringe? c.1.1 = some r := (Option.some_get _).symm
  have hj : (c.2 : ℕ) ≤ r.children.length := by
    have hc := c.2.isLt
    simpa [childCount, hr, PlaneTree.rootDegree] using Nat.le_of_lt_succ hc
  change (((t.graft c.1.1 (PlaneTree.node
      (r.children.insertIdx c.2 PlaneTree.leaf))).fringe? c.1.1).map
      PlaneTree.rootDegree).getD 0 = ((t.fringe? c.1.1).map PlaneTree.rootDegree).getD 0 + 1
  rw [PlaneTree.fringe?_graft c.1.2, hr]
  simp [PlaneTree.rootDegree, List.length_insertIdx, hj]

/-- The number of children at every other old vertex is unchanged. -/
theorem childCount_planeGraft_shift (t : PlaneTree) (c : PlaneCorner t) {v : List ℕ}
    (hv : v ≠ c.1.1) :
    childCount (planeGraft t c) (shiftAddress c.1.1 c.2 v) = childCount t v := by
  let r := (t.fringe? c.1.1).get (Option.isSome_iff_exists.mpr c.1.2)
  have hr : t.fringe? c.1.1 = some r := (Option.some_get _).symm
  unfold planeGraft childCount
  rw [fringe_graft_insert_shift hr hv]

end PlanePreferential

/-- The ends of corner `⟨u, j⟩` in the planted looptree `Loop′(t)`: the cycle positions `j`
and `j + 1 mod (childCount t u + 1)` of `u` (position `0` is `u` itself, the end of its parent
edge or of the half-edge). A corner of a leaf is a loop. -/
def planeCornerEnds (t : PlaneTree) (c : PlaneCorner t) : Sym2 (List ℕ) :=
  s(cycleVertex c.1.1 c.2, cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1)))

namespace PlanePreferential

/-- The old points together with the inserted leaf exhaust the new points. -/
noncomputable def pointGraftEquiv (t : PlaneTree) (c : PlaneCorner t) :
    Option (LoopPrimePoint t) ≃ LoopPrimePoint (planeGraft t c) := by
  let f : Option (LoopPrimePoint t) → LoopPrimePoint (planeGraft t c)
    | none => ⟨⟨c.1.1 ++ [c.2.val], (isLeaf_planeGraft t c).isVertex⟩⟩
    | some x => ⟨⟨shiftAddress c.1.1 c.2 x.val.1,
        isVertex_planeGraft_shiftAddress t c x.val.property⟩⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro x y h
    have he := congrArg (fun p : LoopPrimePoint (planeGraft t c) => p.val.1) h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (shiftAddress_ne_insert _ _ _ he.symm).elim
    | some x =>
      cases y with
      | none => exact (shiftAddress_ne_insert _ _ _ he).elim
      | some y =>
        apply congrArg some
        exact LoopPrimePoint.ext (Subtype.ext (shiftAddress_injective _ _ he))
  · simp [Fintype.card_option, card_loopPrimePoint]

/-- The address of a point given by the graft equivalence. -/
theorem pointGraftEquiv_address (t : PlaneTree) (c : PlaneCorner t)
    (p : Option (LoopPrimePoint t)) :
    (pointGraftEquiv t c p).val.1 =
      p.elim (c.1.1 ++ [c.2.val]) (fun x => shiftAddress c.1.1 c.2 x.val.1) := by
  cases p <;> rfl

/-- Corner indices after the selected corner is split. -/
private noncomputable def shiftedCornerIndex {t : PlaneTree} (c d : PlaneCorner t) : ℕ :=
  if d.1.1 = c.1.1 ∧ c.2.val < d.2.val then d.2.val + 1 else d.2.val

private noncomputable def oldCorner {t : PlaneTree} (c d : PlaneCorner t) :
    PlaneCorner (planeGraft t c) := by
  refine ⟨⟨shiftAddress c.1.1 c.2 d.1.1,
    isVertex_planeGraft_shiftAddress t c d.1.property⟩, ⟨shiftedCornerIndex c d, ?_⟩⟩
  change shiftedCornerIndex c d <
    childCount (planeGraft t c) (shiftAddress c.1.1 c.2 d.1.1) + 1
  have hd := d.2.isLt
  by_cases hv : d.1.1 = c.1.1
  · have hdc : childCount t d.1.1 = childCount t c.1.1 := congrArg (childCount t) hv
    have hd' : d.2.val < childCount t c.1.1 + 1 :=
      hd.trans_le (Nat.succ_le_succ hdc.le)
    have hcenter : shiftAddress c.1.1 c.2 d.1.1 = c.1.1 :=
      (congrArg (shiftAddress c.1.1 c.2) hv).trans (shiftAddress_self _ _)
    rw [hcenter, childCount_planeGraft_center]
    simp only [shiftedCornerIndex, hv, true_and]
    split_ifs <;> omega
  · simpa [shiftedCornerIndex, hv, childCount_planeGraft_shift t c hv] using hd

private def newCorner {t : PlaneTree} (c : PlaneCorner t) (b : Option Bool) :
    PlaneCorner (planeGraft t c) := by
  cases b with
  | none => exact ⟨⟨c.1.1 ++ [c.2.val], (isLeaf_planeGraft t c).isVertex⟩, 0⟩
  | some b =>
    refine ⟨⟨c.1.1, ?_⟩, ⟨c.2.val + b.toNat, ?_⟩⟩
    · simpa only [shiftAddress_self] using
        isVertex_planeGraft_shiftAddress t c c.1.property
    · rw [childCount_planeGraft_center]
      have hj := c.2.isLt
      cases b <;> simp_all

private theorem corner_eq_of_address_index {t : PlaneTree} {c d : PlaneCorner t}
    (hv : c.1.1 = d.1.1) (hi : c.2.val = d.2.val) : c = d := by
  rcases c with ⟨v, i⟩
  rcases d with ⟨w, j⟩
  have h : v = w := Subtype.ext hv
  subst w
  exact congrArg (Sigma.mk v) (Fin.ext hi)

private theorem oldCorner_injective {t : PlaneTree} (c : PlaneCorner t) :
    Function.Injective (oldCorner c) := by
  intro d d' h
  have hv : d.1.1 = d'.1.1 := shiftAddress_injective c.1.1 c.2
    (congrArg (fun z : PlaneCorner (planeGraft t c) => z.1.1) h)
  have hi : shiftedCornerIndex c d = shiftedCornerIndex c d' :=
    congrArg (fun z : PlaneCorner (planeGraft t c) => z.2.val) h
  have hij : d.2.val = d'.2.val := by
    by_cases hc : d.1.1 = c.1.1
    · have hc' : d'.1.1 = c.1.1 := hv.symm.trans hc
      simp only [shiftedCornerIndex, hc, hc', true_and] at hi
      split_ifs at hi <;> omega
    · have hc' : d'.1.1 ≠ c.1.1 := fun h => hc (hv.trans h)
      simpa [shiftedCornerIndex, hc, hc'] using hi
  cases d with
  | mk v i =>
    cases d' with
    | mk v' i' =>
      have he : v = v' := Subtype.ext hv
      subst v'
      exact congrArg (Sigma.mk v) (Fin.ext hij)

private theorem oldCorner_ne_newCorner {t : PlaneTree} (c d : PlaneCorner t) (hd : d ≠ c)
    (b : Option Bool) : oldCorner c d ≠ newCorner c b := by
  intro h
  have hv := congrArg (fun z : PlaneCorner (planeGraft t c) => z.1.1) h
  cases b with
  | none => exact shiftAddress_ne_insert _ _ _ hv
  | some b =>
    have hu : d.1.1 = c.1.1 := shiftAddress_injective c.1.1 c.2
      (hv.trans (shiftAddress_self c.1.1 c.2).symm)
    have hi : shiftedCornerIndex c d = c.2.val + b.toNat :=
      congrArg (fun z : PlaneCorner (planeGraft t c) => z.2.val) h
    have hj : d.2.val ≠ c.2.val := by
      intro he
      apply hd
      cases d with
      | mk v j =>
        have hv' : v = c.1 := Subtype.ext hu
        subst v
        exact Sigma.ext rfl (heq_of_eq (Fin.ext he))
    simp only [shiftedCornerIndex, hu, true_and] at hi
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hi <;>
      split_ifs at hi <;> omega

private theorem newCorner_injective {t : PlaneTree} (c : PlaneCorner t) :
    Function.Injective (newCorner c) := by
  intro b d h
  have hv := congrArg (fun z : PlaneCorner (planeGraft t c) => z.1.1) h
  have hi := congrArg (fun z : PlaneCorner (planeGraft t c) => z.2.val) h
  cases b <;> cases d
  · rfl
  · exact (shiftAddress_ne_insert c.1.1 c.2 c.1.1
      ((shiftAddress_self _ _).trans hv.symm)).elim
  · exact (shiftAddress_ne_insert c.1.1 c.2 c.1.1
      ((shiftAddress_self _ _).trans hv)).elim
  · congr 1
    rename_i b d
    change c.2.val + b.toNat = c.2.val + d.toNat at hi
    cases b <;> cases d <;> simp_all

/-- The surviving old corners, the new leaf corner, and the two halves of the split corner
index the corners after grafting. -/
@[no_expose]
noncomputable def cornerGraftEquiv (t : PlaneTree) (c : PlaneCorner t) :
    ({d : PlaneCorner t // d ≠ c} ⊕ Option Bool) ≃ PlaneCorner (planeGraft t c) := by
  classical
  let f := Sum.elim (fun d : {d : PlaneCorner t // d ≠ c} => oldCorner c d.val) (newCorner c)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro x y h
    cases x with
    | inl d =>
      cases y with
      | inl d' => exact congrArg Sum.inl (Subtype.ext (oldCorner_injective c h))
      | inr b => exact (oldCorner_ne_newCorner c d.val d.property b h).elim
    | inr b =>
      cases y with
      | inl d => exact (oldCorner_ne_newCorner c d.val d.property b h.symm).elim
      | inr b' => exact congrArg Sum.inr (newCorner_injective c h)
  · rw [Fintype.card_sum, Fintype.card_subtype_compl (fun d => d = c)]
    have h1 : Fintype.card {d : PlaneCorner t // d = c} = 1 := by
      have : Unique {d : PlaneCorner t // d = c} :=
        ⟨⟨c, rfl⟩, fun d => Subtype.ext d.property⟩
      exact Fintype.card_unique
    simp only [h1, Fintype.card_option, Fintype.card_bool, card_planeCorner, size_planeGraft]
    have ht := PlaneTree.size_pos t
    omega

/-- A surviving corner keeps its old address after shifting, and its index is raised when it
lies after the selected corner at the same vertex. -/
theorem cornerGraftEquiv_old (t : PlaneTree) (c : PlaneCorner t)
    (d : {d : PlaneCorner t // d ≠ c}) :
    ((cornerGraftEquiv t c (.inl d)).1.1, (cornerGraftEquiv t c (.inl d)).2.val) =
      (shiftAddress c.1.1 c.2 d.val.1.1,
        if d.val.1.1 = c.1.1 ∧ c.2.val < d.val.2.val then d.val.2.val + 1 else d.val.2.val) := by
  change ((oldCorner c d.val).1.1, (oldCorner c d.val).2.val) = _
  rfl

/-- The new leaf corner has address `u ++ [j]` and index zero. -/
theorem cornerGraftEquiv_new_leaf (t : PlaneTree) (c : PlaneCorner t) :
    ((cornerGraftEquiv t c (.inr none)).1.1, (cornerGraftEquiv t c (.inr none)).2.val) =
      (c.1.1 ++ [c.2.val], 0) := by
  change ((newCorner c none).1.1, (newCorner c none).2.val) = _
  rfl

/-- The first half of the split corner has address `u` and index `j`. -/
theorem cornerGraftEquiv_new_first (t : PlaneTree) (c : PlaneCorner t) :
    ((cornerGraftEquiv t c (.inr (some false))).1.1,
      (cornerGraftEquiv t c (.inr (some false))).2.val) = (c.1.1, c.2.val) := by
  change ((newCorner c (some false)).1.1, (newCorner c (some false)).2.val) = _
  rfl

/-- The second half of the split corner has address `u` and index `j + 1`. -/
theorem cornerGraftEquiv_new_second (t : PlaneTree) (c : PlaneCorner t) :
    ((cornerGraftEquiv t c (.inr (some true))).1.1,
      (cornerGraftEquiv t c (.inr (some true))).2.val) = (c.1.1, c.2.val + 1) := by
  change ((newCorner c (some true)).1.1, (newCorner c (some true)).2.val) = _
  rfl

private theorem cycleVertex_shift_center (u : List ℕ) (j r : ℕ) :
    shiftAddress u j (cycleVertex u r) = cycleVertex u (if j < r then r + 1 else r) := by
  by_cases hr : r = 0
  · subst r
    simp [cycleVertex, shiftAddress_self]
  by_cases hj : j < r
  · have hle : j ≤ r - 1 := by omega
    simp [cycleVertex, hr, hj, shiftAddress_child, hle]
    omega
  · have hle : ¬j ≤ r - 1 := by omega
    simp [cycleVertex, hr, hj, shiftAddress_child, hle]

private theorem cycleVertex_shift_off_center {u v : List ℕ} (h : v ≠ u) (j r : ℕ) :
    shiftAddress u j (cycleVertex v r) = cycleVertex (shiftAddress u j v) r := by
  by_cases hr : r = 0 <;> simp [cycleVertex, hr, shiftAddress_append_child h]

private theorem next_cycle_index (d k : ℕ) (hk : k ≤ d) :
    (k + 1) % (d + 1) = if k = d then 0 else k + 1 := by
  by_cases he : k = d
  · simp [he]
  · simp [he, Nat.mod_eq_of_lt (show k + 1 < d + 1 by omega)]

private theorem next_cycle_index_survives {d j k : ℕ} (hj : j ≤ d) (hk : k ≤ d)
    (hne : k ≠ j) :
    ((if j < k then k + 1 else k) + 1) % (d + 2) =
      if j < (k + 1) % (d + 1) then (k + 1) % (d + 1) + 1 else (k + 1) % (d + 1) := by
  have hi : (if j < k then k + 1 else k) ≤ d + 1 := by split_ifs <;> omega
  rw [show d + 2 = (d + 1) + 1 from rfl, next_cycle_index _ _ hi, next_cycle_index _ _ hk]
  split_ifs <;> omega

private theorem next_cycle_index_second {d j : ℕ} (hj : j ≤ d) :
    (j + 1 + 1) % (d + 2) =
      if j < (j + 1) % (d + 1) then (j + 1) % (d + 1) + 1 else (j + 1) % (d + 1) := by
  rw [show d + 2 = (d + 1) + 1 from rfl, next_cycle_index _ _ (Nat.succ_le_succ hj),
    next_cycle_index _ _ hj]
  split_ifs <;> omega

/-- The surviving corners retain both shifted ends. -/
theorem cornerGraftEquiv_old_ends (t : PlaneTree) (c : PlaneCorner t)
    (d : {d : PlaneCorner t // d ≠ c}) :
    planeCornerEnds (planeGraft t c) (cornerGraftEquiv t c (.inl d)) =
      (planeCornerEnds t d.val).map (shiftAddress c.1.1 c.2) := by
  let j := c.2.val
  let k := d.val.2.val
  have hj : j ≤ childCount t c.1.1 := Nat.le_of_lt_succ c.2.isLt
  have hk : k ≤ childCount t d.val.1.1 := Nat.le_of_lt_succ d.val.2.isLt
  change planeCornerEnds (planeGraft t c) (oldCorner c d.val) = _
  unfold planeCornerEnds
  rw [Sym2.map_mk]
  change s(cycleVertex (shiftAddress c.1.1 j d.val.1.1) (shiftedCornerIndex c d),
    cycleVertex (shiftAddress c.1.1 j d.val.1.1) ((shiftedCornerIndex c d + 1) %
      (childCount (planeGraft t c) (shiftAddress c.1.1 j d.val.1.1) + 1))) = _
  by_cases hv : d.val.1.1 = c.1.1
  · have hne : k ≠ j := by
      intro he
      exact d.property (corner_eq_of_address_index hv he)
    have hdc : childCount t d.val.1.1 = childCount t c.1.1 := congrArg (childCount t) hv
    rw [hdc] at hk
    change s(cycleVertex (shiftAddress c.1.1 j d.val.1.1) (shiftedCornerIndex c d),
      cycleVertex (shiftAddress c.1.1 j d.val.1.1) ((shiftedCornerIndex c d + 1) %
        (childCount (planeGraft t c) (shiftAddress c.1.1 j d.val.1.1) + 1))) =
      s(shiftAddress c.1.1 j (cycleVertex d.val.1.1 k),
        shiftAddress c.1.1 j (cycleVertex d.val.1.1 ((k + 1) % (childCount t d.val.1.1 + 1))))
    simp only [shiftedCornerIndex, hv, true_and, shiftAddress_self,
      childCount_planeGraft_center, cycleVertex_shift_center]
    exact congrArg (fun r => s(cycleVertex c.1.1 (if j < k then k + 1 else k),
      cycleVertex c.1.1 r)) (next_cycle_index_survives hj hk hne)
  · dsimp only [j]
    simp only [shiftedCornerIndex, hv, false_and, ite_false, childCount_planeGraft_shift t c hv,
      cycleVertex_shift_off_center hv]

/-- The corner at the inserted leaf is a loop. -/
theorem cornerGraftEquiv_leaf_ends (t : PlaneTree) (c : PlaneCorner t) :
    planeCornerEnds (planeGraft t c) (cornerGraftEquiv t c (.inr none)) =
      s(c.1.1 ++ [c.2.val], c.1.1 ++ [c.2.val]) := by
  change planeCornerEnds (planeGraft t c) (newCorner c none) = _
  have hl := isLeaf_planeGraft t c
  change (planeGraft t c).fringe? (c.1.1 ++ [c.2.val]) = some PlaneTree.leaf at hl
  simp [planeCornerEnds, newCorner, childCount, hl, PlaneTree.leaf,
    PlaneTree.rootDegree, cycleVertex]

/-- The first half of the split corner ends at the inserted leaf. -/
theorem cornerGraftEquiv_first_ends (t : PlaneTree) (c : PlaneCorner t) :
    planeCornerEnds (planeGraft t c) (cornerGraftEquiv t c (.inr (some false))) =
      s(shiftAddress c.1.1 c.2 (cycleVertex c.1.1 c.2), c.1.1 ++ [c.2.val]) := by
  let u := c.1.1
  let j := c.2.val
  have hj : j ≤ childCount t u := Nat.le_of_lt_succ c.2.isLt
  change s(cycleVertex u j,
    cycleVertex u ((j + 1) % (childCount (planeGraft t c) u + 1))) = _
  rw [childCount_planeGraft_center, Nat.mod_eq_of_lt (by omega), cycleVertex_shift_center]
  simp only [Nat.lt_irrefl, ite_false]
  change s(cycleVertex u j, cycleVertex u (j + 1)) = s(cycleVertex u j, u ++ [j])
  rw [show cycleVertex u (j + 1) = u ++ [j] by simp [cycleVertex]]

/-- The second half of the split corner starts at the inserted leaf. -/
theorem cornerGraftEquiv_second_ends (t : PlaneTree) (c : PlaneCorner t) :
    planeCornerEnds (planeGraft t c) (cornerGraftEquiv t c (.inr (some true))) =
      s(c.1.1 ++ [c.2.val], shiftAddress c.1.1 c.2
        (cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1)))) := by
  let u := c.1.1
  let j := c.2.val
  have hj : j ≤ childCount t u := Nat.le_of_lt_succ c.2.isLt
  change s(cycleVertex u (j + 1),
    cycleVertex u ((j + 1 + 1) % (childCount (planeGraft t c) u + 1))) = _
  rw [childCount_planeGraft_center, next_cycle_index_second hj, cycleVertex_shift_center]
  rw [show cycleVertex u (j + 1) = u ++ [j] by simp [cycleVertex]]

end PlanePreferential

private def loopAddressRel (t : PlaneTree) (x y : List ℕ) : Prop :=
  (∃ p a, x = p ++ [a] ∧ y = p ++ [a + 1]) ∨
    y = x ++ [0] ∨ (0 < childCount t x ∧ y = x ++ [childCount t x - 1])

private def loopAddressAdjRel (t : PlaneTree) (x y : List ℕ) : Prop :=
  loopAddressRel t x y ∨ loopAddressRel t y x

private theorem isVertex_append_index_lt {t r : PlaneTree} {p : List ℕ} {a : ℕ}
    (hr : t.fringe? p = some r) (hv : t.IsVertex (p ++ [a])) : a < childCount t p := by
  have h := (PlaneTree.isVertex_append_singleton_iff hr a).mp hv
  simpa [childCount, hr] using h

private theorem corner_of_loopAddressRel {t : PlaneTree} {x y : LoopPrimePoint t}
    (h : loopAddressRel t x.val.1 y.val.1) :
    ∃ c : PlaneCorner t, planeCornerEnds t c = s(x.val.1, y.val.1) := by
  rcases h with ⟨p, a, hx, hy⟩ | hfirst | ⟨hk, hlast⟩
  · have hp : t.IsVertex p := by
      have hvx := x.val.property
      rw [hx] at hvx
      exact hvx.prefix
    obtain ⟨r, hr⟩ := hp
    have ha : a + 1 < childCount t p :=
      isVertex_append_index_lt hr (by rw [← hy]; exact y.val.property)
    refine ⟨⟨⟨p, ⟨r, hr⟩⟩, ⟨a + 1, by
      change a + 1 < childCount t p + 1
      omega⟩⟩, ?_⟩
    rw [hx, hy]
    have hmod : (a + 1 + 1) % (childCount t p + 1) = a + 1 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    simp [planeCornerEnds, cycleVertex, hmod]
  · have hk : 0 < childCount t x.val.1 := by
      obtain ⟨r, hr⟩ := x.val.property
      have h : 0 < childCount t x.val.1 :=
        isVertex_append_index_lt hr (a := 0) (by
          rw [← hfirst]
          exact y.val.property)
      exact h
    refine ⟨⟨x.val, 0⟩, ?_⟩
    rw [hfirst]
    have hmod : (0 + 1) % (childCount t x.val.1 + 1) = 1 :=
      Nat.mod_eq_of_lt (by omega)
    simp [planeCornerEnds, cycleVertex, hmod]
  · refine ⟨⟨x.val, ⟨childCount t x.val.1, by omega⟩⟩, ?_⟩
    rw [hlast, Sym2.eq_swap]
    simp [planeCornerEnds, cycleVertex, hk.ne']

private theorem loopAddressAdjRel_of_corner (t : PlaneTree) (c : PlaneCorner t) :
    cycleVertex c.1.1 c.2 =
        cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1)) ∨
      loopAddressAdjRel t (cycleVertex c.1.1 c.2)
        (cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1))) := by
  by_cases hj0 : (c.2 : ℕ) = 0
  · by_cases hk : childCount t c.1.1 = 0
    · left
      simp [cycleVertex, hj0, hk]
    · right
      have hkpos : 0 < childCount t c.1.1 := Nat.pos_of_ne_zero hk
      have hmod : (c.2 + 1) % (childCount t c.1.1 + 1) = 1 := by
        rw [hj0]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact Or.inl (Or.inr (Or.inl (by simp [cycleVertex, hj0])))
  · have hjpos : 0 < (c.2 : ℕ) := Nat.pos_of_ne_zero hj0
    by_cases hjk : (c.2 : ℕ) = childCount t c.1.1
    · right
      have hmod : (c.2 + 1) % (childCount t c.1.1 + 1) = 0 := by
        rw [hjk]
        exact Nat.mod_self _
      rw [hmod]
      have hkpos : 0 < childCount t c.1.1 := by omega
      have hlast : loopAddressRel t (cycleVertex c.1.1 0) (cycleVertex c.1.1 c.2) :=
        Or.inr (Or.inr ⟨hkpos, by simp [cycleVertex, hjk, hkpos.ne']⟩)
      exact Or.inr hlast
    · right
      have hjk' : (c.2 : ℕ) < childCount t c.1.1 := by
        have hj := c.2.isLt
        omega
      have hmod : (c.2 + 1) % (childCount t c.1.1 + 1) = c.2 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      refine Or.inl (Or.inl ⟨c.1.1, (c.2 : ℕ) - 1, ?_, ?_⟩) <;>
        simp [cycleVertex, hj0, Nat.sub_add_cancel hjpos]

/-- The planted looptree `Loop′(t)` is the simplification of its corner multigraph: two
distinct points are adjacent exactly when they are the ends of some corner. -/
theorem loopPrimeGraph_adj_iff_planeCorner (t : PlaneTree) (x y : LoopPrimePoint t) :
    (loopPrimeGraph t).Adj x y ↔
      x ≠ y ∧ ∃ c : PlaneCorner t, planeCornerEnds t c = s(x.val.1, y.val.1) := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  change x ≠ y ∧ loopAddressAdjRel t x.val.1 y.val.1 ↔ _
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, corner_of_loopAddressRel h⟩
    · obtain ⟨c, hc⟩ := corner_of_loopAddressRel h
      exact ⟨hne, c, by rw [hc, Sym2.eq_swap]⟩
  · rintro ⟨hne, c, hc⟩
    refine ⟨hne, ?_⟩
    rw [planeCornerEnds] at hc
    rcases loopAddressAdjRel_of_corner t c with heq | hrel
    · exfalso
      apply hne
      apply LoopPrimePoint.ext
      apply Subtype.ext
      rw [heq] at hc
      rcases Sym2.eq_iff.mp hc with h | h
      · exact h.1.symm.trans h.2
      · exact h.2.symm.trans h.1
    · rcases Sym2.eq_iff.mp hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simpa only [← hx, ← hy] using hrel
      · rcases hrel with hrel | hrel
        · exact Or.inr (by simpa only [← hx, ← hy] using hrel)
        · exact Or.inl (by simpa only [← hx, ← hy] using hrel)

/-- One step of the plane preferential attachment model: graft in a uniform corner. -/
noncomputable def planeStep (t : PlaneTree) : PMF PlaneTree :=
  (PMF.ofFintype (fun _ : PlaneCorner t => ((Fintype.card (PlaneCorner t) : ℝ≥0∞))⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))).map (planeGraft t)

/-- The step mass of `s` is the number of corners of `t` whose graft gives `s`, divided by
`2N - 1`. -/
theorem planeStep_apply (t s : PlaneTree) :
    planeStep t s = ({c : PlaneCorner t | planeGraft t c = s}.ncard : ℝ≥0∞) /
      ((2 * t.size - 1 : ℕ) : ℝ≥0∞) := by
  classical
  rw [planeStep, PMF.map_apply, tsum_fintype]
  simp only [PMF.ofFintype_apply]
  have hsum : (∑ c : PlaneCorner t, if s = planeGraft t c then
      ((Fintype.card (PlaneCorner t) : ℝ≥0∞))⁻¹ else 0) =
      (Finset.univ.filter fun c : PlaneCorner t => planeGraft t c = s).card *
        ((Fintype.card (PlaneCorner t) : ℝ≥0∞))⁻¹ := by
    calc
      _ = ∑ c : PlaneCorner t, if planeGraft t c = s then
          ((Fintype.card (PlaneCorner t) : ℝ≥0∞))⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : planeGraft t c = s
        · simp [hc]
        · have hs : s ≠ planeGraft t c := Ne.symm hc
          simp [hc, hs]
      _ = ∑ c ∈ Finset.univ.filter (fun c : PlaneCorner t => planeGraft t c = s),
          ((Fintype.card (PlaneCorner t) : ℝ≥0∞))⁻¹ := by
        rw [Finset.sum_filter]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_planeCorner]
  have hc : (Finset.univ.filter fun c : PlaneCorner t => planeGraft t c = s).card =
      {c : PlaneCorner t | planeGraft t c = s}.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext c
    simp
  rw [hc, div_eq_mul_inv]

/-- The law of `T_{k+1}`, started from the planted one-vertex seed. -/
noncomputable def planeLaw : ℕ → PMF PlaneTree
  | 0 => PMF.pure PlaneTree.leaf
  | k + 1 => (planeLaw k).bind planeStep

/-- `T_{k+1}` has `k + 1` vertices. -/
theorem size_of_mem_support_planeLaw {k : ℕ} {t : PlaneTree} (ht : t ∈ (planeLaw k).support) :
    t.size = k + 1 := by
  induction k generalizing t with
  | zero =>
    rw [planeLaw, PMF.mem_support_pure_iff] at ht
    subst t
    rfl
  | succ k ih =>
    rw [planeLaw, PMF.mem_support_bind_iff] at ht
    obtain ⟨s, hs, ht⟩ := ht
    have hs' := ih hs
    unfold planeStep at ht
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨c, _, rfl⟩ := ht
    rw [size_planeGraft, hs']

/-- The joint law of `(T_1, …, T_{k+1})`. -/
noncomputable def planeHistoryLaw : (k : ℕ) → PMF (Fin (k + 1) → PlaneTree)
  | 0 => PMF.pure fun _ => PlaneTree.leaf
  | k + 1 => (planeHistoryLaw k).bind fun h =>
      (planeStep (h (Fin.last k))).map (Fin.snoc (α := fun _ => PlaneTree) h)

/-- Markov factorization of the plane history atoms. -/
theorem planeHistoryLaw_succ_apply (k : ℕ) (h : Fin (k + 2) → PlaneTree) :
    planeHistoryLaw (k + 1) h =
      planeHistoryLaw k (Fin.init h) *
        planeStep (h (Fin.last k).castSucc) (h (Fin.last (k + 1))) := by
  rw [planeHistoryLaw, PMF.bind_apply, tsum_eq_single (Fin.init h)]
  · rw [PMF.map_apply, tsum_eq_single (h (Fin.last (k + 1)))]
    · simp only [Fin.snoc_init_self, ↓reduceIte, Fin.init]
    · intro s hs
      have hne : h ≠ Fin.snoc (Fin.init h) s := by
        intro heq
        apply hs
        have := congrArg (fun f => f (Fin.last (k + 1))) heq
        simpa using this.symm
      simp [hne]
  · intro g hg
    have hne : h ≠ Fin.snoc g (h (Fin.last (k + 1))) := by
      intro heq
      apply hg
      have := congrArg Fin.init heq
      simpa using this.symm
    have hne' : ∀ s, h ≠ Fin.snoc (α := fun _ => PlaneTree) g s := by
      intro s heq
      apply hg
      have hi := congrArg Fin.init heq
      simpa using hi.symm
    have hz : (planeStep (g (Fin.last k))).map
        (Fin.snoc (α := fun _ => PlaneTree) g) h = 0 := by
      rw [PMF.map_apply]
      simp [hne']
    rw [hz, mul_zero]

/-- Plane histories are consistent under removal of the last time. -/
theorem planeHistoryLaw_map_init (k : ℕ) :
    (planeHistoryLaw (k + 1)).map (Fin.init (α := fun _ => PlaneTree)) = planeHistoryLaw k := by
  rw [planeHistoryLaw, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Fin.init_snoc]
  change (planeHistoryLaw k).bind (fun h =>
    (planeStep (h (Fin.last k))).map (Function.const _ h)) = _
  simp only [PMF.map_const]
  exact PMF.bind_pure _

/-- The last coordinate of a plane history has the one-time law. -/
theorem planeHistoryLaw_map_last (k : ℕ) :
    (planeHistoryLaw k).map (fun h => h (Fin.last k)) = planeLaw k := by
  induction k with
  | zero => simp only [planeHistoryLaw, planeLaw, PMF.pure_map]
  | succ k ih =>
    rw [planeHistoryLaw, planeLaw, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, Fin.snoc_last]
    simp_rw [show (fun x : PlaneTree => x) = id from rfl, PMF.map_id]
    simpa only [Function.comp_def] using
      (PMF.bind_map (planeHistoryLaw k) (fun h => h (Fin.last k)) planeStep).symm.trans
        (congrArg (PMF.bind · planeStep) ih)

end BGW.RandomGrowth
