/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.DiscreteDist
public import BGW.Looptrees.DiscreteComparison
public import BGW.Tree.AttachedForestHeight
public import BGW.Tree.GraphMetric
public import BGW.MetricMeasure.RootedScalingBase
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.GromovHausdorff
import BGW.Looptrees.CircleMetric
import BGW.MetricMeasure.Decoration

/-!
# A dominant cycle of a discrete looptree

Let `w` be a vertex of a plane tree `τ` with `k` children. Removing `w` from `τ` leaves at most
`k + 1` connected components: the vertices not below `w`, and the subtrees of the `k` children of
`w`. Let `A(τ, w)` be the largest of their sizes (`0` if `τ` is a single vertex).

In the looptree `Loop′(τ)`, the vertex `w` and its children form a face of length `k + 1`.
The one- and two-position faces are represented by a singleton and a single edge, respectively,
in the simple graph. Every point lies within `A(τ, w)` of this face.
After all distances are multiplied by `c > 0`,
`Loop′(τ)` is therefore within Gromov–Hausdorff distance `c * (A(τ, w) + 1 / 2)` of the circle of
circumference `c * (k + 1)`, that is, of the unit circle with distances multiplied by
`c * (k + 1)`. The edge looptree `Loop(τ)` is within `c * (A(τ, w) + 3 / 2)` of the same circle.

`Loop′(τ)` (`LoopPrimePoint`, `loopPrimeGraph`) is the looptree `Loop(τ)` of
[KortchemskiRichier2020], following [CurienKortchemski2014]: its vertices are those of `τ`, and two
vertices are adjacent when they are consecutive children of the same parent or one is the first or
last child of the other. For a vertex of maximal degree, the bound for `Loop′(τ)` is the
deterministic step of the proof of Theorem 1.1 of [KortchemskiRichier2020].
-/

@[expose] public section

open BGW.MetricMeasure (ScaledMetric BaseDecoration)

namespace BGW.Looptrees

/-! ### The cycle of a vertex -/

/-- Number of children agrees with the outdegree `degreeAt` of the attached-forest API (both are
the root degree of the fringe, `0` at an absent address). -/
theorem childCount_eq_degreeAt (τ : PlaneTree) (u : List ℕ) :
    childCount τ u = τ.degreeAt u := rfl

/-- Position `0` of the cycle of `w` is `w`. -/
@[simp] theorem vertexCyclePoint_zero (τ : PlaneTree) (w : τ.Vertex) :
    vertexCyclePoint τ w 0 = ⟨w⟩ := by
  apply LoopPrimePoint.ext
  apply Subtype.ext
  simp [cycleVertex]

/-- The cycle embedding is injective. -/
theorem vertexCyclePoint_injective (τ : PlaneTree) (w : τ.Vertex) :
    Function.Injective (vertexCyclePoint τ w) := by
  intro a b h
  have hp := congrArg (fun x : LoopPrimePoint τ => cyclePosition w.1 x.val.1) h
  exact Fin.ext (by simpa only [vertexCyclePoint_val_coe, cyclePosition_cycleVertex] using hp)

/-- Attachment fixes the face of `w` (the `foot_base` law of the decoration). -/
@[simp] theorem cycleAttachment_vertexCyclePoint (τ : PlaneTree) (w : τ.Vertex)
    (r : Fin (childCount τ w.1 + 1)) :
    cycleAttachment τ w (vertexCyclePoint τ w r) = vertexCyclePoint τ w r := by
  apply LoopPrimePoint.ext
  apply Subtype.ext
  simp [cycleAttachment]

/-- The vertex `w` is attached to itself. -/
@[simp] theorem cycleAttachment_mk_self (τ : PlaneTree) (w : τ.Vertex) :
    cycleAttachment τ w ⟨w⟩ = ⟨w⟩ := by
  rw [← vertexCyclePoint_zero τ w, cycleAttachment_vertexCyclePoint]

private theorem cyclePosition_nil_nil : cyclePosition [] [] = 0 := by simp [cyclePosition]

private theorem cyclePosition_nil_cons (a : ℕ) (u : List ℕ) :
    cyclePosition [] (a :: u) = a + 1 := by simp [cyclePosition]

private theorem cyclePosition_cons_nil (a : ℕ) (w : List ℕ) :
    cyclePosition (a :: w) [] = 0 := by simp [cyclePosition]

private theorem cyclePosition_cons_cons (a b : ℕ) (w u : List ℕ) :
    cyclePosition (a :: w) (b :: u) = if a = b then cyclePosition w u else 0 := by
  by_cases h : a = b
  · subst b
    simp [cyclePosition, List.cons_prefix_cons]
  · simp [cyclePosition, List.cons_prefix_cons, h]

private theorem cyclePosition_append_cons (w : List ℕ) (a : ℕ) (s : List ℕ) :
    cyclePosition w (w ++ a :: s) = a + 1 := by
  induction w with
  | nil => exact cyclePosition_nil_cons a s
  | cons b w ih => simpa only [List.cons_append, cyclePosition_cons_cons, ↓reduceIte] using ih

private theorem cyclePosition_child_off (w p : List ℕ) (a : ℕ) (h : w ≠ p) :
    cyclePosition w (p ++ [a]) = cyclePosition w p := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => exact False.elim (h rfl)
    | cons b w =>
      cases w <;> simp only [List.nil_append, cyclePosition_cons_nil, cyclePosition_cons_cons,
        cyclePosition_nil_nil, ite_self]
  | cons b p ih =>
    cases w with
    | nil => simp only [List.cons_append, cyclePosition_nil_cons]
    | cons c w =>
      by_cases hc : c = b
      · subst c
        simp only [List.cons_append, cyclePosition_cons_cons, ↓reduceIte]
        exact ih w (by intro hw; exact h (congrArg (List.cons b) hw))
      · simp only [List.cons_append, cyclePosition_cons_cons, ite_eq_right hc]

private theorem cyclePosition_eq_of_adj (τ : PlaneTree) (w : τ.Vertex) {x y : τ.Vertex}
    (hxy : (PlaneTree.vertexGraph τ).Adj x y) (hx : x ≠ w) (hy : y ≠ w) :
    cyclePosition w.1 x.1 = cyclePosition w.1 y.1 := by
  rw [PlaneTree.vertexGraph_adj_iff] at hxy
  rcases hxy.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi]
    exact (cyclePosition_child_off w.1 x.1 i (fun h => hx (Subtype.ext h.symm))).symm
  · rw [hi]
    exact cyclePosition_child_off w.1 y.1 i (fun h => hy (Subtype.ext h.symm))

private theorem reachable_induce_to_prefix (τ : PlaneTree) (w x a : τ.Vertex)
    (hax : a.1 <+: x.1)
    (hne : ∀ z : τ.Vertex, a.1 <+: z.1 → z.1 <+: x.1 → z ≠ w) :
    ((PlaneTree.vertexGraph τ).induce ({w}ᶜ : Set τ.Vertex)).Reachable
      ⟨⟨x.1, x.2⟩, fun hxw =>
        hne x hax List.prefix_rfl (Set.mem_singleton_iff.mp hxw)⟩
      ⟨⟨a.1, a.2⟩, fun haw =>
        hne a List.prefix_rfl hax (Set.mem_singleton_iff.mp haw)⟩ := by
  rcases x with ⟨x, hx⟩
  rcases a with ⟨a, ha⟩
  obtain ⟨s, hs⟩ := hax
  change a ++ s = x at hs
  subst x
  induction s using List.reverseRecOn generalizing w with
  | nil =>
    have he : (⟨a ++ [], hx⟩ : τ.Vertex) = ⟨a, ha⟩ := Subtype.ext (by simp)
    convert SimpleGraph.Reachable.rfl using 1
    apply Subtype.ext
    exact he.symm
  | append_singleton s i ih =>
    have hv : τ.IsVertex (a ++ s) := by
      have h := PlaneTree.isVertex_dropLast hx
      simpa using h
    let v : τ.Vertex := ⟨a ++ s, hv⟩
    have hav : a <+: v.1 := List.prefix_append _ _
    have hvx : v.1 <+: a ++ (s ++ [i]) := by
      exact ⟨[i], by simp [v, List.append_assoc]⟩
    have hvw : v ≠ w := hne v hav hvx
    have hxa : a <+: a ++ (s ++ [i]) := List.prefix_append _ _
    have hxw : (⟨a ++ (s ++ [i]), hx⟩ : τ.Vertex) ≠ w :=
      hne ⟨a ++ (s ++ [i]), hx⟩ hxa List.prefix_rfl
    have hadj : (PlaneTree.vertexGraph τ).Adj v ⟨a ++ (s ++ [i]), hx⟩ := by
      apply (PlaneTree.vertexGraph_adj_iff τ _ _).mpr
      refine ⟨?_, Or.inl ⟨i, by simp [v, List.append_assoc]⟩⟩
      intro h
      have hl := congrArg (fun z : τ.Vertex => z.1.length) h
      simp only [v, List.length_append, List.length_singleton] at hl
      omega
    have hadj' : ((PlaneTree.vertexGraph τ).induce ({w}ᶜ : Set τ.Vertex)).Adj
        ⟨⟨v.1, v.2⟩, fun h => hvw (Set.mem_singleton_iff.mp h)⟩
        ⟨⟨a ++ (s ++ [i]), hx⟩, fun h => hxw (Set.mem_singleton_iff.mp h)⟩ := hadj
    exact hadj'.symm.reachable.trans
      (ih w hv (fun z hz hzv => hne z hz (hzv.trans hvx)))

private theorem exists_suffix_of_cyclePosition_eq_add_one {w x : List ℕ} {i : ℕ}
    (h : cyclePosition w x = i + 1) : ∃ s, x = w ++ i :: s := by
  by_cases hwx : w <+: x
  · obtain ⟨s, hs⟩ := hwx
    cases s with
    | nil =>
      rw [← hs] at h
      simp [cyclePosition] at h
    | cons a s =>
      rw [← hs, cyclePosition_append_cons] at h
      have hai : a = i := by omega
      subst a
      exact ⟨s, hs.symm⟩
  · simp [cyclePosition, hwx] at h

private theorem not_prefix_of_cyclePosition_eq_zero {w x : List ℕ}
    (hx : cyclePosition w x = 0) (hne : x ≠ w) : ¬ w <+: x := by
  intro hwx
  obtain ⟨s, hs⟩ := hwx
  cases s with
  | nil => exact hne (by simpa using hs.symm)
  | cons a s =>
    rw [← hs, cyclePosition_append_cons] at hx
    omega

/-- Number of vertices of `τ` not below `w`: the cut tree `τ.cut w.1` keeps exactly these and `w`
(as a leaf). It is `0` at the root. -/
def outsideComponentSize (τ : PlaneTree) (w : τ.Vertex) : ℕ := (τ.cut w.1).size - 1

/-- Size of the fringe subtree at the zero-based child `w ++ [i]` of `w`. An absent child has
size `0`. At the selected maximum-degree vertex, the bridge to `attachedChild` holds for all
indices with matching zero defaults. -/
def childComponentSize (τ : PlaneTree) (w : τ.Vertex) (i : ℕ) : ℕ :=
  ((τ.fringe? (w.1 ++ [i])).map PlaneTree.size).getD 0

/-- The size `A(τ, w)` of the largest connected component of `τ` minus `w`: the maximum of the
outside size and of all child fringe sizes. The outside part is empty at the root, and
`A(τ, w) = 0` when `τ` is a single vertex. -/
def largestDetachedSize (τ : PlaneTree) (w : τ.Vertex) : ℕ :=
  max (outsideComponentSize τ w) ((Finset.range (childCount τ w.1)).sup (childComponentSize τ w))

/-- The outside part plus `w` is the cut tree. -/
theorem outsideComponentSize_add_one (τ : PlaneTree) (w : τ.Vertex) :
    outsideComponentSize τ w + 1 = (τ.cut w.1).size := by
  have h := (τ.cut w.1).size_pos
  unfold outsideComponentSize
  omega

/-- Nothing lies outside the root. -/
@[simp] theorem outsideComponentSize_root (τ : PlaneTree) :
    outsideComponentSize τ ⟨[], τ.isVertex_nil⟩ = 0 := by simp [outsideComponentSize, PlaneTree.cut]

/-- Evaluation of a child component size on a present child. -/
theorem childComponentSize_of_fringe {τ s : PlaneTree} (w : τ.Vertex) {i : ℕ}
    (h : τ.fringe? (w.1 ++ [i]) = some s) : childComponentSize τ w i = s.size := by
  simp [childComponentSize, h]

/-- At the selected maximum-degree vertex, the child component sizes are the sizes of the
one-based attached children of the attached-forest API, for every `i` (both junk values are `0`).
 -/
theorem childComponentSize_maxDegreeVertex (τ : PlaneTree) (i : ℕ) :
    childComponentSize τ ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ i =
      ((τ.attachedChild (i + 1)).map PlaneTree.size).getD 0 := by
  simpa [childComponentSize] using congrArg
    (fun o : Option PlaneTree => (o.map PlaneTree.size).getD 0)
    (τ.fringe_maxDegreeVertex_child (i + 1))

/-- The connected components of the tree graph with `w` removed are the classes of the cycle
position: two vertices other than `w` are joined by a path avoiding `w` if and only if they
are attached to the same position of the cycle of `w`. -/
theorem vertexGraph_induce_compl_reachable_iff (τ : PlaneTree) (w : τ.Vertex)
    (x y : ({w}ᶜ : Set τ.Vertex)) :
    ((PlaneTree.vertexGraph τ).induce ({w}ᶜ : Set τ.Vertex)).Reachable x y ↔
      cyclePosition w.1 x.1.1 = cyclePosition w.1 y.1.1 := by
  have hx : x.1 ≠ w := fun h => x.2 (Set.mem_singleton_iff.mpr h)
  have hy : y.1 ≠ w := fun h => y.2 (Set.mem_singleton_iff.mpr h)
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u z v h p ih =>
      have hu : u.1 ≠ w := fun hu => u.2 (Set.mem_singleton_iff.mpr hu)
      have hz : z.1 ≠ w := fun hz => z.2 (Set.mem_singleton_iff.mpr hz)
      have hv : v.1 ≠ w := fun hv => v.2 (Set.mem_singleton_iff.mpr hv)
      exact (cyclePosition_eq_of_adj τ w h hu hz).trans (ih hz hv)
  · intro hp
    generalize hpos : cyclePosition w.1 x.1.1 = n
    rw [hpos] at hp
    cases n with
    | zero =>
      have hxp := not_prefix_of_cyclePosition_eq_zero hpos (fun h => hx (Subtype.ext h))
      have hyp := not_prefix_of_cyclePosition_eq_zero hp.symm (fun h => hy (Subtype.ext h))
      let r : τ.Vertex := ⟨[], τ.isVertex_nil⟩
      have px := reachable_induce_to_prefix τ w x.1 r List.nil_prefix
        (fun z _ hzx => by rintro rfl; exact hxp hzx)
      have py := reachable_induce_to_prefix τ w y.1 r List.nil_prefix
        (fun z _ hzy => by rintro rfl; exact hyp hzy)
      exact px.trans py.symm
    | succ i =>
      obtain ⟨sx, hsx⟩ := exists_suffix_of_cyclePosition_eq_add_one hpos
      obtain ⟨sy, hsy⟩ := exists_suffix_of_cyclePosition_eq_add_one hp.symm
      have hc : τ.IsVertex (w.1 ++ [i]) := by
        have h := x.1.2
        rw [hsx] at h
        have h' : τ.IsVertex ((w.1 ++ [i]) ++ sx) := by
          simpa only [List.append_assoc, List.singleton_append] using h
        exact h'.prefix
      let c : τ.Vertex := ⟨w.1 ++ [i], hc⟩
      have hcx : c.1 <+: x.1.1 := ⟨sx, by simpa [c, List.append_assoc] using hsx.symm⟩
      have hcy : c.1 <+: y.1.1 := ⟨sy, by simpa [c, List.append_assoc] using hsy.symm⟩
      have hne (z : τ.Vertex) (hz : c.1 <+: z.1) : z ≠ w := by
        intro h
        have hl := hz.length_le
        rw [h] at hl
        simp only [c, List.length_append, List.length_singleton] at hl
        omega
      have px := reachable_induce_to_prefix τ w x.1 c hcx (fun z hz _ => hne z hz)
      have py := reachable_induce_to_prefix τ w y.1 c hcy (fun z hz _ => hne z hz)
      exact px.trans py.symm

/-- The outside size is at most `A`. -/
theorem outsideComponentSize_le_largestDetachedSize (τ : PlaneTree) (w : τ.Vertex) :
    outsideComponentSize τ w ≤ largestDetachedSize τ w := le_max_left _ _

/-- Every child fringe size is at most `A`. -/
theorem childComponentSize_le_largestDetachedSize (τ : PlaneTree) (w : τ.Vertex) {i : ℕ}
    (hi : i < childCount τ w.1) : childComponentSize τ w i ≤ largestDetachedSize τ w := by
  exact le_trans (Finset.le_sup (f := childComponentSize τ w) (Finset.mem_range.mpr hi))
    (le_max_right _ _)

/-- Characterization of upper bounds on `A`: bound the outside size and each present child size.
 -/
theorem largestDetachedSize_le_iff (τ : PlaneTree) (w : τ.Vertex) (n : ℕ) :
    largestDetachedSize τ w ≤ n ↔
      outsideComponentSize τ w ≤ n ∧ ∀ i < childCount τ w.1, childComponentSize τ w i ≤ n := by
  constructor
  · intro h
    exact ⟨le_trans (outsideComponentSize_le_largestDetachedSize τ w) h,
      fun i hi => le_trans (childComponentSize_le_largestDetachedSize τ w hi) h⟩
  · rintro ⟨ho, hc⟩
    exact max_le ho (Finset.sup_le fun i hi => hc i (Finset.mem_range.mp hi))

private theorem isVertex_cut_iff {τ : PlaneTree} {w x : List ℕ} (hw : τ.IsVertex w) :
    (τ.cut w).IsVertex x ↔ x = w ∨ (τ.IsVertex x ∧ ¬ w <+: x) := by
  induction w generalizing τ x with
  | nil =>
    cases x <;> simp [PlaneTree.cut, PlaneTree.graft, PlaneTree.IsVertex]
  | cons a w ih =>
    obtain ⟨t, ht⟩ := hw
    cases x with
    | nil =>
      simp [PlaneTree.cut, PlaneTree.graft, PlaneTree.IsVertex]
    | cons b u =>
      cases hc : τ.children[a]? with
      | none => simp [PlaneTree.fringe?_cons, hc] at ht
      | some s =>
        have hsw : s.IsVertex w := ⟨t, by simpa [PlaneTree.fringe?_cons, hc] using ht⟩
        by_cases hb : b = a
        · subst b
          simpa [PlaneTree.cut, PlaneTree.graft, PlaneTree.IsVertex,
            PlaneTree.fringe?_cons, hc, List.cons_prefix_cons] using ih (τ := s) (x := u) hsw
        · simp [PlaneTree.cut, PlaneTree.graft, PlaneTree.IsVertex,
            PlaneTree.fringe?_cons, List.getElem?_modify_ne _ _ (Ne.symm hb),
            List.cons_prefix_cons, hb, Ne.symm hb]

private def childComponentMap {τ s : PlaneTree} (w : τ.Vertex) {i : ℕ}
    (hs : τ.fringe? (w.1 ++ [i]) = some s) (u : s.Vertex) :
    {v : τ.Vertex // v ≠ w ∧ cyclePosition w.1 v.1 = i + 1} where
  val := ⟨w.1 ++ [i] ++ u.1,
    (PlaneTree.isVertex_append_iff τ (w.1 ++ [i]) u.1).mpr ⟨s, hs, u.2⟩⟩
  property := by
    constructor
    · intro h
      have hl := congrArg (fun z : τ.Vertex => z.1.length) h
      simp only [List.length_append, List.length_singleton] at hl
      omega
    · simpa only [List.append_assoc, List.singleton_append] using
        cyclePosition_append_cons w.1 i u.1

private theorem childComponentMap_bijective {τ s : PlaneTree} (w : τ.Vertex) {i : ℕ}
    (hs : τ.fringe? (w.1 ++ [i]) = some s) :
    Function.Bijective (childComponentMap w hs) := by
  constructor
  · intro u v h
    apply Subtype.ext
    have he := congrArg (fun z : {v : τ.Vertex // v ≠ w ∧ cyclePosition w.1 v.1 = i + 1} =>
      z.1.1) h
    exact List.append_cancel_left he
  · intro v
    obtain ⟨u, hu⟩ := exists_suffix_of_cyclePosition_eq_add_one v.2.2
    have hv : τ.IsVertex ((w.1 ++ [i]) ++ u) := by
      rw [List.append_assoc, List.singleton_append, ← hu]
      exact v.1.2
    obtain ⟨t, ht, htu⟩ := (PlaneTree.isVertex_append_iff τ (w.1 ++ [i]) u).mp hv
    have hts : t = s := Option.some.inj (ht.symm.trans hs)
    subst t
    refine ⟨⟨u, htu⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa only [childComponentMap, List.append_assoc, List.singleton_append] using hu.symm

private def outsideComponentMap (τ : PlaneTree) (w : τ.Vertex)
    (z : {v : (τ.cut w.1).Vertex // v ≠ ⟨w.1, (PlaneTree.isLeaf_cut w.2).isVertex⟩}) :
    {v : τ.Vertex // v ≠ w ∧ cyclePosition w.1 v.1 = 0} where
  val := ⟨z.1.1, (((isVertex_cut_iff w.2).mp z.1.2).resolve_left (fun h =>
    z.2 (Subtype.ext h))).1⟩
  property := by
    have hn : z.1.1 ≠ w.1 := fun h => z.2 (Subtype.ext h)
    have hz := ((isVertex_cut_iff w.2).mp z.1.2).resolve_left hn
    exact ⟨fun h => z.2 (Subtype.ext (congrArg (fun q : τ.Vertex => q.1) h)), by
      simp [cyclePosition, hz.2]⟩

private theorem outsideComponentMap_bijective (τ : PlaneTree) (w : τ.Vertex) :
    Function.Bijective (outsideComponentMap τ w) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : {v : τ.Vertex // v ≠ w ∧ cyclePosition w.1 v.1 = 0} => z.1.1) h
  · intro v
    have hn : v.1.1 ≠ w.1 := fun h => v.2.1 (Subtype.ext h)
    have hp := not_prefix_of_cyclePosition_eq_zero v.2.2 hn
    have hv : (τ.cut w.1).IsVertex v.1.1 :=
      (isVertex_cut_iff w.2).mpr (Or.inr ⟨v.1.2, hp⟩)
    have hw : (⟨v.1.1, hv⟩ : (τ.cut w.1).Vertex) ≠
        ⟨w.1, (PlaneTree.isLeaf_cut w.2).isVertex⟩ := by
      intro h
      exact v.2.1 (Subtype.ext (show v.1.1 = w.1 from
        congrArg (fun z : (τ.cut w.1).Vertex => z.1) h))
    refine ⟨⟨⟨v.1.1, hv⟩, hw⟩, ?_⟩
    rfl

/-- The size of a present child counts the component of position `i + 1`: the vertices attached
to the child `w ++ [i]`. -/
theorem childComponentSize_eq_natCard (τ : PlaneTree) (w : τ.Vertex) {i : ℕ}
    (hi : i < childCount τ w.1) :
    childComponentSize τ w i =
      Nat.card {v : τ.Vertex // v ≠ w ∧ cyclePosition w.1 v.1 = i + 1} := by
  classical
  have hc : τ.IsVertex (w.1 ++ [i]) := by
    obtain ⟨t, ht⟩ := w.2
    apply (PlaneTree.isVertex_append_singleton_iff ht i).mpr
    simpa [childCount, ht] using hi
  obtain ⟨s, hs⟩ := hc
  rw [childComponentSize_of_fringe w hs]
  simpa only [Nat.card_eq_fintype_card, BGW.ContinuumTrees.FiniteTree.card_vertex] using
    Nat.card_eq_of_bijective (childComponentMap w hs) (childComponentMap_bijective w hs)

/-- The outside size counts the component of position `0`: the vertices other than `w` attached
to `w` itself (none at the root). -/
theorem outsideComponentSize_eq_natCard (τ : PlaneTree) (w : τ.Vertex) :
    outsideComponentSize τ w = Nat.card {v : τ.Vertex // v ≠ w ∧ cyclePosition w.1 v.1 = 0} := by
  classical
  have h := Nat.card_eq_of_bijective (outsideComponentMap τ w) (outsideComponentMap_bijective τ w)
  have hone : Fintype.card {v : (τ.cut w.1).Vertex //
      v = ⟨w.1, (PlaneTree.isLeaf_cut w.2).isVertex⟩} = 1 := Fintype.card_subtype_eq _
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    BGW.ContinuumTrees.FiniteTree.card_vertex] at h
  rw [hone] at h
  simpa only [outsideComponentSize, Nat.card_eq_fintype_card] using h

private theorem sum_range_option_size (ts : List PlaneTree) :
    (∑ i ∈ Finset.range ts.length, ((ts[i]?.map PlaneTree.size).getD 0)) =
      (ts.map PlaneTree.size).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have h0 : (((t :: ts)[0]?.map PlaneTree.size).getD 0) = t.size := by simp
    rw [h0]
    have htail : (∑ i ∈ Finset.range ts.length,
        (((t :: ts)[i + 1]?.map PlaneTree.size).getD 0)) = (ts.map PlaneTree.size).sum := by
      rw [← ih]
      apply Finset.sum_congr rfl
      intro i hi
      simp
    rw [htail]
    exact Nat.add_comm _ _

private theorem sum_childComponentSize {τ s : PlaneTree} (w : τ.Vertex)
    (hs : τ.fringe? w.1 = some s) :
    (∑ i ∈ Finset.range (childCount τ w.1), childComponentSize τ w i) = s.size - 1 := by
  have hcount : childCount τ w.1 = s.children.length := by
    simp [childCount, hs, PlaneTree.rootDegree]
  rw [hcount]
  have hfr (i : ℕ) : τ.fringe? (w.1 ++ [i]) = s.children[i]? := by
    rw [PlaneTree.fringe?_append, hs]
    simp [PlaneTree.fringe?]
  simp_rw [childComponentSize, hfr]
  rw [sum_range_option_size]
  have hsize := PlaneTree.size_node s.children
  rw [PlaneTree.node_children] at hsize
  omega

/-- Size accounting: the outside part, `w`, and the child fringes partition the vertices of `τ`.
With `vertexGraph_induce_compl_reachable_iff`, these are all the components of `τ` minus `w`.
 -/
theorem outsideComponentSize_add_one_add_sum_childComponentSize (τ : PlaneTree) (w : τ.Vertex) :
    outsideComponentSize τ w + 1 +
        ∑ i ∈ Finset.range (childCount τ w.1), childComponentSize τ w i = τ.size := by
  obtain ⟨s, hs⟩ := w.2
  rw [sum_childComponentSize w hs]
  have hcut := outsideComponentSize_add_one τ w
  have hg : (τ.cut w.1).size + s.size = τ.size + 1 := by
    simpa [PlaneTree.cut] using PlaneTree.size_graft_add hs PlaneTree.leaf
  have hsp := s.size_pos
  omega

private theorem graphDist_le_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) : G.dist u v ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp⟩ := (hG.preconnected u v).exists_isPath
  exact le_trans (SimpleGraph.dist_le p) (by have := hp.length_lt; omega)

private theorem childCount_fringe_prefix {τ s : PlaneTree} {a : List ℕ}
    (hs : τ.fringe? a = some s) (p : List ℕ) :
    childCount τ (a ++ p) = childCount s p := by
  simp [childCount, PlaneTree.fringe?_append, hs]

private def fringeLoopPoint {τ s : PlaneTree} {a : List ℕ}
    (hs : τ.fringe? a = some s) (x : LoopPrimePoint s) : LoopPrimePoint τ :=
  ⟨⟨a ++ x.val.1, (PlaneTree.isVertex_append_iff τ a x.val.1).mpr ⟨s, hs, x.val.2⟩⟩⟩

private theorem fringeLoopPoint_ne {τ s : PlaneTree} {a : List ℕ}
    (hs : τ.fringe? a = some s) {x y : LoopPrimePoint s}
    (h : x ≠ y) : fringeLoopPoint hs x ≠ fringeLoopPoint hs y := by
  intro he
  apply h
  apply LoopPrimePoint.ext
  apply Subtype.ext
  exact List.append_cancel_left (congrArg (fun z : LoopPrimePoint τ => z.val.1) he)

private theorem fringeLoopPoint_rel {τ s : PlaneTree} {a : List ℕ}
    (hs : τ.fringe? a = some s) (x y : LoopPrimePoint s)
    (h : (∃ p i, x.val.1 = p ++ [i] ∧ y.val.1 = p ++ [i + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount s x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount s x.val.1 - 1])) :
    (∃ p i, (fringeLoopPoint hs x).val.1 = p ++ [i] ∧
        (fringeLoopPoint hs y).val.1 = p ++ [i + 1]) ∨
      (fringeLoopPoint hs y).val.1 = (fringeLoopPoint hs x).val.1 ++ [0] ∨
      (0 < childCount τ (fringeLoopPoint hs x).val.1 ∧
        (fringeLoopPoint hs y).val.1 = (fringeLoopPoint hs x).val.1 ++
          [childCount τ (fringeLoopPoint hs x).val.1 - 1]) := by
  rcases h with ⟨p, i, hx, hy⟩ | hy | ⟨hk, hy⟩
  · exact Or.inl ⟨a ++ p, i, by simp [fringeLoopPoint, hx, List.append_assoc],
      by simp [fringeLoopPoint, hy, List.append_assoc]⟩
  · exact Or.inr (Or.inl (by simp [fringeLoopPoint, hy, List.append_assoc]))
  · have hc : childCount τ (fringeLoopPoint hs x).val.1 = childCount s x.val.1 :=
      childCount_fringe_prefix hs x.val.1
    rw [hc]
    exact Or.inr (Or.inr ⟨hk, by simp [fringeLoopPoint, hy, List.append_assoc]⟩)

private def fringeLoopHom {τ s : PlaneTree} {a : List ℕ}
    (hs : τ.fringe? a = some s) : loopPrimeGraph s →g loopPrimeGraph τ where
  toFun := fringeLoopPoint hs
  map_rel' := by
    intro x y h
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h ⊢
    rcases h with ⟨hne, h | h⟩
    · exact ⟨fringeLoopPoint_ne hs hne, Or.inl (fringeLoopPoint_rel hs x y h)⟩
    · exact ⟨fringeLoopPoint_ne hs hne, Or.inr (fringeLoopPoint_rel hs y x h)⟩

private theorem childCount_cut_of_not_prefix {τ : PlaneTree} {w p : List ℕ}
    (hw : τ.IsVertex w) (hp : ¬ w <+: p) :
    childCount (τ.cut w) p = childCount τ p := by
  induction w generalizing τ p with
  | nil => exact False.elim (hp List.nil_prefix)
  | cons a w ih =>
    obtain ⟨t, ht⟩ := hw
    cases p with
    | nil => simp [childCount, PlaneTree.cut, PlaneTree.graft, PlaneTree.rootDegree]
    | cons b u =>
      cases hc : τ.children[a]? with
      | none => simp [PlaneTree.fringe?_cons, hc] at ht
      | some s =>
        have hsw : s.IsVertex w := ⟨t, by simpa [PlaneTree.fringe?_cons, hc] using ht⟩
        by_cases hb : b = a
        · subst b
          have hpu : ¬ w <+: u := by
            intro h
            exact hp (by simpa [List.cons_prefix_cons] using h)
          simpa [childCount, PlaneTree.cut, PlaneTree.graft, PlaneTree.fringe?_cons, hc] using
            ih (τ := s) (p := u) hsw hpu
        · simp [childCount, PlaneTree.cut, PlaneTree.graft, PlaneTree.fringe?_cons,
            List.getElem?_modify_ne _ _ (Ne.symm hb)]

private theorem not_prefix_of_cut_child {τ : PlaneTree} {w p : List ℕ}
    (hw : τ.IsVertex w) {i : ℕ} (hc : (τ.cut w).IsVertex (p ++ [i])) : ¬ w <+: p := by
  intro hwp
  have hwc : w <+: p ++ [i] := hwp.trans (List.prefix_append _ _)
  rcases (isVertex_cut_iff hw).mp hc with he | ⟨hv, hn⟩
  · have hl := hwp.length_le
    rw [← he] at hl
    simp only [List.length_append, List.length_singleton] at hl
    omega
  · exact hn hwc

private def cutLoopPoint (τ : PlaneTree) (w : τ.Vertex)
    (x : LoopPrimePoint (τ.cut w.1)) : LoopPrimePoint τ :=
  ⟨x.val.1, by
    rcases (isVertex_cut_iff w.2).mp x.val.2 with h | h
    · rw [h]
      exact w.2
    · exact h.1⟩

private theorem cutLoopPoint_rel (τ : PlaneTree) (w : τ.Vertex)
    (x y : LoopPrimePoint (τ.cut w.1))
    (h : (∃ p i, x.val.1 = p ++ [i] ∧ y.val.1 = p ++ [i + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount (τ.cut w.1) x.val.1 ∧
        y.val.1 = x.val.1 ++ [childCount (τ.cut w.1) x.val.1 - 1])) :
    (∃ p i, (cutLoopPoint τ w x).val.1 = p ++ [i] ∧ y.val.1 = p ++ [i + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1]) := by
  have hcount (p : List ℕ) (i : ℕ) (hc : (τ.cut w.1).IsVertex (p ++ [i])) :
      childCount (τ.cut w.1) p = childCount τ p :=
    childCount_cut_of_not_prefix w.2 (not_prefix_of_cut_child w.2 hc)
  rcases h with ⟨p, i, hx, hy⟩ | hy | ⟨hk, hy⟩
  · exact Or.inl ⟨p, i, hx, hy⟩
  · exact Or.inr (Or.inl hy)
  · have hx := hcount x.val.1 _ (hy ▸ y.val.2)
    rw [hx] at hk
    exact Or.inr (Or.inr ⟨hk, by rwa [← hx]⟩)

private def cutLoopHom (τ : PlaneTree) (w : τ.Vertex) :
    loopPrimeGraph (τ.cut w.1) →g loopPrimeGraph τ where
  toFun := cutLoopPoint τ w
  map_rel' := by
    intro x y h
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h ⊢
    have hn : cutLoopPoint τ w x ≠ cutLoopPoint τ w y := by
      intro he
      exact h.1 (LoopPrimePoint.ext (Subtype.ext (congrArg (fun z : LoopPrimePoint τ =>
        z.val.1) he)))
    obtain ⟨hne, hrel | hrel⟩ := h
    · exact ⟨hn, Or.inl (cutLoopPoint_rel τ w x y hrel)⟩
    · exact ⟨hn, Or.inr (cutLoopPoint_rel τ w y x hrel)⟩

private theorem dist_fringeLoopPoint_le {τ s : PlaneTree} {a : List ℕ}
    (hs : τ.fringe? a = some s) (x y : LoopPrimePoint s) :
    dist (fringeLoopPoint hs x) (fringeLoopPoint hs y) ≤ (s.size - 1 : ℕ) := by
  rw [dist_loopPrime_eq]
  obtain ⟨p, hp⟩ := (loopPrimeGraph_connected s).exists_walk_length_eq_dist x y
  have hb := graphDist_le_card_sub_one (loopPrimeGraph_connected s) x y
  rw [card_loopPrimePoint] at hb
  have hd : (loopPrimeGraph τ).dist (fringeLoopPoint hs x) (fringeLoopPoint hs y) ≤ s.size - 1 := by
    calc
      _ ≤ (p.map (fringeLoopHom hs)).length := SimpleGraph.dist_le _
      _ = p.length := SimpleGraph.Walk.length_map _ _
      _ = (loopPrimeGraph s).dist x y := hp
      _ ≤ s.size - 1 := hb
  exact_mod_cast hd

private theorem dist_cutLoopPoint_le (τ : PlaneTree) (w : τ.Vertex)
    (x y : LoopPrimePoint (τ.cut w.1)) :
    dist (cutLoopPoint τ w x) (cutLoopPoint τ w y) ≤ ((τ.cut w.1).size - 1 : ℕ) := by
  rw [dist_loopPrime_eq]
  obtain ⟨p, hp⟩ := (loopPrimeGraph_connected _).exists_walk_length_eq_dist x y
  have hb := graphDist_le_card_sub_one (loopPrimeGraph_connected _) x y
  rw [card_loopPrimePoint] at hb
  have hd : (loopPrimeGraph τ).dist (cutLoopPoint τ w x) (cutLoopPoint τ w y) ≤
      (τ.cut w.1).size - 1 := by
    calc
      _ ≤ (p.map (cutLoopHom τ w)).length := SimpleGraph.dist_le _
      _ = p.length := SimpleGraph.Walk.length_map _ _
      _ = (loopPrimeGraph _).dist x y := hp
      _ ≤ (τ.cut w.1).size - 1 := hb
  exact_mod_cast hd

/-- Every point of `Loop′(τ)` is within `A(τ, w)` of its attachment to the face of `w`. A point
in the fringe of `w ++ [i]` reaches that child inside the `Loop′` copy of the fringe; any other
point reaches `w` inside `Loop′(τ.cut w.1)`, a subgraph of `Loop′(τ)`; a shortest path in a
connected graph on `N` vertices has length less than `N`. -/
theorem dist_cycleAttachment_le (τ : PlaneTree) (w : τ.Vertex) (x : LoopPrimePoint τ) :
    dist x (cycleAttachment τ w x) ≤ (largestDetachedSize τ w : ℝ) := by
  classical
  by_cases hpre : w.1 <+: x.val.1
  · obtain ⟨u, hu⟩ := hpre
    cases u with
    | nil =>
      have hx : x = ⟨w⟩ := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        simpa using hu.symm
      rw [hx, cycleAttachment_mk_self, dist_self]
      exact_mod_cast Nat.zero_le (largestDetachedSize τ w)
    | cons a u =>
      have hc : τ.IsVertex (w.1 ++ [a]) := by
        have h := x.val.2
        rw [← hu] at h
        have h' : τ.IsVertex ((w.1 ++ [a]) ++ u) := by
          simpa only [List.append_assoc, List.singleton_append] using h
        exact h'.prefix
      have ha : a < childCount τ w.1 := by
        obtain ⟨t, ht⟩ := w.2
        have ha := (PlaneTree.isVertex_append_singleton_iff ht a).mp hc
        simpa [childCount, ht] using ha
      obtain ⟨t, ht⟩ := hc
      have hxu : t.IsVertex u := by
        have h : τ.IsVertex ((w.1 ++ [a]) ++ u) := by
          rw [List.append_assoc, List.singleton_append, hu]
          exact x.val.2
        obtain ⟨r, hr, hru⟩ := (PlaneTree.isVertex_append_iff τ (w.1 ++ [a]) u).mp h
        have hrt : r = t := Option.some.inj (hr.symm.trans ht)
        rwa [← hrt]
      let q : LoopPrimePoint t := ⟨⟨u, hxu⟩⟩
      let z : LoopPrimePoint t := ⟨⟨[], t.isVertex_nil⟩⟩
      have hqx : fringeLoopPoint ht q = x := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        simpa only [fringeLoopPoint, q, List.append_assoc, List.singleton_append] using hu
      have hqz : fringeLoopPoint ht z = cycleAttachment τ w x := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        simp [fringeLoopPoint, z, cycleAttachment, ← hu, cycleVertex, cyclePosition_append_cons]
      calc
        dist x (cycleAttachment τ w x) = dist (fringeLoopPoint ht q) (fringeLoopPoint ht z) := by
          rw [hqx, hqz]
        _ ≤ (t.size - 1 : ℕ) := dist_fringeLoopPoint_le ht q z
        _ ≤ (largestDetachedSize τ w : ℝ) := by
          have hb := childComponentSize_le_largestDetachedSize τ w ha
          rw [childComponentSize_of_fringe w ht] at hb
          exact_mod_cast (show t.size - 1 ≤ largestDetachedSize τ w by omega)
  · have hp : cyclePosition w.1 x.val.1 = 0 := by simp [cyclePosition, hpre]
    have hxc : (τ.cut w.1).IsVertex x.val.1 :=
      (isVertex_cut_iff w.2).mpr (Or.inr ⟨x.val.2, hpre⟩)
    let q : LoopPrimePoint (τ.cut w.1) := ⟨⟨x.val.1, hxc⟩⟩
    let z : LoopPrimePoint (τ.cut w.1) := ⟨⟨w.1, (PlaneTree.isLeaf_cut w.2).isVertex⟩⟩
    have hqx : cutLoopPoint τ w q = x := rfl
    have hqz : cutLoopPoint τ w z = cycleAttachment τ w x := by
      apply LoopPrimePoint.ext
      apply Subtype.ext
      simp [cutLoopPoint, z, cycleAttachment, hp]
    calc
      dist x (cycleAttachment τ w x) = dist (cutLoopPoint τ w q) (cutLoopPoint τ w z) := by
        rw [hqx, hqz]
      _ ≤ ((τ.cut w.1).size - 1 : ℕ) := dist_cutLoopPoint_le τ w q z
      _ ≤ (largestDetachedSize τ w : ℝ) := by
        have hb := outsideComponentSize_le_largestDetachedSize τ w
        exact_mod_cast hb

/-- On integer positions, the circle of circumference `m` carries the cycle distance; this is
`loopCircleDist_eq_addCircle_dist` on `[0, m]`. Vacuous for `m = 0`; no positivity hypothesis is
needed. -/
theorem dist_addCircle_natCast_eq_cycleDist {m : ℕ} (a b : Fin m) :
    dist (((a : ℕ) : ℝ) : AddCircle (m : ℝ)) (((b : ℕ) : ℝ) : AddCircle (m : ℝ)) =
      (cycleDist m a b : ℝ) := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have ha : ((a : ℝ) ∈ Set.Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      constructor <;> [exact Nat.cast_nonneg _; exact_mod_cast (Nat.le_of_lt a.isLt)]
    have hb : ((b : ℝ) ∈ Set.Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      constructor <;> [exact Nat.cast_nonneg _; exact_mod_cast (Nat.le_of_lt b.isLt)]
    rw [← loopCircleDist_eq_addCircle_dist (m + 1 : ℕ) hm a b ha hb]
    have hd : |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| = (Nat.dist a b : ℝ) := by
      by_cases h : a ≤ b
      · have hab : ((a : ℕ) : ℝ) ≤ (b : ℕ) := by exact_mod_cast h
        simp only [Nat.dist, Nat.sub_eq_zero_iff_le.mpr h, Nat.zero_add]
        rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, Nat.cast_sub h]
      · have h' : b ≤ a := Nat.le_of_not_ge h
        have hba : ((b : ℕ) : ℝ) ≤ (a : ℕ) := by exact_mod_cast h'
        simp only [Nat.dist, Nat.sub_eq_zero_iff_le.mpr h', Nat.add_zero]
        rw [abs_of_nonneg (sub_nonneg.mpr hba), Nat.cast_sub h']
    simp only [loopCircleDist, cycleDist, hd]
    have hle : Nat.dist a b ≤ m + 1 := by simp only [Nat.dist]; omega
    rw [← Nat.cast_sub hle, Nat.cast_min]

/-- Circle mesh: every point of the circle of positive integer circumference `m` is within `1 / 2`
of an integer grid point `j : Fin m`. -/
theorem exists_cycle_grid_dist_le {m : ℕ} (hm : 0 < m) (x : AddCircle (m : ℝ)) :
    ∃ j : Fin m, dist x (((j : ℕ) : ℝ) : AddCircle (m : ℝ)) ≤ 1 / 2 := by
  let _ : Fact (0 < (m : ℝ)) := ⟨by exact_mod_cast hm⟩
  let r : ℝ := (AddCircle.equivIco (m : ℝ) 0 x : ℝ)
  have hr : r ∈ Set.Ico 0 (m : ℝ) := by
    simpa only [zero_add] using (AddCircle.equivIco (m : ℝ) 0 x).2
  have hx : (r : AddCircle (m : ℝ)) = x := AddCircle.coe_equivIco
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let n := ⌊r⌋₊
  have hnr : (n : ℝ) ≤ r := Nat.floor_le hr.1
  have hnr1 : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
  have hnm : n < m := by exact_mod_cast hnr.trans_lt hr.2
  rw [← hx]
  by_cases hd : r - n ≤ 1 / 2
  · refine ⟨⟨n, hnm⟩, ?_⟩
    rw [← loopCircleDist_eq_addCircle_dist (m : ℝ) (by exact_mod_cast hm) r n
      ⟨hr.1, hr.2.le⟩ ⟨Nat.cast_nonneg _, by exact_mod_cast hnm.le⟩]
    have hn0 : (0 : ℝ) ≤ r - n := sub_nonneg.mpr hnr
    rw [loopCircleDist, abs_of_nonneg hn0, min_eq_left (by linarith)]
    exact hd
  · have hds : (1 : ℝ) / 2 < r - n := lt_of_not_ge hd
    by_cases he : n + 1 = m
    · refine ⟨⟨0, hm⟩, ?_⟩
      change dist (r : AddCircle (m : ℝ)) (((0 : ℕ) : ℝ) : AddCircle (m : ℝ)) ≤ 1 / 2
      norm_num only [Nat.cast_zero]
      have he' : (n : ℝ) + 1 = (m : ℝ) := by exact_mod_cast he
      rw [← loopCircleDist_eq_addCircle_dist (m : ℝ) (by exact_mod_cast hm) r 0
        ⟨hr.1, hr.2.le⟩ ⟨le_rfl, by exact_mod_cast hm.le⟩]
      rw [loopCircleDist, sub_zero, abs_of_nonneg hr.1, min_eq_right (by linarith)]
      linarith
    · have hlt : n + 1 < m := lt_of_le_of_ne (Nat.succ_le_of_lt hnm) he
      refine ⟨⟨n + 1, hlt⟩, ?_⟩
      change dist (r : AddCircle (m : ℝ)) (((n + 1 : ℕ) : ℝ) : AddCircle (m : ℝ)) ≤ 1 / 2
      push_cast
      rw [← loopCircleDist_eq_addCircle_dist (m : ℝ) (by exact_mod_cast hm) r (n + 1)
        ⟨hr.1, hr.2.le⟩ ⟨by positivity, by exact_mod_cast hlt.le⟩]
      have hn0 : r - ((n : ℝ) + 1) ≤ 0 := sub_nonpos.mpr hnr1.le
      rw [loopCircleDist, abs_of_nonpos hn0, min_eq_left (by linarith)]
      linarith

private theorem dist_equivAddCircle_unit {L : ℝ} (hL : 0 < L) (x y : AddCircle L) :
    dist (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero x)
      (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero y) = L⁻¹ * dist x y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  let e := AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero
  change dist (e (x : AddCircle L)) (e (y : AddCircle L)) =
    L⁻¹ * dist (x : AddCircle L) (y : AddCircle L)
  rw [dist_eq_norm (e (x : AddCircle L)) (e (y : AddCircle L)),
    dist_eq_norm (x : AddCircle L) (y : AddCircle L), ← map_sub, ← AddCircle.coe_sub]
  dsimp only [e]
  rw [AddCircle.equivAddCircle_apply_mk]
  change ‖(((x - y) * (L⁻¹ * 1) : ℝ) : AddCircle (1 : ℝ))‖ =
    L⁻¹ * ‖((x - y : ℝ) : AddCircle L)‖
  have h := AddCircle.norm_coe_mul L (x - y) L⁻¹
  rw [inv_mul_cancel₀ hL.ne', abs_of_pos (inv_pos.mpr hL)] at h
  calc
    _ = ‖((L⁻¹ * (x - y) : ℝ) : AddCircle (1 : ℝ))‖ := by ring_nf
    _ = _ := h

private theorem isometry_scaledAddCircle_unit (c : Set.Ioi (0 : ℝ)) {L : ℝ} (hL : 0 < L) :
    Isometry fun x : ScaledMetric c (AddCircle L) =>
      ScaledMetric.toScaled (⟨(c : ℝ) * L, mul_pos c.2 hL⟩ : Set.Ioi (0 : ℝ))
        (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero (ScaledMetric.ofScaled c x)) := by
  apply Isometry.of_dist_eq
  intro x y
  let e := AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero
  change (c : ℝ) * L * dist (e (ScaledMetric.ofScaled c x)) (e (ScaledMetric.ofScaled c y)) =
    (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y)
  rw [dist_equivAddCircle_unit hL]
  calc
    (c : ℝ) * L * (L⁻¹ * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y)) =
        c * (L * L⁻¹) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hL.ne']; ring

/-- The isometry from the circle of circumference `L` with scale `c` onto the unit circle with
scale `c * L`, induced by `AddCircle.equivAddCircle`. -/
@[no_expose] noncomputable def scaledAddCircleUnitEquiv (c : Set.Ioi (0 : ℝ)) {L : ℝ} (hL : 0 < L) :
    ScaledMetric c (AddCircle L) ≃ᵢ
      ScaledMetric (⟨(c : ℝ) * L, mul_pos c.2 hL⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ)) where
  toEquiv := ((ScaledMetric.equiv c (AddCircle L)).symm.trans
    (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero).toEquiv).trans
      (ScaledMetric.equiv _ (AddCircle (1 : ℝ)))
  isometry_toFun := isometry_scaledAddCircle_unit c hL

/-- The unit-circle isometry on representatives divides by the circumference. -/
@[simp] theorem scaledAddCircleUnitEquiv_apply_coe (c : Set.Ioi (0 : ℝ)) {L : ℝ} (hL : 0 < L)
    (x : ℝ) :
    scaledAddCircleUnitEquiv c hL (ScaledMetric.toScaled c (x : AddCircle L)) =
      ScaledMetric.toScaled _ ((x * L⁻¹ : ℝ) : AddCircle (1 : ℝ)) := by
  change ScaledMetric.toScaled _ ((x * (L⁻¹ * 1) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [mul_one]

/-! ### Gromov–Hausdorff comparison with the dominant cycle -/

/-- Main estimate. After scaling distances by `c`, `Loop′(τ)` is within `c * (A(τ, w) + 1 / 2)` of
the circle whose circumference is the face length `childCount τ w.1 + 1` (also scaled by `c`).
Proof: `ghDist_le_of_base_approx` with zero base distortion, height `c * A`, mesh `c / 2`. The
`Fact` premise always holds (`⟨Nat.cast_pos.2 (Nat.succ_pos _)⟩`); it is Mathlib's compactness
premise for `AddCircle`, required to state `ghDist`. The circumference is the cast of a natural
number: do not `push_cast` it, since the `Fact` instance would no longer match; use
`ghDist_scaled_loopPrime_unitCircle_le` for cast-friendly use. -/
theorem ghDist_scaled_loopPrime_addCircle_le (τ : PlaneTree) (w : τ.Vertex)
    (c : Set.Ioi (0 : ℝ)) [Fact (0 < ((childCount τ w.1 + 1 : ℕ) : ℝ))] :
    GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint τ))
        (ScaledMetric c (AddCircle ((childCount τ w.1 + 1 : ℕ) : ℝ))) ≤
      (c : ℝ) * ((largestDetachedSize τ w : ℝ) + 1 / 2) := by
  classical
  let e : Fin (childCount τ w.1 + 1) → ScaledMetric c (LoopPrimePoint τ) :=
    fun r => ScaledMetric.toScaled c (vertexCyclePoint τ w r)
  let B := Set.range e
  let pos : B → Fin (childCount τ w.1 + 1) := fun z => Classical.choose z.2
  have hpos (z : B) : e (pos z) = z.1 := Classical.choose_spec z.2
  let DX : BaseDecoration B (ScaledMetric c (LoopPrimePoint τ)) := {
    base := Subtype.val
    base_isometry := isometry_subtype_coe
    foot := fun x => ⟨ScaledMetric.toScaled c (cycleAttachment τ w (ScaledMetric.ofScaled c x)),
      ⟨⟨cyclePosition w.1 (ScaledMetric.ofScaled c x).val.1,
        cyclePosition_lt_childCount_add_one w.1 (ScaledMetric.ofScaled c x).val.2⟩, rfl⟩⟩
    foot_base := by
      rintro ⟨z, hz⟩
      obtain ⟨r, rfl⟩ := hz
      apply Subtype.ext
      exact cycleAttachment_vertexCyclePoint τ w r }
  have hDX : DX.WithinHeight ((c : ℝ) * (largestDetachedSize τ w : ℝ)) := by
    intro x
    change dist x (ScaledMetric.toScaled c (cycleAttachment τ w (ScaledMetric.ofScaled c x))) ≤ _
    rw [← ScaledMetric.toScaled_ofScaled c x, ScaledMetric.dist_toScaled]
    exact mul_le_mul_of_nonneg_left (dist_cycleAttachment_le τ w (ScaledMetric.ofScaled c x)) c.2.le
  let f : B → ScaledMetric c (AddCircle ((childCount τ w.1 + 1 : ℕ) : ℝ)) :=
    fun z => ScaledMetric.toScaled c (((pos z : ℕ) : ℝ) : AddCircle _)
  have hdis : ∀ z z' : B, |dist z.1 z'.1 - dist (f z) (f z')| ≤ 2 * (0 : ℝ) := by
    intro z z'
    rw [← hpos z, ← hpos z']
    simp [e, f, dist_vertexCyclePoint, dist_addCircle_natCast_eq_cycleDist]
  have hdense : ∀ y, ∃ z, dist y (f z) ≤ (c : ℝ) / 2 := by
    intro y
    obtain ⟨j, hj⟩ := exists_cycle_grid_dist_le (Nat.succ_pos _) (ScaledMetric.ofScaled c y)
    let z : B := ⟨e j, ⟨j, rfl⟩⟩
    have hp : pos z = j :=
      vertexCyclePoint_injective τ w (congrArg (ScaledMetric.ofScaled c) (hpos z))
    refine ⟨z, ?_⟩
    change dist y (ScaledMetric.toScaled c (((pos z : ℕ) : ℝ) : AddCircle _)) ≤ (c : ℝ) / 2
    rw [hp, ← ScaledMetric.toScaled_ofScaled c y, ScaledMetric.dist_toScaled]
    calc
      (c : ℝ) * dist (ScaledMetric.ofScaled c y) (((j : ℕ) : ℝ) : AddCircle _) ≤ c * (1 / 2) :=
        mul_le_mul_of_nonneg_left hj c.2.le
      _ = (c : ℝ) / 2 := by ring
  have h := BGW.MetricMeasure.ghDist_le_of_base_approx DX
    (BaseDecoration.id (ScaledMetric c (AddCircle ((childCount τ w.1 + 1 : ℕ) : ℝ)))) hDX
    (BaseDecoration.id_withinHeight_zero _) f hdis hdense
  convert h using 1; ring

private theorem ghDist_congr_right {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompactSpace X] [Nonempty X] [CompactSpace Y] [Nonempty Y] [CompactSpace Z] [Nonempty Z]
    (e : Y ≃ᵢ Z) : GromovHausdorff.ghDist X Y = GromovHausdorff.ghDist X Z := by
  unfold GromovHausdorff.ghDist
  rw [GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩]

/-- The same comparison for the edge looptree `Loop(τ)`, at the extra cost `c` of
`ghDist_loopPrime_loop_le`; the circumference is still the `Loop′` face length
`childCount τ w.1 + 1`, including at the root. The `Fact` premise is as in
`ghDist_scaled_loopPrime_addCircle_le`. Do not `push_cast` the circumference; use
`ghDist_scaled_loop_unitCircle_le` for cast-friendly use. -/
theorem ghDist_scaled_loop_addCircle_le (τ : PlaneTree) (w : τ.Vertex) (c : Set.Ioi (0 : ℝ))
    [Fact (0 < ((childCount τ w.1 + 1 : ℕ) : ℝ))] :
    GromovHausdorff.ghDist (ScaledMetric c (LoopPoint τ))
        (ScaledMetric c (AddCircle ((childCount τ w.1 + 1 : ℕ) : ℝ))) ≤
      (c : ℝ) * ((largestDetachedSize τ w : ℝ) + 3 / 2) := by
  have h := ghDist_scaled_loopPrime_addCircle_le τ w c
  have hc : GromovHausdorff.ghDist (ScaledMetric c (LoopPoint τ))
      (ScaledMetric c (LoopPrimePoint τ)) ≤ (c : ℝ) := by
    change dist (GromovHausdorff.toGHSpace (ScaledMetric c (LoopPoint τ)))
      (GromovHausdorff.toGHSpace (ScaledMetric c (LoopPrimePoint τ))) ≤ (c : ℝ)
    rw [dist_comm]
    exact ghDist_loopPrime_loop_le τ c
  calc
    _ ≤ GromovHausdorff.ghDist (ScaledMetric c (LoopPoint τ))
        (ScaledMetric c (LoopPrimePoint τ)) +
        GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint τ))
          (ScaledMetric c (AddCircle ((childCount τ w.1 + 1 : ℕ) : ℝ))) := dist_triangle _ _ _
    _ ≤ (c : ℝ) + c * ((largestDetachedSize τ w : ℝ) + 1 / 2) := add_le_add hc h
    _ = _ := by ring

/-- The bound of [KortchemskiRichier2020], on its looptree `Loop(τ)`, which is
`Loop′(τ)` here:
`c * Loop′(τ)` is within `c * (A(τ, w) + 1 / 2)` of the unit circle `AddCircle 1` scaled by
`c * (childCount τ w.1 + 1)`. By `scaledAddCircleUnitEquiv` this is the circle of circumference
`childCount τ w.1 + 1` scaled by `c`. The bound keeps the scale `c`. No `Fact` premise is needed.
For `w` of maximal degree this is the deterministic step of the proof of Theorem 1.1 of
[KortchemskiRichier2020]. -/
theorem ghDist_scaled_loopPrime_unitCircle_le (τ : PlaneTree) (w : τ.Vertex)
    (c : Set.Ioi (0 : ℝ)) :
    GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint τ))
        (ScaledMetric (⟨(c : ℝ) * ((childCount τ w.1 : ℝ) + 1),
          mul_pos c.2 (Nat.cast_add_one_pos _)⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ))) ≤
      (c : ℝ) * ((largestDetachedSize τ w : ℝ) + 1 / 2) := by
  let _ : Fact (0 < ((childCount τ w.1 + 1 : ℕ) : ℝ)) := ⟨by positivity⟩
  have hL : 0 < ((childCount τ w.1 + 1 : ℕ) : ℝ) := by positivity
  have h := ghDist_scaled_loopPrime_addCircle_le τ w c
  rw [ghDist_congr_right (scaledAddCircleUnitEquiv c hL)] at h
  have hse : (⟨(c : ℝ) * ((childCount τ w.1 + 1 : ℕ) : ℝ), mul_pos c.2 hL⟩ :
      Set.Ioi (0 : ℝ)) = (⟨(c : ℝ) * ((childCount τ w.1 : ℝ) + 1),
        mul_pos c.2 (Nat.cast_add_one_pos _)⟩ : Set.Ioi (0 : ℝ)) := by
    apply Subtype.ext
    norm_cast
  rw [hse] at h
  exact h

/-- Edge-looptree corollary. For scales `c` and `s` with `s = c * (childCount τ w.1 + 1)`
(hypothesis `hs`; `s` is determined by `c` and `w`, and nothing is asserted otherwise),
`c * Loop(τ)` is within `c * (A(τ, w) + 3 / 2)` of the unit circle `AddCircle 1` scaled by `s`. By
`scaledAddCircleUnitEquiv` this is the circle of circumference `childCount τ w.1 + 1` scaled by
`c`. The bound keeps the scale `c`, not `s`. No `Fact` premise is needed. -/
theorem ghDist_scaled_loop_unitCircle_le (τ : PlaneTree) (w : τ.Vertex) (c s : Set.Ioi (0 : ℝ))
    (hs : (s : ℝ) = c * ((childCount τ w.1 : ℝ) + 1)) :
    GromovHausdorff.ghDist (ScaledMetric c (LoopPoint τ)) (ScaledMetric s (AddCircle (1 : ℝ))) ≤
      (c : ℝ) * ((largestDetachedSize τ w : ℝ) + 3 / 2) := by
  let _ : Fact (0 < ((childCount τ w.1 + 1 : ℕ) : ℝ)) := ⟨by positivity⟩
  have hL : 0 < ((childCount τ w.1 + 1 : ℕ) : ℝ) := by positivity
  have h := ghDist_scaled_loop_addCircle_le τ w c
  rw [ghDist_congr_right (scaledAddCircleUnitEquiv c hL)] at h
  have hse : s = (⟨(c : ℝ) * ((childCount τ w.1 + 1 : ℕ) : ℝ),
      mul_pos c.2 hL⟩ : Set.Ioi (0 : ℝ)) := by
    apply Subtype.ext
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  rw [hse]
  simpa only [Nat.cast_add, Nat.cast_one] using h

end BGW.Looptrees
