/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.CountConditioning
public import BGW.Multitype.TwoType.TwoCoordinateBridge

/-!
# Ordered root-graft decompositions

Ordered white-child degrees and black grafts encode a black-rooted plane tree. The decomposition
preserves colour counts and alternating weights, and realizable root data have a unique
reconstruction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- The shifted black-root law on a positive-weight `(N,A)` count cell. The root weight is the
one-step degree shift; all other vertices keep their ordinary alternating weights. -/
noncomputable abbrev shiftedRootCountLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) :
    PMF (CountCell .even N A) :=
  rootCountPMF (Function.update w .even (degreeShift (w .even))) w .even N A h

/-- The flattened forest of black grandchildren below a black root. White children and black
children within each white block retain their source order. The plane-tree input fixes the root
colour to black. -/
def rootGrafts (t : BGW.PlaneTree) : List TwoTypeTree :=
  t.children.flatMap fun u => u.children.map fun v => ⟨v, .even⟩

/-- Ordered white-child degrees and flattened black grafts below a black root. -/
@[ext]
structure RootGraftData where
  /-- Ordered numbers of black children in the white blocks immediately below the root. -/
  whiteDegrees : List ℕ
  /-- Ordered black-rooted grafts, flattened through the white blocks. -/
  grafts : List TwoTypeTree

/-- The complete ordered root data of a black-rooted plane tree. -/
def rootGraftData (t : BGW.PlaneTree) : RootGraftData where
  whiteDegrees := t.children.map fun u => u.children.length
  grafts := rootGrafts t

/-- The number `a` of white children of the black root. -/
def RootGraftData.whiteDegree (d : RootGraftData) : ℕ := d.whiteDegrees.length

/-- The number `b` of black-root grafts. -/
def RootGraftData.graftCount (d : RootGraftData) : ℕ := d.grafts.length

/-- Total black count in the graft forest, excluding the original black root. -/
def RootGraftData.blackCount (d : RootGraftData) : ℕ :=
  (d.grafts.map fun t => count t .even).sum

/-- White count below graft roots, excluding the white root children. -/
def RootGraftData.whiteCount (d : RootGraftData) : ℕ :=
  (d.grafts.map fun t => count t .odd).sum

/-- Root data that arises from a black-rooted tree: block degrees account for every graft and all
grafts have black roots. -/
def RootGraftData.Realizable (d : RootGraftData) : Prop :=
  d.whiteDegrees.sum = d.grafts.length ∧ ∀ t ∈ d.grafts, t.rootType = .even

/-- Group a flattened graft list according to a list of white-child degrees. -/
private def reconstructWhiteChildren : List ℕ → List TwoTypeTree → List BGW.PlaneTree
  | [], _ => []
  | n :: ns, gs =>
      .node ((gs.take n).map fun t => t.tree) :: reconstructWhiteChildren ns (gs.drop n)

/-- Reconstruct a black-rooted plane tree from ordered root data. -/
private def reconstructRoot (d : RootGraftData) : BGW.PlaneTree :=
  .node (reconstructWhiteChildren d.whiteDegrees d.grafts)

private theorem reconstructWhiteChildren_rootGraftData (ts : List BGW.PlaneTree) :
    reconstructWhiteChildren (ts.map fun u => u.children.length)
      (ts.flatMap fun u => u.children.map fun v => ⟨v, .even⟩) = ts := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
      cases u with
      | node us =>
          simp [reconstructWhiteChildren, List.map_map, Function.comp_def, ih]

private theorem reconstructWhiteChildren_whiteDegrees (ns : List ℕ) (gs : List TwoTypeTree)
    (h : ns.sum = gs.length) :
    (reconstructWhiteChildren ns gs).map (fun u => u.children.length) = ns := by
  induction ns generalizing gs with
  | nil => rfl
  | cons n ns ih =>
      have hn : n ≤ gs.length := by
        simp only [List.sum_cons] at h
        omega
      have hns : ns.sum = (gs.drop n).length := by
        simp only [List.sum_cons, List.length_drop] at h ⊢
        omega
      simp only [reconstructWhiteChildren, List.map_cons, BGW.PlaneTree.children_node,
        List.length_map, List.length_take]
      rw [ih (gs.drop n) hns, Nat.min_eq_left hn]

private theorem reconstructWhiteChildren_grafts (ns : List ℕ) (gs : List TwoTypeTree)
    (h : ns.sum = gs.length) (hr : ∀ t ∈ gs, t.rootType = .even) :
    (reconstructWhiteChildren ns gs).flatMap
      (fun u => u.children.map fun v => ⟨v, .even⟩) = gs := by
  induction ns generalizing gs with
  | nil =>
      cases gs with
      | nil => rfl
      | cons t gs => simp at h
  | cons n ns ih =>
      have hn : n ≤ gs.length := by
        simp only [List.sum_cons] at h
        omega
      have hns : ns.sum = (gs.drop n).length := by
        simp only [List.sum_cons, List.length_drop] at h ⊢
        omega
      simp only [reconstructWhiteChildren, List.flatMap_cons, BGW.PlaneTree.children_node,
        List.map_map, Function.comp_def]
      have hhead : ((gs.take n).map fun t => ⟨t.tree, .even⟩) = gs.take n := by
        conv_rhs => rw [← List.map_id (gs.take n)]
        apply List.map_congr_left
        intro t ht
        have htgs : t ∈ gs := List.mem_of_mem_take ht
        cases t
        exact TwoTypeTree.ext rfl (hr _ htgs).symm
      rw [hhead, ih (gs.drop n) hns (fun t ht => hr t (List.mem_of_mem_drop ht))]
      exact List.take_append_drop n gs

private theorem rootGraftData_reconstructRoot (d : RootGraftData) (h : d.Realizable) :
    rootGraftData (reconstructRoot d) = d := by
  apply RootGraftData.ext
  · simpa only [rootGraftData, reconstructRoot, BGW.PlaneTree.children_node] using
      reconstructWhiteChildren_whiteDegrees d.whiteDegrees d.grafts h.1
  · simpa only [rootGraftData, reconstructRoot, rootGrafts, BGW.PlaneTree.children_node] using
      reconstructWhiteChildren_grafts d.whiteDegrees d.grafts h.1 h.2

private theorem reconstructRoot_rootGraftData (t : BGW.PlaneTree) :
    reconstructRoot (rootGraftData t) = t := by
  cases t with
  | node ts =>
      simp only [reconstructRoot, rootGraftData, rootGrafts]
      rw [reconstructWhiteChildren_rootGraftData]
      exact BGW.PlaneTree.node_children _

/-- Realizability exactly characterizes the image of `rootGraftData`; the reconstructing tree is
formed by grouping each prescribed number of grafts below one white child. -/
theorem rootGraftData_realizable_iff (d : RootGraftData) :
    d.Realizable ↔ ∃! t : BGW.PlaneTree, rootGraftData t = d := by
  constructor
  · intro h
    refine ⟨reconstructRoot d, rootGraftData_reconstructRoot d h, ?_⟩
    intro t ht
    rw [← ht, reconstructRoot_rootGraftData]
  · rintro ⟨t, ht, -⟩
    rw [← ht]
    constructor
    · change (t.children.map fun u => u.children.length).sum = (rootGrafts t).length
      simp only [rootGrafts, List.length_flatMap, List.length_map]
    · intro u hu
      obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      rfl

private theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β)
    (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem count_even_graftBlock (u : BGW.PlaneTree) :
    ((u.children.map fun v => ⟨v, .even⟩).map fun t => count t .even).sum =
      (parityDegrees u).2.length := by
  cases u with
  | node vs =>
      simp only [BGW.PlaneTree.children_node, count, parityDegrees_node,
        List.length_flatten, List.map_map, Function.comp_def]

private theorem count_odd_graftBlock (u : BGW.PlaneTree) :
    1 + ((u.children.map fun v => ⟨v, .even⟩).map fun t => count t .odd).sum =
      (parityDegrees u).1.length := by
  cases u with
  | node vs =>
      simp only [BGW.PlaneTree.children_node, count, parityDegrees_node,
        List.length_cons, List.length_flatten, List.map_map, Function.comp_def,
        Nat.add_comm]

/-- Black counts decompose into the original root and its graft forest. -/
theorem count_even_rootGraftData (t : BGW.PlaneTree) :
    count ⟨t, .even⟩ .even = 1 + (rootGraftData t).blackCount := by
  change (parityDegrees t).1.length =
    1 + ((t.children.flatMap fun u => u.children.map fun v => ⟨v, .even⟩).map
      fun u => count u .even).sum
  rw [sum_map_flatMap]
  cases t with
  | node ts =>
      simp only [BGW.PlaneTree.children_node, parityDegrees_node, List.length_cons,
        List.length_flatten, List.map_map, Function.comp_def]
      have hm : (ts.map fun x => (parityDegrees x).2.length) =
          ts.map fun a => ((a.children.map fun x => ⟨x, .even⟩).map
            fun x => count x .even).sum := by
        apply List.map_congr_left
        intro u hu
        exact (count_even_graftBlock u).symm
      rw [hm]
      simp only [List.map_map, Function.comp_def, Nat.add_comm]

/-- White counts decompose into the root's white children and white vertices below grafts. -/
theorem count_odd_rootGraftData (t : BGW.PlaneTree) :
    count ⟨t, .even⟩ .odd =
      (rootGraftData t).whiteDegree + (rootGraftData t).whiteCount := by
  change (parityDegrees t).2.length =
    (t.children.map fun u => u.children.length).length +
    ((t.children.flatMap fun u => u.children.map fun v => ⟨v, .even⟩).map
      fun u => count u .odd).sum
  rw [sum_map_flatMap]
  cases t with
  | node ts =>
      simp only [BGW.PlaneTree.children_node, parityDegrees_node,
        List.length_flatten, List.map_map, Function.comp_def]
      have hm : (ts.map fun x => (parityDegrees x).1.length) =
          ts.map fun a => 1 + ((a.children.map fun x => ⟨x, .even⟩).map
            fun x => count x .odd).sum := by
        apply List.map_congr_left
        intro u hu
        exact (count_odd_graftBlock u).symm
      rw [hm, List.sum_map_add]
      simp only [List.map_map, Function.comp_def, List.length_map, List.map_const',
        List.sum_const_nat, Nat.mul_one]

end BGW.Multitype.TwoType
