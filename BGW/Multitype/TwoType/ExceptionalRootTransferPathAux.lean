/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCountAux
public import BGW.Tree.ContourVertices
public import BGW.Tree.Height
public import BGW.Skorokhod.VervaatStep

/-!
# Residual coding paths and black right corners

The black coordinate is coded in depth-first order by grandchildren minus one. White-child
prefix clocks use the same order. Right-corner counts use proper black ancestors strictly after
the first contour visit, including the terminal root corner.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- DFS addresses of black vertices in a black-rooted plane tree. -/
def evenDepthAddresses (t : BGW.PlaneTree) : List (List ℕ) :=
  t.vertices.filter fun u => u.length % 2 = 0

private theorem length_filter_blocks (ts : List BGW.PlaneTree) (r : ℕ) (hr : r < 2)
    (f : ℕ → ℕ) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).length =
    (ts.map fun t => ((t.vertices.filter
      fun u => u.length % 2 = (r + 1) % 2)).length).sum := by
  induction ts generalizing r f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append,
        List.length_append, List.map_cons, List.sum_cons]
      rw [ih r hr fun i => f (i + 1)]
      congr 1
      simp only [List.filter_map, Function.comp_def, List.length_map, List.length_cons]
      apply congrArg List.length
      apply List.filter_congr
      intro u hu
      simp only [decide_eq_decide]
      omega

private theorem length_filter_vertices (t : BGW.PlaneTree) :
    (t.vertices.filter fun u => u.length % 2 = 0).length = (parityDegrees t).1.length ∧
      (t.vertices.filter fun u => u.length % 2 = 1).length = (parityDegrees t).2.length := by
  induction t with
  | node ts ih =>
      constructor
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_true, ite_true, List.length_cons, parityDegrees_node,
          List.length_flatten]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0).length =
            (ts.map fun t => ((t.vertices.filter
              fun u => u.length % 2 = (0 + 1) % 2)).length).sum := by
          simpa only [id_eq] using length_filter_blocks ts 0 (by decide) id
        rw [hb]
        simp only [Nat.zero_add, Nat.one_mod, List.map_map, Function.comp_def]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).2
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_eq_true_eq, parityDegrees_node, List.length_flatten]
        rw [ite_eq_right (by decide)]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 1).length =
            (ts.map fun t => ((t.vertices.filter
              fun u => u.length % 2 = (1 + 1) % 2)).length).sum := by
          simpa only [id_eq] using length_filter_blocks ts 1 (by decide) id
        rw [hb]
        norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
        apply congrArg List.sum
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).1

/-- The black DFS address list of an even-rooted `(N,A)` cell has length `N`. -/
theorem length_evenDepthAddresses {N A : ℕ} (t : CountCell .even N A) :
    (evenDepthAddresses t.1.tree).length = N := by
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  calc
    (evenDepthAddresses t.1.tree).length = count ⟨t.1.tree, .even⟩ .even :=
      (length_filter_vertices t.1.tree).1
    _ = N := by rw [htroot]; exact t.2.2.1

/-- Number of grandchildren of the vertex at `u`: the sum, over its children, of their child
counts. These are black grandchildren at even depth. Invalid addresses have value zero. -/
def grandchildDegreeAt (t : BGW.PlaneTree) (u : List ℕ) : ℕ :=
  match t.fringe? u with
  | some s => (s.children.map fun v => v.children.length).sum
  | none => 0

/-- Actual black residual increments `B_i - 1` in black DFS order. -/
def blackIncrements (t : BGW.PlaneTree) : List ℤ :=
  (evenDepthAddresses t).map fun u => (grandchildDegreeAt t u : ℤ) - 1

/-- The finite black residual coding path with spatial denominator `B`. Division by zero
gives the zero path. -/
noncomputable def blackResidualPath (t : BGW.PlaneTree) (B : ℝ) : BGW.Skorokhod.D 1 ℝ :=
  BGW.Skorokhod.stepPath (blackIncrements t) B

/-- Number of children of the vertex at `u`, with zero at an invalid address. -/
@[no_expose]
def childDegreeAt (t : BGW.PlaneTree) (u : List ℕ) : ℕ :=
  match t.fringe? u with
  | some s => s.children.length
  | none => 0

/-- The actual white-child prefix clock `H̄`, normalized by `A`. It is a step path indexed by
black DFS order; division by zero follows the underlying step-path convention. -/
noncomputable def whiteChildPrefixClock (t : BGW.PlaneTree) (A : ℕ) :
    BGW.Skorokhod.D 1 ℝ :=
  BGW.Skorokhod.stepPath
    ((evenDepthAddresses t).map fun u => (childDegreeAt t u : ℤ)) A

/-- Uniform discrepancy between the white-child prefix clock and linear time. -/
noncomputable def whiteChildPrefixClockError (t : BGW.PlaneTree) (A : ℕ) : ℝ :=
  ⨆ s, |whiteChildPrefixClock t A s - (s : ℝ)|

/-- A dummy black leaf used only for the absent-dominant-graft path and clock conventions. -/
@[no_expose]
def blackLeaf : BGW.PlaneTree := BGW.PlaneTree.leaf

/-- The selected graft, or the dummy black leaf if the graft forest is empty. The absent-selection
counts remain `(0,0)` in `dominantGraftCounts`, although this dummy leaf has counts `(1,0)`. -/
@[no_expose]
noncomputable def dominantGraftTreeOrLeaf (d : RootGraftData) : TwoTypeTree :=
  (dominantGraftTree d).getD ⟨blackLeaf, .even⟩

/-- The selected residual path, using the documented empty-forest fallback. -/
noncomputable def dominantBlackResidualPath (d : RootGraftData) (B : ℝ) :
    BGW.Skorokhod.D 1 ℝ :=
  blackResidualPath (dominantGraftTreeOrLeaf d).tree B

/-- The selected clock error, using the empty-forest fallback. -/
noncomputable def dominantWhiteChildPrefixClockError (d : RootGraftData) (A : ℕ) : ℝ :=
  whiteChildPrefixClockError (dominantGraftTreeOrLeaf d).tree A

/-- Number of black corners branching to the right of the proper branch from the root to `v`.
The filtered visits occur strictly after the first contour visit to `v`, include the terminal root
corner, and are adjacent to proper black ancestors. The count is zero at an invalid address. -/
def blackCornersRightOf (t : BGW.PlaneTree) (v : List ℕ) : ℕ :=
  let visits := t.vertexContour
  ((List.range visits.length).filter fun r =>
    let u := visits.getD r []
    visits.idxOf v < r ∧ u.length % 2 = 0 ∧ u.length < v.length ∧ u <+: v).length

/-- Black right-corner count at a black DFS index. -/
def blackCornerAt (t : BGW.PlaneTree) (i : Fin (evenDepthAddresses t).length) : ℕ :=
  blackCornersRightOf t ((evenDepthAddresses t).get i)

/-- Black right-corner counts on the public index type `Fin N`. -/
def countCellBlackCorner {N A : ℕ} (t : CountCell .even N A) (i : Fin N) : ℕ :=
  blackCornerAt t.1.tree (Fin.cast (length_evenDepthAddresses t).symm i)

/-- Maximum over `0 ≤ i < N` of the defined black right-corner counts; zero when `N = 0`. -/
def countCellBlackRightCornerMax {N A : ℕ} (t : CountCell .even N A) : ℕ :=
  Finset.univ.sup (countCellBlackCorner t)

/-- Maximum black right-corner count of a black-rooted plane tree, indexed by its black DFS list. -/
def treeBlackRightCornerMax (t : BGW.PlaneTree) : ℕ :=
  Finset.univ.sup (blackCornerAt t)

/-- Maximum right-corner count on the dominant graft; zero for the empty dummy black leaf. -/
noncomputable def dominantBlackRightCornerMax (d : RootGraftData) : ℕ :=
  treeBlackRightCornerMax (dominantGraftTreeOrLeaf d).tree

end BGW.Multitype.TwoType
