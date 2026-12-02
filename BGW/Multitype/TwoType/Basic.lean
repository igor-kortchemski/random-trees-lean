/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Finite
public import BGW.Probability.WeightedFinite

/-!
# Alternating two-type plane trees

A two-type plane tree records its root type; the remaining types alternate by depth. Degree-product
weights are computed simultaneously under the two parity conventions, and finite root-type/size
cells carry the normalized laws associated with these weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

/-- The two vertex types of an alternating plane tree. -/
inductive VertexType where
  | even
  | odd
  deriving DecidableEq

/-- A finite plane tree together with its root type; all other vertex types alternate by depth.
No per-vertex color map is exported: colors are parity-determined through `parityWeights`. -/
@[ext] structure TwoTypeTree where
  /-- The underlying plane tree. -/
  tree : BGW.PlaneTree
  /-- The type of the root; the types of the other vertices alternate with the depth. -/
  rootType : VertexType

/-- The total number of vertices of the underlying plane tree in a `TwoTypeTree`, including its
root. Use the qualified name `TwoType.size` when `BGW.PlaneTree` is also open. -/
def size (t : TwoTypeTree) : ℕ := t.tree.size

/-- The finite cell of two-type trees with a prescribed root type and total size. -/
abbrev SizeCell (root : VertexType) (n : ℕ) :=
  {t : TwoTypeTree // t.rootType = root ∧ size t = n}

/-- A root-type/size cell is finite because its underlying plane trees have fixed finite size. -/
noncomputable instance fintypeSizeCell (root : VertexType) (n : ℕ) :
    Fintype (SizeCell root n) := by
  classical
  apply Fintype.ofInjective (fun t : SizeCell root n =>
    (⟨t.1.tree, t.2.2⟩ : {t : BGW.PlaneTree // t.size = n}))
  intro s t h
  rcases s with ⟨⟨s, sr⟩, hs, hsn⟩
  rcases t with ⟨⟨t, tr⟩, ht, htn⟩
  have hst : s = t := congrArg Subtype.val h
  have hroot : sr = tr := hs.trans ht.symm
  cases hst
  cases hroot
  rfl

/-- Simultaneous degree-product weights under even-rooted and odd-rooted parity conventions.
An even root consumes the second components of its child values, and an odd root consumes
the first. -/
def parityWeights (w₀ w₁ : ℕ → ℝ≥0) : BGW.PlaneTree → ℝ≥0 × ℝ≥0 :=
  BGW.PlaneTree.fold fun rs =>
    (w₀ rs.length * (rs.map Prod.snd).prod,
      w₁ rs.length * (rs.map Prod.fst).prod)

/-- The alternating degree-product weight of a two-type tree, with the root selecting the parity. -/
def twoTypeWeight (w : VertexType → ℕ → ℝ≥0) (t : TwoTypeTree) : ℝ≥0 :=
  match t.rootType with
  | .even => (parityWeights (w .even) (w .odd) t.tree).1
  | .odd => (parityWeights (w .even) (w .odd) t.tree).2

/-- The normalized finite law on a root-type/size cell, proportional to `twoTypeWeight`; its proof
argument records exactly the positive-normalizer condition. -/
noncomputable def sizePMF (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (n : ℕ)
    (h : 0 < ∑ t : SizeCell root n, twoTypeWeight w t) :
    PMF (SizeCell root n) :=
  BGW.Probability.weightedFinitePMFNNReal _ h

/-- A point mass under `sizePMF` is its alternating weight divided by the total cell weight. -/
theorem sizePMF_apply (w : VertexType → ℕ → ℝ≥0) (root : VertexType) (n : ℕ)
    (h : 0 < ∑ t : SizeCell root n, twoTypeWeight w t) (t : SizeCell root n) :
    sizePMF w root n h t =
      (twoTypeWeight w t : ℝ≥0∞) /
        (↑(∑ s : SizeCell root n, twoTypeWeight w s) : ℝ≥0∞) := by
  rw [sizePMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply, ENNReal.ofNNReal_finsetSum]

/-- The even-root component of `parityWeights` at a node uses the odd components of its
children. -/
theorem parityWeights_even_node (w₀ w₁ : ℕ → ℝ≥0) (ts : List BGW.PlaneTree) :
    (parityWeights w₀ w₁ (BGW.PlaneTree.node ts)).1 =
      w₀ ts.length * (ts.map fun t => (parityWeights w₀ w₁ t).2).prod := by
  rw [parityWeights, BGW.PlaneTree.fold_node]
  simp [List.map_map, Function.comp_def]

/-- The odd-root component of `parityWeights` at a node uses the even components of its
children. -/
theorem parityWeights_odd_node (w₀ w₁ : ℕ → ℝ≥0) (ts : List BGW.PlaneTree) :
    (parityWeights w₀ w₁ (BGW.PlaneTree.node ts)).2 =
      w₁ ts.length * (ts.map fun t => (parityWeights w₀ w₁ t).1).prod := by
  rw [parityWeights, BGW.PlaneTree.fold_node]
  simp [List.map_map, Function.comp_def]

end BGW.Multitype.TwoType
