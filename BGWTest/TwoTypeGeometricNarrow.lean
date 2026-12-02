/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.GeometricReduction

/-!
# Narrow checks for the geometric JS reduction

Concrete trees test the root and degree shifts, the finite and global transports, normalized and
zero-weight laws, empty and singleton size cells, and inverse evaluation on a two-leaf tree.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

private def twoOddLeaves : BGW.PlaneTree :=
  BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]

private def evenPath : BGW.PlaneTree :=
  BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]]

private def outputPath : BGW.PlaneTree :=
  BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]]

private def outputTwoLeaves : BGW.PlaneTree :=
  BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]

private def cellTwoOddLeaves : SizeCell .even 3 :=
  ⟨⟨twoOddLeaves, .even⟩, rfl, by
    simp [size, twoOddLeaves, BGW.PlaneTree.leaf, BGW.PlaneTree.size_node]⟩

private def cellEvenPath : SizeCell .even 3 :=
  ⟨⟨evenPath, .even⟩, rfl, by
    simp [size, evenPath, BGW.PlaneTree.leaf, BGW.PlaneTree.size_node]⟩

private def cellLeaf : SizeCell .even 1 :=
  ⟨⟨BGW.PlaneTree.leaf, .even⟩, rfl, by simp [size]⟩

private def outputLeaf : {t : BGW.PlaneTree // t.size = 1} :=
  ⟨BGW.PlaneTree.leaf, by simp⟩

private theorem eq_leaf_of_size_eq_one {t : BGW.PlaneTree} (ht : t.size = 1) :
    t = BGW.PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ts =>
      have hs := BGW.PlaneTree.size_pos s
      simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem planeTree_sizeThree_cases {t : BGW.PlaneTree} (ht : t.size = 3) :
    t = twoOddLeaves ∨ t = evenPath := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp [BGW.PlaneTree.size_node] at ht
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 2 := by
          simp only [BGW.PlaneTree.size_node, List.map_singleton, List.sum_singleton] at ht
          omega
        cases s with
        | node ss =>
          cases ss with
          | nil => simp [BGW.PlaneTree.size_node] at hs
          | cons u ss =>
            cases ss with
            | nil =>
              have hu : u.size = 1 := by
                simp only [BGW.PlaneTree.size_node, List.map_singleton,
                  List.sum_singleton] at hs
                omega
              right
              simp only [evenPath]
              rw [eq_leaf_of_size_eq_one hu]
            | cons v ss =>
              have hu := BGW.PlaneTree.size_pos u
              have hv := BGW.PlaneTree.size_pos v
              simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at hs
              omega
      | cons r ts =>
        cases ts with
        | nil =>
          have hs := BGW.PlaneTree.size_pos s
          have hr := BGW.PlaneTree.size_pos r
          have hsr : s.size + r.size = 2 := by
            simpa only [BGW.PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero] using Nat.add_left_cancel ht
          have hs1 : s.size = 1 := by omega
          have hr1 : r.size = 1 := by omega
          left
          simp only [twoOddLeaves]
          rw [eq_leaf_of_size_eq_one hs1, eq_leaf_of_size_eq_one hr1]
        | cons q ts =>
          have hs := BGW.PlaneTree.size_pos s
          have hr := BGW.PlaneTree.size_pos r
          have hq := BGW.PlaneTree.size_pos q
          simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          omega

private theorem sizeCellThree_cases (t : SizeCell .even 3) :
    t = cellTwoOddLeaves ∨ t = cellEvenPath := by
  rcases planeTree_sizeThree_cases t.2.2 with ht | ht
  · left
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact ht
    · exact t.2.1
  · right
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact ht
    · exact t.2.1

private theorem sizeCellOne_eq (t : SizeCell .even 1) : t = cellLeaf := by
  apply Subtype.ext
  apply TwoTypeTree.ext
  · exact eq_leaf_of_size_eq_one t.2.2
  · exact t.2.1

private theorem cellTwoOddLeaves_ne_cellEvenPath : cellTwoOddLeaves ≠ cellEvenPath := by
  intro h
  have ht := congrArg (fun t : SizeCell .even 3 => t.1.tree) h
  have hlen := congrArg (fun t : BGW.PlaneTree => t.children.length) ht
  simp [cellTwoOddLeaves, cellEvenPath, twoOddLeaves, evenPath] at hlen

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) : jsReducedOffspring a b μ 0 = a := rfl

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (k : ℕ) :
    jsReducedOffspring a b μ (k + 1) = b * μ k := rfl

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    twoTypeWeight (geometricWeights a b μ) ⟨BGW.PlaneTree.leaf, .even⟩ = a := by
  simp [twoTypeWeight, BGW.PlaneTree.leaf, parityWeights_even_node, geometricWeights]

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    twoTypeWeight (geometricWeights a b μ)
      ⟨BGW.PlaneTree.node [BGW.PlaneTree.leaf], .even⟩ = a * b * μ 0 := by
  simp [twoTypeWeight, parityWeights_even_node, parityWeights_odd_node,
    BGW.PlaneTree.leaf, geometricWeights, mul_assoc]

example :
    jsCollapseEven (BGW.PlaneTree.node [BGW.PlaneTree.leaf]) =
      BGW.PlaneTree.node [BGW.PlaneTree.leaf] := by
  simp [BGW.PlaneTree.leaf, jsChain, appendLastChild]

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
      (BGW.PlaneTree.node [BGW.PlaneTree.leaf]) =
      (jsReducedOffspring a b μ 1 : ℝ≥0∞) * jsReducedOffspring a b μ 0 := by
  simp [BGW.PlaneTree.weight_node]

example :
    jsExpandEven BGW.PlaneTree.leaf = BGW.PlaneTree.leaf := by
  simp [BGW.PlaneTree.leaf, jsExpandEven, jsExpandPair]

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (twoTypeWeight (geometricWeights a b μ) ⟨BGW.PlaneTree.leaf, .even⟩ : ℝ≥0∞) =
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
        BGW.PlaneTree.leaf := by
  have h := coe_twoTypeWeight_geometric_jsExpandEven a b μ BGW.PlaneTree.leaf
  rw [show jsExpandEven BGW.PlaneTree.leaf = BGW.PlaneTree.leaf by
    simp [BGW.PlaneTree.leaf, jsExpandEven, jsExpandPair]] at h
  exact h

example : jsCollapseEven twoOddLeaves = outputPath := by
  exact jsCollapseEven_twoOddLeaves

example : jsCollapseEven evenPath = outputTwoLeaves := by
  simp [evenPath, outputTwoLeaves, BGW.PlaneTree.leaf, jsChain, appendLastChild]

example : jsExpandEven outputTwoLeaves = evenPath := by
  simp [outputTwoLeaves, evenPath, BGW.PlaneTree.leaf, jsExpandEven, jsExpandPair]

private theorem twoTypeWeight_cellTwoOddLeaves (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    twoTypeWeight (geometricWeights a b μ) cellTwoOddLeaves =
      a * b ^ 2 * μ 0 ^ 2 := by
  simp only [cellTwoOddLeaves, twoOddLeaves, twoTypeWeight, parityWeights_even_node,
    parityWeights_odd_node, BGW.PlaneTree.leaf, geometricWeights, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

private theorem twoTypeWeight_cellEvenPath (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    twoTypeWeight (geometricWeights a b μ) cellEvenPath = a ^ 2 * b * μ 1 := by
  simp only [cellEvenPath, evenPath, twoTypeWeight, parityWeights_even_node,
    parityWeights_odd_node, BGW.PlaneTree.leaf, geometricWeights, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) outputPath =
      (jsReducedOffspring a b μ 1 : ℝ≥0∞) ^ 2 * jsReducedOffspring a b μ 0 := by
  simp only [outputPath, BGW.PlaneTree.weight_node, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_two,
    BGW.PlaneTree.weight_leaf]
  ring

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) outputTwoLeaves =
      (jsReducedOffspring a b μ 2 : ℝ≥0∞) *
        (jsReducedOffspring a b μ 0 : ℝ≥0∞) ^ 2 := by
  simp only [outputTwoLeaves, BGW.PlaneTree.weight_node, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_two,
    BGW.PlaneTree.weight_leaf]

private theorem sum_twoTypeWeight_sizeThree (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (∑ t : SizeCell .even 3, twoTypeWeight (geometricWeights a b μ) t) =
      a * b ^ 2 * μ 0 ^ 2 + a ^ 2 * b * μ 1 := by
  classical
  have hu : (Finset.univ : Finset (SizeCell .even 3)) =
      {cellTwoOddLeaves, cellEvenPath} := by
    ext t
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact sizeCellThree_cases t
  rw [hu, Finset.sum_pair cellTwoOddLeaves_ne_cellEvenPath]
  simp only [cellTwoOddLeaves, twoOddLeaves, cellEvenPath, evenPath, twoTypeWeight,
    parityWeights_even_node, parityWeights_odd_node, BGW.PlaneTree.leaf, geometricWeights,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (∑' t : BGW.PlaneTree,
      (twoTypeWeight (geometricWeights a b μ) ⟨t, .even⟩ : ℝ≥0∞)) =
    ∑' t : BGW.PlaneTree,
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t :=
  tsum_twoTypeWeight_geometric_eq a b μ

example (t : BGW.PlaneTree) : jsCollapseEquiv.symm (jsCollapseEquiv t) = t :=
  jsCollapseEquiv.left_inv t

example (t : BGW.PlaneTree) : jsCollapseEquiv (jsCollapseEquiv.symm t) = t :=
  jsCollapseEquiv.right_inv t

example (t : SizeCell .even 3) :
    (jsCollapseSizeEquiv 3).symm (jsCollapseSizeEquiv 3 t) = t :=
  (jsCollapseSizeEquiv 3).left_inv t

private def deltaOne (k : ℕ) : ℝ≥0 := if k = 1 then 1 else 0

private def deltaZero (k : ℕ) : ℝ≥0 := if k = 0 then 1 else 0

private theorem hasSum_deltaOne : HasSum deltaOne 1 := by
  exact hasSum_ite_eq 1 1

private theorem hasSum_deltaZero : HasSum deltaZero 1 := by
  exact hasSum_ite_eq 0 1

example : HasSum (jsReducedOffspring (1 / 2) (1 / 2) deltaOne) 1 :=
  hasSum_jsReducedOffspring hasSum_deltaOne (by norm_num)

example : HasSum (jsReducedOffspring 0 1 deltaZero) 1 :=
  hasSum_jsReducedOffspring hasSum_deltaZero (by norm_num)

example (a b : ℝ≥0) : jsReducedOffspring a b deltaOne 0 = a := rfl

example (a b : ℝ≥0) : jsReducedOffspring a b deltaOne 1 = 0 := by
  simp [jsReducedOffspring, deltaOne]

example (a b : ℝ≥0) : jsReducedOffspring a b deltaOne 2 = b := by
  simp [jsReducedOffspring, deltaOne]

example (a b : ℝ≥0) (k : ℕ) : jsReducedOffspring a b deltaOne (k + 3) = 0 := by
  simp [jsReducedOffspring, deltaOne]

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (hμ : μ 0 = 0) :
    jsReducedOffspring a b μ 1 = 0 := by
  simp [jsReducedOffspring, hμ]

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (hμ : μ 0 = 0) :
    twoTypeWeight (geometricWeights a b μ)
      ⟨BGW.PlaneTree.node [BGW.PlaneTree.leaf], .even⟩ = 0 := by
  simp [twoTypeWeight, parityWeights_even_node, parityWeights_odd_node,
    BGW.PlaneTree.leaf, geometricWeights, hμ]

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (hμ : μ 0 = 0) :
    twoTypeWeight (geometricWeights a b μ) cellTwoOddLeaves = 0 := by
  rw [twoTypeWeight_cellTwoOddLeaves, hμ]
  simp

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (∑ t : SizeCell .even 0, twoTypeWeight (geometricWeights a b μ) t) = 0 := by
  let _ : IsEmpty (SizeCell .even 0) := ⟨fun t => by
    have ht := t.2.2
    change t.1.tree.size = 0 at ht
    have hp := BGW.PlaneTree.size_pos t.1.tree
    omega⟩
  simp

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (∑ t : {t : BGW.PlaneTree // t.size = 0},
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1) = 0 := by
  let _ : IsEmpty {t : BGW.PlaneTree // t.size = 0} := ⟨fun t => by
    have hp := BGW.PlaneTree.size_pos t.1
    omega⟩
  simp

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (0 < ∑ t : SizeCell .even 0, twoTypeWeight (geometricWeights a b μ) t) ↔
      (∑ t : {t : BGW.PlaneTree // t.size = 0},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1) ≠ 0 := by
  let _ : IsEmpty (SizeCell .even 0) := ⟨fun t => by
    have ht := t.2.2
    change t.1.tree.size = 0 at ht
    have hp := BGW.PlaneTree.size_pos t.1.tree
    omega⟩
  let _ : IsEmpty {t : BGW.PlaneTree // t.size = 0} := ⟨fun t => by
    have hp := BGW.PlaneTree.size_pos t.1
    omega⟩
  simpa only [Finset.sum_empty, not_lt_zero, not_true_eq_false] using
    sum_weight_jsReducedOffspring_pos_iff a b μ 0

private theorem twoTypeWeight_cellLeaf (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    twoTypeWeight (geometricWeights a b μ) cellLeaf = a := by
  simp [cellLeaf, twoTypeWeight, BGW.PlaneTree.leaf, parityWeights_even_node,
    geometricWeights]

private theorem sum_twoTypeWeight_sizeOne (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t) = a := by
  let _ : Subsingleton (SizeCell .even 1) :=
    ⟨fun s t => (sizeCellOne_eq s).trans (sizeCellOne_eq t).symm⟩
  rw [Fintype.sum_subsingleton _ cellLeaf]
  exact twoTypeWeight_cellLeaf a b μ

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (ha : 0 < a) :
    ∃ h : 0 < ∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t,
      sizePMF (geometricWeights a b μ) .even 1 h = PMF.pure cellLeaf := by
  have hs : (∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t) = a :=
    sum_twoTypeWeight_sizeOne a b μ
  have h : 0 < ∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t := by
    rw [hs]
    exact ha
  refine ⟨h, ?_⟩
  ext t
  rw [sizePMF_apply]
  have ht : t = cellLeaf := sizeCellOne_eq t
  subst t
  rw [twoTypeWeight_cellLeaf, hs, PMF.pure_apply_self]
  exact ENNReal.div_self (by exact_mod_cast ha.ne') ENNReal.coe_ne_top

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (ha : 0 < a) :
    ∃ (h : 0 < ∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t)
      (h' : (∑ t : {t : BGW.PlaneTree // t.size = 1},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1) ≠ 0),
      ((sizePMF (geometricWeights a b μ) .even 1 h).map (jsCollapseSizeEquiv 1) =
        PMF.pure outputLeaf) ∧
      (BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring a b μ) 1 h' =
        PMF.pure outputLeaf) := by
  have hs : (∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t) = a :=
    sum_twoTypeWeight_sizeOne a b μ
  have h : 0 < ∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t := by
    rw [hs]
    exact ha
  have h' := (sum_weight_jsReducedOffspring_pos_iff a b μ 1).1 h
  refine ⟨h, h', ?_⟩
  have hp : sizePMF (geometricWeights a b μ) .even 1 h = PMF.pure cellLeaf := by
    ext t
    rw [sizePMF_apply]
    have ht : t = cellLeaf := sizeCellOne_eq t
    subst t
    rw [twoTypeWeight_cellLeaf, hs, PMF.pure_apply_self]
    exact ENNReal.div_self (by exact_mod_cast ha.ne') ENNReal.coe_ne_top
  constructor
  · rw [hp, PMF.pure_map]
    congr 1
  · rw [← map_sizePMF_geometric_jsCollapse a b μ 1 h h', hp, PMF.pure_map]
    congr 1

private theorem twoTypeWeight_endpoint (t : BGW.PlaneTree) :
    twoTypeWeight (geometricWeights 0 1 deltaZero) ⟨t, .even⟩ = 0 := by
  cases t with
  | node ts =>
    simp [twoTypeWeight, parityWeights_even_node, geometricWeights]

example (n : ℕ) (_hn : 0 < n) :
    (∑ t : SizeCell .even n, twoTypeWeight (geometricWeights 0 1 deltaZero) t) = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  have ht : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
    apply TwoTypeTree.ext
    · rfl
    · exact t.2.1
  rw [ht]
  exact twoTypeWeight_endpoint t.1.tree

example (n : ℕ) (_hn : 0 < n) :
    (∑ t : {t : BGW.PlaneTree // t.size = n},
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring 0 1 deltaZero k : ℝ≥0∞)) t.1) = 0 := by
  rw [← sum_twoTypeWeight_geometric_sizeCell, ← ENNReal.ofNNReal_finsetSum]
  have h : (∑ t : SizeCell .even n,
      twoTypeWeight (geometricWeights 0 1 deltaZero) t) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have ht : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
      apply TwoTypeTree.ext
      · rfl
      · exact t.2.1
    rw [ht]
    exact twoTypeWeight_endpoint t.1.tree
  rw [h]
  rfl

example :
    (∑' t : BGW.PlaneTree,
      (twoTypeWeight (geometricWeights 0 1 deltaZero) ⟨t, .even⟩ : ℝ≥0∞)) = 0 ∧
    (∑' t : BGW.PlaneTree,
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring 0 1 deltaZero k : ℝ≥0∞)) t) = 0 := by
  have hleft : (∑' t : BGW.PlaneTree,
      (twoTypeWeight (geometricWeights 0 1 deltaZero) ⟨t, .even⟩ : ℝ≥0∞)) = 0 := by
    apply ENNReal.tsum_eq_zero.2
    intro t
    rw [twoTypeWeight_endpoint]
    rfl
  refine ⟨hleft, ?_⟩
  rw [← tsum_twoTypeWeight_geometric_eq]
  exact hleft

example : jsCollapseEquiv (jsCollapseEquiv.symm outputTwoLeaves) = outputTwoLeaves := by
  rfl

example : jsCollapseEquiv.symm (jsCollapseEquiv twoOddLeaves) = twoOddLeaves := by
  rfl

private noncomputable def nonuniformMu : ℕ → ℝ≥0
  | 0 => 1 / 2
  | 1 => 1 / 2
  | _ => 0

private theorem nonuniform_sum :
    (∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) nonuniformMu) t) = 3 / 32 := by
  rw [sum_twoTypeWeight_sizeThree]
  norm_num [nonuniformMu]

private theorem nonuniform_pos :
    0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) nonuniformMu) t := by
  rw [nonuniform_sum]
  norm_num

private theorem nonuniform_ratio_twoOdd :
    ((1 / 32 : ℝ≥0) / (3 / 32 : ℝ≥0)) = 1 / 3 := by norm_num

private theorem nonuniform_ratio_evenPath :
    ((1 / 16 : ℝ≥0) / (3 / 32 : ℝ≥0)) = 2 / 3 := by norm_num

private theorem nonuniform_weight_twoOdd :
    twoTypeWeight (geometricWeights (1 / 2) (1 / 2) nonuniformMu) cellTwoOddLeaves = 1 / 32 := by
  rw [twoTypeWeight_cellTwoOddLeaves]
  norm_num [nonuniformMu]

private theorem nonuniform_weight_evenPath :
    twoTypeWeight (geometricWeights (1 / 2) (1 / 2) nonuniformMu) cellEvenPath = 1 / 16 := by
  rw [twoTypeWeight_cellEvenPath]
  norm_num [nonuniformMu]

private theorem nonuniform_enn_ratio_twoOdd :
    (↑(1 / 32 : ℝ≥0) : ℝ≥0∞) / (↑(3 / 32 : ℝ≥0) : ℝ≥0∞) = 1 / 3 := by
  rw [← ENNReal.coe_div (by norm_num : (3 / 32 : ℝ≥0) ≠ 0), nonuniform_ratio_twoOdd]
  norm_num

private theorem nonuniform_enn_ratio_evenPath :
    (↑(1 / 16 : ℝ≥0) : ℝ≥0∞) / (↑(3 / 32 : ℝ≥0) : ℝ≥0∞) = 2 / 3 := by
  rw [← ENNReal.coe_div (by norm_num : (3 / 32 : ℝ≥0) ≠ 0), nonuniform_ratio_evenPath]
  norm_num

example :
    ∃ (_h : 0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) nonuniformMu) t)
      (h' : (∑ t : {t : BGW.PlaneTree // t.size = 3},
        BGW.PlaneTree.weight
          (fun k => (jsReducedOffspring (1 / 2) (1 / 2) nonuniformMu k : ℝ≥0∞)) t.1) ≠ 0),
      let q := BGW.PlaneTree.simplyGeneratedPMF
        (jsReducedOffspring (1 / 2) (1 / 2) nonuniformMu) 3 h'
      (q (jsCollapseSizeEquiv 3 cellTwoOddLeaves) = 1 / 3) ∧
      (q (jsCollapseSizeEquiv 3 cellEvenPath) = 2 / 3) ∧
      ((q.map (jsCollapseSizeEquiv 3).symm) cellTwoOddLeaves = 1 / 3) ∧
      ((q.map (jsCollapseSizeEquiv 3).symm) cellEvenPath = 2 / 3) := by
  classical
  let h := nonuniform_pos
  let h' := (sum_weight_jsReducedOffspring_pos_iff
    (1 / 2) (1 / 2) nonuniformMu 3).1 h
  refine ⟨h, h', ?_, ?_, ?_, ?_⟩
  · rw [← map_sizePMF_geometric_jsCollapse _ _ _ 3 h h', PMF.map_apply, tsum_fintype]
    simp only [Equiv.apply_eq_iff_eq, Fintype.sum_ite_eq]
    rw [sizePMF_apply, nonuniform_sum, nonuniform_weight_twoOdd]
    exact nonuniform_enn_ratio_twoOdd
  · rw [← map_sizePMF_geometric_jsCollapse _ _ _ 3 h h', PMF.map_apply, tsum_fintype]
    simp only [Equiv.apply_eq_iff_eq, Fintype.sum_ite_eq]
    rw [sizePMF_apply, nonuniform_sum, nonuniform_weight_evenPath]
    exact nonuniform_enn_ratio_evenPath
  · rw [map_simplyGeneratedPMF_jsCollapse_symm _ _ _ 3 h h', sizePMF_apply,
      nonuniform_sum, nonuniform_weight_twoOdd]
    exact nonuniform_enn_ratio_twoOdd
  · rw [map_simplyGeneratedPMF_jsCollapse_symm _ _ _ 3 h h', sizePMF_apply,
      nonuniform_sum, nonuniform_weight_evenPath]
    exact nonuniform_enn_ratio_evenPath

private theorem binary_sum (a b : ℝ≥0) :
    (∑ t : SizeCell .even 3, twoTypeWeight (geometricWeights a b deltaOne) t) =
      a ^ 2 * b := by
  rw [sum_twoTypeWeight_sizeThree]
  simp [deltaOne]

private theorem twoTypeWeight_binaryEvenPath (a b : ℝ≥0) :
    twoTypeWeight (geometricWeights a b deltaOne) cellEvenPath = a ^ 2 * b := by
  rw [twoTypeWeight_cellEvenPath]
  simp [deltaOne]

example (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    twoTypeWeight (geometricWeights a b deltaOne) cellTwoOddLeaves = 0 ∧
    0 < ∑ t : SizeCell .even 3, twoTypeWeight (geometricWeights a b deltaOne) t := by
  constructor
  · rw [twoTypeWeight_cellTwoOddLeaves]
    simp [deltaOne]
  · rw [binary_sum]
    positivity

example (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    ∃ (_h : 0 < ∑ t : SizeCell .even 3, twoTypeWeight (geometricWeights a b deltaOne) t)
      (h' : (∑ t : {t : BGW.PlaneTree // t.size = 3},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b deltaOne k : ℝ≥0∞)) t.1) ≠ 0),
      (BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring a b deltaOne) 3 h')
        (jsCollapseSizeEquiv 3 cellEvenPath) = 1 := by
  classical
  have h : 0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights a b deltaOne) t := by
    rw [binary_sum]
    positivity
  let h' := (sum_weight_jsReducedOffspring_pos_iff a b deltaOne 3).1 h
  refine ⟨h, h', ?_⟩
  rw [← map_sizePMF_geometric_jsCollapse _ _ _ 3 h h', PMF.map_apply, tsum_fintype]
  simp only [Equiv.apply_eq_iff_eq, Fintype.sum_ite_eq]
  rw [sizePMF_apply, binary_sum, twoTypeWeight_binaryEvenPath]
  exact ENNReal.div_self (by
    exact_mod_cast (mul_pos (pow_pos ha 2) hb).ne') ENNReal.coe_ne_top

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (∑ t : SizeCell .even 3, (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) =
      ∑ t : {t : BGW.PlaneTree // t.size = 3},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 :=
  sum_twoTypeWeight_geometric_sizeCell a b μ 3

example :
    (∑ t : {t : BGW.PlaneTree // t.size = 3},
      BGW.PlaneTree.weight
        (fun k => (jsReducedOffspring (1 / 2) (1 / 2) nonuniformMu k : ℝ≥0∞)) t.1) =
      3 / 32 := by
  rw [← sum_twoTypeWeight_geometric_sizeCell, ← ENNReal.ofNNReal_finsetSum, nonuniform_sum]
  exact ENNReal.coe_div (by norm_num)

example (t : BGW.PlaneTree) : (jsCollapseEven t).size = t.size :=
  size_jsCollapseEven t

example (t : BGW.PlaneTree) : (jsExpandEven t).size = t.size :=
  size_jsExpandEven t

example (t : {t : BGW.PlaneTree // t.size = 3}) :
    jsCollapseSizeEquiv 3 ((jsCollapseSizeEquiv 3).symm t) = t :=
  (jsCollapseSizeEquiv 3).right_inv t

end BGW.Multitype.TwoType
