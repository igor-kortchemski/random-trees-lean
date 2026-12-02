/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.JansonStefansson
public import BGW.Tree.SimplyGenerated
public import BGW.Combinatorics.NonCrossing.Weight

import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The finite Janson–Stefánsson law for simply generated noncrossing partitions

Kortchemski–Marzouk, *Simply generated non-crossing partitions* (arXiv:1503.09174). The weight on
an even vertex of outdegree `k` is `(c ^ (k + 1))⁻¹`; on an odd vertex it is
`withUnitLeaf w (k + 1)`. Under the direct collapse, the factors of `c` combine into
`(c ^ size)⁻¹`, while the last-child construction shifts odd root degrees by one. Normalizing
on a fixed size therefore gives the simply generated law with weights `withUnitLeaf w`.
The identifiers `noncrossingPartitionWeights` and `sum_weight_withUnitLeaf_ne_zero_from_noncrossingPartition` are compatibility
names for this article interface.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

/-- The article's two-type weights: even outdegree `k` contributes `(c ^ (k+1))⁻¹`, and odd
outdegree `k` contributes `withUnitLeaf w (k+1)`. -/
noncomputable def noncrossingPartitionWeights (w : ℕ → ℝ≥0) (c : ℝ≥0) : VertexType → ℕ → ℝ≥0
  | .even, k => (c ^ (k + 1))⁻¹
  | .odd, k => BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w (k + 1)

private noncomputable def nnWeight (p : ℕ → ℝ≥0) : BGW.PlaneTree → ℝ≥0 :=
  BGW.PlaneTree.fold fun rs => p rs.length * rs.prod

private theorem nnWeight_node (p : ℕ → ℝ≥0) (ts : List BGW.PlaneTree) :
    nnWeight p (BGW.PlaneTree.node ts) = p ts.length * (ts.map (nnWeight p)).prod := by
  simp [nnWeight]

private theorem coe_nnWeight (p : ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    (nnWeight p t : ℝ≥0∞) =
      BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t := by
  induction t with
  | node ts ih =>
    rw [nnWeight_node, BGW.PlaneTree.weight_node, ENNReal.coe_mul]
    congr 1
    calc
      ((ts.map (nnWeight p)).prod : ℝ≥0∞) =
          (ts.map fun t => (nnWeight p t : ℝ≥0∞)).prod :=
        (List.prod_map_hom ts (nnWeight p) ENNReal.ofNNRealHom).symm
      _ = _ := congrArg List.prod (List.map_congr_left ih)

private noncomputable def shiftedWeight (p : ℕ → ℝ≥0)
    (ts : List BGW.PlaneTree) : ℝ≥0 :=
  p (ts.length + 1) * (ts.map (nnWeight p)).prod

private theorem nnWeight_appendLastChild (p : ℕ → ℝ≥0) (t c : BGW.PlaneTree) :
    nnWeight p (appendLastChild t c) = shiftedWeight p t.children * nnWeight p c := by
  rw [appendLastChild, nnWeight_node, shiftedWeight, List.map_append, List.prod_append]
  simp only [List.map_singleton, List.prod_singleton, List.length_append, List.length_singleton]
  ac_rfl

private theorem nnWeight_jsChain (p : ℕ → ℝ≥0) (hp : p 0 = 1)
    (ts : List BGW.PlaneTree) :
    nnWeight p (jsChain ts) = (ts.map fun t => shiftedWeight p t.children).prod := by
  induction ts with
  | nil => simp [jsChain, BGW.PlaneTree.leaf, nnWeight_node, hp]
  | cons t ts ih =>
    rw [jsChain, nnWeight_appendLastChild, ih]
    rfl

private theorem prod_map_const_mul {α : Type*} (c : ℝ≥0) (f : α → ℝ≥0) (l : List α) :
    (l.map fun a => c * f a).prod = c ^ l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
    ac_rfl

private theorem prod_map_inv_pow_mul (c : ℝ≥0) (f : BGW.PlaneTree → ℝ≥0)
    (l : List BGW.PlaneTree) :
    (l.map fun t => (c ^ t.size)⁻¹ * f t).prod =
      (c ^ (l.map BGW.PlaneTree.size).sum)⁻¹ * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add, mul_inv_rev]
    ac_rfl

private theorem parityWeights_noncrossingPartition (w : ℕ → ℝ≥0) {c : ℝ≥0} (hc : 0 < c)
    (t : BGW.PlaneTree) :
    (parityWeights (noncrossingPartitionWeights w c .even) (noncrossingPartitionWeights w c .odd) t).1 =
        (c ^ t.size)⁻¹ *
          nnWeight (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) (jsCollapseEven t) ∧
      c⁻¹ * (parityWeights (noncrossingPartitionWeights w c .even) (noncrossingPartitionWeights w c .odd) t).2 =
        (c ^ t.size)⁻¹ * shiftedWeight
          (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) (jsCollapseOdd t).children := by
  induction t with
  | node ts ih =>
    have hpow (n : ℕ) : (c ^ (n + 1))⁻¹ * c ^ n = c⁻¹ := by
      rw [pow_succ, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hc.ne'), mul_one]
    have hsum : c⁻¹ * (c ^ (ts.map BGW.PlaneTree.size).sum)⁻¹ =
        (c ^ (1 + (ts.map BGW.PlaneTree.size).sum))⁻¹ := by
      rw [pow_add, pow_one, mul_inv_rev]
      ac_rfl
    constructor
    · rw [parityWeights_even_node, jsCollapseEven_node, nnWeight_jsChain _ (by
        simp [BGW.Combinatorics.NonCrossingPartition.withUnitLeaf])]
      have hmap : (ts.map fun s =>
          (parityWeights (noncrossingPartitionWeights w c .even) (noncrossingPartitionWeights w c .odd) s).2) =
          ts.map fun s => c * ((c ^ s.size)⁻¹ * shiftedWeight
            (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w)
              (jsCollapseOdd s).children) := by
        apply List.map_congr_left
        intro s hs
        calc
          _ = (c * c⁻¹) * _ := by rw [mul_inv_cancel₀ hc.ne', one_mul]
          _ = c * (c⁻¹ * _) := by rw [mul_assoc]
          _ = _ := by rw [(ih s hs).2]
      change (c ^ (ts.length + 1))⁻¹ * _ = _
      rw [hmap, prod_map_const_mul, prod_map_inv_pow_mul, BGW.PlaneTree.size_node]
      simp only [List.map_map, Function.comp_def]
      set P := (ts.map fun s => shiftedWeight
        (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) (jsCollapseOdd s).children).prod
      calc
        _ = ((c ^ (ts.length + 1))⁻¹ * c ^ ts.length) *
            ((c ^ (ts.map BGW.PlaneTree.size).sum)⁻¹ * P) := by ac_rfl
        _ = c⁻¹ * ((c ^ (ts.map BGW.PlaneTree.size).sum)⁻¹ * P) := by rw [hpow]
        _ = (c⁻¹ * (c ^ (ts.map BGW.PlaneTree.size).sum)⁻¹) * P := by ac_rfl
        _ = _ := by rw [hsum]
    · rw [parityWeights_odd_node, jsCollapseOdd_node, BGW.PlaneTree.children_node,
        shiftedWeight, BGW.PlaneTree.size_node]
      have hmap : (ts.map fun s =>
          (parityWeights (noncrossingPartitionWeights w c .even) (noncrossingPartitionWeights w c .odd) s).1) =
          ts.map fun s => (c ^ s.size)⁻¹ *
            nnWeight (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w)
              (jsCollapseEven s) := List.map_congr_left fun s hs => (ih s hs).1
      change c⁻¹ * (noncrossingPartitionWeights w c .odd ts.length * _) = _
      rw [hmap, prod_map_inv_pow_mul]
      simp only [List.length_map, List.map_map, Function.comp_def, noncrossingPartitionWeights]
      change c⁻¹ * (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w (ts.length + 1) * _) =
        (c ^ (1 + (ts.map BGW.PlaneTree.size).sum))⁻¹ *
          (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w (ts.length + 1) * _)
      set P := (ts.map fun s => nnWeight
        (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) (jsCollapseEven s)).prod
      calc
        _ = (c⁻¹ * (c ^ (ts.map BGW.PlaneTree.size).sum)⁻¹) *
            (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w (ts.length + 1) * P) := by
              ac_rfl
        _ = _ := by rw [hsum]

/-- Under the direct JS collapse, the article's alternating weight is the constant `(c ^ size)⁻¹`
times the one-type degree-product weight with leaf weight one. Even vertices account for the
constant, and odd outdegree `k` becomes collapsed outdegree `k+1`. The hypothesis
`hc : 0 < c` mirrors the paper's positive parameter and is used in the proof. -/
theorem coe_twoTypeWeight_noncrossingPartition_jsCollapseEven
    (w : ℕ → ℝ≥0) {c : ℝ≥0} (hc : 0 < c) (t : BGW.PlaneTree) :
    (twoTypeWeight (noncrossingPartitionWeights w c) ⟨t, .even⟩ : ℝ≥0∞) =
      (((c ^ t.size)⁻¹ : ℝ≥0) : ℝ≥0∞) *
        BGW.PlaneTree.weight
          (fun k => (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w k : ℝ≥0∞))
          (jsCollapseEven t) := by
  change ((parityWeights (noncrossingPartitionWeights w c .even) (noncrossingPartitionWeights w c .odd) t).1 : ℝ≥0∞) = _
  rw [(parityWeights_noncrossingPartition w hc t).1, ENNReal.coe_mul, coe_nnWeight]

/-- Positivity of the article's two-type normalizer implies positivity of the collapsed one-type
normalizer on the same fixed size. This helper remains public because it appears in the statement
of `map_sizePMF_noncrossingPartitionWeights_jsCollapse`. -/
theorem sum_weight_withUnitLeaf_ne_zero_from_noncrossingPartition
    (w : ℕ → ℝ≥0) {c : ℝ≥0} (hc : 0 < c) (n : ℕ)
    (h : 0 < ∑ t : SizeCell .even n, twoTypeWeight (noncrossingPartitionWeights w c) t) :
    ∑ t : {t : BGW.PlaneTree // t.size = n},
      BGW.PlaneTree.weight
        (fun k =>
          (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w k : ℝ≥0∞)) t.1 ≠ 0 := by
  classical
  rw [Finset.sum_pos_iff] at h
  obtain ⟨t, _, ht⟩ := h
  rw [← pos_iff_ne_zero, Finset.sum_pos_iff]
  refine ⟨jsCollapseSizeEquiv n t, Finset.mem_univ _, pos_iff_ne_zero.mpr ?_⟩
  intro hz
  have hp := coe_twoTypeWeight_noncrossingPartition_jsCollapseEven w hc t.1.tree
  have htw : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
  rw [htw] at hp
  rw [jsCollapseSizeEquiv_apply] at hz
  rw [hz, mul_zero] at hp
  exact ht.ne' (ENNReal.coe_eq_zero.mp hp)

/-- The article's finite JS law identity: mapping the normalized even-rooted two-type law through
the direct collapse gives the simply generated one-type law with weights `withUnitLeaf w`. The
factor `c ^ n` is positive and finite, so it cancels in the two normalizations. The hypothesis
`hc : 0 < c` is retained to mirror the article even though it is derivable from the
positive-normalizer hypothesis. -/
theorem map_sizePMF_noncrossingPartitionWeights_jsCollapse
    (w : ℕ → ℝ≥0) {c : ℝ≥0} (hc : 0 < c) (n : ℕ)
    (h : 0 < ∑ t : SizeCell .even n, twoTypeWeight (noncrossingPartitionWeights w c) t) :
    (sizePMF (noncrossingPartitionWeights w c) .even n h).map (jsCollapseSizeEquiv n) =
      BGW.PlaneTree.simplyGeneratedPMF
        (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) n
        (sum_weight_withUnitLeaf_ne_zero_from_noncrossingPartition w hc n h) := by
  classical
  let W : SizeCell .even n → ℝ≥0∞ := fun t =>
    (twoTypeWeight (noncrossingPartitionWeights w c) t : ℝ≥0∞)
  let V : {t : BGW.PlaneTree // t.size = n} → ℝ≥0∞ := fun t =>
    BGW.PlaneTree.weight
      (fun k => (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w k : ℝ≥0∞)) t.1
  have hV : ∀ t, V (jsCollapseSizeEquiv n t) = ((c ^ n : ℝ≥0) : ℝ≥0∞) * W t := by
    intro t
    have hp := coe_twoTypeWeight_noncrossingPartition_jsCollapseEven w hc t.1.tree
    have htw : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [htw] at hp
    change BGW.PlaneTree.weight _ (jsCollapseEven t.1.tree) =
      ((c ^ n : ℝ≥0) : ℝ≥0∞) * (twoTypeWeight (noncrossingPartitionWeights w c) t : ℝ≥0∞)
    rw [hp, show t.1.tree.size = n from t.2.2, ← mul_assoc, ← ENNReal.coe_mul,
      mul_inv_cancel₀ (pow_ne_zero n hc.ne'), ENNReal.coe_one, one_mul]
  have h0 : ∑ t, W t ≠ 0 := by
    dsimp [W]
    rw [← ENNReal.ofNNReal_finsetSum]
    exact_mod_cast h.ne'
  have htop : ∑ t, W t ≠ ∞ := by
    dsimp [W]
    rw [← ENNReal.ofNNReal_finsetSum]
    exact ENNReal.coe_ne_top
  have h0' : ∑ t, V t ≠ 0 := sum_weight_withUnitLeaf_ne_zero_from_noncrossingPartition w hc n h
  have htop' : ∑ t, V t ≠ ∞ :=
    BGW.PlaneTree.sum_weight_coe_ne_top
      (BGW.Combinatorics.NonCrossingPartition.withUnitLeaf w) n
  exact (BGW.Probability.map_weightedFinitePMF_of_smul (jsCollapseSizeEquiv n) W V
    ((c ^ n : ℝ≥0) : ℝ≥0∞) (by exact_mod_cast pow_ne_zero n hc.ne') ENNReal.coe_ne_top
    hV h0 htop h0' htop').2

end BGW.Multitype.TwoType
