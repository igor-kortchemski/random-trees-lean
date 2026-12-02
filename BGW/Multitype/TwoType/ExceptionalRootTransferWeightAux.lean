/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCoreAux

/-!
# Exact shifted-root weights

The root-graft decomposition transports the shifted alternating weight exactly. Pushforward root
data consequently have an explicit finite-sum atom formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Exact weight of root data, including ordered white-child degrees. On unrealizable data this is
only the displayed formal product; the fiber and reconstruction interfaces exclude such data. -/
noncomputable def rootGraftDataWeight (w : VertexType → ℕ → ℝ≥0)
    (d : RootGraftData) : ℝ≥0 :=
  degreeShift (w .even) d.whiteDegree *
    (d.whiteDegrees.map (w .odd)).prod * (d.grafts.map (twoTypeWeight w)).prod

private theorem even_weight_graftBlock (w : VertexType → ℕ → ℝ≥0) (u : BGW.PlaneTree) :
    ((parityDegrees u).2.map (w .even)).prod =
      (u.children.map fun v => ((parityDegrees v).1.map (w .even)).prod).prod := by
  cases u with
  | node vs =>
      simp only [BGW.PlaneTree.children_node, parityDegrees_node, List.map_flatten,
        List.prod_flatten, List.map_map, Function.comp_def]

private theorem odd_weight_graftBlock (w : VertexType → ℕ → ℝ≥0) (u : BGW.PlaneTree) :
    ((parityDegrees u).1.map (w .odd)).prod =
      w .odd u.children.length *
        (u.children.map fun v => ((parityDegrees v).2.map (w .odd)).prod).prod := by
  cases u with
  | node vs =>
      simp only [BGW.PlaneTree.children_node, parityDegrees_node, List.map_cons,
        List.prod_cons, List.map_flatten, List.prod_flatten, List.map_map,
        Function.comp_def]

/-- The shifted-root decomposition preserves exact alternating weight. -/
theorem rootGraftDataWeight_eq (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (t : CountCell .even N A) :
    rootTwoTypeWeight (Function.update w .even (degreeShift (w .even))) w t.1 =
      rootGraftDataWeight w (rootGraftData t.1.tree) := by
  rcases t with ⟨⟨tree, root⟩, hr, hN, hA⟩
  cases root with
  | odd => contradiction
  | even =>
    cases tree with
    | node ts =>
      simp only [rootTwoTypeWeight_mk_even, parityDegrees_node, List.tail_cons,
        Function.update_self, rootGraftDataWeight, rootGraftData, RootGraftData.whiteDegree,
        rootGrafts, BGW.PlaneTree.rootDegree_node, BGW.PlaneTree.children_node,
        twoTypeWeight, parityWeights_fst_eq_prod_parityDegrees, List.flatMap_def,
        List.map_flatten, List.prod_flatten, List.length_map, List.map_map,
        Function.comp_def]
      have he := List.map_congr_left (l := ts) fun u hu => even_weight_graftBlock w u
      have ho := List.map_congr_left (l := ts) fun u hu => odd_weight_graftBlock w u
      rw [he, ho]
      simp_rw [List.prod_map_mul]
      ring

/-- Pushforward of the shifted count law to ordered root data. -/
noncomputable def shiftedRootDataLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) :
    PMF RootGraftData :=
  (shiftedRootCountLaw w N A h).map fun t => rootGraftData t.1.tree

open scoped Classical in
/-- Atom formula for root data, normalized by the original shifted count normalizer. -/
theorem rootGraftData_law (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (d : RootGraftData) :
    shiftedRootDataLaw w N A h d =
      ((∑ t : CountCell .even N A,
        if rootGraftData t.1.tree = d then rootGraftDataWeight w d else 0 : ℝ≥0) : ℝ≥0∞) /
        (rootCountNormalizer
          (Function.update w .even (degreeShift (w .even))) w .even N A : ℝ≥0∞) := by
  unfold shiftedRootDataLaw shiftedRootCountLaw
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [rootCountPMF_apply]
  have hpoint (t : CountCell .even N A) :
      (if d = rootGraftData t.1.tree then
          (rootTwoTypeWeight (Function.update w .even (degreeShift (w .even))) w t.1 : ℝ≥0) /
            (rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even N A :
              ℝ≥0∞)
        else 0) =
        ((if rootGraftData t.1.tree = d then rootGraftDataWeight w d else 0 : ℝ≥0) :
          ℝ≥0∞) /
          (rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even N A :
            ℝ≥0∞) := by
    by_cases hd : rootGraftData t.1.tree = d
    · subst d
      simp only [ite_true, rootGraftDataWeight_eq]
    · simp [hd, Ne.symm hd]
  rw [Finset.sum_congr rfl fun t ht => hpoint t,
    ← ENNReal.sum_div (s := Finset.univ)
      (f := fun t : CountCell .even N A =>
        ((if rootGraftData t.1.tree = d then rootGraftDataWeight w d else 0 : ℝ≥0) :
          ℝ≥0∞)),
    ← ENNReal.ofNNReal_finsetSum Finset.univ
      (fun t : CountCell .even N A =>
        if rootGraftData t.1.tree = d then rootGraftDataWeight w d else 0)]


end BGW.Multitype.TwoType
