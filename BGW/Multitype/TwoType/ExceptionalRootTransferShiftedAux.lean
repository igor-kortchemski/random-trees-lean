/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux

/-!
# Shifted-root normalizer through the white forest

Below a black root with `a` white children, the white subtrees form an ordered forest of `a`
white-rooted trees with `A` white and `N - 1` black vertices. Exchanging the two colours turns it
into an ordered black forest, so the two-colour forest count identity evaluates the shifted-root
normalizer. A single black tree is an ordered forest with one component.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Colour exchange of a two-type offspring table. -/
private def swapColours (w : VertexType → ℕ → ℝ≥0) : VertexType → ℕ → ℝ≥0
  | .even => w .odd
  | .odd => w .even

private theorem swapColours_even (w : VertexType → ℕ → ℝ≥0) :
    swapColours w .even = w .odd := rfl

private theorem swapColours_odd (w : VertexType → ℕ → ℝ≥0) :
    swapColours w .odd = w .even := rfl

/-- An ordered forest with more components than black vertices is empty. -/
private theorem orderedBlackForestNormalizer_eq_zero_of_lt (w : VertexType → ℕ → ℝ≥0)
    {b N A : ℕ} (h : N < b) : orderedBlackForestNormalizer w b N A = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  exfalso
  have hle : ∀ i, 1 ≤ (f.1 i).1.1 := by
    intro i
    have h1 := one_le_count_rootType (f.1 i).2.2.1
    rw [(f.1 i).2.2.2.1, (f.1 i).2.2.2.2.1] at h1
    exact h1
  have hsum : ∑ _i : Fin b, 1 ≤ ∑ i, (f.1 i).1.1 := Finset.sum_le_sum fun i _ => hle i
  rw [f.2.1] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  omega

private theorem map_mkEven_tree {L : List TwoTypeTree} (h : ∀ g ∈ L, g.rootType = .even) :
    (L.map TwoTypeTree.tree).map (fun t => (⟨t, .even⟩ : TwoTypeTree)) = L := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun g hg => TwoTypeTree.ext rfl (h g hg).symm

private theorem count_node_even (us : List BGW.PlaneTree) :
    count ⟨.node us, .even⟩ .even =
        1 + ((us.map fun u => (⟨u, .even⟩ : TwoTypeTree)).map fun g => count g .odd).sum ∧
      count ⟨.node us, .even⟩ .odd =
        ((us.map fun u => (⟨u, .even⟩ : TwoTypeTree)).map fun g => count g .even).sum := by
  refine ⟨?_, ?_⟩
  · simp only [count_mk_even_even, count_mk_even_odd, parityDegrees_node, List.length_cons,
      List.length_flatten, List.map_map, Function.comp_def]
    omega
  · simp only [count_mk_even_even, count_mk_even_odd, parityDegrees_node,
      List.length_flatten, List.map_map, Function.comp_def]

/-- The shifted black root contributes its degree-shifted atom; each white child carries the
colour-exchanged ordinary weight of its subtree. -/
private theorem shiftedRootWeight_node (w : VertexType → ℕ → ℝ≥0) (us : List BGW.PlaneTree) :
    rootTwoTypeWeight (Function.update w .even (degreeShift (w .even))) w
        ⟨.node us, .even⟩ =
      degreeShift (w .even) us.length *
        ((us.map fun u => (⟨u, .even⟩ : TwoTypeTree)).map
          (twoTypeWeight (swapColours w))).prod := by
  have hu : ∀ u : BGW.PlaneTree, twoTypeWeight (swapColours w) ⟨u, .even⟩ =
      ((parityDegrees u).2.map (w .even)).prod * ((parityDegrees u).1.map (w .odd)).prod := by
    intro u
    show (parityWeights (w .odd) (w .even) u).1 = _
    rw [parityWeights_fst_eq_prod_parityDegrees, mul_comm]
  rw [rootTwoTypeWeight_mk_even, Function.update_self, BGW.PlaneTree.rootDegree_node,
    parityDegrees_node]
  simp only [List.tail_cons, List.map_flatten, List.prod_flatten, List.map_map,
    Function.comp_def, hu, List.prod_map_mul]

private theorem rootCountNormalizer_eq_tsum (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) :
    (rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even N A :
        ℝ≥0∞) =
      ∑' L : List TwoTypeTree, {L : List TwoTypeTree | GraftListValid A (N - 1) L}.indicator
        (fun L => ((degreeShift (w .even) L.length *
          (L.map (twoTypeWeight (swapColours w))).prod : ℝ≥0) : ℝ≥0∞)) L := by
  let κ : CountCell .even N A → List TwoTypeTree :=
    fun t => t.1.tree.children.map fun u => (⟨u, .even⟩ : TwoTypeTree)
  have hκ : Function.Injective κ := by
    intro s t h
    have h' : s.1.tree.children = t.1.tree.children :=
      (List.map_injective_iff.mpr fun a b hab => congrArg TwoTypeTree.tree hab) h
    apply Subtype.ext
    exact TwoTypeTree.ext (BGW.PlaneTree.ext h') (s.2.1.trans t.2.1.symm)
  rw [tsum_indicator_eq_tsum κ hκ _ ?_ ?_, tsum_fintype, rootCountNormalizer,
    ENNReal.ofNNReal_finsetSum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨⟨tr, r⟩, hr, -, -⟩ := t
    dsimp only at hr
    subst hr
    cases tr with
    | node us =>
      simp only [κ, BGW.PlaneTree.children_node, shiftedRootWeight_node, List.length_map]
  · rintro L ⟨hroot, hA, hN1⟩
    have hL := map_mkEven_tree hroot
    obtain ⟨hc1, hc2⟩ := count_node_even (L.map TwoTypeTree.tree)
    rw [hL] at hc1 hc2
    refine ⟨⟨⟨.node (L.map TwoTypeTree.tree), .even⟩, rfl, ?_, ?_⟩, ?_⟩
    · rw [hc1, hN1]
      omega
    · rw [hc2, hA]
    · show (BGW.PlaneTree.node (L.map TwoTypeTree.tree)).children.map
        (fun u => (⟨u, .even⟩ : TwoTypeTree)) = L
      rw [BGW.PlaneTree.children_node, hL]
  · rintro ⟨⟨tr, r⟩, hr, hNc, hAc⟩
    dsimp only at hr
    subst hr
    cases tr with
    | node us =>
      obtain ⟨hc1, hc2⟩ := count_node_even us
      show GraftListValid A (N - 1)
        ((BGW.PlaneTree.node us).children.map fun u => (⟨u, .even⟩ : TwoTypeTree))
      rw [BGW.PlaneTree.children_node]
      refine ⟨fun g hg => ?_, ?_, ?_⟩
      · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hg
        rfl
      · rw [← hc2]
        exact hAc
      · have := hc1.symm.trans hNc
        omega

private theorem tsum_validList_length (w' : VertexType → ℕ → ℝ≥0) (φ : ℕ → ℝ≥0)
    (M K : ℕ) :
    ∑' L : List TwoTypeTree, {L : List TwoTypeTree | GraftListValid M K L}.indicator
        (fun L => ((φ L.length * (L.map (twoTypeWeight w')).prod : ℝ≥0) : ℝ≥0∞)) L =
      ∑' a : ℕ, (φ a : ℝ≥0∞) * orderedBlackForestNormalizer w' a M K := by
  simp only [← tsum_forestList, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun L => ?_
  rw [tsum_eq_single L.length]
  · by_cases h : GraftListValid M K L
    · rw [Set.indicator_of_mem (show L ∈ {L : List TwoTypeTree | GraftListValid M K L}
          from h),
        Set.indicator_of_mem (show L ∈ {L' : List TwoTypeTree | L'.length = L.length ∧
          GraftListValid M K L'} from ⟨rfl, h⟩), ENNReal.coe_mul]
    · rw [Set.indicator_of_notMem (show L ∉ {L : List TwoTypeTree | GraftListValid M K L}
          from h),
        Set.indicator_of_notMem (show L ∉ {L' : List TwoTypeTree | L'.length = L.length ∧
          GraftListValid M K L'} from fun h' => h h'.2), mul_zero]
  · intro a ha
    rw [Set.indicator_of_notMem (show L ∉ {L' : List TwoTypeTree | L'.length = a ∧
      GraftListValid M K L'} from fun h' => ha h'.1.symm), mul_zero]

/-- The shifted normalizer from the white forest below the root, with the original white total
`A` in the forest prefactor. -/
theorem shiftedRootCountNormalizer_eq (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ) (hN : 0 < N) :
    (rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A : ℝ) =
      ∑ a ∈ Finset.Icc 1 A, ((degreeShift (w .even) a : ℝ≥0) : ℝ) * ((a : ℝ) / A) *
        BGW.Probability.WeightedBridge.normalizer (w .odd) A (N - 1) *
        BGW.Probability.WeightedBridge.normalizer (w .even) (N - 1) (A - a) := by
  have hE := rootCountNormalizer_eq_tsum w N A hN
  rw [tsum_validList_length, tsum_eq_sum (s := Finset.Icc 1 A) ?_] at hE
  · have hNN : rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w
        .even N A = ∑ a ∈ Finset.Icc 1 A, degreeShift (w .even) a *
          orderedBlackForestNormalizer (swapColours w) a A (N - 1) := by
      apply ENNReal.coe_injective
      exact_mod_cast hE
    rw [hNN, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha1, haA⟩ := Finset.mem_Icc.mp ha
    rw [NNReal.coe_mul, orderedBlackForestNormalizer_eq (swapColours w) a A (N - 1) ha1 haA,
      swapColours_even, swapColours_odd]
    ring
  · intro a ha
    rw [Finset.mem_Icc, not_and_or] at ha
    rcases ha with ha | ha
    · rw [show a = 0 by omega, degreeShift_zero, ENNReal.coe_zero, zero_mul]
    · rw [orderedBlackForestNormalizer_eq_zero_of_lt _ (show A < a by omega),
        ENNReal.coe_zero, mul_zero]

/-- A single black tree is an ordered forest with one component. -/
private theorem countNormalizer_eq_forest_one (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) :
    countNormalizer w .even N A = orderedBlackForestNormalizer w 1 N A := by
  apply ENNReal.coe_injective
  rw [← tsum_forestList, tsum_indicator_eq_tsum (fun t : CountCell .even N A => [t.1])
      ?_ _ ?_ ?_, tsum_fintype, countNormalizer, ENNReal.ofNNReal_finsetSum]
  · simp
  · intro s t h
    exact Subtype.ext (List.cons.inj h).1
  · rintro L ⟨hlen, hroot, hNs, hAs⟩
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨⟨g, hroot g (by simp), by simpa using hNs, by simpa using hAs⟩, rfl⟩
  · intro t
    refine ⟨rfl, fun g hg => ?_, ?_, ?_⟩
    · rw [List.mem_singleton] at hg
      rw [hg]
      exact t.2.1
    · simpa using t.2.2.1
    · simpa using t.2.2.2

/-- The single-tree count identity. -/
private theorem countNormalizer_even_eq (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) (hN : 0 < N) :
    (countNormalizer w .even N A : ℝ) =
      (1 : ℝ) / N * BGW.Probability.WeightedBridge.normalizer (w .even) N A *
        BGW.Probability.WeightedBridge.normalizer (w .odd) A (N - 1) := by
  rw [countNormalizer_eq_forest_one]
  exact_mod_cast orderedBlackForestNormalizer_eq w 1 N A Nat.one_pos hN

end BGW.Multitype.TwoType
