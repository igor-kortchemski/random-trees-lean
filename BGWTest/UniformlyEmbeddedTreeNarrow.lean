/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.UniformlyEmbeddedTree
import BGW.StableTrees.StableLawAttraction

/-!
# Narrow consumer for uniformly embedded trees

Finite combinatorial checks, exact small codings, and applications of the stable limit theorem,
all after ordinary imports. The two-jump fixture of the private matched-jump coupling is in
`BGWTest/UniformlyEmbeddedTreeCouplingFixture.lean`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators
open BGW BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.NonCrossingTree
open scoped BGW.Laminations

namespace BGW.Laminations

noncomputable section

local instance noncrossingTreeMeasurableSpaceNarrow (n : ℕ) :
    MeasurableSpace (NoncrossingTree n) := ⊤

local instance noncrossingTreeDiscreteMeasurableSpaceNarrow (n : ℕ) :
    DiscreteMeasurableSpace (NoncrossingTree n) := ⟨fun _ => trivial⟩

attribute [local instance] planeTreeMeasurableSpace

private abbrev path3 : PlaneTree := .node [.node [.node []]]

/-- The four-vertex plane path. -/
private abbrev path4 : PlaneTree := .node [.node [.node [.node []]]]

/-- The three-vertex root star. -/
private abbrev star3 : PlaneTree := .node [.node [], .node []]

/-- The size-three path whose middle vertex has left-corner label one. -/
private def decoratedPath3 : DecoratedPlaneTree 3 :=
  ⟨⟨path3, by decide⟩, ⟨fun i => if i.1 = 1 then 1 else 0, by decide⟩⟩

/-- Fibre cardinalities at size three: two path embeddings and one star embedding. -/
private theorem card_shapeFiber_three :
    (shapeFiber (n := 3) (by norm_num) path3).card = 2 ∧
      (shapeFiber (n := 3) (by norm_num) star3).card = 1 := by
  constructor
  · rw [card_shapeFiber (by norm_num) (by decide)]
    decide
  · rw [card_shapeFiber (by norm_num) (by decide)]
    decide

private theorem planeTree_size_one_cases (t : PlaneTree) (ht : t.size = 1) :
    t = .node [] := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons u us =>
      have hu := PlaneTree.size_pos u
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem planeTree_size_two_cases (t : PlaneTree) (ht : t.size = 2) :
    t = .node [.node []] := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons u us =>
      cases us with
      | nil =>
        have hu : u.size = 1 := by simp at ht; omega
        rw [planeTree_size_one_cases u hu]
      | cons v vs =>
        have hu := PlaneTree.size_pos u
        have hv := PlaneTree.size_pos v
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        omega

private theorem planeTree_size_three_cases (t : PlaneTree) (ht : t.size = 3) :
    t = path3 ∨ t = star3 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons u us =>
      cases us with
      | nil =>
        have hu : u.size = 2 := by simp at ht; omega
        exact Or.inl (congrArg (fun v => PlaneTree.node [v]) (planeTree_size_two_cases u hu))
      | cons v vs =>
        cases vs with
        | nil =>
          have hu := PlaneTree.size_pos u
          have hv := PlaneTree.size_pos v
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil, add_zero] at ht
          right
          rw [planeTree_size_one_cases u (by omega), planeTree_size_one_cases v (by omega)]
        | cons w ws =>
          have hu := PlaneTree.size_pos u
          have hv := PlaneTree.size_pos v
          have hw := PlaneTree.size_pos w
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          omega

private def sizeFourShape : Fin 5 → PlaneTree :=
  ![path4, .node [.node [.node [], .node []]], .node [.node [.node []], .node []],
    .node [.node [], .node [.node []]], .node [.node [], .node [], .node []]]

private theorem planeTree_size_four_cases (t : PlaneTree) (ht : t.size = 4) :
    ∃ i, t = sizeFourShape i := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons u us =>
      cases us with
      | nil =>
        have hu : u.size = 3 := by simp at ht; omega
        rcases planeTree_size_three_cases u hu with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      | cons v vs =>
        have hu := PlaneTree.size_pos u
        have hv := PlaneTree.size_pos v
        cases vs with
        | nil =>
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil, add_zero] at ht
          by_cases h : u.size = 1
          · rw [planeTree_size_one_cases u h, planeTree_size_two_cases v (by omega)]
            exact ⟨3, rfl⟩
          · rw [planeTree_size_two_cases u (by omega), planeTree_size_one_cases v (by omega)]
            exact ⟨2, rfl⟩
        | cons w ws =>
          have hw := PlaneTree.size_pos w
          cases ws with
          | nil =>
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
              List.sum_nil, add_zero] at ht
            rw [planeTree_size_one_cases u (by omega), planeTree_size_one_cases v (by omega),
              planeTree_size_one_cases w (by omega)]
            exact ⟨4, rfl⟩
          | cons x xs =>
            have hx := PlaneTree.size_pos x
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
            omega

/-- The five plane shapes of size four carry `12 = #NC₄` corner vectors. -/
private theorem sum_card_leftCornerChoices_four :
    (leftCornerChoices path4 4).card +
      (leftCornerChoices (.node [.node [.node [], .node []]]) 4).card +
      (leftCornerChoices (.node [.node [.node []], .node []]) 4).card +
      (leftCornerChoices (.node [.node [], .node [.node []]]) 4).card +
      (leftCornerChoices (.node [.node [], .node [], .node []]) 4).card = 12 ∧
    Fintype.card (NoncrossingTree 4) = 12 := by
  constructor
  · simp only [leftCornerChoices, Fintype.card_piFinset]
    decide
  · classical
    let fib (i : Fin 5) : Finset (NoncrossingTree 4) := shapeFiber (by decide) (sizeFourShape i)
    have hsize : ∀ i, (sizeFourShape i).size = 4 := by decide
    have hinj : Function.Injective sizeFourShape := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [sizeFourShape]
    have hcover : (Finset.univ : Finset (Fin 5)).biUnion fib = Finset.univ := by
      ext θ
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        obtain ⟨i, hi⟩ := planeTree_size_four_cases _ (size_shape (by decide) θ)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          simpa [fib, shapeFiber] using hi⟩
    have hdis : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint fib := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro θ hθi hθj
      have hi : shape (by decide) θ = sizeFourShape i := by simpa [fib, shapeFiber] using hθi
      have hj : shape (by decide) θ = sizeFourShape j := by simpa [fib, shapeFiber] using hθj
      exact hij (hinj (hi.symm.trans hj))
    have hc (i : Fin 5) : (fib i).card =
        ∏ j : Fin 4, if j.1 = 0 then 1 else (sizeFourShape i).degrees.getD j.1 0 + 1 :=
      card_shapeFiber (by decide) (hsize i)
    change (Finset.univ : Finset (NoncrossingTree 4)).card = 12
    rw [← hcover, Finset.card_biUnion hdis]
    simp only [hc]
    decide

/-- Both corner vectors of the size-three path have mass one half. -/
private theorem uniformLeftCornerLaw_path3 :
    uniformLeftCornerLaw path3 3 {![0, 0, 0]} = 2⁻¹ ∧
      uniformLeftCornerLaw path3 3 {![0, 1, 0]} = 2⁻¹ ∧
      uniformLeftCornerLaw path3 3 {![0, 2, 0]} = 0 := by
  have h₀ : ![0, 0, 0] ∈ leftCornerChoices path3 3 := by decide
  have h₁ : ![0, 1, 0] ∈ leftCornerChoices path3 3 := by decide
  have h₂ : ![0, 2, 0] ∉ leftCornerChoices path3 3 := by decide
  have hc : (leftCornerChoices path3 3).card = 2 := by
    rw [leftCornerChoices, Fintype.card_piFinset]
    decide
  simp [uniformLeftCornerLaw, h₀, h₁, h₂, hc]

/-- The decorated size-three fixture checks the clock, both integer bounds, the geometric left
count, the left-subtree size, and the exact first hit. -/
private theorem decoratedPath3_geometry :
    (vertexClock (by decide) decoratedPath3 (1 : Fin 3) : ℕ) = 2 ∧
      descendantCount decoratedPath3 (1 : Fin 3) = 1 ∧
      maxChildSubtreeSize decoratedPath3 (1 : Fin 3) = 1 ∧
      (((vertexClock (by decide) decoratedPath3 (1 : Fin 3) : ℕ) : ℤ) - 1).natAbs ≤ 3 ∧
      min (((vertexClock (by decide) decoratedPath3 (1 : Fin 3) : ℕ) : ℤ) - 1).natAbs
        (((vertexClock (by decide) decoratedPath3 (1 : Fin 3) : ℕ) : ℤ) -
          ((1 : ℤ) + descendantCount decoratedPath3 (1 : Fin 3))).natAbs ≤ 2 ∧
      leftCount (by decide) (leftCornerInverse (by decide) decoratedPath3) (1 : Fin 3) = 1 ∧
      leftSubtreeSize decoratedPath3 (1 : Fin 3) = 1 ∧
      foldedBefore decoratedPath3 (vertexAddress decoratedPath3 (1 : Fin 3)) = 0 ∧
      IsLeast {j : ℕ | 2 ≤ j ∧
        ((decoratedPath3.1.1.increments.take j).sum : ℤ) =
          (decoratedPath3.1.1.increments.take 2).sum -
            (decoratedPath3.2.1 (1 : Fin 3) : ℤ)} 3 := by
  have hc : (vertexClock (by decide) decoratedPath3 (1 : Fin 3) : ℕ) = 2 := by
    rw [vertexClock_val]
    decide
  have hleft : leftCount (by decide) (leftCornerInverse (by decide) decoratedPath3)
      (1 : Fin 3) = 1 := by
    change (noncrossingTreeEquiv_decoratedPlaneTree (by decide)
      (leftCornerInverse (by decide) decoratedPath3)).2.1 (1 : Fin 3) = 1
    rw [noncrossingTreeEquiv_leftCornerInverse]
    decide
  have hS : descendantCount decoratedPath3 (1 : Fin 3) = 1 := by decide
  have hM : maxChildSubtreeSize decoratedPath3 (1 : Fin 3) = 1 := by decide
  rw [hc, hleft, hS, hM]
  refine ⟨rfl, rfl, rfl, by decide, by decide, rfl, by decide, by decide, ?_⟩
  exact isLeast_leftCornerHit decoratedPath3 (1 : Fin 3)

/-- All four joint corner atoms of the size-four path have mass one quarter when evaluated
through the embedding-to-corners pushforward. -/
private theorem uniformEmbedding_path4_jointAtoms :
    ((uniformEmbeddingLaw (by decide) path4).map
      (fun θ => (leftCorners (by decide) θ).1)) {![0, 0, 0, 0]} = 4⁻¹ ∧
    ((uniformEmbeddingLaw (by decide) path4).map
      (fun θ => (leftCorners (by decide) θ).1)) {![0, 0, 1, 0]} = 4⁻¹ ∧
    ((uniformEmbeddingLaw (by decide) path4).map
      (fun θ => (leftCorners (by decide) θ).1)) {![0, 1, 0, 0]} = 4⁻¹ ∧
    ((uniformEmbeddingLaw (by decide) path4).map
      (fun θ => (leftCorners (by decide) θ).1)) {![0, 1, 1, 0]} = 4⁻¹ := by
  have hmap := map_leftCorners_uniformEmbeddingLaw (n := 4) (t := path4) (by decide) (by decide)
  have h₀ : ![0, 0, 0, 0] ∈ leftCornerChoices path4 4 := by decide
  have h₁ : ![0, 0, 1, 0] ∈ leftCornerChoices path4 4 := by decide
  have h₂ : ![0, 1, 0, 0] ∈ leftCornerChoices path4 4 := by decide
  have h₃ : ![0, 1, 1, 0] ∈ leftCornerChoices path4 4 := by decide
  have hc : (leftCornerChoices path4 4).card = 4 := by
    rw [leftCornerChoices, Fintype.card_piFinset]
    decide
  simp [hmap, uniformLeftCornerLaw, h₀, h₁, h₂, h₃, hc]

/-- Three exact quantile corners at `k = 2`. -/
private theorem quantileCorner_two :
    quantileCorner 2 0 = 0 ∧ quantileCorner 2 ⟨1 / 2, by norm_num, by norm_num⟩ = 1 ∧
      quantileCorner 2 1 = 2 := by
  norm_num [quantileCorner, Nat.floor_eq_iff]

/-- The size-one coding is the root point and the size-two coding is exactly the compact coded
by the two orientations of the diameter. -/
private theorem noncrossingTreeCompacts_small :
    (∀ θ : NoncrossingTree 1, noncrossingTreeCompacts θ = codedCompactsOfRelation ∅) ∧
      ∀ θ : NoncrossingTree 2, noncrossingTreeCompacts θ =
        codedCompactsOfRelation
          ({(clockTime (0 : Fin 2), clockTime (1 : Fin 2)),
            (clockTime (1 : Fin 2), clockTime (0 : Fin 2))} :
            Set (unitInterval × unitInterval)) := by
  constructor
  · intro θ
    change codedCompactsOfRelation (noncrossingTreeChordRelation θ) = _
    congr 1
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨a, b, hab, _⟩
    exact θ.noLoops _ hab (Sym2.mk_isDiag_iff.mpr (Subsingleton.elim a b))
  · intro θ
    have hAdj := θ.isTree.connected.preconnected.exists_adj_of_nontrivial (0 : Fin 2)
    obtain ⟨b, hb⟩ := hAdj
    obtain ⟨hmem, hne⟩ :=
      (SimpleGraph.fromEdgeSet_adj (↑θ.edges : Set (Sym2 (Fin 2)))).mp hb
    have hb1 : b = 1 := by
      fin_cases b <;> simp_all
    subst b
    have hmem' : s((0 : Fin 2), (1 : Fin 2)) ∈ θ.edges := hmem
    have hmem'' : s((1 : Fin 2), (0 : Fin 2)) ∈ θ.edges := Sym2.eq_swap ▸ hmem'
    change codedCompactsOfRelation (noncrossingTreeChordRelation θ) = _
    congr 1
    ext p
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      have hne' : a ≠ b := fun h => θ.noLoops _ hab (Sym2.mk_isDiag_iff.mpr h)
      fin_cases a <;> fin_cases b <;> simp_all
    · intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨0, 1, hmem', rfl⟩
      · exact ⟨1, 0, hmem'', rfl⟩

/-- Positive size tails supply admissible sizes `q k ≥ k`; criticality and nondegeneracy alone
do not justify taking `q k = k + 1`. -/
private theorem exists_stableDomain_admissibleSizes_three_halves :
    ∃ (μ : PMF ℕ) (B : ℕ → ℝ) (q : ℕ → ℕ),
      StableDomain μ (3 / 2) B ∧ Tendsto q atTop atTop ∧
        (∀ k, k ≤ q k) ∧ ∀ k, Admissible μ (q k) := by
  classical
  obtain ⟨μ, B, h⟩ := exists_stableDomain (θ := 3 / 2) (by norm_num)
  have hcrit : ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
    rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      h.critical.le
  have hne : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using
      h.nondegenerate
  have hfinite :
      (LocallyFinite.bienaymeLaw μ.toMeasure) {T | ¬ LocallyFinite.FiniteVertices T} = 0 :=
    LocallyFinite.ae_finiteVertices_bienaymeLaw μ.toMeasure hcrit hne
  have hex (k : ℕ) : ∃ n ≥ k, Admissible μ n := by
    by_contra! hzero
    have htail := DiscreteForest.bienaymeLaw_sizeGeEvent_ne_zero μ h.critical h.nondegenerate k
    apply htail
    refine measure_mono_null (t :=
      {T | ¬ LocallyFinite.FiniteVertices T} ∪
        ⋃ n : Set.Ici k, LocallyFinite.sizeEvent n.1) ?_ ?_
    · intro T hT
      rcases hT with hinfinite | hsize
      · exact Or.inl hinfinite
      · by_cases hf : LocallyFinite.FiniteVertices T
        · exact Or.inr (Set.mem_iUnion.2
            ⟨⟨_, hsize⟩, hf, rfl⟩)
        · exact Or.inl hf
    · exact measure_union_null hfinite (measure_iUnion_null fun n => not_not.mp (hzero n.1 n.2))
  choose q hq hqa using hex
  exact ⟨μ, B, q, h, tendsto_atTop_mono hq tendsto_id, hq, hqa⟩

/-- The main theorem at `α = 3/2` for any stable-domain witness. -/
private theorem tendsto_uniformlyEmbeddedTreeLaw_three_halves {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ (3 / 2) B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => uniformlyEmbeddedTreeLaw μ (q k)) atTop
      (𝓝 (uniformStableTriangulationLaw (3 / 2))) :=
  tendsto_uniformlyEmbeddedTreeLaw h (by norm_num) hqtop hq


end

end BGW.Laminations
