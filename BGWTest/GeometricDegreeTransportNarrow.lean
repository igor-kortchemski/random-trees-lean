/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.GeometricDegrees

/-! Concrete checks of parity degrees, collapse statistics, output-leaf exclusion, degenerate sizes,
and the finite size-conditioned laws transported by the Janson–Stefánsson collapse. -/

@[expose] public section

open scoped ENNReal NNReal

namespace BGWTest

open BGW.Multitype.TwoType

private abbrev leaf : BGW.PlaneTree := BGW.PlaneTree.leaf
private abbrev node : List BGW.PlaneTree → BGW.PlaneTree := BGW.PlaneTree.node

private def sizeTwo : BGW.PlaneTree := node [leaf]
private def twoOdd : BGW.PlaneTree := node [leaf, leaf]
private def evenPath : BGW.PlaneTree := node [node [leaf]]
private def sizeFour : BGW.PlaneTree := node [node [leaf, leaf]]
private def depthFive : BGW.PlaneTree := node [node [node [leaf, leaf]]]

private def phiZero (k : ℕ) : ℕ := if k = 0 then 1 else 0
private def phiOne (k : ℕ) : ℕ := if k = 1 then 1 else 0
private def phiTwo (k : ℕ) : ℕ := if k = 2 then 1 else 0

example : parityDegrees leaf = ([0], []) := by simp
example : ((parityDegrees leaf).2.map phiZero).sum = 0 := rfl
example : (leaf.degrees.map (degreeShift phiZero)).sum = 0 := rfl
example : List.Perm (jsCollapseEven leaf).degrees
    ((parityDegrees leaf).2.map (· + 1) ++ List.replicate (parityDegrees leaf).1.length 0) :=
  perm_degrees_jsCollapseEven leaf
example : (jsCollapseEven leaf).degrees.count 0 = (parityDegrees leaf).1.length :=
  count_zero_degrees_jsCollapseEven leaf
example (k : ℕ) : (jsCollapseEven leaf).degrees.count (k + 1) =
    (parityDegrees leaf).2.count k := count_succ_degrees_jsCollapseEven leaf k
example {M : Type*} [AddCommMonoid M] (φ : ℕ → M) :
    ((jsCollapseEven leaf).degrees.map (degreeShift φ)).sum =
      ((parityDegrees leaf).2.map φ).sum := sum_map_degreeShift_jsCollapseEven φ leaf

example : parityDegrees sizeTwo = ([1], [0]) := rfl
example : parityDegrees twoOdd = ([2], [0, 0]) := rfl
example : parityDegrees evenPath = ([1, 0], [1]) := rfl
example : parityDegrees sizeFour = ([1, 0, 0], [2]) := rfl
example : parityDegrees depthFive = ([1, 2], [1, 0, 0]) := rfl

example : (jsCollapseEven sizeTwo).degrees = [1, 0] := rfl
example : (jsCollapseEven twoOdd).degrees = [1, 1, 0] := rfl
example : (jsCollapseEven evenPath).degrees = [2, 0, 0] := rfl
example : (jsCollapseEven sizeFour).degrees = [3, 0, 0, 0] := rfl
example : jsCollapseEven depthFive = node [node [node [leaf]], leaf] := rfl
example : (jsCollapseEven depthFive).degrees = [2, 1, 1, 0, 0] := rfl

example : (jsCollapseEven sizeTwo).degrees.count 0 = 1 := rfl
example : (jsCollapseEven sizeTwo).degrees.count 1 = 1 := rfl
example : (jsCollapseEven sizeTwo).degrees.count 2 = 0 := rfl
example : (jsCollapseEven twoOdd).degrees.count 0 = 1 := rfl
example : (jsCollapseEven twoOdd).degrees.count 1 = 2 := rfl
example : (jsCollapseEven twoOdd).degrees.count 2 = 0 := rfl
example : (jsCollapseEven evenPath).degrees.count 0 = 2 := rfl
example : (jsCollapseEven evenPath).degrees.count 1 = 0 := rfl
example : (jsCollapseEven evenPath).degrees.count 2 = 1 := rfl
example : (jsCollapseEven sizeFour).degrees.count 0 = 3 := rfl
example : (jsCollapseEven sizeFour).degrees.count 1 = 0 := rfl
example : (jsCollapseEven sizeFour).degrees.count 2 = 0 := rfl
example : ((parityDegrees sizeTwo).2.count 0) = 1 := rfl
example : ((parityDegrees twoOdd).2.count 0) = 2 := rfl
example : ((parityDegrees evenPath).2.count 1) = 1 := rfl
example : ((parityDegrees sizeFour).2.count 2) = 1 := rfl

example : degreeShift phiZero 0 = 0 := by simp
example (k : ℕ) : degreeShift phiOne (k + 1) = phiOne k := by simp

/-- Both sides of the statistic transport, for `φ₀`, `φ₁` and the degree-two indicator `φ₂`, on
the four trees of sizes two, three (two) and four: the odd-vertex sum and the shifted sum over the
collapsed tree, both equal to the stated value. -/
private abbrev bothSides (φ : ℕ → ℕ) (t : BGW.PlaneTree) (v : ℕ) : Prop :=
  ((parityDegrees t).2.map φ).sum = v ∧
    ((jsCollapseEven t).degrees.map (degreeShift φ)).sum = v

example : bothSides phiZero sizeTwo 1 := ⟨rfl, rfl⟩
example : bothSides phiOne sizeTwo 0 := ⟨rfl, rfl⟩
example : bothSides phiTwo sizeTwo 0 := ⟨rfl, rfl⟩
example : bothSides phiZero twoOdd 2 := ⟨rfl, rfl⟩
example : bothSides phiOne twoOdd 0 := ⟨rfl, rfl⟩
example : bothSides phiTwo twoOdd 0 := ⟨rfl, rfl⟩
example : bothSides phiZero evenPath 0 := ⟨rfl, rfl⟩
example : bothSides phiOne evenPath 1 := ⟨rfl, rfl⟩
example : bothSides phiTwo evenPath 0 := ⟨rfl, rfl⟩
example : bothSides phiZero sizeFour 0 := ⟨rfl, rfl⟩
example : bothSides phiOne sizeFour 0 := ⟨rfl, rfl⟩
example : bothSides phiTwo sizeFour 1 := ⟨rfl, rfl⟩
example : ((parityDegrees depthFive).2.map phiZero).sum = 2 := rfl
example : ((jsCollapseEven depthFive).degrees.map (degreeShift phiZero)).sum = 2 := rfl
example : ((parityDegrees depthFive).2.map phiOne).sum = 1 := rfl
example : ((jsCollapseEven depthFive).degrees.map (degreeShift phiOne)).sum = 1 := rfl

example : jsExpandEven twoOdd = evenPath := rfl
example {M : Type*} [AddCommMonoid M] (φ : ℕ → M) :
    ((parityDegrees (jsExpandEven twoOdd)).2.map φ).sum =
      (twoOdd.degrees.map (degreeShift φ)).sum :=
  sum_map_parityDegrees_jsExpandEven φ twoOdd
example : ((parityDegrees (jsExpandEven twoOdd)).2.map phiOne).sum = 1 := rfl
example : (twoOdd.degrees.map (degreeShift phiOne)).sum = 1 := rfl

-- Output-leaf exclusion: the naive statistic `Σ φ₀(k - 1)` over the collapsed tree counts the
-- output leaves (`φ₀(0 - 1) = φ₀ 0 = 1`), so it differs from the odd-vertex statistic.
example : ((jsCollapseEven twoOdd).degrees.map fun k => phiZero (k - 1)).sum = 3 := rfl
example : ((parityDegrees twoOdd).2.map phiZero).sum = 2 := rfl
example : ((jsCollapseEven twoOdd).degrees.map fun k => phiZero (k - 1)).sum ≠
    ((parityDegrees twoOdd).2.map phiZero).sum := by decide
example : ((jsCollapseEven evenPath).degrees.map fun k => phiZero (k - 1)).sum = 2 := rfl
example : ((parityDegrees evenPath).2.map phiZero).sum = 0 := rfl
example : ((jsCollapseEven evenPath).degrees.map fun k => phiZero (k - 1)).sum ≠
    ((parityDegrees evenPath).2.map phiZero).sum := by decide

private theorem tree_eq_leaf_of_size_one {t : BGW.PlaneTree} (h : t.size = 1) : t = leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ts =>
      have hs := BGW.PlaneTree.size_pos s
      simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at h
      omega

private theorem tree_eq_sizeTwo_of_size_two {t : BGW.PlaneTree} (h : t.size = 2) :
    t = sizeTwo := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at h
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 1 := by
          simp only [BGW.PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at h
          omega
        rw [tree_eq_leaf_of_size_one hs]
        rfl
      | cons u ts =>
        have hs := BGW.PlaneTree.size_pos s
        have hu := BGW.PlaneTree.size_pos u
        simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at h
        omega

private theorem tree_size_three_eq (t : BGW.PlaneTree) (h : t.size = 3) :
    t = twoOdd ∨ t = evenPath := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at h
    | cons s ts =>
      cases ts with
      | nil =>
        right
        have hs : s.size = 2 := by
          simp only [BGW.PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at h
          omega
        exact congrArg (fun u => node [u]) (tree_eq_sizeTwo_of_size_two hs)
      | cons u ts =>
        cases ts with
        | nil =>
          have hs := BGW.PlaneTree.size_pos s
          have hu := BGW.PlaneTree.size_pos u
          have hs1 : s.size = 1 := by
            simp only [BGW.PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at h
            omega
          have hu1 : u.size = 1 := by
            simp only [BGW.PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at h
            omega
          rw [tree_eq_leaf_of_size_one hs1, tree_eq_leaf_of_size_one hu1]
          exact Or.inl rfl
        | cons v ts =>
          have hs := BGW.PlaneTree.size_pos s
          have hu := BGW.PlaneTree.size_pos u
          have hv := BGW.PlaneTree.size_pos v
          simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at h
          omega

private def twoOddCell : SizeCell .even 3 := ⟨⟨twoOdd, .even⟩, rfl, rfl⟩
private def evenPathCell : SizeCell .even 3 := ⟨⟨evenPath, .even⟩, rfl, rfl⟩
private def twoOddOneCell : {t : BGW.PlaneTree // t.size = 3} := ⟨twoOdd, rfl⟩
private def evenPathOneCell : {t : BGW.PlaneTree // t.size = 3} := ⟨evenPath, rfl⟩

private theorem sizeCell_even_three_eq (t : SizeCell .even 3) :
    t = twoOddCell ∨ t = evenPathCell := by
  rcases tree_size_three_eq t.1.tree t.2.2 with h | h
  · left
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact h
    · exact t.2.1
  · right
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact h
    · exact t.2.1

private theorem oneCell_three_eq (t : {t : BGW.PlaneTree // t.size = 3}) :
    t = twoOddOneCell ∨ t = evenPathOneCell := by
  rcases tree_size_three_eq t.1 t.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

private theorem map_eq_pure_of_constant {α M : Type*} (p : PMF α) (f : α → M) (m : M)
    (h : ∀ x, f x = m) : p.map f = PMF.pure m := by
  have hf : f = Function.const α m := funext h
  rw [hf, PMF.map_const]

example {M : Type*} [AddCommMonoid M] (φ : ℕ → M) (a b : ℝ≥0) (μ : ℕ → ℝ≥0)
    (ha : 0 < a) :
    ∃ h : 0 < ∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t,
      ∃ h' : ∑ t : {t : BGW.PlaneTree // t.size = 1},
          BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 ≠ 0,
        ((sizePMF (geometricWeights a b μ) .even 1 h).map
            (fun t => ((parityDegrees t.1.tree).2.map φ).sum) = PMF.pure 0) ∧
        ((BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring a b μ) 1 h').map
            (fun t => (t.1.degrees.map (degreeShift φ)).sum) = PMF.pure 0) := by
  classical
  have hpos : 0 < ∑ t : SizeCell .even 1, twoTypeWeight (geometricWeights a b μ) t := by
    have hmem : (⟨⟨leaf, .even⟩, rfl, rfl⟩ : SizeCell .even 1) ∈ Finset.univ :=
      Finset.mem_univ _
    have hw : 0 < twoTypeWeight (geometricWeights a b μ)
        (⟨⟨leaf, .even⟩, rfl, rfl⟩ : SizeCell .even 1) := by
      change 0 < (parityWeights (geometricWeights a b μ .even)
        (geometricWeights a b μ .odd) leaf).1
      rw [show leaf = node [] from rfl, parityWeights_even_node]
      simpa [geometricWeights] using ha
    exact hw.trans_le (Finset.single_le_sum
      (f := fun t : SizeCell .even 1 => twoTypeWeight (geometricWeights a b μ) t)
      (fun _ _ => bot_le) hmem)
  have hne := (sum_weight_jsReducedOffspring_pos_iff a b μ 1).1 hpos
  refine ⟨hpos, hne, map_eq_pure_of_constant _ _ 0 ?_, map_eq_pure_of_constant _ _ 0 ?_⟩
  · intro t
    have ht : t.1.tree = leaf := tree_eq_leaf_of_size_one t.2.2
    change ((parityDegrees t.1.tree).2.map φ).sum = 0
    rw [ht, parityDegrees_leaf]
    rfl
  · intro t
    have ht : t.1 = leaf := tree_eq_leaf_of_size_one t.2
    change (t.1.degrees.map (degreeShift φ)).sum = 0
    rw [ht]
    simp [degreeShift, BGW.PlaneTree.leaf]

private theorem sizeZero_left (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (φ : ℕ → ℝ≥0∞) :
    (∑ t : SizeCell .even 0, (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞) *
        ((parityDegrees t.1.tree).2.map φ).sum) = 0 := by
  classical
  have hempty : (Finset.univ : Finset (SizeCell .even 0)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro t _
    have hp := BGW.PlaneTree.size_pos t.1.tree
    have hz : t.1.tree.size = 0 := t.2.2
    omega
  rw [hempty]
  simp

private theorem twoOddCell_ne_evenPathCell : twoOddCell ≠ evenPathCell := by
  intro h
  have ht : twoOdd = evenPath := congrArg (fun t : SizeCell .even 3 => t.1.tree) h
  have hd : ([2, 0, 0] : List ℕ) = [1, 1, 0] := congrArg BGW.PlaneTree.degrees ht
  simp at hd

private theorem twoOddOneCell_ne_evenPathOneCell : twoOddOneCell ≠ evenPathOneCell := by
  intro h
  have ht : twoOdd = evenPath := congrArg Subtype.val h
  have hd : ([2, 0, 0] : List ℕ) = [1, 1, 0] := congrArg BGW.PlaneTree.degrees ht
  simp at hd

private theorem sum_sizeCell_three {M : Type*} [AddCommMonoid M]
    (f : SizeCell .even 3 → M) : ∑ t, f t = f twoOddCell + f evenPathCell := by
  classical
  have hu : (Finset.univ : Finset (SizeCell .even 3)) = {twoOddCell, evenPathCell} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact sizeCell_even_three_eq t
  rw [hu, Finset.sum_pair twoOddCell_ne_evenPathCell]

private theorem sum_oneCell_three {M : Type*} [AddCommMonoid M]
    (f : {t : BGW.PlaneTree // t.size = 3} → M) :
    ∑ t, f t = f twoOddOneCell + f evenPathOneCell := by
  classical
  have hu : (Finset.univ : Finset {t : BGW.PlaneTree // t.size = 3}) =
      {twoOddOneCell, evenPathOneCell} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact oneCell_three_eq t
  rw [hu, Finset.sum_pair twoOddOneCell_ne_evenPathOneCell]

private theorem geometric_leaf_weights (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    (parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) leaf).1 = a ∧
      (parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) leaf).2 =
        μ 0 := by
  constructor
  · rw [show leaf = node [] from rfl, parityWeights_even_node]
    simp [geometricWeights]
  · rw [show leaf = node [] from rfl, parityWeights_odd_node]
    simp [geometricWeights]

private theorem weight_twoOdd_formula (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    twoTypeWeight (geometricWeights a b μ) twoOddCell = a * b ^ 2 * (μ 0 * μ 0) := by
  change (parityWeights (geometricWeights a b μ .even)
    (geometricWeights a b μ .odd) twoOdd).1 = _
  rw [show twoOdd = node [leaf, leaf] from rfl, parityWeights_even_node]
  simp only [(geometric_leaf_weights a b μ).2, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.length_cons, List.length_nil, mul_one, geometricWeights]

private theorem weight_evenPath_formula (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    twoTypeWeight (geometricWeights a b μ) evenPathCell = a * b * (μ 1 * a) := by
  change (parityWeights (geometricWeights a b μ .even)
    (geometricWeights a b μ .odd) evenPath).1 = _
  rw [show evenPath = node [sizeTwo] from rfl, parityWeights_even_node]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show sizeTwo = node [leaf] from rfl, parityWeights_odd_node]
  simp only [(geometric_leaf_weights a b μ).1, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.length_cons, List.length_nil, mul_one, zero_add, pow_one,
    geometricWeights]

private noncomputable def muHalf : ℕ → ℝ≥0
  | 0 => 1 / 2
  | 1 => 1 / 2
  | _ => 0

private noncomputable def muDeltaOne : ℕ → ℝ≥0
  | 0 => 0
  | 1 => 1
  | _ => 0

private theorem weight_twoOdd_half :
    twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) twoOddCell = 1 / 32 := by
  rw [weight_twoOdd_formula]
  norm_num [muHalf]

private theorem weight_evenPath_half :
    twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) evenPathCell = 1 / 16 := by
  rw [weight_evenPath_formula]
  norm_num [muHalf]

private theorem reducedWeight_twoOdd_half :
    BGW.PlaneTree.weight
      (fun k => (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)) twoOdd =
        ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
  change (([2, 0, 0].map fun k =>
    (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)).prod) =
      ((1 / 16 : ℝ≥0) : ℝ≥0∞)
  have h : jsReducedOffspring (1 / 2) (1 / 2) muHalf 2 *
      (jsReducedOffspring (1 / 2) (1 / 2) muHalf 0 *
        jsReducedOffspring (1 / 2) (1 / 2) muHalf 0) = 1 / 16 := by
    norm_num [jsReducedOffspring, muHalf]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact_mod_cast h

private theorem reducedWeight_evenPath_half :
    BGW.PlaneTree.weight
      (fun k => (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)) evenPath =
        ((1 / 32 : ℝ≥0) : ℝ≥0∞) := by
  change (([1, 1, 0].map fun k =>
    (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)).prod) =
      ((1 / 32 : ℝ≥0) : ℝ≥0∞)
  have h : jsReducedOffspring (1 / 2) (1 / 2) muHalf 1 *
      (jsReducedOffspring (1 / 2) (1 / 2) muHalf 1 *
        jsReducedOffspring (1 / 2) (1 / 2) muHalf 0) = 1 / 32 := by
    norm_num [jsReducedOffspring, muHalf]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact_mod_cast h

private theorem totalWeight_half :
    (∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t) = 3 / 32 := by
  rw [sum_sizeCell_three, weight_twoOdd_half, weight_evenPath_half]
  norm_num

private theorem normalizers_half :
    (0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t) ∧
      (∑ t : {t : BGW.PlaneTree // t.size = 3},
        BGW.PlaneTree.weight
          (fun k => (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)) t.1 ≠ 0) := by
  have h : 0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t := by
    rw [totalWeight_half]
    norm_num
  exact ⟨h, (sum_weight_jsReducedOffspring_pos_iff (1 / 2) (1 / 2) muHalf 3).1 h⟩

private theorem half_input_map_apply
    (h : 0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t)
    (φ : ℕ → ℕ) (y : ℕ) :
    (sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
        (fun t => ((parityDegrees t.1.tree).2.map φ).sum) y =
      (if y = ((parityDegrees twoOdd).2.map φ).sum then
          (twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) twoOddCell : ℝ≥0∞) /
            (↑(∑ t : SizeCell .even 3,
              twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t) : ℝ≥0∞)
        else 0) +
      (if y = ((parityDegrees evenPath).2.map φ).sum then
          (twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) evenPathCell : ℝ≥0∞) /
            (↑(∑ t : SizeCell .even 3,
              twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t) : ℝ≥0∞)
        else 0) := by
  classical
  rw [PMF.map_apply, tsum_fintype, sum_sizeCell_three, sizePMF_apply, sizePMF_apply]
  simp [twoOddCell, evenPathCell]

private theorem enn_32_div : (32⁻¹ : ℝ≥0∞) / (3 / 32) = 3⁻¹ := by
  have hq : (1 / 32 : ℝ≥0) / (3 / 32) = 1 / 3 := by norm_num
  have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hq
  simpa [ENNReal.coe_div, ENNReal.coe_mul] using hc

private theorem enn_16_div : (16⁻¹ : ℝ≥0∞) / (3 / 32) = 2 / 3 := by
  have hq : (1 / 16 : ℝ≥0) / (3 / 32) = 2 / 3 := by norm_num
  have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hq
  simpa [ENNReal.coe_div, ENNReal.coe_mul] using hc

private theorem enn_32_mul_two : (32⁻¹ : ℝ≥0∞) * 2 = 16⁻¹ := by
  have hq : (1 / 32 : ℝ≥0) * 2 = 1 / 16 := by norm_num
  have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hq
  simpa [ENNReal.coe_div, ENNReal.coe_mul] using hc

private theorem half_law_values
    (h : 0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t)
    (h' : ∑ t : {t : BGW.PlaneTree // t.size = 3},
      BGW.PlaneTree.weight
        (fun k => (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)) t.1 ≠ 0) :
    ((sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
        (fun t => ((parityDegrees t.1.tree).2.map phiZero).sum) 2 = 1 / 3) ∧
    ((sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
        (fun t => ((parityDegrees t.1.tree).2.map phiZero).sum) 0 = 2 / 3) ∧
    ((BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring (1 / 2) (1 / 2) muHalf) 3 h').map
        (fun t => (t.1.degrees.map (degreeShift phiZero)).sum) 2 = 1 / 3) ∧
    ((BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring (1 / 2) (1 / 2) muHalf) 3 h').map
        (fun t => (t.1.degrees.map (degreeShift phiZero)).sum) 0 = 2 / 3) ∧
    ((sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
        (fun t => ((parityDegrees t.1.tree).2.map phiOne).sum) 0 = 1 / 3) ∧
    ((sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
        (fun t => ((parityDegrees t.1.tree).2.map phiOne).sum) 1 = 2 / 3) ∧
    ((BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring (1 / 2) (1 / 2) muHalf) 3 h').map
        (fun t => (t.1.degrees.map (degreeShift phiOne)).sum) 0 = 1 / 3) ∧
    ((BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring (1 / 2) (1 / 2) muHalf) 3 h').map
        (fun t => (t.1.degrees.map (degreeShift phiOne)).sum) 1 = 2 / 3) := by
  have htr0 := map_sizePMF_geometric_oddDegreeSum phiZero (1 / 2) (1 / 2) muHalf 3 h h'
  have htr1 := map_sizePMF_geometric_oddDegreeSum phiOne (1 / 2) (1 / 2) muHalf 3 h h'
  have v02 : (sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
      (fun t => ((parityDegrees t.1.tree).2.map phiZero).sum) 2 = 1 / 3 := by
    rw [half_input_map_apply, totalWeight_half, weight_twoOdd_half, weight_evenPath_half]
    norm_num [twoOddCell, evenPathCell, twoOdd, evenPath, sizeTwo, phiZero,
      parityDegrees_leaf]
    exact enn_32_div
  have v00 : (sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
      (fun t => ((parityDegrees t.1.tree).2.map phiZero).sum) 0 = 2 / 3 := by
    rw [half_input_map_apply, totalWeight_half, weight_twoOdd_half, weight_evenPath_half]
    norm_num [twoOddCell, evenPathCell, twoOdd, evenPath, sizeTwo, phiZero,
      parityDegrees_leaf]
    exact enn_16_div
  have v10 : (sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
      (fun t => ((parityDegrees t.1.tree).2.map phiOne).sum) 0 = 1 / 3 := by
    rw [half_input_map_apply, totalWeight_half, weight_twoOdd_half, weight_evenPath_half]
    norm_num [twoOddCell, evenPathCell, twoOdd, evenPath, sizeTwo, phiOne,
      parityDegrees_leaf]
    exact enn_32_div
  have v11 : (sizePMF (geometricWeights (1 / 2) (1 / 2) muHalf) .even 3 h).map
      (fun t => ((parityDegrees t.1.tree).2.map phiOne).sum) 1 = 2 / 3 := by
    rw [half_input_map_apply, totalWeight_half, weight_twoOdd_half, weight_evenPath_half]
    norm_num [twoOddCell, evenPathCell, twoOdd, evenPath, sizeTwo, phiOne,
      parityDegrees_leaf]
    exact enn_16_div
  refine ⟨v02, v00, ?_, ?_, v10, v11, ?_, ?_⟩
  · rw [← htr0]
    exact v02
  · rw [← htr0]
    exact v00
  · rw [← htr1]
    exact v10
  · rw [← htr1]
    exact v11

example :
    ((∑ t : SizeCell .even 3,
        (twoTypeWeight (geometricWeights (1 / 2) (1 / 2) muHalf) t : ℝ≥0∞) *
          ((parityDegrees t.1.tree).2.map (fun k => (phiZero k : ℝ≥0∞))).sum) = 1 / 16) ∧
      (∑ t : {t : BGW.PlaneTree // t.size = 3},
        BGW.PlaneTree.weight
            (fun k => (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)) t.1 *
          (t.1.degrees.map (degreeShift (fun k => (phiZero k : ℝ≥0∞)))).sum = 1 / 16) := by
  constructor
  · rw [sum_sizeCell_three, weight_twoOdd_half, weight_evenPath_half]
    norm_num [twoOddCell, evenPathCell, twoOdd, evenPath, sizeTwo, phiZero,
      parityDegrees_leaf]
    exact enn_32_mul_two
  · rw [sum_oneCell_three]
    change BGW.PlaneTree.weight
        (fun k => (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)) twoOdd *
          (twoOdd.degrees.map (degreeShift (fun k => (phiZero k : ℝ≥0∞)))).sum +
        BGW.PlaneTree.weight
          (fun k => (jsReducedOffspring (1 / 2) (1 / 2) muHalf k : ℝ≥0∞)) evenPath *
          (evenPath.degrees.map (degreeShift (fun k => (phiZero k : ℝ≥0∞)))).sum = 1 / 16
    rw [reducedWeight_twoOdd_half, reducedWeight_evenPath_half]
    norm_num [twoOdd, evenPath, sizeTwo, phiZero, degreeShift, BGW.PlaneTree.leaf]
    exact enn_32_mul_two

/-- The composed `λ = 1/2` instance: the actual normalizers feed the law values. -/
example := half_law_values normalizers_half.1 normalizers_half.2

private theorem map_eq_pure_of_support {α M : Type*} (p : PMF α) (f : α → M) (m : M)
    (h : ∀ x, p x ≠ 0 → f x = m) : p.map f = PMF.pure m := by
  classical
  have hsub : (p.map f).support ⊆ {m} := by
    rw [PMF.support_map]
    rintro y ⟨x, hx, rfl⟩
    exact Set.mem_singleton_iff.2 (h x hx)
  have hsupp : (p.map f).support = {m} := by
    apply Set.Subset.antisymm hsub
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    obtain ⟨z, hz⟩ := (p.map f).support_nonempty
    have hzm : z = m := by simpa using hsub hz
    rwa [← hzm]
  apply PMF.ext
  intro y
  by_cases hy : y = m
  · subst y
    have ho : (p.map f) m = 1 := ((p.map f).apply_eq_one_iff m).2 hsupp
    rw [ho, PMF.pure_apply_self]
  · have hz : (p.map f) y = 0 := ((p.map f).apply_eq_zero_iff y).2 (by
      rw [hsupp]
      simpa using hy)
    rw [hz]
    simp [PMF.pure_apply, hy]

private theorem deltaOne_law (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    ∃ h : 0 < ∑ t : SizeCell .even 3, twoTypeWeight (geometricWeights a b muDeltaOne) t,
      ∃ h' : ∑ t : {t : BGW.PlaneTree // t.size = 3},
          BGW.PlaneTree.weight
            (fun k => (jsReducedOffspring a b muDeltaOne k : ℝ≥0∞)) t.1 ≠ 0,
        ((sizePMF (geometricWeights a b muDeltaOne) .even 3 h).map
            (fun t => ((parityDegrees t.1.tree).2.map phiOne).sum) = PMF.pure 1) ∧
        ((BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring a b muDeltaOne) 3 h').map
            (fun t => (t.1.degrees.map (degreeShift phiOne)).sum) = PMF.pure 1) ∧
        sizePMF (geometricWeights a b muDeltaOne) .even 3 h twoOddCell = 0 := by
  classical
  have hmem : evenPathCell ∈ (Finset.univ : Finset (SizeCell .even 3)) := Finset.mem_univ _
  have hw : 0 < twoTypeWeight (geometricWeights a b muDeltaOne) evenPathCell := by
    rw [weight_evenPath_formula]
    simp only [muDeltaOne]
    positivity
  have h : 0 < ∑ t : SizeCell .even 3,
      twoTypeWeight (geometricWeights a b muDeltaOne) t :=
    hw.trans_le (Finset.single_le_sum
      (f := fun t : SizeCell .even 3 => twoTypeWeight (geometricWeights a b muDeltaOne) t)
      (fun _ _ => bot_le) hmem)
  have h' := (sum_weight_jsReducedOffspring_pos_iff a b muDeltaOne 3).1 h
  refine ⟨h, h', ?_, ?_, ?_⟩
  · apply map_eq_pure_of_support
    intro x hx
    rcases sizeCell_even_three_eq x with rfl | rfl
    · exfalso
      apply hx
      rw [sizePMF_apply, weight_twoOdd_formula]
      simp [muDeltaOne]
    · rfl
  · rw [← map_sizePMF_geometric_oddDegreeSum phiOne a b muDeltaOne 3 h h']
    apply map_eq_pure_of_support
    intro x hx
    rcases sizeCell_even_three_eq x with rfl | rfl
    · exfalso
      apply hx
      rw [sizePMF_apply, weight_twoOdd_formula]
      simp [muDeltaOne]
    · rfl
  · rw [sizePMF_apply, weight_twoOdd_formula]
    simp [muDeltaOne]

private theorem sizeZero_right (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (φ : ℕ → ℝ≥0∞) :
    (∑ t : {t : BGW.PlaneTree // t.size = 0},
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 *
        (t.1.degrees.map (degreeShift φ)).sum) = 0 := by
  classical
  have hempty : (Finset.univ : Finset {t : BGW.PlaneTree // t.size = 0}) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro t _
    have hp := BGW.PlaneTree.size_pos t.1
    have hz : t.1.size = 0 := t.2
    omega
  rw [hempty]
  simp

example (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (φ : ℕ → ℝ≥0∞) :
    (∑ t : SizeCell .even 0, (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞) *
        ((parityDegrees t.1.tree).2.map φ).sum) =
      ∑ t : {t : BGW.PlaneTree // t.size = 0},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 *
          (t.1.degrees.map (degreeShift φ)).sum := by
  rw [sizeZero_left, sizeZero_right]

end BGWTest
