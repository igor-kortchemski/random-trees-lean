/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.CountConditioning

/-!
# Narrow consumer for finite two-type count conditioning

Concrete small trees check the count, root-weight, shifted-root, and normalization interfaces.
Generic examples check the antidiagonal, empty-cell, tilt, and normalized-law APIs without any
local duplicate of those definitions.
-/

@[expose] public section

open scoped ENNReal NNReal
open scoped BGW.Multitype.TwoType

namespace BGWTest.CountConditioningNarrow

noncomputable section

open BGW.Multitype.TwoType

/-- A one-element path, used as the even-rooted singleton fixture. -/
private def evenLeaf : TwoTypeTree := ⟨BGW.PlaneTree.leaf, .even⟩

/-- A one-element path, used as the odd-rooted singleton fixture. -/
private def oddLeaf : TwoTypeTree := ⟨BGW.PlaneTree.leaf, .odd⟩

/-- The even-rooted path with three vertices. -/
private def evenPath : TwoTypeTree :=
  ⟨BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]], .even⟩

/-- The even-rooted tree with two odd leaves. -/
private def evenForkTwo : TwoTypeTree :=
  ⟨BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], .even⟩

example : count evenLeaf .even = 1 := by
  rw [evenLeaf, count_mk_even_even]
  rfl
example : count evenLeaf .odd = 0 := by
  rw [evenLeaf, count_mk_even_odd]
  rfl
example : count oddLeaf .even = 0 := by
  rw [oddLeaf, count_mk_odd_even]
  rfl
example : count oddLeaf .odd = 1 := by
  rw [oddLeaf, count_mk_odd_odd]
  rfl
example : count evenPath .even = 2 := by
  rw [evenPath, count_mk_even_even]
  rfl
example : count evenPath .odd = 1 := by
  rw [evenPath, count_mk_even_odd]
  rfl
example : size evenLeaf = count evenLeaf .even + count evenLeaf .odd :=
  size_eq_count_add_count evenLeaf
example : size evenPath = count evenPath .even + count evenPath .odd :=
  size_eq_count_add_count evenPath
example : 1 ≤ count evenLeaf evenLeaf.rootType := one_le_count_rootType evenLeaf
example : 1 ≤ count evenPath evenPath.rootType := one_le_count_rootType evenPath

example : Fintype (CountCell .even 2 2) := inferInstance

/-- The two-leaf fork as an element of its count cell. -/
private def evenForkTwoCell : CountCell .even 1 2 :=
  ⟨evenForkTwo, rfl, by decide, by decide⟩

private theorem size_eq_one_eq_leaf {t : BGW.PlaneTree} (h : t.size = 1) :
    t = BGW.PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [BGW.PlaneTree.size_node] at h
    have hnil : ts = [] := by
      cases ts with
      | nil => rfl
      | cons s ts =>
        have hs := BGW.PlaneTree.size_pos s
        simp only [List.map_cons, List.sum_cons] at h
        omega
    subst ts
    rfl

private theorem size_eq_two_eq_path {t : BGW.PlaneTree} (h : t.size = 2) :
    t = BGW.PlaneTree.node [BGW.PlaneTree.leaf] := by
  cases t with
  | node ts =>
    rw [BGW.PlaneTree.size_node] at h
    cases ts with
    | nil => simp at h
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 1 := by simpa using Nat.add_left_cancel h
        rw [size_eq_one_eq_leaf hs]
      | cons u ts =>
        have hs := BGW.PlaneTree.size_pos s
        have hu := BGW.PlaneTree.size_pos u
        simp only [List.map_cons, List.sum_cons] at h
        omega

private theorem tree_eq_forkTwo_of_counts (tree : BGW.PlaneTree)
    (he : count ⟨tree, .even⟩ .even = 1) (ho : count ⟨tree, .even⟩ .odd = 2) :
    tree = BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf] := by
  have hsize : tree.size = 3 := by
    have h := size_eq_count_add_count ⟨tree, .even⟩
    rw [he, ho] at h
    exact h
  cases tree with
  | node ts =>
    rw [BGW.PlaneTree.size_node] at hsize
    cases ts with
    | nil => simp at hsize
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 2 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
          omega
        rw [size_eq_two_eq_path hs] at he
        simp [count] at he
      | cons u ts =>
        cases ts with
        | nil =>
          have hs0 := BGW.PlaneTree.size_pos s
          have hu0 := BGW.PlaneTree.size_pos u
          have hs : s.size = 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
            omega
          have hu : u.size = 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
            omega
          rw [size_eq_one_eq_leaf hs, size_eq_one_eq_leaf hu]
        | cons v ts =>
          have hs0 := BGW.PlaneTree.size_pos s
          have hu0 := BGW.PlaneTree.size_pos u
          have hv0 := BGW.PlaneTree.size_pos v
          simp only [List.map_cons, List.sum_cons] at hsize
          omega

private theorem countCell_even_one_two_unique (t : CountCell .even 1 2) :
    t = evenForkTwoCell := by
  have ht : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  have he : count ⟨t.1.tree, .even⟩ .even = 1 := by
    simpa only [ht] using t.2.2.1
  have ho : count ⟨t.1.tree, .even⟩ .odd = 2 := by
    simpa only [ht] using t.2.2.2
  apply Subtype.ext
  apply TwoTypeTree.ext
  · exact tree_eq_forkTwo_of_counts t.1.tree he ho
  · exact t.2.1.trans evenForkTwoCell.2.1.symm

/-- Offspring weights whose even weight at degree two vanishes while its degree-one weight is
one. -/
private def zeroAtTwoWeights : VertexType → ℕ → ℝ≥0
  | .even, 2 => 0
  | _, _ => 1

/-- The shifted even root law used for the unique `(1,2)` cell. -/
private def zeroAtTwoRoot : VertexType → ℕ → ℝ≥0 :=
  Function.update zeroAtTwoWeights .even (degreeShift (zeroAtTwoWeights .even))

private theorem zeroAtTwo_rootCountNormalizer :
    rootCountNormalizer zeroAtTwoRoot zeroAtTwoWeights .even 1 2 = 1 := by
  classical
  let _ : Unique (CountCell .even 1 2) :=
    { default := evenForkTwoCell, uniq := countCell_even_one_two_unique }
  rw [rootCountNormalizer, Fintype.sum_unique]
  change rootTwoTypeWeight zeroAtTwoRoot zeroAtTwoWeights evenForkTwo = 1
  simp [rootTwoTypeWeight, zeroAtTwoRoot, zeroAtTwoWeights, evenForkTwo,
    BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf]

example : twoTypeWeight zeroAtTwoWeights evenForkTwo = 0 := by
  simp [twoTypeWeight, parityWeights_even_node, parityWeights_odd_node, zeroAtTwoWeights,
    evenForkTwo, BGW.PlaneTree.leaf]

example : rootCountPMF zeroAtTwoRoot zeroAtTwoWeights .even 1 2
    (by rw [zeroAtTwo_rootCountNormalizer]; exact zero_lt_one) evenForkTwoCell = 1 := by
  rw [rootCountPMF_apply, zeroAtTwo_rootCountNormalizer]
  simp [rootTwoTypeWeight, zeroAtTwoRoot, zeroAtTwoWeights, evenForkTwoCell, evenForkTwo,
    BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf]

/-- The four-vertex path in the `(2,2)` cell. -/
private def evenPathFour : TwoTypeTree :=
  ⟨BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]]], .even⟩

/-- The `(2,2)` fork whose first odd child is a leaf. -/
private def evenForkLeft : TwoTypeTree :=
  ⟨BGW.PlaneTree.node [BGW.PlaneTree.leaf,
    BGW.PlaneTree.node [BGW.PlaneTree.leaf]], .even⟩

/-- The `(2,2)` fork whose second odd child is a leaf. -/
private def evenForkRight : TwoTypeTree :=
  ⟨BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf],
    BGW.PlaneTree.leaf], .even⟩

private theorem size_eq_three_cases {t : BGW.PlaneTree} (h : t.size = 3) :
    t = BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf]] ∨
      t = BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf] := by
  cases t with
  | node ts =>
    rw [BGW.PlaneTree.size_node] at h
    cases ts with
    | nil => simp at h
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 2 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
          omega
        exact Or.inl (by rw [size_eq_two_eq_path hs])
      | cons u ts =>
        cases ts with
        | nil =>
          have hs0 := BGW.PlaneTree.size_pos s
          have hu0 := BGW.PlaneTree.size_pos u
          have hs : s.size = 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
            omega
          have hu : u.size = 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
            omega
          exact Or.inr (by rw [size_eq_one_eq_leaf hs, size_eq_one_eq_leaf hu])
        | cons v ts =>
          have hs0 := BGW.PlaneTree.size_pos s
          have hu0 := BGW.PlaneTree.size_pos u
          have hv0 := BGW.PlaneTree.size_pos v
          simp only [List.map_cons, List.sum_cons] at h
          omega

private theorem tree_cases_of_two_two (tree : BGW.PlaneTree)
    (he : count ⟨tree, .even⟩ .even = 2) (ho : count ⟨tree, .even⟩ .odd = 2) :
    tree = evenPathFour.tree ∨ tree = evenForkLeft.tree ∨ tree = evenForkRight.tree := by
  have hsize : tree.size = 4 := by
    have h := size_eq_count_add_count ⟨tree, .even⟩
    rw [he, ho] at h
    exact h
  cases tree with
  | node ts =>
    rw [BGW.PlaneTree.size_node] at hsize
    cases ts with
    | nil => simp at hsize
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 3 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
          omega
        rcases size_eq_three_cases hs with hs | hs
        · exact Or.inl (by rw [hs]; rfl)
        · rw [hs] at he
          simp [count] at he
      | cons u ts =>
        cases ts with
        | nil =>
          have hs0 := BGW.PlaneTree.size_pos s
          have hu0 := BGW.PlaneTree.size_pos u
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
          have hs : s.size = 1 ∨ s.size = 2 := by omega
          have hu : u.size = 1 ∨ u.size = 2 := by omega
          rcases hs with hs | hs <;> rcases hu with hu | hu
          · omega
          · exact Or.inr (Or.inl (by rw [size_eq_one_eq_leaf hs, size_eq_two_eq_path hu]; rfl))
          · exact Or.inr (Or.inr (by rw [size_eq_two_eq_path hs, size_eq_one_eq_leaf hu]; rfl))
          · omega
        | cons v ts =>
          cases ts with
          | nil =>
            have hs0 := BGW.PlaneTree.size_pos s
            have hu0 := BGW.PlaneTree.size_pos u
            have hv0 := BGW.PlaneTree.size_pos v
            have hs : s.size = 1 := by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
              omega
            have hu : u.size = 1 := by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
              omega
            have hv : v.size = 1 := by
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
              omega
            rw [size_eq_one_eq_leaf hs, size_eq_one_eq_leaf hu, size_eq_one_eq_leaf hv] at he
            simp [count] at he
          | cons z ts =>
            have hs0 := BGW.PlaneTree.size_pos s
            have hu0 := BGW.PlaneTree.size_pos u
            have hv0 := BGW.PlaneTree.size_pos v
            have hz0 := BGW.PlaneTree.size_pos z
            simp only [List.map_cons, List.sum_cons] at hsize
            omega

/-- The path in its `(2,2)` count cell. -/
private def evenPathFourCell : CountCell .even 2 2 := ⟨evenPathFour, rfl, by decide, by decide⟩

/-- The left ordered fork in its `(2,2)` count cell. -/
private def evenForkLeftCell : CountCell .even 2 2 := ⟨evenForkLeft, rfl, by decide, by decide⟩

/-- The right ordered fork in its `(2,2)` count cell. -/
private def evenForkRightCell : CountCell .even 2 2 :=
  ⟨evenForkRight, rfl, by decide, by decide⟩

/-- Enumeration of the three ordered trees in the `(2,2)` cell. -/
private def cellTwoTwo (i : Fin 3) : CountCell .even 2 2 :=
  ![evenPathFourCell, evenForkLeftCell, evenForkRightCell] i

private def equivTwoTwo : Fin 3 ≃ CountCell .even 2 2 := by
  apply Equiv.ofBijective cellTwoTwo
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [cellTwoTwo, evenPathFourCell, evenForkLeftCell,
      evenForkRightCell, evenPathFour, evenForkLeft, evenForkRight, BGW.PlaneTree.leaf]
  · intro t
    have ht : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
      TwoTypeTree.ext rfl t.2.1.symm
    have he : count ⟨t.1.tree, .even⟩ .even = 2 := by
      simpa only [ht] using t.2.2.1
    have ho : count ⟨t.1.tree, .even⟩ .odd = 2 := by
      simpa only [ht] using t.2.2.2
    rcases tree_cases_of_two_two t.1.tree he ho with h | h | h
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      apply TwoTypeTree.ext
      · exact h.symm
      · exact t.2.1.symm
    · refine ⟨1, ?_⟩
      apply Subtype.ext
      apply TwoTypeTree.ext
      · exact h.symm
      · exact t.2.1.symm
    · refine ⟨2, ?_⟩
      apply Subtype.ext
      apply TwoTypeTree.ext
      · exact h.symm
      · exact t.2.1.symm

/-- Positive weights chosen so the ordinary `(2,2)` masses are `1, 3/2, 3/2`. -/
private def positiveWeights : VertexType → ℕ → ℝ≥0
  | .even, 0 => 3
  | .even, 1 => 1
  | .even, 2 => 1 / 2
  | _, _ => 1

/-- The shifted root law associated with `positiveWeights`. -/
private def positiveRoot : VertexType → ℕ → ℝ≥0 :=
  Function.update positiveWeights .even (degreeShift (positiveWeights .even))

private theorem shifted_path_weight :
    rootTwoTypeWeight positiveRoot positiveWeights evenPathFour = 3 := by
  simp [rootTwoTypeWeight, positiveRoot, positiveWeights, evenPathFour,
    BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf]

private theorem shifted_left_weight :
    rootTwoTypeWeight positiveRoot positiveWeights evenForkLeft = 3 := by
  simp [rootTwoTypeWeight, positiveRoot, positiveWeights, evenForkLeft,
    BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf]

private theorem shifted_right_weight :
    rootTwoTypeWeight positiveRoot positiveWeights evenForkRight = 3 := by
  simp [rootTwoTypeWeight, positiveRoot, positiveWeights, evenForkRight,
    BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf]

private theorem positive_rootCountNormalizer :
    rootCountNormalizer positiveRoot positiveWeights .even 2 2 = 9 := by
  rw [rootCountNormalizer, ← Equiv.sum_comp equivTwoTwo]
  rw [Fin.sum_univ_three]
  change rootTwoTypeWeight positiveRoot positiveWeights evenPathFour +
    rootTwoTypeWeight positiveRoot positiveWeights evenForkLeft +
      rootTwoTypeWeight positiveRoot positiveWeights evenForkRight = 9
  rw [shifted_path_weight, shifted_left_weight, shifted_right_weight]
  norm_num

private theorem positive_countNormalizer : countNormalizer positiveWeights .even 2 2 = 4 := by
  rw [countNormalizer, ← Equiv.sum_comp equivTwoTwo]
  rw [Fin.sum_univ_three]
  change twoTypeWeight positiveWeights evenPathFour + twoTypeWeight positiveWeights evenForkLeft +
    twoTypeWeight positiveWeights evenForkRight = 4
  simp [twoTypeWeight, parityWeights_even_node, parityWeights_odd_node, positiveWeights,
    evenPathFour, evenForkLeft, evenForkRight, BGW.PlaneTree.leaf]
  norm_num

example : rootCountPMF positiveRoot positiveWeights .even 2 2
    (by rw [positive_rootCountNormalizer]; norm_num) evenPathFourCell = 1 / 3 := by
  rw [rootCountPMF_apply, positive_rootCountNormalizer]
  change (rootTwoTypeWeight positiveRoot positiveWeights evenPathFour : ℝ≥0∞) / 9 = 1 / 3
  rw [shifted_path_weight]
  apply (ENNReal.div_eq_div_iff (a := 3) (b := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num

private theorem positive_path_atom : countPMF positiveWeights .even 2 2
    (by rw [positive_countNormalizer]; norm_num) evenPathFourCell = 1 / 4 := by
  rw [countPMF_apply, positive_countNormalizer]
  change (twoTypeWeight positiveWeights evenPathFour : ℝ≥0∞) / 4 = 1 / 4
  simp [twoTypeWeight, parityWeights_even_node, parityWeights_odd_node, positiveWeights,
    evenPathFour, BGW.PlaneTree.leaf]

example : countPMF positiveWeights .even 2 2
    (by rw [positive_countNormalizer]; norm_num) evenPathFourCell = 1 / 4 :=
  positive_path_atom

example (rootW w : VertexType → ℕ → ℝ≥0) (t : TwoTypeTree) :
    w t.rootType t.tree.rootDegree * rootTwoTypeWeight rootW w t =
      rootW t.rootType t.tree.rootDegree * twoTypeWeight w t :=
  rootTwoTypeWeight_mul_rootWeight rootW w t

example (w : VertexType → ℕ → ℝ≥0) :
    rootTwoTypeWeight w w evenLeaf = twoTypeWeight w evenLeaf :=
  rootTwoTypeWeight_eq_twoTypeWeight w evenLeaf

example (rootW w : VertexType → ℕ → ℝ≥0) :
    rootTwoTypeWeight rootW w evenLeaf = rootW .even 0 := by
  simp [rootTwoTypeWeight, evenLeaf, BGW.PlaneTree.rootDegree,
    BGW.PlaneTree.leaf]

example (rootW w : VertexType → ℕ → ℝ≥0) :
    rootTwoTypeWeight rootW w oddLeaf = rootW .odd 0 := by
  simp [rootTwoTypeWeight, oddLeaf, BGW.PlaneTree.rootDegree,
    BGW.PlaneTree.leaf]

example (rootW w : VertexType → ℕ → ℝ≥0) :
    rootTwoTypeWeight rootW w evenPath =
      rootW .even 1 * w .even 0 * w .odd 1 := by
  simp [rootTwoTypeWeight, evenPath]
  ac_rfl

example :
    0 * rootTwoTypeWeight zeroAtTwoRoot zeroAtTwoWeights evenForkTwo =
      1 * twoTypeWeight zeroAtTwoWeights evenForkTwo :=
  rootTwoTypeWeight_mul_rootWeight zeroAtTwoRoot zeroAtTwoWeights evenForkTwo

private def evenLeafCell : CountCell .even 1 0 := ⟨evenLeaf, rfl, by decide, by decide⟩

private def evenPathCell : CountCell .even 2 1 := ⟨evenPath, rfl, by decide, by decide⟩

example (w : VertexType → ℕ → ℝ≥0) (h : 0 < countNormalizer w .even 1 0)
    (hr : 0 < rootCountNormalizer w w .even 1 0) :
    rootCountPMF w w .even 1 0 hr evenLeafCell = countPMF w .even 1 0 h evenLeafCell := by
  rw [rootCountPMF_apply, countPMF_apply, rootTwoTypeWeight_eq_twoTypeWeight,
    rootCountNormalizer_eq_countNormalizer]

example (w : VertexType → ℕ → ℝ≥0) (h : 0 < countNormalizer w .even 2 1)
    (hr : 0 < rootCountNormalizer w w .even 2 1) :
    rootCountPMF w w .even 2 1 hr evenPathCell = countPMF w .even 2 1 h evenPathCell := by
  rw [rootCountPMF_apply, countPMF_apply, rootTwoTypeWeight_eq_twoTypeWeight,
    rootCountNormalizer_eq_countNormalizer]

example (w : VertexType → ℕ → ℝ≥0) (root : VertexType) (n : ℕ) :
    ∑ ab ∈ Finset.antidiagonal n, countNormalizer w root ab.1 ab.2 =
      ∑ t : SizeCell root n, twoTypeWeight w t :=
  sum_countNormalizer_antidiagonal w root n

example (w : VertexType → ℕ → ℝ≥0) (b : ℕ) :
    ¬ 0 < countNormalizer w .even 0 b := by
  let _ := isEmpty_countCell_even_zero b
  simp [countNormalizer]

example (w : VertexType → ℕ → ℝ≥0) (a : ℕ) :
    ¬ 0 < countNormalizer w .odd a 0 := by
  let _ := isEmpty_countCell_odd_zero a
  simp [countNormalizer]

example (w : VertexType → ℕ → ℝ≥0) (root : VertexType) (a b : ℕ)
    (h : 0 < countNormalizer w root a b)
    (h' : 0 < rootCountNormalizer w w root a b) :
    rootCountPMF w w root a b h' = countPMF w root a b h :=
  rootCountPMF_eq_countPMF w root a b h h'

example (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0) (a b : ℕ) :
    countNormalizer (twoTypeTilt w c d) .even a b =
      (c .even ^ a * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1)) *
        countNormalizer w .even a b :=
  countNormalizer_tilt_even w c d a b

example (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0) (a b : ℕ) :
    countNormalizer (twoTypeTilt w c d) .odd a b =
      (c .even ^ a * c .odd ^ b * d .even ^ (b - 1) * d .odd ^ a) *
        countNormalizer w .odd a b :=
  countNormalizer_tilt_odd w c d a b

example (rootW w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0) (a b : ℕ) :
    rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .even a b =
      (c .even ^ a * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1)) *
        rootCountNormalizer rootW w .even a b :=
  rootCountNormalizer_tilt_even rootW w c d a b

example (rootW w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0) (a b : ℕ) :
    rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .odd a b =
      (c .even ^ a * c .odd ^ b * d .even ^ (b - 1) * d .odd ^ a) *
        rootCountNormalizer rootW w .odd a b :=
  rootCountNormalizer_tilt_odd rootW w c d a b

example (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (a b : ℕ) (h : 0 < countNormalizer w .even a b)
    (h' : 0 < countNormalizer (twoTypeTilt w c d) .even a b) :
    countPMF (twoTypeTilt w c d) .even a b h' = countPMF w .even a b h :=
  countPMF_tilt_even w c d a b h h'

example (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (a b : ℕ) (h : 0 < countNormalizer w .odd a b)
    (h' : 0 < countNormalizer (twoTypeTilt w c d) .odd a b) :
    countPMF (twoTypeTilt w c d) .odd a b h' = countPMF w .odd a b h :=
  countPMF_tilt_odd w c d a b h h'

example (rootW w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (a b : ℕ) (h : 0 < rootCountNormalizer rootW w .even a b)
    (h' : 0 < rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .even a b) :
    rootCountPMF (twoTypeTilt rootW c d) (twoTypeTilt w c d) .even a b h' =
      rootCountPMF rootW w .even a b h :=
  rootCountPMF_tilt_even rootW w c d a b h h'

example (rootW w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (a b : ℕ) (h : 0 < rootCountNormalizer rootW w .odd a b)
    (h' : 0 < rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .odd a b) :
    rootCountPMF (twoTypeTilt rootW c d) (twoTypeTilt w c d) .odd a b h' =
      rootCountPMF rootW w .odd a b h :=
  rootCountPMF_tilt_odd rootW w c d a b h h'

/-- Exceptional root weights for the tilt checks, with the degree-one even weight doubled. -/
private def doubledRoot : VertexType → ℕ → ℝ≥0 :=
  Function.update positiveWeights .even
    (Function.update (positiveWeights .even) 1 (2 * positiveWeights .even 1))

example :
    1 * rootTwoTypeWeight doubledRoot positiveWeights evenPath =
      2 * twoTypeWeight positiveWeights evenPath := by
  have h := rootTwoTypeWeight_mul_rootWeight doubledRoot positiveWeights evenPath
  change 1 * rootTwoTypeWeight doubledRoot positiveWeights evenPath =
    (2 * 1) * twoTypeWeight positiveWeights evenPath at h
  simpa only [mul_one] using h

private theorem doubled_rootCountNormalizer :
    rootCountNormalizer doubledRoot positiveWeights .even 2 2 = 5 := by
  rw [rootCountNormalizer, ← Equiv.sum_comp equivTwoTwo, Fin.sum_univ_three]
  change rootTwoTypeWeight doubledRoot positiveWeights evenPathFour +
    rootTwoTypeWeight doubledRoot positiveWeights evenForkLeft +
      rootTwoTypeWeight doubledRoot positiveWeights evenForkRight = 5
  simp [rootTwoTypeWeight, doubledRoot, positiveWeights, evenPathFour, evenForkLeft,
    evenForkRight, BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf]
  norm_num

private theorem doubled_path_atom : rootCountPMF doubledRoot positiveWeights .even 2 2
    (by rw [doubled_rootCountNormalizer]; norm_num) evenPathFourCell = 2 / 5 := by
  rw [rootCountPMF_apply, doubled_rootCountNormalizer]
  change (rootTwoTypeWeight doubledRoot positiveWeights evenPathFour : ℝ≥0∞) / 5 = 2 / 5
  simp [rootTwoTypeWeight, doubledRoot, positiveWeights, evenPathFour,
    BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf]

/-- Relabel a weight family by exchanging the two colours. -/
private def swapWeights (w : VertexType → ℕ → ℝ≥0) : VertexType → ℕ → ℝ≥0
  | .even => w .odd
  | .odd => w .even

private def swapTwoTwo : CountCell .even 2 2 ≃ CountCell .odd 2 2 where
  toFun t := ⟨⟨t.1.tree, .odd⟩, rfl, by
    have ht : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [count_mk_odd_even, ← count_mk_even_odd, ht, t.2.2.2], by
    have ht : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [count_mk_odd_odd, ← count_mk_even_even, ht, t.2.2.1]⟩
  invFun t := ⟨⟨t.1.tree, .even⟩, rfl, by
    have ht : (⟨t.1.tree, .odd⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [count_mk_even_even, ← count_mk_odd_odd, ht, t.2.2.2], by
    have ht : (⟨t.1.tree, .odd⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [count_mk_even_odd, ← count_mk_odd_even, ht, t.2.2.1]⟩
  left_inv t := Subtype.ext (TwoTypeTree.ext rfl t.2.1.symm)
  right_inv t := Subtype.ext (TwoTypeTree.ext rfl t.2.1.symm)

private theorem swap_root_weight (rootW w : VertexType → ℕ → ℝ≥0)
    (t : CountCell .even 2 2) :
    rootTwoTypeWeight (swapWeights rootW) (swapWeights w) (swapTwoTwo t).1 =
      rootTwoTypeWeight rootW w t.1 := by
  have ht : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
  change rootTwoTypeWeight (swapWeights rootW) (swapWeights w) ⟨t.1.tree, .odd⟩ = _
  rw [← ht, rootTwoTypeWeight_mk_odd, rootTwoTypeWeight_mk_even]
  rfl

private theorem swap_root_normalizer (rootW w : VertexType → ℕ → ℝ≥0) :
    rootCountNormalizer (swapWeights rootW) (swapWeights w) .odd 2 2 =
      rootCountNormalizer rootW w .even 2 2 := by
  rw [rootCountNormalizer, rootCountNormalizer, ← Equiv.sum_comp swapTwoTwo]
  exact Finset.sum_congr rfl fun t _ => swap_root_weight rootW w t

private theorem swap_count_normalizer :
    countNormalizer (swapWeights positiveWeights) .odd 2 2 = 4 := by
  rw [← rootCountNormalizer_eq_countNormalizer, swap_root_normalizer,
    rootCountNormalizer_eq_countNormalizer, positive_countNormalizer]

private theorem swap_doubled_normalizer :
    rootCountNormalizer (swapWeights doubledRoot) (swapWeights positiveWeights) .odd 2 2 = 5 :=
  (swap_root_normalizer doubledRoot positiveWeights).trans doubled_rootCountNormalizer

private theorem swap_positive_path_atom :
    countPMF (swapWeights positiveWeights) .odd 2 2
        (by rw [swap_count_normalizer]; norm_num) (swapTwoTwo evenPathFourCell) = 1 / 4 := by
  have h := positive_path_atom
  rw [countPMF_apply, positive_countNormalizer] at h
  rw [countPMF_apply, swap_count_normalizer, ← rootTwoTypeWeight_eq_twoTypeWeight,
    swap_root_weight, rootTwoTypeWeight_eq_twoTypeWeight]
  exact h

private theorem swap_doubled_path_atom :
    rootCountPMF (swapWeights doubledRoot) (swapWeights positiveWeights) .odd 2 2
        (by rw [swap_doubled_normalizer]; norm_num) (swapTwoTwo evenPathFourCell) = 2 / 5 := by
  have h := doubled_path_atom
  rw [rootCountPMF_apply, doubled_rootCountNormalizer] at h
  rw [rootCountPMF_apply, swap_doubled_normalizer, swap_root_weight]
  exact h

private def tiltC : VertexType → ℝ≥0 := fun _ => 1

private def tiltD : VertexType → ℝ≥0
  | .even => 2
  | .odd => 3

private theorem even_tilt_normalizer :
    countNormalizer (twoTypeTilt positiveWeights tiltC tiltD) .even 2 2 =
      12 * countNormalizer positiveWeights .even 2 2 := by
  rw [countNormalizer_tilt_even]
  norm_num [tiltC, tiltD]

private theorem even_tilt_root_normalizer :
    rootCountNormalizer (twoTypeTilt doubledRoot tiltC tiltD)
        (twoTypeTilt positiveWeights tiltC tiltD) .even 2 2 =
      12 * rootCountNormalizer doubledRoot positiveWeights .even 2 2 := by
  rw [rootCountNormalizer_tilt_even]
  norm_num [tiltC, tiltD]

private theorem odd_tilt_normalizer :
    countNormalizer (twoTypeTilt (swapWeights positiveWeights) tiltC tiltD) .odd 2 2 =
      18 * countNormalizer (swapWeights positiveWeights) .odd 2 2 := by
  rw [countNormalizer_tilt_odd]
  norm_num [tiltC, tiltD]

private theorem odd_tilt_root_normalizer :
    rootCountNormalizer (twoTypeTilt (swapWeights doubledRoot) tiltC tiltD)
        (twoTypeTilt (swapWeights positiveWeights) tiltC tiltD) .odd 2 2 =
      18 * rootCountNormalizer (swapWeights doubledRoot) (swapWeights positiveWeights) .odd 2 2 :=
  by
    rw [rootCountNormalizer_tilt_odd]
    norm_num [tiltC, tiltD]

example : countPMF (twoTypeTilt positiveWeights tiltC tiltD) .even 2 2
    (by rw [even_tilt_normalizer, positive_countNormalizer]; norm_num)
    evenPathFourCell = 1 / 4 := by
  rw [countPMF_tilt_even _ _ _ _ _ (by rw [positive_countNormalizer]; norm_num)]
  exact positive_path_atom

example : rootCountPMF (twoTypeTilt doubledRoot tiltC tiltD)
    (twoTypeTilt positiveWeights tiltC tiltD) .even 2 2
    (by rw [even_tilt_root_normalizer, doubled_rootCountNormalizer]; norm_num)
    evenPathFourCell = 2 / 5 := by
  rw [rootCountPMF_tilt_even _ _ _ _ _ _ (by rw [doubled_rootCountNormalizer]; norm_num)]
  exact doubled_path_atom

example : countPMF (twoTypeTilt (swapWeights positiveWeights) tiltC tiltD) .odd 2 2
    (by rw [odd_tilt_normalizer, swap_count_normalizer]; norm_num)
    (swapTwoTwo evenPathFourCell) = 1 / 4 := by
  rw [countPMF_tilt_odd _ _ _ _ _ (by rw [swap_count_normalizer]; norm_num)]
  exact swap_positive_path_atom

example : rootCountPMF (twoTypeTilt (swapWeights doubledRoot) tiltC tiltD)
    (twoTypeTilt (swapWeights positiveWeights) tiltC tiltD) .odd 2 2
    (by rw [odd_tilt_root_normalizer, swap_doubled_normalizer]; norm_num)
    (swapTwoTwo evenPathFourCell) = 2 / 5 := by
  rw [rootCountPMF_tilt_odd _ _ _ _ _ _ (by rw [swap_doubled_normalizer]; norm_num)]
  exact swap_doubled_path_atom

/-- On the [FerayKortchemski2018] count cell, the shifted exceptional root factor is `w_even
(rootDegree - 1)`.
The bounds on `K` force the cell to have more than one vertex, hence its root is not a leaf. -/
theorem shifted_root_factor (w : VertexType → ℕ → ℝ≥0) (n K : ℕ)
    (hK0 : 1 ≤ K) (hKn : K < n) (t : CountCell .even (n - K) (K + 1)) :
    Function.update w .even (degreeShift (w .even)) .even t.1.tree.rootDegree =
      w .even (t.1.tree.rootDegree - 1) := by
  have hn : 2 ≤ n := by omega
  have hsize : size t.1 = n + 1 := by
    have h := countCell_size t
    omega
  have hdegree : 0 < t.1.tree.rootDegree := by
    by_contra h
    have hzero : t.1.tree.rootDegree = 0 := Nat.eq_zero_of_not_pos h
    have hchildren : t.1.tree.children = [] := by
      simpa [BGW.PlaneTree.rootDegree] using hzero
    have htree : t.1.tree = BGW.PlaneTree.leaf := by
      rw [← BGW.PlaneTree.node_children t.1.tree, hchildren]
      rfl
    simp [size, htree] at hsize
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hdegree)
  rw [hk]
  simp

/-- Tilting before applying the [FerayKortchemski2018] degree shift gives the direct count factor
with exponent
`K` on `d_even`. This is deliberately proved from the root equation, rather than by tilting an
already shifted root, which would put `K + 1` there. -/
theorem shifted_root_weight_tilt (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (n K : ℕ) (hK0 : 1 ≤ K) (hKn : K < n) (t : CountCell .even (n - K) (K + 1)) :
    rootTwoTypeWeight
        (Function.update (twoTypeTilt w c d) .even (degreeShift (twoTypeTilt w c d .even)))
        (twoTypeTilt w c d) t.1 =
      (c .even ^ (n - K) * c .odd ^ (K + 1) * d .even ^ K * d .odd ^ (n - K - 1)) *
        rootTwoTypeWeight (Function.update w .even (degreeShift (w .even))) w t.1 := by
  have hn : 2 ≤ n := by omega
  have hsize : size t.1 = n + 1 := by
    have h := countCell_size t
    omega
  have hdegree : 0 < t.1.tree.rootDegree := by
    by_contra h
    have hzero : t.1.tree.rootDegree = 0 := Nat.eq_zero_of_not_pos h
    have hchildren : t.1.tree.children = [] := by
      simpa [BGW.PlaneTree.rootDegree] using hzero
    have htree : t.1.tree = BGW.PlaneTree.leaf := by
      rw [← BGW.PlaneTree.node_children t.1.tree, hchildren]
      rfl
    simp [size, htree] at hsize
    omega
  have hbase := shifted_root_factor w n K hK0 hKn t
  have htilt := shifted_root_factor (twoTypeTilt w c d) n K hK0 hKn t
  rcases t with ⟨⟨tree, root⟩, hr, he, ho⟩
  cases root with
  | odd => simp at hr
  | even =>
    change 0 < tree.rootDegree at hdegree
    rw [rootTwoTypeWeight_mk_even, rootTwoTypeWeight_mk_even, hbase, htilt]
    simp only [twoTypeTilt, BGW.Probability.WeightedBridge.tilt,
      prod_map_tilt] at hbase htilt ⊢
    simp only [count] at he ho
    have h₁ := (parityDegrees_sums tree).1
    have h₂ := (parityDegrees_sums tree).2
    rw [parityDegrees_fst_eq_cons] at h₁ h₂ he ⊢
    simp only [List.tail_cons, List.length_cons, List.sum_cons] at h₁ h₂ he ⊢
    rw [← he, ← ho]
    have hsum : (parityDegrees tree).2.sum = (parityDegrees tree).1.tail.length := by
      omega
    rw [← h₁, hsum]
    have hroot : tree.rootDegree - 1 + (parityDegrees tree).1.tail.sum = K := by
      omega
    rw [← hroot]
    simp only [pow_add, pow_succ, Nat.add_sub_cancel]
    ac_rfl

/-- The shifted-after-tilting normalizer has the [FerayKortchemski2018] factor with `d_even ^ K`. -/
theorem shifted_rootCountNormalizer_tilt (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (n K : ℕ) (hK0 : 1 ≤ K) (hKn : K < n) :
    rootCountNormalizer
        (Function.update (twoTypeTilt w c d) .even (degreeShift (twoTypeTilt w c d .even)))
        (twoTypeTilt w c d) .even (n - K) (K + 1) =
      (c .even ^ (n - K) * c .odd ^ (K + 1) * d .even ^ K * d .odd ^ (n - K - 1)) *
        rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even
          (n - K) (K + 1) := by
  unfold rootCountNormalizer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact shifted_root_weight_tilt w c d n K hK0 hKn t

/-- Tilting an already shifted root instead gives the distinct exponent `K + 1`. -/
theorem tilt_already_shifted_root_weight (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (n K : ℕ) (t : CountCell .even (n - K) (K + 1)) :
    rootTwoTypeWeight
        (twoTypeTilt (Function.update w .even (degreeShift (w .even))) c d)
        (twoTypeTilt w c d) t.1 =
      (c .even ^ (n - K) * c .odd ^ (K + 1) * d .even ^ (K + 1) *
        d .odd ^ (n - K - 1)) *
        rootTwoTypeWeight (Function.update w .even (degreeShift (w .even))) w t.1 := by
  rw [rootTwoTypeWeight_tilt_even _ w c d t.1 t.2.1, t.2.2.1, t.2.2.2]

example (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0) :
    countNormalizer (twoTypeTilt w (Function.update c .even 0) d) .even 1 0 = 0 := by
  rw [countNormalizer_tilt_even]
  simp

example (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0) :
    countNormalizer (twoTypeTilt w c (Function.update d .even 0)) .even 1 0 =
      c .even * countNormalizer w .even 1 0 := by
  rw [countNormalizer_tilt_even]
  simp

example (w : VertexType → ℕ → ℝ≥0) (root : VertexType) (a b : ℕ) :
    rootCountNormalizer w w root a b = countNormalizer w root a b :=
  rootCountNormalizer_eq_countNormalizer w root a b

end
end BGWTest.CountConditioningNarrow
