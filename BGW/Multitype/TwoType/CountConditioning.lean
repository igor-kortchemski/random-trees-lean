/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.GeometricDegrees
public import BGW.Probability.WeightedBridge.Basic

/-!
# Finite biconditioning of two-type trees

For an alternating two-type tree, `count t c` is the number of vertices of colour `c`, with depth
parity translated through the declared root type. Thus `count t .even + count t .odd = size t`.
The flat subtype `CountCell root a b` fixes the root and both colour counts. It embeds into
`SizeCell root (a + b)`, and the antidiagonal normalizer identity partitions a size cell into
count cells. The root colour always occurs, so `CountCell .even 0 b` and `CountCell .odd a 0`
are empty.

The root is the head of `(parityDegrees t.tree).1`. The weight `rootTwoTypeWeight rootW w t`
uses `rootW` directly at that head and `w` only on the tail and on the other parity list, with
the colour assignment swapped for an odd root. There is no quotient by the ordinary root weight,
so that weight may be zero. In particular, `rootTwoTypeWeight w w = twoTypeWeight w`, including
at zero weights.

Normalizers and unnormalized weights are in `ℝ≥0`; PMF atoms are in `ℝ≥0∞`. A finite sum over an
empty cell, or over a cell whose weights all vanish, has normalizer zero. A normalized law exists
only with an explicit positive-normalizer proof; no junk probability law is assigned otherwise.

The colour-indexed tilt reuses `BGW.Probability.WeightedBridge.tilt` at each colour. With the
convention `0 ^ 0 = 1`, its value at degree zero is `c r * w r 0`, even when `d r = 0`. On an
even-rooted `(a,b)` cell the constant factor is
`c_even^a c_odd^b d_even^b d_odd^(a-1)`; on an odd-rooted cell it is
`c_even^a c_odd^b d_even^(b-1) d_odd^a`. An even root forces `a > 0` and an odd root forces
`b > 0`; on the respective empty zero-count cells, the normalizer identities are `0 = 0`.
Tilting both the exceptional root weight and the ordinary weight by the same parameters preserves
the normalized root-biased law. Tilting only the root-degree weight has no such general
invariance.

For [FerayKortchemski2018], black is `.even`, white is `.odd`, the exceptional black-root
offspring law is
`degreeShift (w .even)`, and the counts are `(n-K,K+1)` [FerayKortchemski2018].
General multitype laws, countable conditioning, moving-law families, and scaling limits are
outside this finite fixed-law interface.

Clients using finite sums over `CountCell` should open the scoped subtype instance with
`open scoped BGW.Multitype.TwoType`.
-/



@[expose] public section

open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

/-- Number of vertices of a specified colour, using the even/odd depth lists and the declared
root type to translate depth parity into colour. -/
def count (t : TwoTypeTree) (c : VertexType) : ℕ :=
  match t.rootType, c with
  | .even, .even => (parityDegrees t.tree).1.length
  | .even, .odd => (parityDegrees t.tree).2.length
  | .odd, .even => (parityDegrees t.tree).2.length
  | .odd, .odd => (parityDegrees t.tree).1.length

/-- For an even root, even-colour vertices are exactly the even-depth vertices. -/
@[simp] theorem count_mk_even_even (t : BGW.PlaneTree) :
    count ⟨t, .even⟩ .even = (parityDegrees t).1.length := rfl

/-- For an even root, odd-colour vertices are exactly the odd-depth vertices. -/
@[simp] theorem count_mk_even_odd (t : BGW.PlaneTree) :
    count ⟨t, .even⟩ .odd = (parityDegrees t).2.length := rfl

/-- For an odd root, even-colour vertices are exactly the odd-depth vertices. -/
@[simp] theorem count_mk_odd_even (t : BGW.PlaneTree) :
    count ⟨t, .odd⟩ .even = (parityDegrees t).2.length := rfl

/-- For an odd root, odd-colour vertices are exactly the even-depth vertices. -/
@[simp] theorem count_mk_odd_odd (t : BGW.PlaneTree) :
    count ⟨t, .odd⟩ .odd = (parityDegrees t).1.length := rfl

/-- The two colour counts sum to the total number of vertices, including the root. -/
theorem size_eq_count_add_count (t : TwoTypeTree) :
    size t = count t .even + count t .odd := by
  rcases t with ⟨tree, root⟩
  have h := (perm_parityDegrees_degrees tree).length_eq
  cases root <;> simpa [size, count, add_comm] using h.symm

/-- Every tree contains at least one vertex of its declared root colour. -/
theorem one_le_count_rootType (t : TwoTypeTree) : 1 ≤ count t t.rootType := by
  rcases t with ⟨tree, root⟩
  cases tree with
  | node ts => cases root <;> simp [count]

/-- The even-depth degree list is headed by the root degree. -/
theorem parityDegrees_fst_eq_cons (t : BGW.PlaneTree) :
    (parityDegrees t).1 = t.rootDegree :: (parityDegrees t).1.tail := by
  cases t with
  | node ts => simp [BGW.PlaneTree.rootDegree]

/-- Alternating two-type trees with prescribed root type and prescribed even/odd colour counts.
The counts force total size `a + b` by `countCell_size`. -/
abbrev CountCell (root : VertexType) (a b : ℕ) :=
  {t : TwoTypeTree // t.rootType = root ∧ count t .even = a ∧ count t .odd = b}

/-- A tree in a biconditioned cell has total size `a + b`. -/
theorem countCell_size {root : VertexType} {a b : ℕ} (t : CountCell root a b) :
    size t.1 = a + b := by
  rw [size_eq_count_add_count, t.2.2.1, t.2.2.2]

/-- No even-rooted tree has zero even-colour vertices. -/
theorem isEmpty_countCell_even_zero (b : ℕ) : IsEmpty (CountCell .even 0 b) := by
  constructor
  intro t
  have h := one_le_count_rootType t.1
  rw [t.2.1, t.2.2.1] at h
  omega

/-- No odd-rooted tree has zero odd-colour vertices. -/
theorem isEmpty_countCell_odd_zero (a : ℕ) : IsEmpty (CountCell .odd a 0) := by
  constructor
  intro t
  have h := one_le_count_rootType t.1
  rw [t.2.1, t.2.2.2] at h
  omega

/-- Biconditioned cells are finite through their canonical injection into a root-type/size cell.
This scoped instance belongs to the library's own subtype and introduces no global instance on a
Mathlib carrier. Clients activate it with `open scoped BGW.Multitype.TwoType`. -/
noncomputable scoped instance fintypeCountCell (root : VertexType) (a b : ℕ) :
    Fintype (CountCell root a b) := by
  classical
  apply Fintype.ofInjective (fun t : CountCell root a b =>
    (⟨t.1, t.2.1, countCell_size t⟩ : SizeCell root (a + b)))
  intro s t h
  apply Subtype.ext
  exact congrArg (fun u : SizeCell root (a + b) => u.1) h

-- Activate the scoped instance for the finite sums defined below in this module.
open scoped BGW.Multitype.TwoType

private theorem parityWeights_swap (w₀ w₁ : ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    (parityWeights w₀ w₁ t).swap = parityWeights w₁ w₀ t := by
  induction t with
  | node ts ih =>
    have h₁ : (ts.map fun s => (parityWeights w₀ w₁ s).1) =
        ts.map fun s => (parityWeights w₁ w₀ s).2 :=
      List.map_congr_left fun s hs => congrArg Prod.snd (ih s hs)
    have h₂ : (ts.map fun s => (parityWeights w₀ w₁ s).2) =
        ts.map fun s => (parityWeights w₁ w₀ s).1 :=
      List.map_congr_left fun s hs => congrArg Prod.fst (ih s hs)
    apply Prod.ext
    · change (parityWeights w₀ w₁ (.node ts)).2 = (parityWeights w₁ w₀ (.node ts)).1
      rw [parityWeights_odd_node, parityWeights_even_node, h₁]
    · change (parityWeights w₀ w₁ (.node ts)).1 = (parityWeights w₁ w₀ (.node ts)).2
      rw [parityWeights_even_node, parityWeights_odd_node, h₂]

/-- The odd-rooted alternating weight uses `w₁` on even-depth degrees and `w₀` on odd-depth
degrees. -/
theorem parityWeights_snd_eq_prod_parityDegrees (w₀ w₁ : ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    (parityWeights w₀ w₁ t).2 =
      ((parityDegrees t).1.map w₁).prod * ((parityDegrees t).2.map w₀).prod := by
  calc
    (parityWeights w₀ w₁ t).2 = (parityWeights w₁ w₀ t).1 :=
      congrArg Prod.fst (parityWeights_swap w₀ w₁ t)
    _ = _ := parityWeights_fst_eq_prod_parityDegrees w₁ w₀ t

/-- Every odd-depth vertex has one even-depth parent, and every nonroot even-depth vertex has
one odd-depth parent. Thus each parity's degree sum counts the children of the opposite
parity, with the root excluded. -/
theorem parityDegrees_sums (t : BGW.PlaneTree) :
    (parityDegrees t).1.sum = (parityDegrees t).2.length ∧
      (parityDegrees t).2.sum + 1 = (parityDegrees t).1.length := by
  induction t with
  | node ts ih =>
    have h₁ : (ts.map fun s => (parityDegrees s).1.sum) =
        ts.map fun s => (parityDegrees s).2.length :=
      List.map_congr_left fun s hs => (ih s hs).1
    have h₂ : (ts.map fun s => (parityDegrees s).1.length) =
        ts.map fun s => (parityDegrees s).2.sum + 1 :=
      List.map_congr_left fun s hs => (ih s hs).2.symm
    have hs₁ := congrArg List.sum h₁
    have hs₂ := congrArg List.sum h₂
    simp only [List.sum_map_add, List.map_const', List.sum_const_nat, Nat.mul_one] at hs₂
    simp only [parityDegrees_node, List.sum_cons, List.length_cons, List.sum_flatten,
      List.length_flatten, List.map_map, Function.comp_def]
    omega

/-- The product of tilted weights on a degree list gains one factor of `c` per entry and a
power of `d` given by the sum of the degrees. -/
theorem prod_map_tilt (w : ℕ → ℝ≥0) (c d : ℝ≥0) (l : List ℕ) :
    (l.map (BGW.Probability.WeightedBridge.tilt w c d)).prod =
      c ^ l.length * d ^ l.sum * (l.map w).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih,
      BGW.Probability.WeightedBridge.tilt, pow_succ, pow_add]
    ac_rfl


/-- Finite alternating-tree weight with an exceptional root offspring weight. The root factor is
inserted directly; the ordinary weight is used only at nonroot vertices, including when the
ordinary weight at the root degree is zero. Here `t.tree.rootDegree` is the head of
`(parityDegrees t.tree).1`, so `.tail` removes exactly the root. -/
def rootTwoTypeWeight (rootW w : VertexType → ℕ → ℝ≥0) (t : TwoTypeTree) : ℝ≥0 :=
  rootW t.rootType t.tree.rootDegree *
    match t.rootType with
    | .even =>
        ((parityDegrees t.tree).1.tail.map (w .even)).prod *
          ((parityDegrees t.tree).2.map (w .odd)).prod
    | .odd =>
        ((parityDegrees t.tree).1.tail.map (w .odd)).prod *
          ((parityDegrees t.tree).2.map (w .even)).prod

/-- Even-root equation for the direct exceptional-root weight. -/
@[simp] theorem rootTwoTypeWeight_mk_even (rootW w : VertexType → ℕ → ℝ≥0)
    (t : BGW.PlaneTree) :
    rootTwoTypeWeight rootW w ⟨t, .even⟩ =
      rootW .even t.rootDegree *
        (((parityDegrees t).1.tail.map (w .even)).prod *
          ((parityDegrees t).2.map (w .odd)).prod) := rfl

/-- Odd-root equation for the direct exceptional-root weight. -/
@[simp] theorem rootTwoTypeWeight_mk_odd (rootW w : VertexType → ℕ → ℝ≥0)
    (t : BGW.PlaneTree) :
    rootTwoTypeWeight rootW w ⟨t, .odd⟩ =
      rootW .odd t.rootDegree *
        (((parityDegrees t).1.tail.map (w .odd)).prod *
          ((parityDegrees t).2.map (w .even)).prod) := rfl

/-- Giving the root the same weight as every other vertex recovers `twoTypeWeight`. -/
theorem rootTwoTypeWeight_eq_twoTypeWeight (w : VertexType → ℕ → ℝ≥0) (t : TwoTypeTree) :
    rootTwoTypeWeight w w t = twoTypeWeight w t := by
  rcases t with ⟨tree, root⟩
  cases root with
  | even =>
    rw [rootTwoTypeWeight_mk_even, twoTypeWeight,
      parityWeights_fst_eq_prod_parityDegrees, parityDegrees_fst_eq_cons]
    simp only [List.tail_cons, List.map_cons, List.prod_cons]
    ac_rfl
  | odd =>
    rw [rootTwoTypeWeight_mk_odd, twoTypeWeight,
      parityWeights_snd_eq_prod_parityDegrees, parityDegrees_fst_eq_cons]
    simp only [List.tail_cons, List.map_cons, List.prod_cons]
    ac_rfl

/-- Multiplying by the ordinary root weight recovers the ordinary weight times the exceptional
root weight. The multiplicative identity remains valid when either root weight is zero. -/
theorem rootTwoTypeWeight_mul_rootWeight (rootW w : VertexType → ℕ → ℝ≥0)
    (t : TwoTypeTree) :
    w t.rootType t.tree.rootDegree * rootTwoTypeWeight rootW w t =
      rootW t.rootType t.tree.rootDegree * twoTypeWeight w t := by
  calc
    w t.rootType t.tree.rootDegree * rootTwoTypeWeight rootW w t =
        rootW t.rootType t.tree.rootDegree * rootTwoTypeWeight w w t := by
      rcases t with ⟨tree, root⟩
      cases root <;> simp only [rootTwoTypeWeight] <;> ac_rfl
    _ = rootW t.rootType t.tree.rootDegree * twoTypeWeight w t := by
      rw [rootTwoTypeWeight_eq_twoTypeWeight]

/-- Total finite weight on a prescribed root-and-colour-count cell. The sum is zero on an empty
cell or when every tree in the cell has weight zero. -/
noncomputable def countNormalizer (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) : ℝ≥0 :=
  ∑ t : CountCell root a b, twoTypeWeight w t

/-- Count-cell normalizers partition the total weight on the corresponding size cell. -/
theorem sum_countNormalizer_antidiagonal (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (n : ℕ) :
    ∑ ab ∈ Finset.antidiagonal n, countNormalizer w root ab.1 ab.2 =
      ∑ t : SizeCell root n, twoTypeWeight w t := by
  classical
  let e : (Σ ab : {ab : ℕ × ℕ // ab ∈ Finset.antidiagonal n},
      CountCell root ab.1.1 ab.1.2) ≃ SizeCell root n :=
    { toFun := fun x => ⟨x.2.1, x.2.2.1,
        (countCell_size x.2).trans (Finset.mem_antidiagonal.mp x.1.2)⟩
      invFun := fun t =>
        ⟨⟨(count t.1 .even, count t.1 .odd), by
          simp only [Finset.mem_antidiagonal]
          exact (size_eq_count_add_count t.1).symm.trans t.2.2⟩,
          ⟨t.1, t.2.1, rfl, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨tree, r⟩, hr, ha, hb⟩⟩
        dsimp at ha hb ⊢
        subst a
        subst b
        rfl
      right_inv := by
        intro t
        apply Subtype.ext
        rfl }
  rw [Finset.sum_subtype (Finset.antidiagonal n) (fun _ => Iff.rfl)
    (fun ab : ℕ × ℕ => countNormalizer w root ab.1 ab.2)]
  unfold countNormalizer
  refine (Fintype.sum_sigma' (fun (ab : {ab : ℕ × ℕ // ab ∈ Finset.antidiagonal n})
    (t : CountCell root ab.1.1 ab.1.2) =>
    twoTypeWeight w t.1)).symm.trans ?_
  simpa [e] using Equiv.sum_comp e (fun t : SizeCell root n => twoTypeWeight w t)

/-- Total finite root-biased weight on a prescribed root-and-colour-count cell. The sum is zero
on an empty cell or when every tree in the cell has root-biased weight zero. -/
noncomputable def rootCountNormalizer (rootW w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) : ℝ≥0 :=
  ∑ t : CountCell root a b, rootTwoTypeWeight rootW w t

/-- Without an exceptional root law, the root-biased and ordinary normalizers coincide. -/
theorem rootCountNormalizer_eq_countNormalizer (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) :
    rootCountNormalizer w w root a b = countNormalizer w root a b := by
  apply Finset.sum_congr rfl
  intro t _
  exact rootTwoTypeWeight_eq_twoTypeWeight w t.1

/-- The finite alternating law conditioned on root type and both colour counts. -/
noncomputable def countPMF (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) (h : 0 < countNormalizer w root a b) :
    PMF (CountCell root a b) :=
  BGW.Probability.weightedFinitePMFNNReal _ h

/-- An atom of the count-conditioned law is its alternating weight divided by the cell
normalizer. -/
theorem countPMF_apply (w : VertexType → ℕ → ℝ≥0) (root : VertexType) (a b : ℕ)
    (h : 0 < countNormalizer w root a b) (t : CountCell root a b) :
    countPMF w root a b h t =
      (twoTypeWeight w t : ℝ≥0∞) / (countNormalizer w root a b : ℝ≥0∞) := by
  unfold countPMF BGW.Probability.weightedFinitePMFNNReal countNormalizer
  rw [BGW.Probability.weightedFinitePMF_apply, ENNReal.ofNNReal_finsetSum]

/-- The finite alternating law with an exceptional root offspring weight, conditioned on root
type and both colour counts. -/
noncomputable def rootCountPMF (rootW w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) (h : 0 < rootCountNormalizer rootW w root a b) :
    PMF (CountCell root a b) :=
  BGW.Probability.weightedFinitePMFNNReal _ h

/-- An atom of the root-biased count-conditioned law is its direct root-biased weight divided by
its cell normalizer. -/
theorem rootCountPMF_apply (rootW w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) (h : 0 < rootCountNormalizer rootW w root a b)
    (t : CountCell root a b) :
    rootCountPMF rootW w root a b h t =
      (rootTwoTypeWeight rootW w t : ℝ≥0∞) /
        (rootCountNormalizer rootW w root a b : ℝ≥0∞) := by
  unfold rootCountPMF BGW.Probability.weightedFinitePMFNNReal rootCountNormalizer
  rw [BGW.Probability.weightedFinitePMF_apply, ENNReal.ofNNReal_finsetSum]

/-- With no exceptional root law, the root-biased and ordinary biconditioned laws agree. The
hypothesis `h'` follows from `h` through `rootCountNormalizer_eq_countNormalizer`, but is retained
to type the left-hand side. -/
theorem rootCountPMF_eq_countPMF (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) (h : 0 < countNormalizer w root a b)
    (h' : 0 < rootCountNormalizer w w root a b) :
    rootCountPMF w w root a b h' = countPMF w root a b h := by
  apply PMF.ext
  intro t
  rw [rootCountPMF_apply, countPMF_apply, rootTwoTypeWeight_eq_twoTypeWeight,
    rootCountNormalizer_eq_countNormalizer]

/-- Type-dependent exponential tilt, reusing the scalar weighted-bridge tilt at each colour.
With `0 ^ 0 = 1`, `twoTypeTilt w c d r 0 = c r * w r 0` even when `d r = 0`. -/
def twoTypeTilt (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0) :
    VertexType → ℕ → ℝ≥0 :=
  fun r => BGW.Probability.WeightedBridge.tilt (w r) (c r) (d r)

private theorem rootTwoTypeWeight_tilt_even_aux (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (t : TwoTypeTree) (ht : t.rootType = .even) :
    rootTwoTypeWeight (twoTypeTilt rootW c d) (twoTypeTilt w c d) t =
      (c .even ^ count t .even * c .odd ^ count t .odd *
        d .even ^ count t .odd * d .odd ^ (count t .even - 1)) *
      rootTwoTypeWeight rootW w t := by
  rcases t with ⟨tree, root⟩
  cases root with
  | odd => simp at ht
  | even =>
    rw [rootTwoTypeWeight_mk_even, rootTwoTypeWeight_mk_even]
    simp only [count, twoTypeTilt, BGW.Probability.WeightedBridge.tilt, prod_map_tilt]
    have h₁ := (parityDegrees_sums tree).1
    have h₂ := (parityDegrees_sums tree).2
    rw [parityDegrees_fst_eq_cons] at h₁ h₂ ⊢
    simp only [List.tail_cons, List.length_cons, List.sum_cons, Nat.add_sub_cancel] at h₁ h₂ ⊢
    have hsum : (parityDegrees tree).2.sum = (parityDegrees tree).1.tail.length := by
      omega
    rw [← h₁, hsum]
    simp only [pow_add, pow_succ]
    ac_rfl

private theorem rootTwoTypeWeight_tilt_odd_aux (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (t : TwoTypeTree) (ht : t.rootType = .odd) :
    rootTwoTypeWeight (twoTypeTilt rootW c d) (twoTypeTilt w c d) t =
      (c .even ^ count t .even * c .odd ^ count t .odd *
        d .even ^ (count t .odd - 1) * d .odd ^ count t .even) *
      rootTwoTypeWeight rootW w t := by
  rcases t with ⟨tree, root⟩
  cases root with
  | even => simp at ht
  | odd =>
    rw [rootTwoTypeWeight_mk_odd, rootTwoTypeWeight_mk_odd]
    simp only [count, twoTypeTilt, BGW.Probability.WeightedBridge.tilt, prod_map_tilt]
    have h₁ := (parityDegrees_sums tree).1
    have h₂ := (parityDegrees_sums tree).2
    rw [parityDegrees_fst_eq_cons] at h₁ h₂ ⊢
    simp only [List.tail_cons, List.length_cons, List.sum_cons, Nat.add_sub_cancel] at h₁ h₂ ⊢
    have hsum : (parityDegrees tree).2.sum = (parityDegrees tree).1.tail.length := by
      omega
    rw [← h₁, hsum]
    simp only [pow_add, pow_succ]
    ac_rfl

private theorem coe_mul_div_coe_mul_left (k w n : ℝ≥0) (hk : k ≠ 0) :
    ((k * w : ℝ≥0) : ℝ≥0∞) / ((k * n : ℝ≥0) : ℝ≥0∞) =
      (w : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  exact ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hk) ENNReal.coe_ne_top

/-- On an even-rooted tree, the complete tilt factor depends only on its two colour counts:
`b` edges leave even vertices and `a-1` edges leave odd vertices. The root hypothesis selects
which of the two formulas applies; the other formula fails for the opposite root type. Since an
even root gives `count t .even ≥ 1`, the truncated subtraction `a - 1` is never active here. -/
theorem twoTypeWeight_tilt_even (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (t : TwoTypeTree) (ht : t.rootType = .even) :
    twoTypeWeight (twoTypeTilt w c d) t =
      (c .even ^ count t .even * c .odd ^ count t .odd *
        d .even ^ count t .odd * d .odd ^ (count t .even - 1)) *
      twoTypeWeight w t := by
  simpa only [rootTwoTypeWeight_eq_twoTypeWeight] using
    rootTwoTypeWeight_tilt_even_aux w w c d t ht

/-- On an odd-rooted tree, the complete tilt factor depends only on its two colour counts:
`b-1` edges leave even vertices and `a` edges leave odd vertices. The root hypothesis selects
which of the two formulas applies; the other formula fails for the opposite root type. Since an
odd root gives `count t .odd ≥ 1`, the truncated subtraction `b - 1` is never active here. -/
theorem twoTypeWeight_tilt_odd (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (t : TwoTypeTree) (ht : t.rootType = .odd) :
    twoTypeWeight (twoTypeTilt w c d) t =
      (c .even ^ count t .even * c .odd ^ count t .odd *
        d .even ^ (count t .odd - 1) * d .odd ^ count t .even) *
      twoTypeWeight w t := by
  simpa only [rootTwoTypeWeight_eq_twoTypeWeight] using
    rootTwoTypeWeight_tilt_odd_aux w w c d t ht

/-- Tilting both the exceptional root weight and the ordinary weight on an even-rooted tree gives
the same count-dependent factor as `twoTypeWeight_tilt_even`. -/
theorem rootTwoTypeWeight_tilt_even (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (t : TwoTypeTree) (ht : t.rootType = .even) :
    rootTwoTypeWeight (twoTypeTilt rootW c d) (twoTypeTilt w c d) t =
      (c .even ^ count t .even * c .odd ^ count t .odd *
        d .even ^ count t .odd * d .odd ^ (count t .even - 1)) *
      rootTwoTypeWeight rootW w t := by
  exact rootTwoTypeWeight_tilt_even_aux rootW w c d t ht

/-- Tilting both the exceptional root weight and the ordinary weight on an odd-rooted tree gives
the same count-dependent factor as `twoTypeWeight_tilt_odd`. -/
theorem rootTwoTypeWeight_tilt_odd (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (t : TwoTypeTree) (ht : t.rootType = .odd) :
    rootTwoTypeWeight (twoTypeTilt rootW c d) (twoTypeTilt w c d) t =
      (c .even ^ count t .even * c .odd ^ count t .odd *
        d .even ^ (count t .odd - 1) * d .odd ^ count t .even) *
      rootTwoTypeWeight rootW w t := by
  exact rootTwoTypeWeight_tilt_odd_aux rootW w c d t ht

/-- Normalizer transformation under an exponential tilt on an even-rooted count cell. No
nonzeroness hypotheses are needed. The truncation `a - 1` only matters when `a = 0`, where the
cell is empty and both sides are zero. -/
theorem countNormalizer_tilt_even (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (a b : ℕ) :
    countNormalizer (twoTypeTilt w c d) .even a b =
      (c .even ^ a * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1)) *
        countNormalizer w .even a b := by
  unfold countNormalizer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [twoTypeWeight_tilt_even w c d t.1 t.2.1, t.2.2.1, t.2.2.2]

/-- Normalizer transformation under an exponential tilt on an odd-rooted count cell. No
nonzeroness hypotheses are needed. The truncation `b - 1` only matters when `b = 0`, where the
cell is empty and both sides are zero. -/
theorem countNormalizer_tilt_odd (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (a b : ℕ) :
    countNormalizer (twoTypeTilt w c d) .odd a b =
      (c .even ^ a * c .odd ^ b * d .even ^ (b - 1) * d .odd ^ a) *
        countNormalizer w .odd a b := by
  unfold countNormalizer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [twoTypeWeight_tilt_odd w c d t.1 t.2.1, t.2.2.1, t.2.2.2]

/-- Root-biased normalizer transformation on an even-rooted count cell, with both weight families
tilted by the same parameters. No nonzeroness hypotheses are needed. On the empty cell `a = 0`,
the truncated exponent is irrelevant and both sides are zero. -/
theorem rootCountNormalizer_tilt_even (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (a b : ℕ) :
    rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .even a b =
      (c .even ^ a * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1)) *
        rootCountNormalizer rootW w .even a b := by
  unfold rootCountNormalizer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [rootTwoTypeWeight_tilt_even rootW w c d t.1 t.2.1, t.2.2.1, t.2.2.2]

/-- Root-biased normalizer transformation on an odd-rooted count cell, with both weight families
tilted by the same parameters. No nonzeroness hypotheses are needed. On the empty cell `b = 0`,
the truncated exponent is irrelevant and both sides are zero. -/
theorem rootCountNormalizer_tilt_odd (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (a b : ℕ) :
    rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .odd a b =
      (c .even ^ a * c .odd ^ b * d .even ^ (b - 1) * d .odd ^ a) *
        rootCountNormalizer rootW w .odd a b := by
  unfold rootCountNormalizer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [rootTwoTypeWeight_tilt_odd rootW w c d t.1 t.2.1, t.2.2.1, t.2.2.2]

/-- Exponential tilting does not change the normalized law on an even-rooted count cell. The
hypothesis `h'` forces the constant tilt factor of `countNormalizer_tilt_even` to be nonzero, so
any tilt parameter occurring with positive exponent is nonzero. Then `h` is implied by `h'` but
is retained to type the right-hand side. -/
theorem countPMF_tilt_even (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (a b : ℕ) (h : 0 < countNormalizer w .even a b)
    (h' : 0 < countNormalizer (twoTypeTilt w c d) .even a b) :
    countPMF (twoTypeTilt w c d) .even a b h' = countPMF w .even a b h := by
  have hk : c .even ^ a * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1) ≠ 0 := by
    intro hk
    rw [countNormalizer_tilt_even, hk] at h'
    simp at h'
  apply PMF.ext
  intro t
  rw [countPMF_apply, countPMF_apply, twoTypeWeight_tilt_even w c d t.1 t.2.1,
    t.2.2.1, t.2.2.2, countNormalizer_tilt_even]
  exact coe_mul_div_coe_mul_left _ _ _ hk

/-- Exponential tilting does not change the normalized law on an odd-rooted count cell. The
hypothesis `h'` forces the constant tilt factor of `countNormalizer_tilt_odd` to be nonzero, so
any tilt parameter occurring with positive exponent is nonzero. Then `h` is implied by `h'` but
is retained to type the right-hand side. -/
theorem countPMF_tilt_odd (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (a b : ℕ) (h : 0 < countNormalizer w .odd a b)
    (h' : 0 < countNormalizer (twoTypeTilt w c d) .odd a b) :
    countPMF (twoTypeTilt w c d) .odd a b h' = countPMF w .odd a b h := by
  have hk : c .even ^ a * c .odd ^ b * d .even ^ (b - 1) * d .odd ^ a ≠ 0 := by
    intro hk
    rw [countNormalizer_tilt_odd, hk] at h'
    simp at h'
  apply PMF.ext
  intro t
  rw [countPMF_apply, countPMF_apply, twoTypeWeight_tilt_odd w c d t.1 t.2.1,
    t.2.2.1, t.2.2.2, countNormalizer_tilt_odd]
  exact coe_mul_div_coe_mul_left _ _ _ hk

/-- Tilting both weight families preserves the normalized root-biased law on an even-rooted count
cell. Positivity `h'` forces the constant factor of `rootCountNormalizer_tilt_even` to be nonzero;
thus `h` follows from `h'` and is retained only to type the right-hand side. -/
theorem rootCountPMF_tilt_even (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (a b : ℕ)
    (h : 0 < rootCountNormalizer rootW w .even a b)
    (h' : 0 < rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .even a b) :
    rootCountPMF (twoTypeTilt rootW c d) (twoTypeTilt w c d) .even a b h' =
      rootCountPMF rootW w .even a b h := by
  have hk : c .even ^ a * c .odd ^ b * d .even ^ b * d .odd ^ (a - 1) ≠ 0 := by
    intro hk
    rw [rootCountNormalizer_tilt_even, hk] at h'
    simp at h'
  apply PMF.ext
  intro t
  rw [rootCountPMF_apply, rootCountPMF_apply,
    rootTwoTypeWeight_tilt_even rootW w c d t.1 t.2.1, t.2.2.1, t.2.2.2,
    rootCountNormalizer_tilt_even]
  exact coe_mul_div_coe_mul_left _ _ _ hk

/-- Tilting both weight families preserves the normalized root-biased law on an odd-rooted count
cell. Positivity `h'` forces the constant factor of `rootCountNormalizer_tilt_odd` to be nonzero;
thus `h` follows from `h'` and is retained only to type the right-hand side. -/
theorem rootCountPMF_tilt_odd (rootW w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (a b : ℕ)
    (h : 0 < rootCountNormalizer rootW w .odd a b)
    (h' : 0 < rootCountNormalizer (twoTypeTilt rootW c d) (twoTypeTilt w c d) .odd a b) :
    rootCountPMF (twoTypeTilt rootW c d) (twoTypeTilt w c d) .odd a b h' =
      rootCountPMF rootW w .odd a b h := by
  have hk : c .even ^ a * c .odd ^ b * d .even ^ (b - 1) * d .odd ^ a ≠ 0 := by
    intro hk
    rw [rootCountNormalizer_tilt_odd, hk] at h'
    simp at h'
  apply PMF.ext
  intro t
  rw [rootCountPMF_apply, rootCountPMF_apply,
    rootTwoTypeWeight_tilt_odd rootW w c d t.1 t.2.1, t.2.2.1, t.2.2.2,
    rootCountNormalizer_tilt_odd]
  exact coe_mul_div_coe_mul_left _ _ _ hk

end BGW.Multitype.TwoType
