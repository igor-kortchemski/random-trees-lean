/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.CountConditioning

/-!
# Borel weights for the [FerayKortchemski2018] dual-tree law

This module defines the colour-indexed Borel weights and evaluates their shifted-root
finite conditioning atoms and normalizers.
-/

@[expose] public section

open BGW
open scoped BigOperators ENNReal NNReal

namespace BGW.Multitype.TwoType.LongCycleFactorization

noncomputable section

/-- The unnormalized Borel weight `a b^i (i+1)^(i-1) / i!` in `ℝ≥0`. -/
def borelWeight (a b : ℝ≥0) (i : ℕ) : ℝ≥0 :=
  a * b ^ i * ((i + 1 : ℕ) : ℝ≥0) ^ (i - 1) / (Nat.factorial i : ℝ≥0)

/-- Colour-indexed Borel weights: black is even and white is odd. -/
def borelWeights (aBullet bBullet aCirc bCirc : ℝ≥0) : VertexType → ℕ → ℝ≥0
  | .even => borelWeight aBullet bBullet
  | .odd => borelWeight aCirc bCirc

private def borelPositiveCellTree (N A : ℕ) : PlaneTree :=
  .node (.node (List.replicate (N - 1) .leaf) :: List.replicate (A - 1) .leaf)

private theorem count_borelPositiveCellTree (N A : ℕ) (hN : 0 < N) (hA : 0 < A) :
    count ⟨borelPositiveCellTree N A, .even⟩ .even = N ∧
      count ⟨borelPositiveCellTree N A, .even⟩ .odd = A := by
  have hNs : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hAs : A - 1 + 1 = A := Nat.sub_add_cancel hA
  constructor <;>
    simp [borelPositiveCellTree, count, parityDegrees_node, PlaneTree.leaf, hNs, hAs]

private def borelPositiveCellMem (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) : CountCell .even N A :=
  ⟨⟨borelPositiveCellTree N A, .even⟩, rfl,
    (count_borelPositiveCellTree N A hN hA).1,
    (count_borelPositiveCellTree N A hN hA).2⟩

private theorem rootTwoTypeWeight_pos_of_pos {w : VertexType → ℕ → ℝ≥0}
    {N A : ℕ} (t : CountCell .even N A) (hw : ∀ c k, 0 < w c k)
    (hd : 0 < t.1.tree.rootDegree) :
    0 < rootTwoTypeWeight
      (Function.update w .even (degreeShift (w .even))) w t.1 := by
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  rw [← htroot, rootTwoTypeWeight_mk_even]
  apply mul_pos
  · rw [Function.update_self]
    cases hdegree : t.1.tree.rootDegree with
    | zero => omega
    | succ d =>
      rw [degreeShift_succ]
      exact hw _ _
  · apply mul_pos <;> apply List.prod_pos <;>
      intro x hx <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx <;> exact hw _ _

/-- Positive Borel parameters give strictly positive weight at every degree. -/
theorem borelWeight_pos {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    0 < borelWeight a b i := by
  unfold borelWeight
  positivity

/-- The Borel shifted-root atom at root degree `i + 1`, exposing the factor `μ_bullet(i)`.
Ordinary Borel weights remain on every nonroot vertex. -/
theorem borelShiftedRootAtom (aBullet bBullet aCirc bCirc : ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even N A)
    (t : CountCell .even N A) (i : ℕ) (hi : t.1.tree.rootDegree = i + 1) :
    rootCountPMF
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even N A h t =
      (((borelWeight aBullet bBullet i *
        ((((parityDegrees t.1.tree).1.tail.map
          ((borelWeights aBullet bBullet aCirc bCirc) .even)).prod) *
          ((parityDegrees t.1.tree).2.map
            ((borelWeights aBullet bBullet aCirc bCirc) .odd)).prod) : ℝ≥0)) : ℝ≥0∞) /
        (rootCountNormalizer
          (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
            (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
          (borelWeights aBullet bBullet aCirc bCirc) .even N A : ℝ≥0∞) := by
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  rw [rootCountPMF_apply, ← htroot, rootTwoTypeWeight_mk_even, Function.update_self,
    hi, degreeShift_succ]
  rfl

/-- Positive Borel parameters give a positive `(n-K,K+1)` shifted-root normalizer. -/
theorem borelRootCountNormalizer_pos {aBullet bBullet aCirc bCirc : ℝ≥0}
    (haBullet : 0 < aBullet) (hbBullet : 0 < bBullet)
    (haCirc : 0 < aCirc) (hbCirc : 0 < bCirc) {n K : ℕ}
    (hKn : K < n) :
    0 < rootCountNormalizer
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1) := by
  classical
  have hw : ∀ c k, 0 < borelWeights aBullet bBullet aCirc bCirc c k := by
    intro c k
    cases c <;> exact borelWeight_pos (by assumption) (by assumption) k
  unfold rootCountNormalizer
  exact Finset.sum_pos' (fun t ht => bot_le)
    ⟨borelPositiveCellMem (n - K) (K + 1) (by omega) (by omega), Finset.mem_univ _,
      rootTwoTypeWeight_pos_of_pos _ hw (by
        simp [borelPositiveCellMem, borelPositiveCellTree])⟩

end

end BGW.Multitype.TwoType.LongCycleFactorization
