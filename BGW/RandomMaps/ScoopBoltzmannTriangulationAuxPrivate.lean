/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
public import BGW.Looptrees.Cactus
public import BGW.Multitype.TwoType.Basic

/-! # Private proof material for exposure-Boltzmann triangulations -/

@[expose] public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees
open BGW.Multitype.TwoType
open scoped NNReal BigOperators

namespace BGW.RandomMaps

private theorem natCard_whiteVertex_pos (t : PlaneTree) : 0 < Nat.card (WhiteVertex t) := by
  let w : WhiteVertex t := ⟨⟨[], ⟨t, rfl⟩⟩, ⟨0, rfl⟩⟩
  let _ : Nonempty (WhiteVertex t) := ⟨w⟩
  let _ : Finite (WhiteVertex t) :=
    Finite.of_injective (fun w : WhiteVertex t => w.1) Subtype.val_injective
  exact Nat.card_pos
private theorem card_exterior_add_inner_aux {m : ℕ} (R : RawBoundaryMap m) :
    Nat.card R.ExteriorVertex + R.innerVertexCount =
      Nat.card (OrbitClass R.rotation.vertex) := by
  classical
  let E : R.ExteriorVertex ⊕ {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} ≃
      OrbitClass R.rotation.vertex :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun v => by
      constructor
      · intro h hex
        obtain ⟨d, he, hd⟩ := hex
        exact h d hd he
      · intro h d hd he
        exact h ⟨d, he, hd⟩))).trans
      (Equiv.sumCompl fun v : OrbitClass R.rotation.vertex =>
        ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v)
  rw [RawBoundaryMap.innerVertexCount, ← Nat.card_congr E, Nat.card_sum]
private theorem planeTree_size_eq_one_iff (t : PlaneTree) : t.size = 1 ↔ t = PlaneTree.leaf := by
  constructor
  · intro ht
    cases t with
    | node ts =>
      cases ts with
      | nil => rfl
      | cons s ts =>
        have hs := PlaneTree.size_pos s
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        omega
  · intro ht
    subst t
    exact PlaneTree.size_leaf
/-- The white-root star with `n` black leaves. -/
private def whiteRootStar (n : ℕ) : PlaneTree :=
  PlaneTree.node (List.replicate n PlaneTree.leaf)
/-- The white-root star as an even-rooted tree of size `n + 1`. -/
private def whiteRootStarCell (n : ℕ) : SizeCell .even (n + 1) :=
  ⟨⟨whiteRootStar n, .even⟩, rfl, by
    change (whiteRootStar n).size = n + 1
    rw [whiteRootStar, PlaneTree.size_node, List.map_replicate, List.sum_replicate]
    simp only [PlaneTree.size_leaf, smul_eq_mul, mul_one]
    omega⟩
private theorem twoTypeWeight_whiteRootStarCell
    (w : BGW.Multitype.TwoType.VertexType → ℕ → ℝ≥0) (n : ℕ) :
    twoTypeWeight w (whiteRootStarCell n) = w .even n * w .odd 0 ^ n := by
  change twoTypeWeight w ⟨whiteRootStar n, .even⟩ = _
  rw [twoTypeWeight]
  change (parityWeights (w .even) (w .odd) (whiteRootStar n)).1 = _
  have hleaf : (parityWeights (w .even) (w .odd) PlaneTree.leaf).2 = w .odd 0 := by
    rw [show PlaneTree.leaf = PlaneTree.node [] from rfl, parityWeights_odd_node]
    simp
  rw [whiteRootStar, parityWeights_even_node]
  simp only [List.length_replicate, List.map_replicate, List.prod_replicate, hleaf]
end BGW.RandomMaps

end
