/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.Scoop
public import BGW.Multitype.TwoType.GeometricReduction
public import BGW.RandomMaps.ScoopBoltzmannTriangulationAuxTree

/-! # Vertex products for exposure-Boltzmann triangulations -/

@[expose] public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps.ScoopBoltzmannTriangulationAux

private def blackVertexNodeEquiv (ts : List PlaneTree) :
    BlackVertex (PlaneTree.node ts) ≃ Σ i : Fin ts.length, WhiteVertex ts[i.1] where
  toFun b := by
    match hb : b.1.1 with
    | [] => exact False.elim (by
        have ho := b.2
        rw [hb] at ho
        exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) ho)
    | i :: u =>
      have hs := b.1.2
      rw [hb, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons] at hs
      have hi : i < ts.length := by
        by_contra hi
        have hs' := hs
        have hget : ts[i]? = none := List.getElem?_eq_none_iff.mpr (le_of_not_gt hi)
        rw [hget] at hs'
        simp at hs'
      let s := ts[i]
      have hu : s.IsVertex u := by
        simpa only [PlaneTree.IsVertex, List.getElem?_eq_getElem hi, Option.bind_some, s] using hs
      have he : Even u.length := by
        have ho := b.2
        rw [hb] at ho
        obtain ⟨k, hk⟩ := ho
        simp only [List.length_cons] at hk
        exact ⟨k, by omega⟩
      exact ⟨⟨i, hi⟩, ⟨⟨u, hu⟩, he⟩⟩
  invFun x :=
    let i := x.1
    let u := x.2
    ⟨⟨i.1 :: u.1.1, by
        obtain ⟨s, hs⟩ := u.1.2
        refine ⟨s, ?_⟩
        simp only [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem i.isLt,
          Option.bind_some]
        exact hs⟩, by
        obtain ⟨k, hk⟩ := u.2
        simp only [List.length_cons]
        exact ⟨k, by omega⟩⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, ho⟩
    cases v with
    | nil => exact False.elim ((Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) ho)
    | cons i u => rfl
  right_inv := by
    rintro ⟨i, ⟨⟨u, hu⟩, he⟩⟩
    rfl

private def whiteVertexNodeEquiv (ts : List PlaneTree) :
    WhiteVertex (PlaneTree.node ts) ≃ Option (Σ i : Fin ts.length, BlackVertex ts[i.1]) where
  toFun w := by
    match hw : w.1.1 with
    | [] => exact none
    | i :: u =>
      have hs := w.1.2
      rw [hw, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons] at hs
      have hi : i < ts.length := by
        by_contra hi
        have hs' := hs
        have hget : ts[i]? = none := List.getElem?_eq_none_iff.mpr (le_of_not_gt hi)
        rw [hget] at hs'
        simp at hs'
      let s := ts[i]
      have hu : s.IsVertex u := by
        simpa only [PlaneTree.IsVertex, List.getElem?_eq_getElem hi, Option.bind_some, s] using hs
      have ho : Odd u.length := by
        have he := w.2
        rw [hw] at he
        obtain ⟨k, hk⟩ := he
        simp only [List.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      exact some ⟨⟨i, hi⟩, ⟨⟨u, hu⟩, ho⟩⟩
  invFun x :=
    match x with
    | none => ⟨⟨[], ⟨PlaneTree.node ts, rfl⟩⟩, ⟨0, rfl⟩⟩
    | some y =>
      let i := y.1
      let u := y.2
      ⟨⟨i.1 :: u.1.1, by
          obtain ⟨s, hs⟩ := u.1.2
          refine ⟨s, ?_⟩
          simp only [PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem i.isLt,
            Option.bind_some]
          exact hs⟩, by
          obtain ⟨k, hk⟩ := u.2
          simp only [List.length_cons]
          exact ⟨k + 1, by omega⟩⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, he⟩
    cases v <;> rfl
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some y =>
      obtain ⟨i, ⟨⟨u, hu⟩, ho⟩⟩ := y
      rfl

private theorem whiteBlackProducts_eq_parityWeights (F : ℕ → ℝ≥0) (t : PlaneTree) :
    ((∏ᶠ w : WhiteVertex t, F (childCount t w.1.1)) =
      ((parityWeights F (fun _ => 1) t).1)) ∧
    ((∏ᶠ b : BlackVertex t, F (childCount t b.1.1)) =
      ((parityWeights F (fun _ => 1) t).2)) := by
  induction t with
  | node ts ih =>
    let _ : Finite (WhiteVertex (PlaneTree.node ts)) :=
      Finite.of_injective (fun w : WhiteVertex (PlaneTree.node ts) => w.1) Subtype.val_injective
    let _ : Finite (BlackVertex (PlaneTree.node ts)) :=
      Finite.of_injective (fun b : BlackVertex (PlaneTree.node ts) => b.1) Subtype.val_injective
    let _ := Fintype.ofFinite (WhiteVertex (PlaneTree.node ts))
    let _ := Fintype.ofFinite (BlackVertex (PlaneTree.node ts))
    let _ : ∀ i : Fin ts.length, Finite (WhiteVertex ts[i.1]) := fun i =>
      Finite.of_injective (fun w : WhiteVertex ts[i.1] => w.1) Subtype.val_injective
    let _ : ∀ i : Fin ts.length, Finite (BlackVertex ts[i.1]) := fun i =>
      Finite.of_injective (fun b : BlackVertex ts[i.1] => b.1) Subtype.val_injective
    let _ : ∀ i : Fin ts.length, Fintype (WhiteVertex ts[i.1]) := fun i => Fintype.ofFinite _
    let _ : ∀ i : Fin ts.length, Fintype (BlackVertex ts[i.1]) := fun i => Fintype.ofFinite _
    constructor
    · calc
        (∏ᶠ w : WhiteVertex (PlaneTree.node ts), F (childCount (PlaneTree.node ts) w.1.1)) =
            ∏ᶠ x : Option (Σ i : Fin ts.length, BlackVertex ts[i.1]),
              F (childCount (PlaneTree.node ts) ((whiteVertexNodeEquiv ts).symm x).1.1) :=
          (finprod_comp_equiv (whiteVertexNodeEquiv ts).symm).symm
        _ = F ts.length * ∏ᶠ x : Σ i : Fin ts.length, BlackVertex ts[i.1],
              F (childCount (PlaneTree.node ts) (x.1.1 :: x.2.1.1)) := by
          rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_option]
          simp [whiteVertexNodeEquiv, childCount, PlaneTree.fringe?]
        _ = F ts.length * ∏ i : Fin ts.length,
              ((parityWeights F (fun _ => 1) ts[i.1]).2) := by
          congr 1
          rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro i _
          rw [← (ih ts[i.1] (List.get_mem ts i)).2, finprod_eq_prod_of_fintype]
          apply Finset.prod_congr rfl
          intro y _
          change F (childCount (PlaneTree.node ts) (i.1 :: y.1.1)) = F (childCount ts[i.1] y.1.1)
          simp [childCount, PlaneTree.fringe?]
        _ = ((parityWeights F (fun _ => 1) (PlaneTree.node ts)).1) := by
          have hfun : (List.ofFn fun i : Fin ts.length =>
              (parityWeights F (fun _ => 1) ts[i.1]).2) =
              ts.map (fun t => (parityWeights F (fun _ => 1) t).2) := by
            conv_rhs => rw [← List.ofFn_get ts]
            have hcomp : (fun t => (parityWeights F (fun _ => 1) t).2) ∘ ts.get =
                (fun i : Fin ts.length => (parityWeights F (fun _ => 1) ts[i.1]).2) := by
              funext i
              exact congrArg (fun t => (parityWeights F (fun _ => 1) t).2) List.get_eq_getElem
            have hEq := (List.map_ofFn (f := ts.get)
              (g := fun t => (parityWeights F (fun _ => 1) t).2)).symm
            rw [hcomp] at hEq
            exact hEq
          rw [← List.prod_ofFn, hfun]
          exact (parityWeights_even_node F (fun _ => 1) ts).symm
    · calc
        (∏ᶠ b : BlackVertex (PlaneTree.node ts), F (childCount (PlaneTree.node ts) b.1.1)) =
            ∏ᶠ x : Σ i : Fin ts.length, WhiteVertex ts[i.1],
              F (childCount (PlaneTree.node ts) ((blackVertexNodeEquiv ts).symm x).1.1) :=
          (finprod_comp_equiv (blackVertexNodeEquiv ts).symm).symm
        _ = ∏ i : Fin ts.length,
              ((parityWeights F (fun _ => 1) ts[i.1]).1) := by
          rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro i _
          rw [← (ih ts[i.1] (List.get_mem ts i)).1, finprod_eq_prod_of_fintype]
          apply Finset.prod_congr rfl
          intro y _
          change F (childCount (PlaneTree.node ts) (i.1 :: y.1.1)) = F (childCount ts[i.1] y.1.1)
          simp [childCount, PlaneTree.fringe?]
        _ = ((parityWeights F (fun _ => 1) (PlaneTree.node ts)).2) := by
          have hfun : (List.ofFn fun i : Fin ts.length =>
              (parityWeights F (fun _ => 1) ts[i.1]).1) =
              ts.map (fun t => (parityWeights F (fun _ => 1) t).1) := by
            conv_rhs => rw [← List.ofFn_get ts]
            have hcomp : (fun t => (parityWeights F (fun _ => 1) t).1) ∘ ts.get =
                (fun i : Fin ts.length => (parityWeights F (fun _ => 1) ts[i.1]).1) := by
              funext i
              exact congrArg (fun t => (parityWeights F (fun _ => 1) t).1) List.get_eq_getElem
            have hEq := (List.map_ofFn (f := ts.get)
              (g := fun t => (parityWeights F (fun _ => 1) t).1)).symm
            rw [hcomp] at hEq
            exact hEq
          rw [← List.prod_ofFn, hfun]
          simpa only [one_mul] using (parityWeights_odd_node F (fun _ => 1) ts).symm



private theorem parityWeights_split (w₀ w₁ : ℕ → ℝ≥0) (t : PlaneTree) :
    ((parityWeights w₀ w₁ t).1 =
        (parityWeights w₀ (fun _ => 1) t).1 *
          (parityWeights (fun _ => 1) w₁ t).1) ∧
      ((parityWeights w₀ w₁ t).2 =
        (parityWeights w₀ (fun _ => 1) t).2 *
          (parityWeights (fun _ => 1) w₁ t).2) := by
  induction t with
  | node ts ih =>
    have hmap₂ : (ts.map fun t => (parityWeights w₀ w₁ t).2) =
        ts.map fun t => (parityWeights w₀ (fun _ => 1) t).2 *
          (parityWeights (fun _ => 1) w₁ t).2 :=
      List.map_congr_left fun t ht => (ih t ht).2
    have hmap₁ : (ts.map fun t => (parityWeights w₀ w₁ t).1) =
        ts.map fun t => (parityWeights w₀ (fun _ => 1) t).1 *
          (parityWeights (fun _ => 1) w₁ t).1 :=
      List.map_congr_left fun t ht => (ih t ht).1
    constructor <;>
      simp only [parityWeights_even_node, parityWeights_odd_node, hmap₁, hmap₂,
        List.prod_map_mul, one_mul] <;> ac_rfl

private theorem parityWeights_flip (w₀ w₁ : ℕ → ℝ≥0) (t : PlaneTree) :
    ((parityWeights w₀ w₁ t).1 = (parityWeights w₁ w₀ t).2) ∧
      ((parityWeights w₀ w₁ t).2 = (parityWeights w₁ w₀ t).1) := by
  induction t with
  | node ts ih =>
    constructor
    · rw [parityWeights_even_node, parityWeights_odd_node]
      congr 1
      exact congrArg List.prod (List.map_congr_left fun s hs => (ih s hs).2)
    · rw [parityWeights_odd_node, parityWeights_even_node]
      congr 1
      exact congrArg List.prod (List.map_congr_left fun s hs => (ih s hs).1)

/-- Alternating two-type weights are the product over white and black vertices. -/
theorem twoTypeWeight_eq_whiteBlackProducts (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (t : PlaneTree) :
    twoTypeWeight (geometricWeights a b μ) ⟨t, .even⟩ =
      (∏ᶠ w : WhiteVertex t, a * b ^ childCount t w.1.1) *
        ∏ᶠ b : BlackVertex t, μ (childCount t b.1.1) := by
  rw [twoTypeWeight]
  change (parityWeights (geometricWeights a b μ .even) μ t).1 = _
  rw [(parityWeights_flip (geometricWeights a b μ .even) μ t).1,
    (parityWeights_split μ (geometricWeights a b μ .even) t).2,
    ← (whiteBlackProducts_eq_parityWeights μ t).2,
    ← (parityWeights_flip (geometricWeights a b μ .even) (fun _ => 1) t).1,
    ← (whiteBlackProducts_eq_parityWeights (geometricWeights a b μ .even) t).1,
    mul_comm]
  simp only [geometricWeights]

/-- Normalize a geometric alternating tree weight into white and black products. -/
theorem treeWeight_factor (F b Z c : ℝ≥0) (Q : ℕ → ℝ≥0)
    (hsub : F * (1 - b) = c) (hxi : F * b = Z) (hZ : Z ≠ 0) (t : PlaneTree) :
    F ^ t.size * twoTypeWeight (geometricWeights (1 - b) b (fun k => Z⁻¹ * Q (k + 1)))
      ⟨t, .even⟩ = c ^ Nat.card (WhiteVertex t) *
        ∏ᶠ v : BlackVertex t, Q (childCount t v.1.1 + 1) := by
  classical
  let _ : Finite (WhiteVertex t) :=
    Finite.of_injective (fun w : WhiteVertex t => w.1) Subtype.val_injective
  let _ := Fintype.ofFinite (WhiteVertex t)
  let _ : Finite (BlackVertex t) :=
    Finite.of_injective (fun v : BlackVertex t => v.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex t)
  have hwhite : (∏ᶠ w : WhiteVertex t, (1 - b) * b ^ childCount t w.1.1) =
      (1 - b) ^ Nat.card (WhiteVertex t) * b ^ Nat.card (BlackVertex t) := by
    rw [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum]
    simp only [Finset.card_univ, Nat.card_eq_fintype_card]
    rw [← finsum_eq_sum_of_fintype, finsum_childCount_whiteVertex, Nat.card_eq_fintype_card]
  have hblack : (∏ᶠ v : BlackVertex t, Z⁻¹ * Q (childCount t v.1.1 + 1)) =
      Z⁻¹ ^ Nat.card (BlackVertex t) * ∏ᶠ v : BlackVertex t,
        Q (childCount t v.1.1 + 1) := by
    rw [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Finset.prod_const]
    simp only [Finset.card_univ, Nat.card_eq_fintype_card]
    rw [finprod_eq_prod_of_fintype]
  rw [twoTypeWeight_eq_whiteBlackProducts, hwhite, hblack, ← natCard_white_add_black t, pow_add]
  calc
    _ = (F * (1 - b)) ^ Nat.card (WhiteVertex t) *
        (F * b * Z⁻¹) ^ Nat.card (BlackVertex t) *
        ∏ᶠ v : BlackVertex t, Q (childCount t v.1.1 + 1) := by
      simp only [mul_pow]
      ac_rfl
    _ = _ := by rw [hsub, hxi, mul_assoc, mul_inv_cancel₀ hZ, one_pow, one_mul]

end BGW.RandomMaps.ScoopBoltzmannTriangulationAux

end
