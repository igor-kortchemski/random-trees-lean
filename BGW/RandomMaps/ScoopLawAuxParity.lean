/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Cactus
public import BGW.Multitype.TwoType.GeometricDegrees
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Parity-weight presentation of black filling products

Private recursive identification of products over odd-depth vertices with alternating weights.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

private def parityWeightsEN (w₀ w₁ : ℕ → ℝ≥0∞) :
    PlaneTree → ℝ≥0∞ × ℝ≥0∞ :=
  BGW.PlaneTree.fold fun rs =>
    (w₀ rs.length * (rs.map Prod.snd).prod, w₁ rs.length * (rs.map Prod.fst).prod)

private theorem parityWeightsEN_even_node (w₀ w₁ : ℕ → ℝ≥0∞) (ts : List PlaneTree) :
    (parityWeightsEN w₀ w₁ (PlaneTree.node ts)).1 =
      w₀ ts.length * (ts.map fun t => (parityWeightsEN w₀ w₁ t).2).prod := by
  simp [parityWeightsEN, List.map_map, Function.comp_def]

private theorem parityWeightsEN_odd_node (w₀ w₁ : ℕ → ℝ≥0∞) (ts : List PlaneTree) :
    (parityWeightsEN w₀ w₁ (PlaneTree.node ts)).2 =
      w₁ ts.length * (ts.map fun t => (parityWeightsEN w₀ w₁ t).1).prod := by
  simp [parityWeightsEN, List.map_map, Function.comp_def]

private theorem parityWeightsEN_eq_prod_parityDegrees (w₀ w₁ : ℕ → ℝ≥0∞)
    (t : PlaneTree) :
    (parityWeightsEN w₀ w₁ t).1 =
        ((parityDegrees t).1.map w₀).prod * ((parityDegrees t).2.map w₁).prod ∧
      (parityWeightsEN w₀ w₁ t).2 =
        ((parityDegrees t).1.map w₁).prod * ((parityDegrees t).2.map w₀).prod := by
  induction t with
  | node ts ih =>
    have hmap₂ : (ts.map fun t => (parityWeightsEN w₀ w₁ t).2) =
        ts.map fun t => ((parityDegrees t).1.map w₁).prod *
          ((parityDegrees t).2.map w₀).prod :=
      List.map_congr_left fun t ht => (ih t ht).2
    have hmap₁ : (ts.map fun t => (parityWeightsEN w₀ w₁ t).1) =
        ts.map fun t => ((parityDegrees t).1.map w₀).prod *
          ((parityDegrees t).2.map w₁).prod :=
      List.map_congr_left fun t ht => (ih t ht).1
    constructor
    · simp only [parityWeightsEN_even_node, parityDegrees_node, hmap₂, List.map_cons,
        List.prod_cons, List.map_flatten, List.prod_flatten, List.map_map,
        Function.comp_def, List.prod_map_mul]
      ac_rfl
    · simp only [parityWeightsEN_odd_node, parityDegrees_node, hmap₁, List.map_cons,
        List.prod_cons, List.map_flatten, List.prod_flatten, List.map_map,
        Function.comp_def, List.prod_map_mul]
      ac_rfl

private theorem prod_map_scaled (w : ℕ → ℝ≥0∞) (c d : ℝ≥0∞) (l : List ℕ) :
    (l.map fun k => c ^ k * d * w k).prod =
      c ^ l.sum * d ^ l.length * (l.map w).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, ih,
      pow_add, pow_one]
    ac_rfl

private theorem coe_listProdScoopLaw (l : List ℝ≥0) :
    (l.prod : ℝ≥0∞) = (l.map ENNReal.ofNNRealHom).prod :=
  map_list_prod ENNReal.ofNNRealHom l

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

private theorem whiteBlackProducts_eq_parityWeights (F : ℕ → ℝ≥0∞) (t : PlaneTree) :
    ((∏ᶠ w : WhiteVertex t, F (childCount t w.1.1)) =
      ((parityWeightsEN F (fun _ => 1) t).1 : ℝ≥0∞)) ∧
    ((∏ᶠ b : BlackVertex t, F (childCount t b.1.1)) =
      ((parityWeightsEN F (fun _ => 1) t).2 : ℝ≥0∞)) := by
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
              ((parityWeightsEN F (fun _ => 1) ts[i.1]).2 : ℝ≥0∞) := by
          congr 1
          rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro i _
          rw [← (ih ts[i.1] (List.get_mem ts i)).2, finprod_eq_prod_of_fintype]
          apply Finset.prod_congr rfl
          intro y _
          change F (childCount (PlaneTree.node ts) (i.1 :: y.1.1)) = F (childCount ts[i.1] y.1.1)
          simp [childCount, PlaneTree.fringe?]
        _ = ((parityWeightsEN F (fun _ => 1) (PlaneTree.node ts)).1 : ℝ≥0∞) := by
          have hfun : (List.ofFn fun i : Fin ts.length =>
              (parityWeightsEN F (fun _ => 1) ts[i.1]).2) =
              ts.map (fun t => (parityWeightsEN F (fun _ => 1) t).2) := by
            conv_rhs => rw [← List.ofFn_get ts]
            have hcomp : (fun t => (parityWeightsEN F (fun _ => 1) t).2) ∘ ts.get =
                (fun i : Fin ts.length => (parityWeightsEN F (fun _ => 1) ts[i.1]).2) := by
              funext i
              exact congrArg (fun t => (parityWeightsEN F (fun _ => 1) t).2) List.get_eq_getElem
            have hEq := (List.map_ofFn (f := ts.get)
              (g := fun t => (parityWeightsEN F (fun _ => 1) t).2)).symm
            rw [hcomp] at hEq
            exact hEq
          rw [← List.prod_ofFn, hfun]
          exact (parityWeightsEN_even_node F (fun _ => 1) ts).symm
    · calc
        (∏ᶠ b : BlackVertex (PlaneTree.node ts), F (childCount (PlaneTree.node ts) b.1.1)) =
            ∏ᶠ x : Σ i : Fin ts.length, WhiteVertex ts[i.1],
              F (childCount (PlaneTree.node ts) ((blackVertexNodeEquiv ts).symm x).1.1) :=
          (finprod_comp_equiv (blackVertexNodeEquiv ts).symm).symm
        _ = ∏ i : Fin ts.length,
              ((parityWeightsEN F (fun _ => 1) ts[i.1]).1 : ℝ≥0∞) := by
          rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro i _
          rw [← (ih ts[i.1] (List.get_mem ts i)).1, finprod_eq_prod_of_fintype]
          apply Finset.prod_congr rfl
          intro y _
          change F (childCount (PlaneTree.node ts) (i.1 :: y.1.1)) = F (childCount ts[i.1] y.1.1)
          simp [childCount, PlaneTree.fringe?]
        _ = ((parityWeightsEN F (fun _ => 1) (PlaneTree.node ts)).2 : ℝ≥0∞) := by
          have hfun : (List.ofFn fun i : Fin ts.length =>
              (parityWeightsEN F (fun _ => 1) ts[i.1]).1) =
              ts.map (fun t => (parityWeightsEN F (fun _ => 1) t).1) := by
            conv_rhs => rw [← List.ofFn_get ts]
            have hcomp : (fun t => (parityWeightsEN F (fun _ => 1) t).1) ∘ ts.get =
                (fun i : Fin ts.length => (parityWeightsEN F (fun _ => 1) ts[i.1]).1) := by
              funext i
              exact congrArg (fun t => (parityWeightsEN F (fun _ => 1) t).1) List.get_eq_getElem
            have hEq := (List.map_ofFn (f := ts.get)
              (g := fun t => (parityWeightsEN F (fun _ => 1) t).1)).symm
            rw [hcomp] at hEq
            exact hEq
          rw [← List.prod_ofFn, hfun]
          simpa only [one_mul] using (parityWeightsEN_odd_node F (fun _ => 1) ts).symm

