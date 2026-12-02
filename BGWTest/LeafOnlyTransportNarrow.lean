/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.MarkedConditioning.LeafOnly
import BGW.Combinatorics.Dissection.Law

/-!
# Narrow fixed-leaf dissection transport consumer

Compiled examples cover small trees and dissections, cardinalities, conditioning, native
[CurienHaasKortchemski2015] computations, [CurienKortchemski2014NonCrossing] uniformity and
independence, and invariance by non-critical tilts.
-/

namespace BGW.Combinatorics.Dissection

open MeasureTheory ProbabilityTheory
open BGW.PlaneTree BGW.LocallyFinite
open scoped ENNReal BigOperators BGW.LocallyFinite

noncomputable section

example : leafStar 0 = BGW.PlaneTree.leaf := rfl

example : (leafStar 0).degreeCount 0 = 1 := by decide

example : (node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]).size = 3 := by
  decide

example : (leafStar 3).size = 4 ∧ 4 < 5 := by decide

example : (node [node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf],
    BGW.PlaneTree.leaf]).size = 5 := by
  decide

example : IsEmpty (LeafOnlyTree 0) := ⟨fun t => by
  have hs := size_le_two_mul_sub_one t
  have hp := size_pos t.1
  simp only [Nat.mul_zero] at hs
  omega⟩

example : Nonempty (LeafOnlyTree 1) := nonempty_leafOnlyTree (by decide)

private theorem mirror_leaf_simple : BGW.PlaneTree.leaf.mirror = BGW.PlaneTree.leaf := by
  simpa only [BGW.PlaneTree.leaf, List.map_nil, List.reverse_nil] using
    (mirror_node ([] : List BGW.PlaneTree))

example (n : ℕ) : LeafOnlyTree n = LeafTree n := rfl

example : (node [BGW.PlaneTree.leaf,
      node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]]).mirror =
    node [node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], BGW.PlaneTree.leaf] := by
  simp [mirror_node, BGW.PlaneTree.leaf]

example (w : ℕ → ℝ≥0∞) :
    weight w (node [BGW.PlaneTree.leaf, node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]]).mirror =
      weight w (node [BGW.PlaneTree.leaf, node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]]) :=
  weight_mirror w _

example (w : ℕ → ℝ≥0∞) :
    dissectionWeight w (PolygonDissection.empty 2) = w 2 :=
  dissectionWeight_empty w (by decide)

example (w : ℕ → ℝ≥0∞) :
    dissectionWeight w (PolygonDissection.empty 3) = w 3 :=
  dissectionWeight_empty w (by decide)

private theorem diagonal02 : IsDiagonal (n := 3) s(0,2) := by
  let _ : Decidable (IsDiagonal (n := 3) s(0,2)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

private theorem diagonal13 : IsDiagonal (n := 3) s(1,3) := by
  let _ : Decidable (IsDiagonal (n := 3) s(1,3)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

private def quad02 : PolygonDissection 3 := PolygonDissection.singleton s(0,2) diagonal02
private def quad13 : PolygonDissection 3 := PolygonDissection.singleton s(1,3) diagonal13

example (w : ℕ → ℝ≥0∞) (D : PolygonDissection 3) :
    leafOnlyWeight w (dualLeafTree (by decide) D) = w 0 ^ 3 * dissectionWeight w D :=
  leafOnlyWeight_dualLeafTree w (by decide) D

private theorem triangle_diagonals_empty (D : PolygonDissection 2) : D.diagonals = ∅ := by
  let _ : DecidablePred (IsDiagonal (n := 2)) := fun e => by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hdiag := D.isDiagonal e he
  revert hdiag
  refine Sym2.inductionOn e (fun a b => ?_)
  intro hdiag
  fin_cases a <;> fin_cases b <;> revert hdiag <;> decide

private theorem triangle_cases (D : PolygonDissection 2) : D = PolygonDissection.empty 2 :=
  PolygonDissection.ext (triangle_diagonals_empty D)

private theorem card_polygon_two : Fintype.card (PolygonDissection 2) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨PolygonDissection.empty 2, triangle_cases⟩

private theorem quad_diagonal_choices {e : Sym2 (Fin 4)} (he : IsDiagonal (n := 3) e) :
    e = s(0,2) ∨ e = s(1,3) := by
  let _ : DecidablePred (IsDiagonal (n := 3)) := fun e => by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  revert he
  refine Sym2.inductionOn e (fun a b => ?_)
  intro hdiag
  fin_cases a <;> fin_cases b <;> revert hdiag <;> decide

private theorem crossQuad : Cross (n := 3) s(0,2) s(1,3) := by
  let _ : Decidable (Cross (n := 3) s(0,2) s(1,3)) := by
    unfold Cross CyclicBetween
    infer_instance
  decide

private theorem quad_cases (D : PolygonDissection 3) :
    D = PolygonDissection.empty 3 ∨ D = quad02 ∨ D = quad13 := by
  by_cases h02 : s(0,2) ∈ D.diagonals
  · by_cases h13 : s(1,3) ∈ D.diagonals
    · exact False.elim (D.noncrossing _ h02 _ h13 crossQuad)
    · have hs : D.diagonals = {s(0,2)} := by
        apply Finset.Subset.antisymm
        · intro e he
          rcases quad_diagonal_choices (D.isDiagonal e he) with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact False.elim (h13 he)
        · exact Finset.singleton_subset_iff.mpr h02
      exact Or.inr (Or.inl (PolygonDissection.ext hs))
  · by_cases h13 : s(1,3) ∈ D.diagonals
    · have hs : D.diagonals = {s(1,3)} := by
        apply Finset.Subset.antisymm
        · intro e he
          rcases quad_diagonal_choices (D.isDiagonal e he) with rfl | rfl
          · exact False.elim (h02 he)
          · exact Finset.mem_singleton_self _
        · exact Finset.singleton_subset_iff.mpr h13
      exact Or.inr (Or.inr (PolygonDissection.ext hs))
    · have hs : D.diagonals = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        rcases quad_diagonal_choices (D.isDiagonal e he) with rfl | rfl
        · exact h02 he
        · exact h13 he
      exact Or.inl (PolygonDissection.ext hs)

private def dissectionOfFin3 (i : Fin 3) : PolygonDissection 3 :=
  if i = 0 then PolygonDissection.empty 3 else if i = 1 then quad02 else quad13

private noncomputable def finThreeEquivDissection : Fin 3 ≃ PolygonDissection 3 :=
  Equiv.ofBijective dissectionOfFin3 (by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [dissectionOfFin3, quad02, quad13, PolygonDissection.ext_iff,
          PolygonDissection.singleton]
    · intro D
      rcases quad_cases D with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)

private theorem card_polygon_three : Fintype.card (PolygonDissection 3) = 3 := by
  simpa using (Fintype.card_congr finThreeEquivDissection).symm

example : Fintype.card (PolygonDissection 3) = 3 := card_polygon_three

example : Fintype.card (LeafOnlyTree 3) = 3 := by
  calc
    Fintype.card (LeafOnlyTree 3) = Fintype.card (PolygonDissection 3) :=
      (Fintype.card_congr (equivLeafTree (by decide))).symm
    _ = 3 := card_polygon_three

example : Fintype.card (PolygonDissection 2) = 1 := card_polygon_two

example : Fintype.card (LeafOnlyTree 2) = 1 := by
  calc
    Fintype.card (LeafOnlyTree 2) = Fintype.card (PolygonDissection 2) :=
      (Fintype.card_congr (equivLeafTree (by decide))).symm
    _ = 1 := card_polygon_two

example (μ : PMF ℕ) (hμ1 : μ 1 = 0) (n : ℕ) :
    bienaymeLaw μ.toMeasure (leafCountEvent n) = leafOnlyNormalizer μ n :=
  bienaymeLaw_leafCountEvent μ hμ1 n

example (μ : PMF ℕ) (hμ1 : μ 1 = 0) (n : ℕ) (t : BGW.PlaneTree) :
    (bienaymeLaw μ.toMeasure)[|leafCountEvent n] {t.toLocallyFinite} =
      if t.degreeCount 0 = n ∧ t.degreeCount 1 = 0 then
        BGW.PlaneTree.weight μ t / leafOnlyNormalizer μ n else 0 :=
  cond_leafCountEvent_singleton μ hμ1 n t

example {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    IsClockwiseMirroredDual D (clockwiseMirroredDualLeafTree hn D).1 := isClockwiseMirroredDual_clockwiseMirroredDualLeafTree hn D

private theorem clockwiseMirroredDualLeafTree_quad02 :
    (clockwiseMirroredDualLeafTree (n := 3) (by decide) ⟨quad02⟩).1 =
    node [node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], BGW.PlaneTree.leaf] := by
  change (clockwiseSuccessorDualTree (n := 3) (by decide) ⟨quad02⟩).mirror = _
  unfold clockwiseSuccessorDualTree
  have hr : (reflectToClockwise (n := 3)).symm ⟨quad02⟩ = quad02 := by
    apply PolygonDissection.ext
    rfl
  rw [hr, dualTree_of_diagonals_eq_singleton_02 (by rfl)]
  simp [mirror_node, BGW.PlaneTree.leaf]

private theorem clockwiseMirroredDualLeafTree_quad13 :
    (clockwiseMirroredDualLeafTree (n := 3) (by decide) ⟨quad13⟩).1 =
    node [BGW.PlaneTree.leaf, node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]] := by
  change (clockwiseSuccessorDualTree (n := 3) (by decide) ⟨quad13⟩).mirror = _
  unfold clockwiseSuccessorDualTree
  have hr : (reflectToClockwise (n := 3)).symm ⟨quad13⟩ = quad13 := by
    apply PolygonDissection.ext
    decide
  rw [hr, dualTree_of_diagonals_eq_singleton_13 (by decide)]
  simp [mirror_node, BGW.PlaneTree.leaf]

example : IsClockwiseMirroredDual (n := 3) ⟨quad02⟩
    (node [node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], BGW.PlaneTree.leaf]) := by
  rw [← clockwiseMirroredDualLeafTree_quad02]
  exact isClockwiseMirroredDual_clockwiseMirroredDualLeafTree (by decide) ⟨quad02⟩

example : IsClockwiseMirroredDual (n := 3) ⟨quad13⟩
    (node [BGW.PlaneTree.leaf, node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]]) := by
  rw [← clockwiseMirroredDualLeafTree_quad13]
  exact isClockwiseMirroredDual_clockwiseMirroredDualLeafTree (by decide) ⟨quad13⟩

private theorem dissectionWeight_of_quad_dual (w : ℕ → ℝ≥0∞) (D : PolygonDissection 3)
    (h : ((dualTree (by decide) D).degrees : Multiset ℕ) = [2, 0, 2, 0, 0]) :
    dissectionWeight w D = w 2 ^ 2 := by
  have hdeg := degrees_dualTree (n := 3) (by decide) D
  rw [h, dualDegreeMultiset] at hdeg
  have hfaces : (faces D).1.map (fun F => faceDegree F - 1) = {2, 2} := by
    apply add_right_cancel (b := Multiset.replicate 3 0)
    rw [← hdeg]
    decide
  rw [dissectionWeight, Finset.prod_eq_multiset_prod]
  change ((faces D).1.map fun F => w (faceDegree F - 1)).prod = _
  have hw := congrArg (fun m : Multiset ℕ => (m.map w).prod) hfaces
  simpa [Multiset.map_map, pow_two] using hw

example (w : ℕ → ℝ≥0∞) : dissectionWeight w quad02 = w 2 ^ 2 :=
  dissectionWeight_of_quad_dual w quad02 (by
    rw [dualTree_of_diagonals_eq_singleton_02 (by rfl)]
    decide)

example (w : ℕ → ℝ≥0∞) : dissectionWeight w quad13 = w 2 ^ 2 := by
  apply dissectionWeight_of_quad_dual w quad13
  rw [dualTree_of_diagonals_eq_singleton_13 (by rfl)]
  decide

example : (clockwiseMirroredDualLeafTree (n := 2) (by decide)
    ⟨PolygonDissection.empty 2⟩).1.degreeCount 0 = 2 := by
  rw [val_clockwiseMirroredDualLeafTree, degreeCount_mirror]
  exact degreeCount_zero_clockwiseSuccessorDualTree (by decide) _

private theorem pentagonDiagonal02 : IsDiagonal (n := 4) s(0,2) := by
  let _ : Decidable (IsDiagonal (n := 4) s(0,2)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

private theorem pentagonDiagonal03 : IsDiagonal (n := 4) s(0,3) := by
  let _ : Decidable (IsDiagonal (n := 4) s(0,3)) := by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  decide

private def pentagon02 : ClockwiseDissection 5 :=
  ⟨PolygonDissection.singleton s(0,2) pentagonDiagonal02⟩

example : (reflectToClockwise (n := 4)).symm pentagon02 =
    PolygonDissection.singleton s(0,3) pentagonDiagonal03 := by
  apply PolygonDissection.ext
  rfl

private theorem nextVertex_eq_of_min {n : ℕ} {D : ClockwiseDissection (n+1)}
    (v u w : Fin (n+1)) (hw : w ≠ u ∧ IsEdge D.dissection s(v,w))
    (hmin : ∀ x, x ≠ u ∧ IsEdge D.dissection s(v,x) → (w-u).val ≤ (x-u).val) :
    clockwiseNextVertex D v u = w := by
  classical
  have hS : {x | x ≠ u ∧ IsEdge D.dissection s(v,x)}.Nonempty := ⟨w, hw⟩
  rw [clockwiseNextVertex, dite_eq_left hS]
  have heq : (Function.argminOn (fun x : Fin (n+1) => (x-u).val)
      {x | x ≠ u ∧ IsEdge D.dissection s(v,x)} hS - u).val = (w-u).val := by
    exact le_antisymm (Function.argminOn_le (fun x : Fin (n+1) => (x-u).val) _ hw)
      (hmin _ (Function.argminOn_mem (fun x : Fin (n+1) => (x-u).val) _ hS))
  have hfin : Function.argminOn (fun x : Fin (n+1) => (x-u).val)
      {x | x ≠ u ∧ IsEdge D.dissection s(v,x)} hS - u = w - u := Fin.ext heq
  exact (@sub_left_injective (Fin (n+1)) _ u) hfin

private theorem clockwiseFaceOf_cycle_three {D : ClockwiseDissection 5} {d e f : Dart 4}
    (h0 : clockwiseNextDart D d = e) (h1 : clockwiseNextDart D e = f) (h2 : clockwiseNextDart D f = d) :
    clockwiseFaceOf D d = {d, e, f} := by
  ext x
  simp only [clockwiseFaceOf, List.mem_toFinset, List.mem_iterate, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk25 : k < 25 := by simpa [Dart, Fintype.card_prod, Fintype.card_fin] using hk
    interval_cases k <;> simp [Function.iterate_succ_apply', h0, h1, h2]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by simp [h0]⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', h0, h1]⟩

private theorem clockwiseFaceOf_cycle_four {D : ClockwiseDissection 5} {d e f g : Dart 4}
    (h0 : clockwiseNextDart D d = e) (h1 : clockwiseNextDart D e = f)
    (h2 : clockwiseNextDart D f = g) (h3 : clockwiseNextDart D g = d) :
    clockwiseFaceOf D d = {d, e, f, g} := by
  ext x
  simp only [clockwiseFaceOf, List.mem_toFinset, List.mem_iterate, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk25 : k < 25 := by simpa [Dart, Fintype.card_prod, Fintype.card_fin] using hk
    interval_cases k <;> simp [Function.iterate_succ_apply', h0, h1, h2, h3]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by simp [h0]⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply', h0, h1]⟩
    · exact ⟨3, by decide, by simp [Function.iterate_succ_apply', h0, h1, h2]⟩

example (w : ℕ → ℝ≥0∞) : clockwiseDissectionWeight w pentagon02 = w 2 * w 3 := by
  let _ : DecidablePred (IsEdge pentagon02.dissection) := fun e => by
    unfold IsEdge IsBoundary boundarySide
    infer_instance
  let _ : DecidablePred (IsClockwiseDart pentagon02) := fun e => by
    unfold IsClockwiseDart
    infer_instance
  have n02 : clockwiseNextDart pentagon02 (0,2) = (2,1) := by
    change (2, clockwiseNextVertex pentagon02 2 0) = (2,1)
    congr 1
    apply nextVertex_eq_of_min (D := pentagon02) 2 0 1 ⟨by decide, by decide⟩
    intro x hx
    fin_cases x <;> revert hx <;> decide
  have n21 : clockwiseNextDart pentagon02 (2,1) = (1,0) := by
    change (1, clockwiseNextVertex pentagon02 1 2) = (1,0)
    congr 1
    apply nextVertex_eq_of_min (D := pentagon02) 1 2 0 ⟨by decide, by decide⟩
    intro x hx
    fin_cases x <;> revert hx <;> decide
  have n10 : clockwiseNextDart pentagon02 (1,0) = (0,2) := by
    change (0, clockwiseNextVertex pentagon02 0 1) = (0,2)
    congr 1
    apply nextVertex_eq_of_min (D := pentagon02) 0 1 2 ⟨by decide, by decide⟩
    intro x hx
    fin_cases x <;> revert hx <;> decide
  have n20 : clockwiseNextDart pentagon02 (2,0) = (0,4) := by
    change (0, clockwiseNextVertex pentagon02 0 2) = (0,4)
    congr 1
    apply nextVertex_eq_of_min (D := pentagon02) 0 2 4 ⟨by decide, by decide⟩
    intro x hx
    fin_cases x <;> revert hx <;> decide
  have n04 : clockwiseNextDart pentagon02 (0,4) = (4,3) := by
    change (4, clockwiseNextVertex pentagon02 4 0) = (4,3)
    congr 1
    apply nextVertex_eq_of_min (D := pentagon02) 4 0 3 ⟨by decide, by decide⟩
    intro x hx
    fin_cases x <;> revert hx <;> decide
  have n43 : clockwiseNextDart pentagon02 (4,3) = (3,2) := by
    change (3, clockwiseNextVertex pentagon02 3 4) = (3,2)
    congr 1
    apply nextVertex_eq_of_min (D := pentagon02) 3 4 2 ⟨by decide, by decide⟩
    intro x hx
    fin_cases x <;> revert hx <;> decide
  have n32 : clockwiseNextDart pentagon02 (3,2) = (2,0) := by
    change (2, clockwiseNextVertex pentagon02 2 3) = (2,0)
    congr 1
    apply nextVertex_eq_of_min (D := pentagon02) 2 3 0 ⟨by decide, by decide⟩
    intro x hx
    fin_cases x <;> revert hx <;> decide
  let T : Finset (Dart 4) := {(0,2), (2,1), (1,0)}
  let Q : Finset (Dart 4) := {(2,0), (0,4), (4,3), (3,2)}
  have hT0 : clockwiseFaceOf pentagon02 (0,2) = T := clockwiseFaceOf_cycle_three n02 n21 n10
  have hT1 : clockwiseFaceOf pentagon02 (2,1) = T :=
    (clockwiseFaceOf_cycle_three n21 n10 n02).trans (by decide)
  have hT2 : clockwiseFaceOf pentagon02 (1,0) = T :=
    (clockwiseFaceOf_cycle_three n10 n02 n21).trans (by decide)
  have hQ0 : clockwiseFaceOf pentagon02 (2,0) = Q := clockwiseFaceOf_cycle_four n20 n04 n43 n32
  have hQ1 : clockwiseFaceOf pentagon02 (0,4) = Q :=
    (clockwiseFaceOf_cycle_four n04 n43 n32 n20).trans (by decide)
  have hQ2 : clockwiseFaceOf pentagon02 (4,3) = Q :=
    (clockwiseFaceOf_cycle_four n43 n32 n20 n04).trans (by decide)
  have hQ3 : clockwiseFaceOf pentagon02 (3,2) = Q :=
    (clockwiseFaceOf_cycle_four n32 n20 n04 n43).trans (by decide)
  have hval : ∀ d ∈ clockwiseDarts pentagon02,
      d = (0,2) ∨ d = (2,1) ∨ d = (1,0) ∨ d = (2,0) ∨
        d = (0,4) ∨ d = (4,3) ∨ d = (3,2) := by
    intro d hd
    have hd' := mem_clockwiseDarts.mp hd
    rcases d with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> revert hd' <;> decide
  have hne : T ≠ Q := by decide
  rw [clockwiseDissectionWeight_eq_prod w (by decide) pentagon02]
  have hfaces : (clockwiseDarts pentagon02).image (clockwiseFaceOf pentagon02) = {T, Q} := by
    ext F
    rw [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases hval d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hT0]
      · simp [hT1]
      · simp [hT2]
      · simp [hQ0]
      · simp [hQ1]
      · simp [hQ2]
      · simp [hQ3]
    · intro hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact ⟨(0,2), mem_clockwiseDarts.mpr (by decide), hT0⟩
      · exact ⟨(2,0), mem_clockwiseDarts.mpr (by decide), hQ0⟩
  rw [hfaces, Finset.prod_pair hne]
  simp [T, Q, faceDegree]

example (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n) (hT : 0 < leafOnlyNormalizer μ n) :
    (dissectionPMF μ n (dissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn hT)).map
      (equivLeafTree hn) = leafOnlyPMF μ n hT := map_dissectionPMF_dualLeafTree μ hn hT

private theorem hcQuarter : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2 : ℝ) := by norm_num
private theorem hcThird : (1 / 3 : ℝ) ∈ Set.Ioo 0 (1 / 2 : ℝ) := by norm_num

example (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n) (hT : 0 < leafOnlyNormalizer μ n) :
    (clockwiseDissectionPMF μ n (clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn hT)).map
      (clockwiseDissectionEquivLeafOnlyTree hn) = leafOnlyPMF μ n hT :=
  map_clockwiseDissectionPMF_clockwiseDissectionEquivLeafOnlyTree μ hn hT

example (μ : PMF ℕ) {n : ℕ} (h : 0 < dissectionNormalizer μ n) (D : PolygonDissection n) :
    dissectionPMF μ n h D = dissectionWeight μ D / dissectionNormalizer μ n :=
  dissectionPMF_apply μ n h D

example (μ : PMF ℕ) {n : ℕ} (h : 0 < clockwiseDissectionNormalizer μ n)
    (D : ClockwiseDissection (n+1)) :
    clockwiseDissectionPMF μ n h D = clockwiseDissectionWeight μ D / clockwiseDissectionNormalizer μ n :=
  clockwiseDissectionPMF_apply μ n h D

private theorem leafCountEvent_three_pos_quarter :
    0 < bienaymeLaw (geometricTailOffspring hcQuarter).toMeasure (leafCountEvent 3) := by
  rw [bienaymeLaw_leafCountEvent (geometricTailOffspring hcQuarter) (geometricTailOffspring_one hcQuarter) 3]
  exact leafOnlyNormalizer_geometricTailOffspring_pos hcQuarter (by decide)

example :
    ((clockwiseDissectionPMF (geometricTailOffspring hcQuarter) 3
      (clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos _ (by decide)
        (leafOnlyNormalizer_pos_of_leafCountEvent_pos _ (geometricTailOffspring_one hcQuarter)
          leafCountEvent_three_pos_quarter))).map
      fun D => (clockwiseMirroredDualLeafTree (by decide) D).1.toLocallyFinite).toMeasure =
        (bienaymeLaw (geometricTailOffspring hcQuarter).toMeasure)[|leafCountEvent 3] :=
  map_clockwiseDissectionPMF_toMeasure_eq_cond_leafCountEvent
    (geometricTailOffspring hcQuarter) (geometricTailOffspring_one hcQuarter) (by decide)
      leafCountEvent_three_pos_quarter

private theorem normalizer_quarter :
    dissectionNormalizer (geometricTailOffspring hcQuarter) 3 = ENNReal.ofReal (3 / 16) := by
  rw [dissectionNormalizer]
  simp_rw [dissectionWeight_geometricTailOffspring hcQuarter (n := 3) (by decide)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_polygon_three]
  calc
    _ = ENNReal.ofReal 3 * ENNReal.ofReal ((1 / 4 : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    _ = ENNReal.ofReal (3 * (1 / 4 : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    _ = _ := by norm_num

private theorem normalizer_third :
    dissectionNormalizer (geometricTailOffspring hcThird) 3 = ENNReal.ofReal (1 / 3) := by
  rw [dissectionNormalizer]
  simp_rw [dissectionWeight_geometricTailOffspring hcThird (n := 3) (by decide)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_polygon_three]
  calc
    _ = ENNReal.ofReal 3 * ENNReal.ofReal ((1 / 3 : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      norm_num
    _ = ENNReal.ofReal (3 * (1 / 3 : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    _ = _ := by norm_num

example : dissectionNormalizer (geometricTailOffspring hcQuarter) 3 = 3 / 16 := by
  rw [normalizer_quarter, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16)]
  norm_num

example : dissectionNormalizer (geometricTailOffspring hcThird) 3 = 1 / 3 := by
  rw [normalizer_third, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
  norm_num

example (c : ℝ) (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    leafOnlyNormalizer (geometricTailOffspring hc) 3 =
      3 * geometricTailOffspring hc 0 ^ 3 * ENNReal.ofReal c ^ 2 := by
  rw [leafOnlyNormalizer_eq (n := 3) (geometricTailOffspring hc) (by decide), dissectionNormalizer]
  simp_rw [dissectionWeight_geometricTailOffspring hc (n := 3) (by decide)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_polygon_three]
  ring

example : leafOnlyNormalizer (geometricTailOffspring hcQuarter) 3 = 1 / 18 := by
  rw [leafOnlyNormalizer_eq (n := 3) (geometricTailOffspring hcQuarter) (by decide),
    normalizer_quarter, geometricTailOffspring_zero]
  have hμ : ENNReal.ofReal ((1 - 2 * (1 / 4 : ℝ)) / (1 - 1 / 4 : ℝ)) =
      ENNReal.ofReal (2 / 3) := by norm_num
  rw [hμ, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have h : (1 / 18 : ℝ≥0∞) = ENNReal.ofReal (1 / 18 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 18)]
    norm_num
  rw [h, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ 3)]
  norm_num

example : leafOnlyNormalizer (geometricTailOffspring hcThird) 3 = 1 / 24 := by
  rw [leafOnlyNormalizer_eq (n := 3) (geometricTailOffspring hcThird) (by decide),
    normalizer_third, geometricTailOffspring_zero]
  have hμ : ENNReal.ofReal ((1 - 2 * (1 / 3 : ℝ)) / (1 - 1 / 3 : ℝ)) =
      ENNReal.ofReal (1 / 2) := by norm_num
  rw [hμ, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h : (1 / 24 : ℝ≥0∞) = ENNReal.ofReal (1 / 24 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 24)]
    norm_num
  rw [h, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 3)]
  norm_num

example :
    leafOnlyPMF (geometricTailOffspring hcQuarter) 3 (leafOnlyNormalizer_geometricTailOffspring_pos hcQuarter (by decide)) =
      leafOnlyPMF (geometricTailOffspring hcThird) 3 (leafOnlyNormalizer_geometricTailOffspring_pos hcThird (by decide)) :=
  leafOnlyPMF_geometricTailOffspring_eq hcQuarter hcThird (by decide)

example : dissectionPMF (geometricTailOffspring hcQuarter) 3
      (dissectionNormalizer_geometricTailOffspring_pos hcQuarter (by decide)) quad02 = 1 / 3 := by
  rw [dissectionPMF_geometricTailOffspring_eq_uniform hcQuarter (by decide), uniformDissectionPMF_apply,
    card_polygon_three]
  norm_num

example : dissectionPMF (geometricTailOffspring hcQuarter) 3
      (dissectionNormalizer_geometricTailOffspring_pos hcQuarter (by decide)) quad13 = 1 / 3 := by
  rw [dissectionPMF_geometricTailOffspring_eq_uniform hcQuarter (by decide), uniformDissectionPMF_apply,
    card_polygon_three]
  norm_num

example : dissectionPMF (geometricTailOffspring hcThird) 3
      (dissectionNormalizer_geometricTailOffspring_pos hcThird (by decide)) quad02 = 1 / 3 := by
  rw [dissectionPMF_geometricTailOffspring_eq_uniform hcThird (by decide), uniformDissectionPMF_apply,
    card_polygon_three]
  norm_num

private theorem two_inv_eq_ofReal : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private noncomputable def binaryPMF : PMF ℕ :=
  PMF.ofFinset (fun k => if k = 0 ∨ k = 2 then 1 / 2 else 0) {0, 2}
    (by
      norm_num [two_inv_eq_ofReal, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)])
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

private theorem binaryPMF_toMeasure_apply (d : ℕ) : binaryPMF.toMeasure {d} = binaryPMF d :=
  binaryPMF.toMeasure_apply_singleton d (measurableSet_singleton d)

example : binaryPMF 0 = 1 / 2 := rfl
example : binaryPMF 2 = 1 / 2 := rfl
example : binaryPMF 1 = 0 := rfl

example : bienaymeLaw binaryPMF.toMeasure
    {(node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]).toLocallyFinite} = 1 / 8 := by
  rw [bienaymeLaw_toLocallyFinite]
  simp_rw [binaryPMF_toMeasure_apply]
  rw [weight_node]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_cons, List.length_nil, weight_leaf]
  have h0 : binaryPMF 0 = ENNReal.ofReal (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ)
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h2 : binaryPMF 2 = ENNReal.ofReal (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ)
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h0, h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h8 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  rw [h8]
  norm_num

private def plantedCherry : BGW.PlaneTree :=
  node [node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]]

example : plantedCherry.toLocallyFinite ∈ leafCountEvent 2 := by
  apply (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _).mpr
  decide

example : bienaymeLaw binaryPMF.toMeasure {plantedCherry.toLocallyFinite} = 0 := by
  rw [bienaymeLaw_toLocallyFinite]
  simp_rw [binaryPMF_toMeasure_apply]
  simp [plantedCherry, weight_node, binaryPMF]

example : (bienaymeLaw binaryPMF.toMeasure)[|leafCountEvent 2]
    {plantedCherry.toLocallyFinite} = 0 := by
  rw [cond_leafCountEvent_singleton binaryPMF (by rfl) 2]
  have ht : ¬(plantedCherry.degreeCount 0 = 2 ∧ plantedCherry.degreeCount 1 = 0) := by decide
  rw [ite_eq_right ht]

private theorem weight_pure_zero_ne_one (t : LeafOnlyTree 2) :
    BGW.PlaneTree.weight (PMF.pure 0) t.1 = 0 := by
  have hex : ∃ d ∈ t.1.degrees, d ≠ 0 := by
    by_contra hn
    push Not at hn
    have hle : t.1.degreeCount 0 ≤ t.1.degrees.length := List.count_le_length
    have hnlt : ¬t.1.degreeCount 0 < t.1.degrees.length := by
      intro hlt
      obtain ⟨d, hd, hne⟩ := List.count_lt_length_iff.mp hlt
      exact hne (hn d hd)
    have hlen : t.1.degrees.length = 2 := by
      have hz := t.2.1
      change t.1.degreeCount 0 = 2 at hz
      omega
    have hsum : t.1.degrees.sum = 0 := List.sum_eq_zero (fun d hd => hn d hd)
    have htotal := sum_degrees_add_one t.1
    have hsize := length_degrees t.1
    omega
  obtain ⟨d, hd, hne⟩ := hex
  apply (weight_eq_zero_iff _ _).mpr
  exact ⟨d, hd, by simp [PMF.pure_apply, hne]⟩

private theorem leafOnlyNormalizer_pure_zero_two : leafOnlyNormalizer (PMF.pure 0) 2 = 0 := by
  rw [leafOnlyNormalizer_eq_sum]
  apply Finset.sum_eq_zero
  intro t _
  exact weight_pure_zero_ne_one t

example : leafOnlyNormalizer (PMF.pure 0) 2 = 0 := leafOnlyNormalizer_pure_zero_two

example : (bienaymeLaw (PMF.pure 0).toMeasure)[|leafCountEvent 2] = 0 := by
  apply cond_eq_zero_of_meas_eq_zero
  rw [bienaymeLaw_leafCountEvent (PMF.pure 0) (by simp [PMF.pure_apply]) 2,
    leafOnlyNormalizer_pure_zero_two]

example (t : BGW.PlaneTree) :
    (bienaymeLaw (PMF.pure 0).toMeasure)[|leafOnlyEvent 2] {t.toLocallyFinite} = 0 := by
  rw [cond_leafOnlyEvent_singleton]
  by_cases ht : t.degreeCount 0 = 2 ∧ t.degreeCount 1 = 0
  · rw [ite_eq_left ht, leafOnlyNormalizer_pure_zero_two]
    have hz := weight_pure_zero_ne_one ⟨t, ht⟩
    rw [hz]
    simp
  · rw [ite_eq_right ht]

example (t : BGW.PlaneTree) :
    (bienaymeLaw (PMF.pure 0).toMeasure)[|leafCountEvent 2] {t.toLocallyFinite} = 0 := by
  rw [cond_leafCountEvent_singleton (PMF.pure 0) (by simp [PMF.pure_apply]) 2]
  by_cases ht : t.degreeCount 0 = 2 ∧ t.degreeCount 1 = 0
  · rw [ite_eq_left ht, leafOnlyNormalizer_pure_zero_two]
    have hz := weight_pure_zero_ne_one ⟨t, ht⟩
    rw [hz]
    simp
  · rw [ite_eq_right ht]

example : dissectionNormalizer (PMF.pure 2) 2 = 1 := by
  rw [dissectionNormalizer]
  classical
  rw [Finset.sum_eq_single (PolygonDissection.empty 2)]
  · rw [dissectionWeight_empty (PMF.pure 2) (by decide)]
    simp [PMF.pure_apply]
  · intro D _ hD
    exact (hD (triangle_cases D)).elim
  · simp

example : leafOnlyNormalizer (PMF.pure 2) 2 = 0 := by
  rw [leafOnlyNormalizer_eq (n := 2) (PMF.pure 2) (by decide)]
  simp [PMF.pure_apply]

example (w v : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (hv : ∀ k, 2 ≤ k → v k = a ^ (k - 1) * w k) (D : PolygonDissection 3) :
    dissectionWeight v D = a ^ 2 * dissectionWeight w D := by
  simpa using dissectionWeight_tilt w v a hv (by decide) D

example (w v : ℕ → ℝ≥0∞) (a : ℝ≥0∞) (ha0 : a ≠ 0) (hatop : a ≠ ∞)
    (hv : ∀ k, 2 ≤ k → v k = a ^ (k - 1) * w k)
    (hvpos : 0 < dissectionNormalizer v 3) (hvtop : dissectionNormalizer v 3 ≠ ∞)
    (hwpos : 0 < dissectionNormalizer w 3) (hwtop : dissectionNormalizer w 3 ≠ ∞) :
    weightedDissectionPMF v 3 hvpos hvtop = weightedDissectionPMF w 3 hwpos hwtop :=
  weightedDissectionPMF_tilt w v a ha0 hatop hv (by decide) hvpos hvtop hwpos hwtop

end
end BGW.Combinatorics.Dissection
