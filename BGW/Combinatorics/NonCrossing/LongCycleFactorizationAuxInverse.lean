/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.ContourVertices
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.List.Indexes

/-!
# Decoding the [FerayKortchemski2018] corner word

At a black root, the first occurrence of the final label ends the first child
excursion. At a white root, the last occurrence of the initial label ends that
excursion. Alternating these two splits recovers the ordered list of children.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxInverse

open BGW BGW.PlaneTree

/-- Decode an alternating contour word of corner classes; the Boolean records a black root.
The empty word decodes to a leaf. -/
private def decode {α : Type*} [BEq α] (black : Bool) (l : List α) : PlaneTree :=
  match (if black then l.getLast? else l.head?) with
  | none => .leaf
  | some a =>
    let k := if black then l.idxOf a else l.length - 1 - l.reverse.idxOf a
    if hk : k < l.length then
      let first := (if black then l else l.tail).take k
      .node (decode (!black) first :: (decode black (l.drop (k + 1))).children)
    else .leaf
termination_by l.length
decreasing_by
  · exact lt_of_le_of_lt (List.length_take_le _ _) hk
  · simp only [List.length_drop]; omega

private theorem decode_black {α : Type*} [BEq α] [LawfulBEq α]
    (xs ys : List α) (a : α) (ha : a ∉ xs) (hl : (a :: ys).getLast? = some a) :
    decode true (xs ++ a :: ys) =
      .node (decode false xs :: (decode true ys).children) := by
  rw [decode]
  simp [List.idxOf_append, ha, hl]

private theorem decode_white {α : Type*} [BEq α] [LawfulBEq α]
    (xs ys : List α) (a : α) (ha : a ∉ ys) (hl : (a :: xs).getLast? = some a) :
    decode false ((a :: xs) ++ ys) =
      .node (decode true xs :: (decode false ys).children) := by
  have hfirst : (a :: xs).reverse.head? = some a := by simpa only [List.head?_reverse] using hl
  have hidx : (a :: xs).reverse.idxOf a = 0 := by
    cases h : (a :: xs).reverse with
    | nil => simp [h] at hfirst
    | cons b bs =>
      have hba : b = a := by simpa [h] using hfirst
      simp [hba]
  have hk : ((a :: xs) ++ ys).length - 1 - (((a :: xs) ++ ys).reverse.idxOf a) =
      xs.length := by
    rw [List.reverse_append, List.idxOf_append, ite_eq_right (by simpa using ha), hidx]
    simp
  rw [decode]
  simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.head?_cons]
  rw [show (a :: (xs ++ ys)).length - 1 - (a :: (xs ++ ys)).reverse.idxOf a =
    xs.length from hk]
  have hlt : xs.length < (a :: (xs ++ ys)).length := by
    simp only [List.length_cons, List.length_append]
    omega
  rw [dite_eq_left hlt]
  simp

private def shift : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

private theorem shift_injective : Function.Injective shift := by
  intro u v h
  cases u <;> cases v <;> simp_all [shift]

private theorem shift_length (u : List ℕ) : (shift u).length = u.length := by
  cases u <;> rfl

private theorem contour_cons (s : PlaneTree) (ss : List PlaneTree) :
    (node (s :: ss)).vertexContour =
      [] :: (s.vertexContour.map (List.cons 0) ++
        (node ss).vertexContour.map shift) := by
  simp only [vertexContour_node, List.mapIdx_cons, List.flatten_cons, List.map_cons,
    shift, List.map_flatten, List.append_assoc, List.singleton_append]
  congr 2
  rw [List.mapIdx_eq_ofFn, List.mapIdx_eq_ofFn, List.map_ofFn]
  apply congrArg (fun xs : List (List (List ℕ)) => [] :: xs.flatten)
  apply congrArg List.ofFn
  funext i
  simp [List.map_map, Function.comp_def, shift]

private def corners (black : Bool) (t : PlaneTree) : List (List ℕ) :=
  t.vertexContour.tail.filter fun u => decide (u.length % 2 = if black then 0 else 1)

private theorem contour_head_tail (t : PlaneTree) :
    [] :: t.vertexContour.tail = t.vertexContour := by
  cases t
  simp

private theorem corners_black_cons (s : PlaneTree) (ss : List PlaneTree) :
    corners true (node (s :: ss)) =
      (corners false s).map (List.cons 0) ++ [] :: (corners true (node ss)).map shift := by
  have h (u : List ℕ) : (u.length + 1) % 2 = 0 ↔ u.length % 2 = 1 := by omega
  rw [corners, contour_cons, ← contour_head_tail s, ← contour_head_tail (node ss)]
  have hskip : decide ((0 + 1) % 2 = 0) = false := by decide
  have htrue : decide True = true := rfl
  have hnil : shift [] = [] := rfl
  simp only [corners, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.map_cons,
    List.filter_append, List.filter_cons, List.length_cons, List.length_nil, List.filter_map,
    Function.comp_def, h, shift_length, hnil, hskip, htrue]

private theorem corners_white_cons (s : PlaneTree) (ss : List PlaneTree) :
    corners false (node (s :: ss)) =
      [0] :: ((corners true s).map (List.cons 0) ++ (corners false (node ss)).map shift) := by
  have h (u : List ℕ) : (u.length + 1) % 2 = 1 ↔ u.length % 2 = 0 := by omega
  rw [corners, contour_cons, ← contour_head_tail s, ← contour_head_tail (node ss)]
  have htrue : decide True = true := rfl
  have hskip : decide (0 % 2 = 1) = false := by decide
  have hnil : shift [] = [] := rfl
  simp only [corners, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.map_cons,
    List.filter_append, List.filter_cons, List.length_cons, List.length_nil, List.filter_map,
    Function.comp_def, h, shift_length, hnil, htrue, hskip, List.cons_append]

private theorem black_last (t : PlaneTree) :
    (corners true t).getLast? = none ∨ (corners true t).getLast? = some [] := by
  cases t with
  | node ts =>
    induction ts with
    | nil => simp [corners]
    | cons s ss ih =>
      rw [corners_black_cons]
      simp only [List.getLast?_append, List.getLast?_cons, List.getLast?_map]
      rcases ih with h | h <;> simp [h, shift]

private theorem corner_mem_contour {black : Bool} {t : PlaneTree} {u : List ℕ}
    (hu : u ∈ corners black t) : u ∈ t.vertexContour :=
  List.mem_of_mem_tail (List.mem_of_mem_filter hu)

private theorem root_mem_contour (t : PlaneTree) : [] ∈ t.vertexContour := by
  rw [← contour_head_tail t]
  exact List.mem_cons_self

/-- Decoding ignores the names used for corner classes, provided distinct contour
addresses retain distinct names. -/
private theorem decode_corners {α : Type*} [BEq α] [LawfulBEq α] (t : PlaneTree) :
    ∀ (black : Bool) (f : List ℕ → α), Set.InjOn f {u | u ∈ t.vertexContour} →
      decode black ((corners black t).map f) = t := by
  induction t with
  | node ts ih =>
    induction ts with
    | nil =>
      intro black f hf
      have hn : (node []).vertexContour.tail = [] := rfl
      rw [corners, hn, List.filter_nil, List.map_nil, decode]
      cases black <;> rfl
    | cons s ss hss =>
      intro black f hf
      have hs (u : List ℕ) (hu : u ∈ s.vertexContour) :
          0 :: u ∈ (node (s :: ss)).vertexContour := by
        rw [contour_cons]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hu))
      have htail (u : List ℕ) (hu : u ∈ (node ss).vertexContour) :
          shift u ∈ (node (s :: ss)).vertexContour := by
        rw [contour_cons]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hu))
      have hfs : Set.InjOn (f ∘ List.cons 0) {u | u ∈ s.vertexContour} :=
        fun _ hu _ hv he => (List.cons.inj (hf (hs _ hu) (hs _ hv) he)).2
      have hft : Set.InjOn (f ∘ shift) {u | u ∈ (node ss).vertexContour} :=
        fun _ hu _ hv he => shift_injective (hf (htail _ hu) (htail _ hv) he)
      have hdecodeS (b : Bool) := ih s List.mem_cons_self b _ hfs
      have hdecodeT (b : Bool) :=
        hss (fun u hu => ih u (List.mem_cons_of_mem _ hu)) b _ hft
      cases black
      · rw [corners_white_cons]
        simp only [List.map_cons, List.map_append, List.map_map]
        rw [show f [0] :: ((corners true s).map (f ∘ List.cons 0) ++
              (corners false (node ss)).map (f ∘ shift)) =
            (f [0] :: (corners true s).map (f ∘ List.cons 0)) ++
              (corners false (node ss)).map (f ∘ shift) from rfl]
        rw [decode_white, hdecodeS true, hdecodeT false, children_node]
        · intro hm
          obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
          have he' := hf (htail u (corner_mem_contour hu)) (hs [] (root_mem_contour s)) he
          cases u <;> simp [shift] at he'
        · simp only [List.getLast?_cons, List.getLast?_map]
          rcases black_last s with h | h <;> simp [h]
      · rw [corners_black_cons]
        simp only [List.map_cons, List.map_append, List.map_map]
        rw [decode_black, hdecodeS false, hdecodeT true, children_node]
        · intro hm
          obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
          have he' := hf (hs u (corner_mem_contour hu)) (root_mem_contour _) he
          simp at he'
        · simp only [List.getLast?_cons, List.getLast?_map]
          rcases black_last (node ss) with h | h <;> simp [h, shift]

/-- Decode the block names read in contour order. The right summand is reserved
for addresses that do not occur in the black corner word. -/
@[no_expose] noncomputable def decodePartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : PlaneTree :=
  decode true (List.ofFn fun i => (Sum.inl (P.part i) : Finset (Fin n) ⊕ List ℕ))

/-- The block word of a tree recovers that tree even though the vertex addresses
have been replaced by block names. -/
theorem decodePartition_of_corners {n : ℕ} (t : PlaneTree) (B : Fin n → List ℕ)
    (hB : List.ofFn B = t.vertexContour.tail.filter (fun u => decide (u.length % 2 = 0)))
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hP : ∀ i j, j ∈ P.part i ↔ B i = B j) :
    decodePartition P = t := by
  classical
  let f (u : List ℕ) : Finset (Fin n) ⊕ List ℕ :=
    if hu : ∃ i, B i = u then Sum.inl (P.part hu.choose) else Sum.inr u
  have hclass (i : Fin n) : f (B i) = Sum.inl (P.part i) := by
    have hi : ∃ j, B j = B i := ⟨i, rfl⟩
    dsimp only [f]
    rw [dite_eq_left hi]
    apply congrArg Sum.inl
    exact ((P.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ hi.choose)).mp
      ((hP hi.choose i).mpr hi.choose_spec)).symm
  have hf : Function.Injective f := by
    intro u v he
    by_cases hu : ∃ i, B i = u <;> by_cases hv : ∃ i, B i = v
    · rw [← hu.choose_spec, ← hv.choose_spec, hclass, hclass] at he
      have hpart := Sum.inl.inj he
      have hm : hv.choose ∈ P.part hu.choose := by
        rw [hpart]
        exact P.mem_part (Finset.mem_univ _)
      rw [← hu.choose_spec, ← hv.choose_spec]
      exact (hP _ _).mp hm
    · rw [← hu.choose_spec, hclass, show f v = Sum.inr v from dite_eq_right hv] at he
      cases he
    · rw [← hv.choose_spec, hclass, show f u = Sum.inr u from dite_eq_right hu] at he
      cases he
    · exact Sum.inr.inj ((dite_eq_right hu).symm.trans (he.trans (dite_eq_right hv)))
  have hc : List.ofFn B = corners true t := hB
  unfold decodePartition
  rw [show (List.ofFn fun i => Sum.inl (P.part i)) = (List.ofFn B).map f by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact (hclass i).symm, hc]
  exact decode_corners t true f hf.injOn

end BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxInverse
