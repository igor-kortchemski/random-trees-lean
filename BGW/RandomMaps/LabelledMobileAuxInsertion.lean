/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxWhite

/-!
# Dart rotation by contour corner insertion

The incoming arcs of each corner are ordered by cyclic distance, followed by its source dart.
The vertex rotation concatenates these corner lists and reverses the order at the point.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)
noncomputable section
namespace BGW.RandomMaps

private def pairedDart {N : ℕ} (d : Fin (2 * N)) : Fin (2 * N) :=
  if hd : d.1 % 2 = 0 then
    ⟨d.1 + 1, by have hd' := d.2; omega⟩
  else
    ⟨d.1 - 1, by have hd' := d.2; omega⟩

private theorem pairedDart_involutive (N : ℕ) : Function.Involutive (@pairedDart N) := by
  intro d
  by_cases hd : d.1 % 2 = 0
  · have hodd : (d.1 + 1) % 2 ≠ 0 := by omega
    apply Fin.ext
    simp [pairedDart, hd, hodd]
  · have hodd : d.1 % 2 = 1 := by omega
    have heven : (d.1 - 1) % 2 = 0 := by omega
    apply Fin.ext
    simp [pairedDart, hodd, heven]
    omega

private theorem pairedDart_bijective (N : ℕ) : Function.Bijective (@pairedDart N) :=
  (pairedDart_involutive N).bijective

private def pairedDartPerm (N : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  Equiv.ofBijective pairedDart (pairedDart_bijective N)

private def sourceDart {N : ℕ} (i : Fin N) : Fin (2 * N) :=
  ⟨2 * i.1, by omega⟩

private def targetDart {N : ℕ} (i : Fin N) : Fin (2 * N) :=
  ⟨2 * i.1 + 1, by omega⟩

private def cellSource {n K : ℕ} (T : LabelledMobileCell n K) :
    Fin (n - 1) → Fin (T.1.tree.size - 1) :=
  Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1.symm)

private def cellSuccessor {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    Option (Fin (n - 1)) :=
  (bdgjsSuccessor T.1 (cellSource T i)).map
    (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1))

private def cellCorner {n K : ℕ} (T : LabelledMobileCell n K) (d : Fin (2 * (n - 1))) :
    Option (Fin (n - 1)) :=
  let i : Fin (n - 1) := ⟨d.1 / 2, by have hd := d.2; omega⟩
  if d.1 % 2 = 0 then some i else cellSuccessor T i

private def cellDartVertex {n K : ℕ} (T : LabelledMobileCell n K)
    (d : Fin (2 * (n - 1))) : Option (LeafVertex T.1.tree) :=
  (cellCorner T d).map (fun j => whiteContourLeaf T.1 (cellSource T j))

-- Within a target wedge the nearest incoming arc is innermost. The source dart follows
-- the incoming darts. The cyclic order of white wedges is their expanded-contour order.
private def cornerDarts {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    List (Fin (2 * (n - 1))) :=
  let preceding : List (Fin (n - 1)) :=
    (List.range (n - 1)).map fun k =>
      ⟨(j.1 + (n - 1) - 1 - k) % (n - 1), Nat.mod_lt _ (by have hj := j.2; omega)⟩
  ((preceding.filter fun i => cellSuccessor T i == some j).map targetDart) ++ [sourceDart j]

private def insertedVertexDarts {n K : ℕ} (_hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (w : Option (LeafVertex T.1.tree)) : List (Fin (2 * (n - 1))) := by
  classical
  exact match w with
    | none => ((List.finRange (n - 1)).filter fun i => (cellSuccessor T i).isNone).reverse.map
        targetDart
    | some u => ((List.finRange (n - 1)).flatMap (cornerDarts T)).filter fun d =>
        decide (cellDartVertex T d = some u)

private def cyclicListSuccessor {D : ℕ} (l : List (Fin D)) (d : Fin D) : Fin D :=
  match l.dropWhile (fun e => e != d) with
  | _ :: e :: _ => e
  | [_] => l.head?.getD d
  | _ => d

private def insertedCornerSuccessor {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (d : Fin (2 * (n - 1))) : Fin (2 * (n - 1)) :=
  cyclicListSuccessor (insertedVertexDarts hn T (cellDartVertex T d)) d

private theorem cellCorner_source {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    cellCorner T (sourceDart i) = some i := by
  have hi : ((2 * i.1) / 2 : ℕ) = i.1 := by omega
  have he : (sourceDart i).1 % 2 = 0 := by change (2 * i.1) % 2 = 0; omega
  unfold cellCorner
  rw [ite_eq_left he, Option.some.injEq]
  exact Fin.ext hi

private theorem cellCorner_target {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    cellCorner T (targetDart i) = cellSuccessor T i := by
  have hi : ((2 * i.1 + 1) / 2 : ℕ) = i.1 := by omega
  have he : (targetDart i).1 % 2 ≠ 0 := by change (2 * i.1 + 1) % 2 ≠ 0; omega
  unfold cellCorner
  rw [ite_eq_right he]
  exact congrArg (cellSuccessor T) (Fin.ext hi)

private theorem source_or_target {N : ℕ} (d : Fin (2 * N)) :
    ∃ i : Fin N, d = sourceDart i ∨ d = targetDart i := by
  let i : Fin N := ⟨d.1 / 2, by have h := d.2; omega⟩
  refine ⟨i, ?_⟩
  by_cases h : d.1 % 2 = 0
  · exact Or.inl (Fin.ext (by change d.1 = 2 * (d.1 / 2); omega))
  · exact Or.inr (Fin.ext (by change d.1 = 2 * (d.1 / 2) + 1; omega))

private theorem sourceDart_injective (N : ℕ) : Function.Injective (@sourceDart N) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2 * i.1 = 2 * j.1 at he
  exact Fin.ext (by omega)

private theorem targetDart_injective (N : ℕ) : Function.Injective (@targetDart N) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2 * i.1 + 1 = 2 * j.1 + 1 at he
  exact Fin.ext (by omega)

private theorem targetDart_ne_sourceDart {N : ℕ} (i j : Fin N) :
    targetDart i ≠ sourceDart j := by
  intro h
  have he := congrArg Fin.val h
  change 2 * i.1 + 1 = 2 * j.1 at he
  omega

private def precedingCorner {N : ℕ} (j k : Fin N) : Fin N :=
  ⟨(j.1 + N - 1 - k.1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩

private theorem precedingCorner_involutive {N : ℕ} (j : Fin N) :
    Function.Involutive (precedingCorner j) := by
  intro k
  have hj := j.2
  have hk := k.2
  let A := j.1 + N - 1
  change (⟨(A - ((A - k.1) % N)) % N, _⟩ : Fin N) = k
  apply Fin.ext
  change (A - ((A - k.1) % N)) % N = k.1
  by_cases h : k.1 < j.1
  · have hNk : N ≤ A - k.1 := by dsimp only [A]; omega
    have hsub : A - k.1 - N < N := by dsimp only [A]; omega
    rw [Nat.mod_eq_sub_mod hNk, Nat.mod_eq_of_lt hsub]
    have hk' : A - (A - k.1 - N) = N + k.1 := by omega
    rw [hk', Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hk' : A - k.1 < N := by dsimp only [A]; omega
    rw [Nat.mod_eq_of_lt hk']
    have hsub : A - (A - k.1) = k.1 := by dsimp only [A]; omega
    rw [hsub, Nat.mod_eq_of_lt hk]

private theorem cornerDarts_eq {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    cornerDarts T j =
      (((List.finRange (n - 1)).map (precedingCorner j)).filter
        (fun i => cellSuccessor T i == some j)).map targetDart ++ [sourceDart j] := by
  have h :
      (List.range (n - 1)).map (fun k =>
        (⟨(j.1 + (n - 1) - 1 - k) % (n - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :
          Fin (n - 1))) =
      (List.finRange (n - 1)).map (precedingCorner j) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    apply Fin.ext
    simp [precedingCorner]
  unfold cornerDarts
  rw [h]

private theorem mem_cornerDarts_iff {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (d : Fin (2 * (n - 1))) :
    d ∈ cornerDarts T j ↔ cellCorner T d = some j := by
  have hmem (i : Fin (n - 1)) : i ∈ (List.finRange (n - 1)).map (precedingCorner j) :=
    List.mem_map.mpr ⟨precedingCorner j i, List.mem_finRange _,
      precedingCorner_involutive j i⟩
  obtain ⟨i, rfl | rfl⟩ := source_or_target d
  · rw [cellCorner_source, cornerDarts_eq, List.mem_append, List.mem_singleton,
      Option.some.injEq]
    have hnot : sourceDart i ∉ (((List.finRange (n - 1)).map (precedingCorner j)).filter
        (fun k => cellSuccessor T k == some j)).map targetDart := by
      intro h
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h
      exact targetDart_ne_sourceDart k i hk
    simp only [hnot, false_or]
    exact (sourceDart_injective (n - 1)).eq_iff
  · rw [cellCorner_target, cornerDarts_eq, List.mem_append, List.mem_singleton]
    simp only [targetDart_ne_sourceDart, or_false]
    constructor
    · intro h
      obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      obtain rfl := targetDart_injective (n - 1) he
      exact beq_iff_eq.mp (List.mem_filter.mp hk).2
    · intro h
      exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hmem i, beq_iff_eq.mpr h⟩, rfl⟩

private theorem cornerDarts_nodup {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) : (cornerDarts T j).Nodup := by
  rw [cornerDarts_eq]
  apply List.Nodup.append
  · exact ((((List.nodup_finRange _).map
      (precedingCorner_involutive j).injective).filter _).map (targetDart_injective _))
  · exact List.nodup_singleton _
  · intro d hd hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact targetDart_ne_sourceDart i j (List.mem_singleton.mp hj)

private theorem mem_insertedVertexDarts_iff {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (w : Option (LeafVertex T.1.tree)) (d : Fin (2 * (n - 1))) :
    d ∈ insertedVertexDarts hn T w ↔ cellDartVertex T d = w := by
  classical
  cases w with
  | none =>
    obtain ⟨i, rfl | rfl⟩ := source_or_target d
    · unfold insertedVertexDarts cellDartVertex
      rw [cellCorner_source]
      simp only [Option.map_some, reduceCtorEq, iff_false]
      intro h
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h
      exact targetDart_ne_sourceDart k i hk
    · unfold insertedVertexDarts cellDartVertex
      rw [cellCorner_target]
      simp only [List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange,
        true_and, (targetDart_injective _).eq_iff]
      cases h : cellSuccessor T i <;> simp [h]
  | some u =>
    unfold insertedVertexDarts
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    cases he : cellCorner T d with
    | none => simp [cellDartVertex, he] at h
    | some j =>
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, (mem_cornerDarts_iff T j d).mpr he⟩

private theorem insertedVertexDarts_nodup {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (w : Option (LeafVertex T.1.tree)) :
    (insertedVertexDarts hn T w).Nodup := by
  classical
  cases w with
  | none =>
    apply List.Nodup.map (targetDart_injective _)
    exact List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
  | some u =>
    apply List.Nodup.filter
    apply List.nodup_flatMap.mpr
    refine ⟨fun j _ => cornerDarts_nodup T j, ?_⟩
    apply (List.nodup_finRange _).imp
    intro j k hjk d hj hk
    have h := (mem_cornerDarts_iff T j d).mp hj
    rw [(mem_cornerDarts_iff T k d).mp hk] at h
    exact hjk (Option.some.inj h).symm

private theorem dropWhile_nextOr {N : ℕ} (l : List (Fin N)) (d r : Fin N) (hd : d ∈ l) :
    (match l.dropWhile (fun e => e != d) with
    | _ :: e :: _ => e
    | [_] => r
    | _ => d) = l.nextOr d r := by
  induction l with
  | nil => simp at hd
  | cons x xs ih =>
    by_cases he : d = x
    · subst x
      cases xs <;> simp
    · have hin : d ∈ xs := (List.mem_cons.mp hd).resolve_left he
      rw [List.nextOr_cons_of_ne _ _ _ _ he, List.dropWhile_cons_of_pos]
      · exact ih hin
      · simp [Ne.symm he]

private theorem cyclicListSuccessor_eq_formPerm {D : ℕ} (l : List (Fin D))
    (hl : l.Nodup) (d : Fin D) (hd : d ∈ l) : cyclicListSuccessor l d = l.formPerm d := by
  rw [cyclicListSuccessor, dropWhile_nextOr l d _ hd, List.formPerm_apply_mem_eq_next hl d hd]
  cases l with
  | nil => simp at hd
  | cons a l => rfl

private theorem insertedCornerSuccessor_eq_formPerm {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (d : Fin (2 * (n - 1))) :
    insertedCornerSuccessor hn T d =
      (insertedVertexDarts hn T (cellDartVertex T d)).formPerm d := by
  apply cyclicListSuccessor_eq_formPerm _ (insertedVertexDarts_nodup hn T _)
  exact (mem_insertedVertexDarts_iff hn T _ _).mpr rfl

private theorem insertedCornerSuccessor_preserves {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (d : Fin (2 * (n - 1))) :
    cellDartVertex T (insertedCornerSuccessor hn T d) = cellDartVertex T d := by
  apply (mem_insertedVertexDarts_iff hn T _ _).mp
  rw [insertedCornerSuccessor_eq_formPerm]
  apply List.formPerm_apply_mem_of_mem
  exact (mem_insertedVertexDarts_iff hn T _ _).mpr rfl

private theorem insertedCornerSuccessor_bijective {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) : Function.Bijective (insertedCornerSuccessor hn T) := by
  have hi : Function.Injective (insertedCornerSuccessor hn T) := by
    intro a b h
    have hw : cellDartVertex T a = cellDartVertex T b := by
      rw [← insertedCornerSuccessor_preserves hn T a, h, insertedCornerSuccessor_preserves]
    rw [insertedCornerSuccessor_eq_formPerm, insertedCornerSuccessor_eq_formPerm, hw] at h
    exact (List.formPerm _).injective h
  exact ⟨hi, Finite.surjective_of_injective hi⟩

private def insertedCornerPermutation {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    Equiv.Perm (Fin (2 * (n - 1))) :=
  Equiv.ofBijective (insertedCornerSuccessor hn T) (insertedCornerSuccessor_bijective hn T)

private theorem bdgjsRawRotation_edge_involutive (m : ℕ) :
    ∀ d, pairedDartPerm m (pairedDartPerm m d) = d := by
  intro d
  change pairedDart (pairedDart d) = d
  exact pairedDart_involutive m d

private theorem bdgjsRawRotation_edge_fixedPointFree (m : ℕ) :
    ∀ d, pairedDartPerm m d ≠ d := by
  intro d hd
  change pairedDart d = d at hd
  by_cases he : d.1 % 2 = 0
  · have hv := congrArg Fin.val hd
    simp [pairedDart, he] at hv
  · have hv := congrArg Fin.val hd
    simp [pairedDart, he] at hv
    omega

private theorem paired_source {N : ℕ} (i : Fin N) :
    pairedDartPerm N (sourceDart i) = targetDart i := by
  change pairedDart (sourceDart i) = targetDart i
  apply Fin.ext
  simp [pairedDart, sourceDart, targetDart]

private theorem paired_target {N : ℕ} (i : Fin N) :
    pairedDartPerm N (targetDart i) = sourceDart i := by
  rw [← paired_source]
  exact pairedDart_involutive N _

private def endpointLabel (L : WellLabelledPlaneTree) : Option (LeafVertex L.tree) → ℤ
  | none => minLabel L - 1
  | some u => L.label u.1

private theorem endpointLabel_dartStep {n K : ℕ} (_hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    endpointLabel T.1 (cellDartVertex T (sourceDart i)) =
      endpointLabel T.1 (cellDartVertex T (targetDart i)) + 1 := by
  rw [cellDartVertex, cellDartVertex, cellCorner_source, cellCorner_target]
  let j := cellSource T i
  change whiteContourLabel T.1 j =
    endpointLabel T.1 ((cellSuccessor T i).map
      (fun j => whiteContourLeaf T.1 (cellSource T j))) + 1
  cases hj : bdgjsSuccessor T.1 j with
  | none =>
    have h : whiteContourLabel T.1 j = minLabel T.1 :=
      (bdgjsSuccessor_none_iff T.1 j).mp hj
    simp [cellSuccessor, ← show j = cellSource T i from rfl, hj, endpointLabel, h]
  | some k =>
    have hk : whiteContourLabel T.1 k = whiteContourLabel T.1 j - 1 := by
      unfold bdgjsSuccessor at hj
      split_ifs at hj
      exact of_decide_eq_true (List.find?_some
        (p := fun a => decide (whiteContourLabel T.1 a = whiteContourLabel T.1 j - 1)) hj)
    have hcast : cellSource T (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) k) = k :=
      Fin.ext rfl
    simp only [cellSuccessor, ← show j = cellSource T i from rfl, hj, Option.map_some,
      hcast, endpointLabel]
    change _ = whiteContourLabel _ _ + 1
    omega

private theorem parity_flip (a b : ℤ) (h : a = b + 1) :
    decide (b % 2 = 0) = !decide (a % 2 = 0) := by
  rw [← decide_not]
  exact decide_eq_decide.mpr (by omega)

private theorem whiteContourLeaf_surjective (L : WellLabelledPlaneTree) (h : 1 < L.tree.size) :
    Function.Surjective (whiteContourLeaf L) := by
  intro u
  let j := L.tree.dfsEquiv.symm u.1
  have hf : subtree u.1 = leaf :=
    Option.some.inj ((fringe_subtree u.1).symm.trans u.2)
  have hu : bdgjsWhiteContourLeaf L j = u := by
    rw [bdgjs_whiteContour_projection]
    apply Subtype.ext
    apply Subtype.ext
    change (L.tree.dfsEquiv j).1 ++ rightmostLeafAddress (subtree (L.tree.dfsEquiv j)) = u.1.1
    dsimp only [j]
    rw [Equiv.apply_symm_apply, hf]
    exact List.append_nil _
  by_cases hj : j.1 < L.tree.size - 1
  · exact ⟨⟨j.1, hj⟩, hu⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have he : j = ⟨L.tree.size - 1, by omega⟩ := Fin.ext (by
      change j.1 = L.tree.size - 1
      have hj' := j.2
      omega)
    rw [he, bdgjs_whiteContour_projection, rightmostLeafProjection_terminal] at hu
    exact (bdgjs_whiteContour_projection L ⟨0, L.tree.size_pos⟩).trans hu

private theorem endpoint_has_source {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (u : LeafVertex T.1.tree) :
    ∃ i, cellDartVertex T (sourceDart i) = some u := by
  obtain ⟨j, hj⟩ := whiteContourLeaf_surjective T.1 (by have h := T.2.1; omega) u
  let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) j
  refine ⟨i, ?_⟩
  have he : cellSource T i = j := Fin.ext rfl
  rw [cellDartVertex, cellCorner_source, Option.map_some, he, hj]

private theorem point_has_target {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    ∃ d, cellDartVertex T d = none := by
  have hs : 1 < T.1.tree.size := by have h := T.2.1; omega
  let j := minimumSource T.1 hs
  let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) j
  have hij : cellSource T i = j := Fin.ext rfl
  have hj : whiteContourLabel T.1 j = minLabel T.1 := minimumSource_minimal T.1 hs
  have hnone : bdgjsSuccessor T.1 j = none := (bdgjsSuccessor_none_iff T.1 j).mpr hj
  refine ⟨targetDart i, ?_⟩
  rw [cellDartVertex, cellCorner_target, cellSuccessor, hij, hnone]
  rfl

private theorem endpoint_eq_of_sameCycle {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    {a b : Fin (2 * (n - 1))} (h : (insertedCornerPermutation hn T).SameCycle a b) :
    cellDartVertex T a = cellDartVertex T b := by
  let p := insertedCornerPermutation hn T
  have hs (d) : cellDartVertex T (p d) = cellDartVertex T d :=
    insertedCornerSuccessor_preserves hn T d
  have hsi (d) : cellDartVertex T (p.symm d) = cellDartVertex T d := by
    rw [← hs (p.symm d), p.apply_symm_apply]
  obtain ⟨z, hz⟩ := h
  change (p ^ z) a = b at hz
  have hp (z : ℤ) (d) : cellDartVertex T ((p ^ z) d) = cellDartVertex T d := by
    induction z using Int.induction_on generalizing d with
    | zero => rfl
    | succ z ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hs]
    | pred z ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      exact hsi d
  rw [← hz, hp]

private theorem sameCycle_of_endpoint_eq {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    {a b : Fin (2 * (n - 1))} (h : cellDartVertex T a = cellDartVertex T b) :
    (insertedCornerPermutation hn T).SameCycle a b := by
  let p := insertedCornerPermutation hn T
  let w := cellDartVertex T a
  let l := insertedVertexDarts hn T w
  have ha : a ∈ l := (mem_insertedVertexDarts_iff hn T w a).mpr rfl
  have hb : b ∈ l := (mem_insertedVertexDarts_iff hn T w b).mpr h.symm
  have hpow (k : ℕ) : (p ^ k) a = (l.formPerm ^ k) a ∧ (p ^ k) a ∈ l := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hw := (mem_insertedVertexDarts_iff hn T w ((p ^ k) a)).mp ih.2
      have he : p ((p ^ k) a) = l.formPerm ((p ^ k) a) := by
        change insertedCornerSuccessor hn T _ = _
        rw [insertedCornerSuccessor_eq_formPerm, hw]
      rw [he, ← ih.1]
      exact ⟨rfl, List.formPerm_apply_mem_of_mem ih.2⟩
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hb
  let k := (j + l.length - i) % l.length
  have hmod : (i + k) % l.length = j := by
    dsimp only [k]
    rw [Nat.add_mod_mod, show i + (j + l.length - i) = j + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have he := List.formPerm_pow_apply_getElem l (insertedVertexDarts_nodup hn T w) k i hi
  rw [hai] at he
  have hidx : (⟨(i + k) % l.length, Nat.mod_lt _ (i.zero_le.trans_lt hi)⟩ : Fin l.length) =
      ⟨j, hj⟩ := Fin.ext hmod
  have hget := congrArg l.get hidx
  exact ⟨k, by rw [zpow_natCast]; exact (hpow k).1.trans (he.trans (hget.trans hbj))⟩

private def insertedOrbitEquiv {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    OrbitClass (insertedCornerPermutation hn T) ≃ Option (LeafVertex T.1.tree) := by
  let f : OrbitClass (insertedCornerPermutation hn T) → Option (LeafVertex T.1.tree) :=
    Quotient.lift (cellDartVertex T) (fun _ _ h => endpoint_eq_of_sameCycle hn T h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro h
        exact Quotient.sound (sameCycle_of_endpoint_eq hn T h)
  · intro w
    cases w with
    | none =>
      obtain ⟨d, hd⟩ := point_has_target hn T
      exact ⟨orbit (insertedCornerPermutation hn T) d, hd⟩
    | some u =>
      obtain ⟨i, hi⟩ := endpoint_has_source hn T u
      exact ⟨orbit (insertedCornerPermutation hn T) (sourceDart i), hi⟩

private theorem bdgjsRawRotation_bipartite {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) :
    ∃ c : Fin (2 * (n - 1)) → Bool,
      (∀ d, c (pairedDartPerm (n - 1) d) = !c d) ∧
      ∀ d, c (insertedCornerPermutation hn T d) = c d := by
  let c (d) := decide (endpointLabel T.1 (cellDartVertex T d) % 2 = 0)
  refine ⟨c, ?_, ?_⟩
  · intro d
    obtain ⟨i, rfl | rfl⟩ := source_or_target d
    · rw [paired_source]
      exact parity_flip _ _ (endpointLabel_dartStep hn T i)
    · rw [paired_target]
      have hp : c (targetDart i) = !c (sourceDart i) :=
        parity_flip _ _ (endpointLabel_dartStep hn T i)
      rw [hp, Bool.not_not]
  · intro d
    change decide (endpointLabel T.1
      (cellDartVertex T (insertedCornerSuccessor hn T d)) % 2 = 0) = c d
    rw [insertedCornerSuccessor_preserves]


private def RotationWord {D : Type*} (α σ : Equiv.Perm D) (a b : D) : Prop :=
  ∃ w : List (Equiv.Perm D),
    (∀ g ∈ w, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
    w.foldl (fun d g => g d) a = b

private theorem rotationWord_trans {D : Type*} {α σ : Equiv.Perm D} {a b c : D}
    (hab : RotationWord α σ a b) (hbc : RotationWord α σ b c) :
    RotationWord α σ a c := by
  obtain ⟨u, hu, hbu⟩ := hab
  obtain ⟨v, hv, hcv⟩ := hbc
  refine ⟨u ++ v, ?_, by rwa [List.foldl_append, hbu]⟩
  intro g hg
  exact (List.mem_append.mp hg).elim (hu g) (hv g)

private theorem rotationWord_symm {D : Type*} {α σ : Equiv.Perm D} {a b : D}
    (hab : RotationWord α σ a b) : RotationWord α σ b a := by
  obtain ⟨u, hu, rfl⟩ := hab
  induction u generalizing a with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g u ih =>
    have h := ih (a := g a) (fun k hk => hu k (List.mem_cons_of_mem g hk))
    apply rotationWord_trans h
    refine ⟨[g.symm], ?_, by simp⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    rcases hu g List.mem_cons_self with rfl | rfl | rfl | rfl <;> simp

private theorem rotationWord_of_sameCycle {D : Type*} [Finite D] {α σ : Equiv.Perm D}
    {a b : D} (h : σ.SameCycle a b) : RotationWord α σ a b := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    apply rotationWord_trans ih
    exact ⟨[σ], by simp, rfl⟩

private theorem bdgjsRawRotation_connected {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) :
    RotationConnected (pairedDartPerm (n - 1))
      (insertedCornerPermutation hn T) := by
  let α := pairedDartPerm (n - 1)
  let σ := insertedCornerPermutation hn T
  let endpoint := cellDartVertex T
  let z (d) := endpointLabel T.1 (endpoint d)
  let rank (d) := (z d - (minLabel T.1 - 1)).toNat
  obtain ⟨p, hp⟩ := point_has_target hn T
  have hnonneg (d) : 0 ≤ z d - (minLabel T.1 - 1) := by
    change 0 ≤ endpointLabel T.1 (endpoint d) - (minLabel T.1 - 1)
    cases he : endpoint d with
    | none => simp [endpointLabel]
    | some u =>
      rw [endpointLabel]
      have hmin : minLabel T.1 ≤ T.1.label u.1 :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩)
      omega
  have hdec (i) : rank (targetDart i) < rank (sourceDart i) := by
    have hd := endpointLabel_dartStep hn T i
    change z (sourceDart i) = z (targetDart i) + 1 at hd
    have ha := Int.toNat_of_nonneg (hnonneg (sourceDart i))
    have hb := Int.toNat_of_nonneg (hnonneg (targetDart i))
    change (rank (sourceDart i) : ℤ) = z (sourceDart i) - (minLabel T.1 - 1) at ha
    change (rank (targetDart i) : ℤ) = z (targetDart i) - (minLabel T.1 - 1) at hb
    omega
  have hcycle (a b) (h : endpoint a = endpoint b) : RotationWord α σ a b :=
    rotationWord_of_sameCycle (sameCycle_of_endpoint_eq hn T h)
  have hreach (k : ℕ) : ∀ d, rank d = k → RotationWord α σ d p := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro d hk
      cases he : endpoint d with
      | none => exact hcycle d p (he.trans hp.symm)
      | some u =>
        obtain ⟨i, hi⟩ := endpoint_has_source hn T u
        have hr (d e) (h : endpoint d = endpoint e) : rank d = rank e := by
          dsimp only [rank, z]
          rw [h]
        have hless := hdec i
        rw [← hr d (sourceDart i) (he.trans hi.symm), hk] at hless
        refine rotationWord_trans (hcycle d (sourceDart i) (he.trans hi.symm)) ?_
        refine rotationWord_trans ?_ (ih _ hless _ rfl)
        exact ⟨[α], by simp, paired_source i⟩
  intro a b
  exact rotationWord_trans (hreach _ a rfl) (rotationWord_symm (hreach _ b rfl))

private theorem face_has_targetDart {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    Function.Surjective (fun i : Fin (n - 1) =>
      orbit ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
        (targetDart i)) := by
  let α := pairedDartPerm (n - 1)
  let σ := insertedCornerPermutation hn T
  let p := α.trans σ
  let z (d) := endpointLabel T.1 (cellDartVertex T d)
  intro f
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  change orbit p d = f at hd
  by_contra h
  have hs (k : ℕ) : ∃ i, (p ^ k) d = sourceDart i := by
    obtain ⟨i, hi | hi⟩ := source_or_target ((p ^ k) d)
    · exact ⟨i, hi⟩
    · have horbit : orbit p ((p ^ k) d) = orbit p d :=
        Quotient.sound ((Equiv.Perm.SameCycle.refl p d).pow_left (n := k))
      exfalso
      apply h
      refine ⟨i, ?_⟩
      change orbit p (targetDart i) = f
      rw [← hi]
      exact horbit.trans hd
  have hp (k : ℕ) : z ((p ^ k) d) = z d - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨i, hi⟩ := hs k
      have hstep := endpointLabel_dartStep hn T i
      change z (sourceDart i) = z (targetDart i) + 1 at hstep
      rw [hi] at ih ⊢
      change z (σ (α (sourceDart i))) = _
      rw [show α (sourceDart i) = targetDart i from paired_source i]
      have hz : z (σ (targetDart i)) = z (targetDart i) :=
        congrArg (endpointLabel T.1) (insertedCornerSuccessor_preserves hn T _)
      rw [hz]
      omega
  have hr := hp (orderOf p)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hr
  have hpos := orderOf_pos p
  omega

private abbrev ExpandedBlackVertex (t : PlaneTree) := {u : t.Vertex // ¬ Even u.1.length}

private theorem blackCorner_bound {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    2 * j.1 + 1 < (jsExpandEven T.1.tree).vertexContour.length := by
  rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hj := j.2
  omega

private def expandedBlackCorner {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    ExpandedBlackVertex (jsExpandEven T.1.tree) := by
  let t := jsExpandEven T.1.tree
  let a := t.vertexContour[2 * j.1 + 1]'(blackCorner_bound T j)
  refine ⟨⟨a, (mem_vertexContour_iff _ _).mp (List.getElem_mem _)⟩, ?_⟩
  have h := vertexContour_parity t (2 * j.1 + 1) (blackCorner_bound T j)
  change ¬ Even a.length
  rw [Nat.even_iff]
  change a.length % 2 = (2 * j.1 + 1) % 2 at h
  omega

private theorem expandedBlackCorner_surjective {n K : ℕ} (T : LabelledMobileCell n K) :
    Function.Surjective (expandedBlackCorner T) := by
  intro u
  let t := jsExpandEven T.1.tree
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((mem_vertexContour_iff t u.1.1).mpr u.1.2)
  have h := vertexContour_parity t j hj
  rw [he] at h
  have hu := u.2
  rw [Nat.even_iff] at hu
  have hlen : t.vertexContour.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  rw [hlen] at hj
  have hid : 2 * (j / 2) + 1 = j := by omega
  let i : Fin (n - 1) := ⟨j / 2, by omega⟩
  refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
  have hc : (⟨2 * i.1 + 1, blackCorner_bound T i⟩ : Fin t.vertexContour.length) =
      ⟨j, by simpa only [hlen] using hj⟩ := Fin.ext hid
  exact (congrArg t.vertexContour.get hc).trans he

end BGW.RandomMaps
