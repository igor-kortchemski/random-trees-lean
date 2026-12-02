/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxFaceAddresses
import all BGW.RandomMaps.LabelledMobileAuxFaceDegree
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxFaces
import all BGW.RandomMaps.LabelledMobileAuxGapWalk
import all BGW.RandomMaps.LabelledMobileAuxBlackVisits
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxJS
import all BGW.RandomMaps.LabelledMobileAuxWhite

/-!
# Faces of the inserted map

A black contour corner is indexed by a nonroot child in DFS order. Its face
depends exactly on the parent of that child.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven jsCollapseEven_jsExpandEven)

noncomputable section
namespace BGW.RandomMaps

private theorem rawForward_isDescent_source {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    isDescent (bdgjsRawMap hn T ε) (sourceDart i) = true := by
  apply decide_eq_true
  rw [show (bdgjsRawMap hn T ε).rotation.edge (sourceDart i) = targetDart i from paired_source i,
    rawDistance_forward, rawDistance_forward]
  have h := endpointLabel_dartStep hn T i
  omega

private theorem rawForward_isDescent_target {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    isDescent (bdgjsRawMap hn T ε) (targetDart i) = false := by
  rw [← show (bdgjsRawMap hn T ε).rotation.edge (sourceDart i) = _ from paired_source i,
    isDescent_edge, rawForward_isDescent_source]
  rfl

private def nextDFSVertex {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : T.1.tree.Vertex :=
  T.1.tree.dfsEquiv ⟨i.1 + 1, by have hi := i.2; have hs := T.2.1; omega⟩

private theorem nextDFSVertex_ne_root {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : (nextDFSVertex T i).1 ≠ [] := by
  intro h
  have he := T.1.tree.dfsEquiv.injective (Subtype.ext
    (h.trans (dfsEquiv_zero_val T.1.tree).symm))
  exact Nat.succ_ne_zero i.1 (congrArg Fin.val he)

private def childAtDFS {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    Σ u : InternalVertex T.1.tree, Fin (outdegree u.1) := by
  let v := nextDFSVertex T i
  let a := v.1.dropLast
  let k := v.1.getLast (nextDFSVertex_ne_root T i)
  have hv : a ++ [k] = v.1 := List.dropLast_append_getLast _
  have ha : T.1.tree.IsVertex a := by
    obtain ⟨_, h, _⟩ := (isVertex_append_iff T.1.tree a [k]).mp (hv ▸ v.2)
    exact ⟨_, h⟩
  let u : T.1.tree.Vertex := ⟨a, ha⟩
  have hk : k < outdegree u :=
    (isVertex_append_singleton_iff (fringe_subtree u) k).mp (hv ▸ v.2)
  exact ⟨⟨u, by omega⟩, ⟨k, hk⟩⟩

private theorem childAtDFS_child {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    childVertex (childAtDFS T i).1.1 (childAtDFS T i).2 = nextDFSVertex T i :=
  Subtype.ext (List.dropLast_append_getLast (nextDFSVertex_ne_root T i))

private theorem childAtDFS_parent {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    (childAtDFS T i).1.1.1 = (nextDFSVertex T i).1.dropLast := rfl

private def dfsChildEquiv {n K : ℕ} (T : LabelledMobileCell n K) :
    Fin (n - 1) ≃ Σ u : InternalVertex T.1.tree, Fin (outdegree u.1) :=
  Equiv.ofBijective (childAtDFS T) (by
    constructor
    · intro i j h
      have he : nextDFSVertex T i = nextDFSVertex T j := by
        rw [← childAtDFS_child, ← childAtDFS_child, h]
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val (T.1.tree.dfsEquiv.injective he)))
    · rintro ⟨u, k⟩
      let v := childVertex u.1 k
      let j := T.1.tree.dfsEquiv.symm v
      have hj : 0 < j.1 := by
        by_contra! h
        have he : j = ⟨0, T.1.tree.size_pos⟩ := by
          apply Fin.ext
          change j.1 = 0
          omega
        have hev : T.1.tree.dfsEquiv j = v := Equiv.apply_symm_apply _ _
        have hv : v.1 = [] := by
          rw [← hev, he, dfsEquiv_zero_val]
        change u.1.1 ++ [k.1] = [] at hv
        simp at hv
      let i : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; have := T.2.1; omega⟩
      have hnext : nextDFSVertex T i = v := by
        unfold nextDFSVertex
        rw [show (⟨i.1 + 1, _⟩ : Fin T.1.tree.size) = j from Fin.ext (by dsimp [i]; omega),
          Equiv.apply_symm_apply]
      have hu : (childAtDFS T i).1 = u := by
        apply Subtype.ext
        apply Subtype.ext
        rw [childAtDFS_parent, hnext]
        change (u.1.1 ++ [k.1]).dropLast = u.1.1
        simp
      refine ⟨i, Sigma.ext hu ?_⟩
      have he := congrArg Subtype.val ((childAtDFS_child T i).trans hnext)
      change (childAtDFS T i).1.1.1 ++ [(childAtDFS T i).2.1] = u.1.1 ++ [k.1] at he
      have hk := (List.append_singleton_inj.mp he).2
      exact (Fin.heq_ext_iff (congrArg (fun w : InternalVertex T.1.tree => outdegree w.1) hu)).2
        hk)

private theorem firstChild_DFS {t : PlaneTree} (u : InternalVertex t) :
    t.vertices[(t.dfsEquiv.symm u.1).1 + 1]? = some (u.1.1 ++ [0]) := by
  let j := t.dfsEquiv.symm u.1
  have hj : t.vertices[j.1]? = some u.1.1 := by
    rw [getElem?_vertices_dfsEquiv, Equiv.apply_symm_apply]
  have hb : (subtree u.1).vertices[1]? = some [0] := by
    cases he : subtree u.1 with
    | node cs =>
      have ht := u.2
      change 0 < (subtree u.1).rootDegree at ht
      rw [he] at ht
      cases cs with
      | nil => contradiction
      | cons c cs => cases c; simp
  obtain ⟨rest, h⟩ := vertices_fringe_prefix hj (fringe_subtree u.1)
  change ((subtree u.1).vertices.map (u.1.1 ++ ·)) ++ rest = t.vertices.drop j.1 at h
  have hbound : 1 < ((subtree u.1).vertices.map (u.1.1 ++ ·)).length := by
    simpa using (List.getElem?_eq_some_iff.mp hb).1
  have he := congrArg (fun l : List (List ℕ) => l[1]?) h
  rw [List.getElem?_append_left hbound, List.getElem?_map, hb, List.getElem?_drop] at he
  simpa only [Option.map_some, Nat.add_comm] using he.symm

private def firstChildCorner {n K : ℕ} (T : LabelledMobileCell n K)
    (u : InternalVertex T.1.tree) : Fin (n - 1) :=
  ⟨(T.1.tree.dfsEquiv.symm u.1).1, by
    have h := internalSource_bound T.1 u
    have hs := T.2.1
    omega⟩

private theorem childAtDFS_first {n K : ℕ} (T : LabelledMobileCell n K)
    (u : InternalVertex T.1.tree) : (childAtDFS T (firstChildCorner T u)).1 = u := by
  apply Subtype.ext
  apply Subtype.ext
  rw [childAtDFS_parent]
  have h := firstChild_DFS u
  change T.1.tree.vertices[(firstChildCorner T u).1 + 1]? = _ at h
  have hh := getElem?_vertices_dfsEquiv T.1.tree
    ⟨(firstChildCorner T u).1 + 1, by have := (firstChildCorner T u).2; have := T.2.1; omega⟩
  rw [h] at hh
  change some (u.1.1 ++ [0]) = some (nextDFSVertex T (firstChildCorner T u)).1 at hh
  rw [← Option.some.inj hh]
  simp

private theorem blackCorner_owner {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    jsEvenAddress (jsExpandEven T.1.tree) (expandedBlackCorner T i).1.1 =
      (childAtDFS T i).1.1.1 := by
  let t := T.1.tree
  have hs : t.size = n := T.2.1
  have h := congrArg (fun l : List (List ℕ) => l[i.1]?) (blackAddresses_expand_owners t)
  rw [List.getElem?_map, getElem?_blackAddresses,
    List.getElem?_eq_getElem (blackCorner_bound T i), Option.map_some,
    dfsParentAddresses, List.getElem?_map, ← List.drop_one, List.getElem?_drop,
    Nat.add_comm 1, getElem?_vertices_dfsEquiv t
      ⟨i.1 + 1, by have := i.2; omega⟩, Option.map_some] at h
  exact Option.some.inj h

private theorem forwardFace_eq_iff_parent {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i j : Fin (n - 1)) :
    orbit (facePerm (bdgjsRawMap hn T ε).rotation) (targetDart i) =
      orbit (facePerm (bdgjsRawMap hn T ε).rotation) (targetDart j) ↔
      (childAtDFS T i).1 = (childAtDFS T j).1 := by
  let q := facePerm (bdgjsRawMap hn T ε).rotation
  rw [face_orbit_iff_iterate_of_firstReturn q (previousBlackVisit T)
    (firstReturn_of_contourGap hn T rfl (firstReturn_contourGap hn T)) i j,
    previousBlackVisit_orbits hn T]
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    rw [← blackCorner_owner, ← blackCorner_owner, h]
  · intro h
    apply Subtype.ext
    apply (jsVertexMap_bijective _).1
    apply Subtype.ext
    change jsEvenAddress _ (expandedBlackCorner T i).1.1 =
      jsEvenAddress _ (expandedBlackCorner T j).1.1
    rw [blackCorner_owner, blackCorner_owner, h]

private theorem forwardFaces_degrees {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    let R := bdgjsRawMap hn T ε
    ∃ f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation),
      (∀ u, f u = orbit (facePerm R.rotation) (targetDart (firstChildCorner T u))) ∧
      (∀ u, Nat.card {d // orbit (facePerm R.rotation) d = f u} = 2 * outdegree u.1) := by
  let R := bdgjsRawMap hn T ε
  let q := facePerm R.rotation
  let g (i : Fin (n - 1)) := orbit q (targetDart i)
  have hg := forwardFace_eq_iff_parent hn T ε
  let f : InternalVertex T.1.tree ≃ OrbitClass q :=
    Equiv.ofBijective (fun u => g (firstChildCorner T u)) (by
      constructor
      · intro u v h
        simpa only [childAtDFS_first] using (hg _ _).mp h
      · intro a
        obtain ⟨i, hi⟩ := face_has_targetDart hn T a
        refine ⟨(childAtDFS T i).1, ?_⟩
        exact ((hg _ _).mpr (childAtDFS_first T _)).trans hi)
  refine ⟨f, fun _ => rfl, ?_⟩
  intro u
  rw [face_card_twice_ascents R]
  let a := f u
  let E : {i : Fin (n - 1) // g i = a} ≃
      {d // orbit q d = a ∧ isDescent R d = false} :=
    Equiv.ofBijective (fun i => ⟨targetDart i.1, i.2, rawForward_isDescent_target hn T ε i.1⟩)
      ⟨fun i j h => Subtype.ext (targetDart_injective _ (congrArg Subtype.val h)), by
        rintro ⟨d, hd, ha⟩
        obtain ⟨i, rfl | rfl⟩ := source_or_target d
        · rw [rawForward_isDescent_source hn T ε] at ha
          cases ha
        · exact ⟨⟨i, hd⟩, rfl⟩⟩
  let J : Fin (outdegree u.1) ≃ {i : Fin (n - 1) // g i = a} :=
    Equiv.ofBijective (fun j => ⟨(dfsChildEquiv T).symm ⟨u, j⟩, by
      apply (hg _ _).mpr
      change (dfsChildEquiv T ((dfsChildEquiv T).symm ⟨u, j⟩)).1 =
        (childAtDFS T (firstChildCorner T u)).1
      rw [Equiv.apply_symm_apply, childAtDFS_first]⟩) (by
        constructor
        · intro j k h
          have hidx := congrArg (fun x : {i : Fin (n - 1) // g i = a} => x.1) h
          have hh := (dfsChildEquiv T).symm.injective hidx
          exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
        · rintro ⟨i, hi⟩
          have hu : (dfsChildEquiv T i).1 = u :=
            ((hg _ _).mp hi).trans (childAtDFS_first T u)
          rcases he : (dfsChildEquiv T i) with ⟨v, j⟩
          rw [he] at hu
          change v = u at hu
          subst v
          refine ⟨j, Subtype.ext ?_⟩
          apply (dfsChildEquiv T).injective
          rw [Equiv.apply_symm_apply]
          exact he.symm)
  rw [← Nat.card_congr E, ← Nat.card_congr J, Nat.card_fin]

end BGW.RandomMaps
