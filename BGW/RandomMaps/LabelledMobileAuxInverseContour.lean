/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxInverseCounts
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxWhite

/-!
# The decorated inverse contour

Each contour address is paired with the dart of the outgoing incidence. At the terminal
root visit the original root incidence is used. All visits to a white vertex have the
same map distance.
-/

noncomputable section
namespace BGW.RandomMaps

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsExpandEven_jsCollapseEven)

private def inverseContourTrace {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List (List ℕ × Fin (2 * m))
  | 0, _, _, d => [([], d)]
  | k + 1, root, white, d =>
    ((rawMobileChildren R root white d).mapIdx (fun i e =>
      ([], e) :: (inverseContourTrace R k false (!white) e).map
        (fun (a, c) => (i :: a, c)))).flatten
      ++ [([], d)]

private theorem map_mapIdx_apply {A B C : Type*} (l : List A) (f : ℕ → A → B) (g : B → C) :
    (l.mapIdx f).map g = l.mapIdx (fun i x => g (f i x)) := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_map, List.getElem_mapIdx]

private theorem flatten_cons_blocks {A B : Type*} (l : List A) (f : ℕ → A → List B) (d : B) :
    (l.mapIdx (fun i x => d :: f i x)).flatten ++ [d] =
      d :: (l.mapIdx (fun i x => f i x ++ [d])).flatten := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.cons_append, List.append_assoc]
    rw [ih]
    rfl

private theorem inverseContourTrace_addresses {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseContourTrace R k root white d).map Prod.fst =
      (rawMobileDataAux R k root white d).tree.vertexContour := by
  induction k generalizing root white d with
  | zero => simp [inverseContourTrace, rawMobileDataAux]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let t (e : Fin (2 * m)) := (rawMobileDataAux R k false (!white) e).tree
    let f (i : ℕ) (e : Fin (2 * m)) := (t e).vertexContour.map (List.cons i)
    have hnode : (rawMobileDataAux R (k + 1) root white d).tree = node (cs.map t) := by
      simp only [rawMobileDataAux, List.map_map, Function.comp_def, cs, t]
    rw [inverseContourTrace, List.map_append, List.map_flatten, map_mapIdx_apply, hnode,
      vertexContour_node]
    have hf : cs.mapIdx (fun i e =>
        (([], e) :: (inverseContourTrace R k false (!white) e).map
          (fun (a, c) => (i :: a, c))).map Prod.fst) = cs.mapIdx (fun i e => [] :: f i e) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hcs : i < cs.length := by simpa only [List.length_mapIdx] using hi
      simp only [List.getElem_mapIdx, List.map_cons, List.map_map, Function.comp_def]
      congr 1
      unfold f t
      rw [← ih false (!white) (cs[i]'hcs)]
      simp only [List.map_map, Function.comp_def]
    have hg : ((cs.map t).mapIdx (fun i s => s.vertexContour.map (List.cons i) ++ [[]])) =
        cs.mapIdx (fun i e => f i e ++ [[]]) := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_mapIdx, List.getElem_map, f]
    change ((cs.mapIdx _).flatten ++ [[]]) = _
    rw [hf, hg, flatten_cons_blocks]

private theorem inverseContourTrace_darts {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseContourTrace R k root white d).map Prod.snd =
      (rawMobileDataAux R k root white d).contourDarts ++ [d] := by
  induction k generalizing root white d with
  | zero => rfl
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    rw [inverseContourTrace, List.map_append, List.map_flatten, map_mapIdx_apply, rawMobileDataAux]
    simp only [List.map_singleton, List.flatMap, List.map_map, Function.comp_def]
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi _
    have hcs : i < cs.length := by simpa only [List.length_mapIdx, cs] using hi
    simp only [List.getElem_mapIdx, List.getElem_map, List.map_cons, List.map_map,
      Function.comp_def]
    change cs[i]'hcs :: (inverseContourTrace R k false (!white) (cs[i]'hcs)).map Prod.snd = _
    rw [ih]
    rfl

private theorem rawDistance_eq_of_end_eq {m : ℕ} (R : RawOrientedPointedMap m)
    {a b : Fin (2 * m)} (ha : isDescent R a = true) (hb : isDescent R b = true)
    (h : inverseEnd R true a = inverseEnd R true b) : rawDistance R a = rawDistance R b := by
  simp only [inverseEnd, ite_true, descentOf, dite_eq_left ha, dite_eq_left hb, Sum.inl.injEq] at h
  have he := congrArg Subtype.val h
  change orbit R.rotation.vertex a = orbit R.rotation.vertex b at he
  unfold rawDistance
  rw [he]

private theorem inverseContourTrace_white_label {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : List ℕ) (u v : Fin (2 * m)) (ha : addressParity white a = true)
    (hu : (a, u) ∈ inverseContourTrace R k root white d)
    (hv : (a, v) ∈ inverseContourTrace R k root white d) : rawDistance R u = rawDistance R v := by
  induction k generalizing root white d a u v with
  | zero =>
    simp only [inverseContourTrace, List.mem_singleton, Prod.mk.injEq] at hu hv
    rw [hu.2, hv.2]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    have hblock (a : List ℕ) (u : Fin (2 * m))
        (hu : (a, u) ∈ inverseContourTrace R (k + 1) root white d) :
        (a = [] ∧ (u = d ∨ u ∈ cs)) ∨ ∃ (i : ℕ) (hi : i < cs.length) (b : List ℕ),
          a = i :: b ∧ (b, u) ∈ inverseContourTrace R k false (!white) cs[i] := by
      simp only [inverseContourTrace, List.mem_append, List.mem_singleton, List.mem_flatten,
        Prod.mk.injEq] at hu
      rcases hu with ⟨l, hl, hu⟩ | ⟨rfl, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hl
        rcases List.mem_cons.mp hu with he | hu
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact Or.inl ⟨rfl, Or.inr (List.getElem_mem hi)⟩
        · obtain ⟨⟨b, v⟩, hmem, h⟩ := List.mem_map.mp hu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr ⟨i, hi, b, rfl, hmem⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
    cases a with
    | nil =>
      have hw : white = true := by cases white <;> simp [addressParity] at ha ⊢
      subst white
      have hdist (u : Fin (2 * m)) (hu : ([], u) ∈ inverseContourTrace R (k + 1) root true d) :
          rawDistance R u = rawDistance R d := by
        rcases hblock [] u hu with ⟨_, rfl | hm⟩ | ⟨_, _, _, hh, _⟩
        · rfl
        · have hx := (rawMobileChildren_spec R root true d hd).2 u |>.mp hm
          exact rawDistance_eq_of_end_eq R hx.1 hd hx.2.1
        · cases hh
      exact (hdist u hu).trans (hdist v hv).symm
    | cons i b =>
      obtain ⟨i₁, hi₁, b₁, he, hm₁⟩ := (hblock (i :: b) u hu).resolve_left (by simp)
      obtain ⟨i₂, hi₂, b₂, he', hm₂⟩ := (hblock (i :: b) v hv).resolve_left (by simp)
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he'
      exact ih false (!white) cs[i] ((rawMobileChildren_spec R root white d hd).2 _ |>.mp
        (List.getElem_mem hi₁)).1 b u v ((addressParity_cons white i b).symm.trans ha) hm₁ hm₂

private def rawCornerDistance {m : ℕ} (R : RawOrientedPointedMap m) (j : ℕ) : ℤ :=
  rawDistance R ((rawMobileData R).contourDarts[2 * j]?.getD (rawRootSource R))

private theorem rawContourDarts_length {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawMobileData R).contourDarts.length = 2 * m := by
  have h := rawMobileDataAux_length_add_two R m true true (rawRootSource R)
  change (rawMobileData R).contourDarts.length + 2 = 2 * (rawExpandedMobile R).size at h
  rw [rawExpandedMobile_size_of_incidence] at h
  omega

private theorem rawCornerDistance_congr {m : ℕ} (R : RawOrientedPointedMap m) (a b : ℕ)
    (ha : a ≤ m) (hb : b ≤ m)
    (h : (rawExpandedMobile R).vertexContour[2 * a]? =
      (rawExpandedMobile R).vertexContour[2 * b]?) :
    rawCornerDistance R a = rawCornerDistance R b := by
  let d := rawRootSource R
  let L := inverseContourTrace R m true true d
  let t := rawExpandedMobile R
  have haddr : L.map Prod.fst = t.vertexContour := inverseContourTrace_addresses R m true true d
  have hdarts : L.map Prod.snd = (rawMobileData R).contourDarts ++ [d] :=
    inverseContourTrace_darts R m true true d
  have hlen : L.length = 2 * m + 1 := by
    rw [← List.length_map Prod.fst, haddr, length_vertexContour,
      show t.size = m + 1 from rawExpandedMobile_size_of_incidence R]
    omega
  have hidx (j : ℕ) (hj : j ≤ m) : 2 * j < L.length := by omega
  have haddr' (j : ℕ) (hj : j ≤ m) : t.vertexContour[2 * j]? = some (L[2 * j]'(hidx j hj)).1 := by
    rw [← haddr, List.getElem?_map, List.getElem?_eq_getElem (hidx j hj)]
    rfl
  have hdarts' (j : ℕ) (hj : j ≤ m) : rawCornerDistance R j =
      rawDistance R (L[2 * j]'(hidx j hj)).2 := by
    let D := (rawMobileData R).contourDarts
    have hl : D.length = 2 * m := rawContourDarts_length R
    have he := congrArg (fun xs : List (Fin (2 * m)) => xs[2 * j]?) hdarts
    rw [List.getElem?_map, List.getElem?_eq_getElem (hidx j hj)] at he
    apply congrArg (rawDistance R)
    change D[2 * j]?.getD d = _
    change some (L[2 * j]'(hidx j hj)).2 = (D ++ [d])[2 * j]? at he
    by_cases hlt : 2 * j < D.length
    · rw [List.getElem?_append_left hlt] at he
      rw [← he]
      rfl
    · have hjm : j = m := by omega
      rw [List.getElem?_append_right (by omega), show 2 * j - D.length = 0 by omega] at he
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact (Option.some.inj he).symm
  rw [haddr' a ha, haddr' b hb, Option.some.injEq] at h
  have hpar : addressParity true (L[2 * a]'(hidx a ha)).1 = true := by
    have hbound : 2 * a < t.vertexContour.length := by
      rw [← haddr, List.length_map]
      exact hidx a ha
    have hh := vertexContour_parity t (2 * a) hbound
    have he : (L[2 * a]'(hidx a ha)).1.length % 2 = 0 := by
      have heq := haddr' a ha
      rw [List.getElem?_eq_getElem hbound, Option.some.injEq] at heq
      rw [← heq]
      omega
    simp [addressParity, he]
  rw [hdarts' a ha, hdarts' b hb]
  apply inverseContourTrace_white_label R m true true d (rawRootSource_isDescent R) _ _ _ hpar
  · exact List.getElem_mem _
  · rw [h]
    exact List.getElem_mem _

private theorem rightmostLeafProjection_last_child (L : WellLabelledPlaneTree)
    (u : L.tree.Vertex) (h : 0 < outdegree u) :
    rightmostLeafProjection L (L.tree.dfsEquiv.symm
      (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩)) =
      rightmostLeafProjection L (L.tree.dfsEquiv.symm u) := by
  let v := childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
  apply Subtype.ext
  apply Subtype.ext
  unfold rightmostLeafProjection
  simp only [Equiv.apply_symm_apply]
  change v.1 ++ rightmostLeafAddress (subtree v) = u.1 ++ rightmostLeafAddress (subtree u)
  cases htu : subtree u with
  | node ts =>
    cases ts using List.reverseRecOn with
    | nil => simp [outdegree, htu] at h
    | append_singleton ts r =>
      have hd : outdegree u = ts.length + 1 := by simp [outdegree, htu]
      have hval : v.1 = u.1 ++ [ts.length] := by change _ ++ [outdegree u - 1] = _; simp [hd]
      have hfr : L.tree.fringe? v.1 = some r := by
        rw [hval, fringe?_append, fringe_subtree, htu, Option.bind_some, fringe?_node_cons]
        simp
      have hv : subtree v = r := (fringe_subtree v).symm.trans hfr |> Option.some.inj
      rw [hval, hv, rightmostLeafAddress_node, List.append_assoc]
      rfl

private theorem collapsed_last_child_corner_eq (t : PlaneTree) (u : (jsCollapseEven t).Vertex)
    (h : 0 < outdegree u) :
    t.vertexContour[2 * ((jsCollapseEven t).dfsEquiv.symm
      (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩)).val]? =
      t.vertexContour[2 * ((jsCollapseEven t).dfsEquiv.symm u).val]? := by
  let L : WellLabelledPlaneTree :=
    ⟨jsCollapseEven t, fun _ => 0, rfl, fun _ _ => by decide,
      fun _ _ _ => by decide, fun _ _ => rfl⟩
  let a := L.tree.dfsEquiv.symm (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩)
  let b := L.tree.dfsEquiv.symm u
  have hW : expandedWhiteCorner L a = expandedWhiteCorner L b := by
    apply (expandedLeafEquiv L.tree).injective
    change bdgjsWhiteContourLeaf L a = bdgjsWhiteContourLeaf L b
    rw [bdgjs_whiteContour_projection, bdgjs_whiteContour_projection]
    exact rightmostLeafProjection_last_child L u h
  have hAddr := congrArg (fun x : ExpandedWhiteVertex (jsExpandEven L.tree) => x.1.1) hW
  have he : (jsExpandEven L.tree).vertexContour[2 * a.val]? =
      (jsExpandEven L.tree).vertexContour[2 * b.val]? := by
    change (mobileContour (jsExpandEven L.tree))[2 * a.val]? =
      (mobileContour (jsExpandEven L.tree))[2 * b.val]?
    rw [List.getElem?_eq_getElem (mobileContour_white_bound L a),
      List.getElem?_eq_getElem (mobileContour_white_bound L b)]
    exact congrArg some hAddr
  have htree : jsExpandEven L.tree = t := jsExpandEven_jsCollapseEven t
  change t.vertexContour[2 * a.val]? = t.vertexContour[2 * b.val]?
  rw [← htree]
  exact he

end BGW.RandomMaps
