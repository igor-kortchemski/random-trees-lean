/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxInverseTree
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# White vertices of the inverse tree

Counting the white endpoints in the incidence traversal counts the even-depth
vertices of the expanded tree. JS collapse sends them to the leaves.
-/

noncomputable section
namespace BGW.RandomMaps

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsCollapseEven)

private def addressParity (white : Bool) (a : List ℕ) : Bool :=
  a.length % 2 == (if white then 0 else 1)

private theorem addressParity_cons (white : Bool) (i : ℕ) (a : List ℕ) :
    addressParity white (i :: a) = addressParity (!white) a := by
  cases white <;> apply Bool.eq_iff_iff.mpr <;> simp [addressParity] <;> omega

private theorem inverseTraversal_count_white {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseTraversalVertices R k root white d).countP Sum.isLeft =
      (rawMobileDataAux R k root white d).tree.vertices.countP (addressParity white) := by
  induction k generalizing root white d with
  | zero => cases white <;> simp [inverseTraversalVertices, rawMobileDataAux,
      inverseEnd, leaf, addressParity]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let t (c : Fin (2 * m)) := (rawMobileDataAux R k false (!white) c).tree
    have hnode : (rawMobileDataAux R (k + 1) root white d).tree = node (cs.map t) := by
      simp only [rawMobileDataAux, List.map_map, Function.comp_def, cs, t]
    have hcount : Sum.isLeft (inverseEnd R white d) = addressParity white [] := by
      cases white <;> rfl
    rw [inverseTraversalVertices, hnode, vertices_node, List.countP_cons, List.countP_cons,
      hcount, List.countP_flatMap, List.countP_flatten]
    congr 1
    apply congrArg List.sum
    apply List.ext_getElem (by simp [cs])
    intro i hi hi'
    have hcs : i < cs.length := by simpa [cs] using hi
    simp only [List.getElem_map, List.getElem_mapIdx, List.countP_map, Function.comp_def]
    rw [ih false (!white) (cs[i]'hcs)]
    apply List.countP_congr
    intro a _
    rw [addressParity_cons]

private theorem card_expandedWhiteVertex (t : PlaneTree) :
    Nat.card (ExpandedWhiteVertex t) = t.vertices.countP (addressParity true) := by
  classical
  let F := t.vertices.toFinset.filter (fun a => Even a.length)
  let E : ExpandedWhiteVertex t ≃ {u // u ∈ F} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (t.vertices.toFinset.filter (fun a => Even a.length)).card = _
  rw [(nodup_vertices t).card_eq_countP]
  apply List.countP_congr
  intro a _
  simp [addressParity, Nat.even_iff]

private theorem rawExpandedMobile_card_white {m : ℕ} (R : RawOrientedPointedMap m) :
    Nat.card (ExpandedWhiteVertex (rawExpandedMobile R)) = Nat.card (NonpointVertex R) := by
  classical
  let d := rawRootSource R
  let L := inverseTraversalVertices R m true true d
  let : Fintype (InverseVertex R) := Fintype.ofFinite _
  let F := Finset.univ.filter (fun v : InverseVertex R => v.isLeft)
  let E : NonpointVertex R ≃ {v // v ∈ F} :=
    { toFun := fun v => ⟨Sum.inl v, by simp [F]⟩
      invFun := fun v => v.1.getLeft ((Finset.mem_filter.mp v.2).2)
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (Sum.inl_getLeft v.1 _) }
  have h := inverseTraversal_spec R m true true d (rawRootSource_isDescent R)
  have hall (v : InverseVertex R) : v ∈ L := by
    apply (h.2 v).mpr
    obtain ⟨p, hp, _⟩ := (inverseIncidenceGraph_isTree R).existsUnique_path (inverseEnd R true d) v
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card, card_inverseVertex R] at hlen
    exact ⟨p, by omega, hp, Or.inl rfl⟩
  have hL : L.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => by simpa using hall v)
  have hcard : Nat.card (NonpointVertex R) = F.card := by
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hfin := h.1.card_eq_countP (P := fun v : InverseVertex R => v.isLeft)
  change (L.toFinset.filter _).card = _ at hfin
  rw [hL] at hfin
  rw [card_expandedWhiteVertex]
  change (rawMobileDataAux R m true true d).tree.vertices.countP (addressParity true) = _
  rw [← inverseTraversal_count_white R m true true d, hcard, hfin]
  apply List.countP_congr
  intro a _
  cases a <;> rfl

private theorem rawInverseTree_degreeCount_zero {m : ℕ} (R : RawOrientedPointedMap m) :
    (jsCollapseEven (rawExpandedMobile R)).degreeCount 0 + 1 = rawVertexCount R.rotation := by
  classical
  rw [← natCard_leaves, ← Nat.card_congr (jsWhiteLeafEquiv (rawExpandedMobile R)),
    rawExpandedMobile_card_white, ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe R.point)

end BGW.RandomMaps
