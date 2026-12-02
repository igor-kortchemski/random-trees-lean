/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux7
public import BGW.Tree.DFS
public import BGW.Tree.VertexFinite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting vertices of ordered duals

The degree enumeration of a labelled plane tree is independent of the enumeration of the
labels. For a dissection its labelling splits the degrees into faces and retained sides.
-/

@[expose] public section

namespace BGW.PlaneTree.Internal

/-- The multiset of outdegrees can be enumerated using any bijective vertex labelling. -/
theorem degrees_eq_map_labels (t : PlaneTree) {α : Type*} [Fintype α]
    (label : t.Vertex ≃ α) (f : α → ℕ)
    (hf : ∀ u : t.Vertex, (t.fringe? u.1).map rootDegree = some (f (label u))) :
    (t.degrees : Multiset ℕ) = (Finset.univ : Finset α).1.map f := by
  classical
  let l : List t.Vertex := t.vertices.attach.map (fun u =>
    ⟨u.1, (mem_vertices_iff t u.1).mp u.2⟩)
  have hnodup : l.Nodup := by
    apply (nodup_vertices t).attach.map
    exact fun _ _ h => Subtype.ext (congrArg (fun u : t.Vertex => u.1) h)
  have huniv : l.toFinset = Finset.univ := by
    ext u
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨⟨u.1, (mem_vertices_iff t u.1).mpr u.2⟩,
      List.mem_attach _ _, rfl⟩
  have hl : (l : Multiset t.Vertex) = (Finset.univ : Finset t.Vertex).1 := by
    rw [← huniv, List.toFinset_val]
    rw [List.dedup_eq_self.mpr hnodup]
  have hdeg : l.map (fun u => some (f (label u))) = t.degrees.map some := by
    simp_rw [← hf]
    rw [← map_fringe?_vertices_rootDegree]
    calc
      _ = t.vertices.attach.map (fun u => (t.fringe? u.1).map rootDegree) :=
        List.map_map (g := fun u : t.Vertex => (t.fringe? u.1).map rootDegree)
          (f := fun u : {a // a ∈ t.vertices} => ⟨u.1, (mem_vertices_iff t u.1).mp u.2⟩)
          (l := t.vertices.attach)
      _ = _ := List.attach_map_val (l := t.vertices) (f := fun a => (t.fringe? a).map rootDegree)
  apply Multiset.map_injective (Option.some_injective ℕ)
  rw [← Multiset.map_univ_val_equiv label]
  simp only [← hl, Multiset.map_coe, List.map_map, Function.comp_def, hdeg]

end BGW.PlaneTree.Internal

namespace BGW.Combinatorics.Dissection.Internal

variable {n : ℕ} {D : PolygonDissection n}

/-- Enumeration by a disjoint sum of face labels and exterior-side labels. -/
theorem multiset_of_face_side_degrees :
    (Finset.univ : Finset ((faces D) ⊕ {i : Fin (n+1) // i ≠ 0})).1.map
      (Sum.elim (fun F => faceDegree F.1 - 1) (fun _ => 0)) =
      (faces D).1.map (fun F => faceDegree F - 1) + Multiset.replicate n 0 := by
  classical
  have hcard : Fintype.card {i : Fin (n+1) // i ≠ 0} = n := by
    rw [Fintype.card_subtype_compl (fun i : Fin (n+1) => i = 0)]
    simp
  have hfaces : (Finset.univ : Finset (faces D)) = (faces D).attach := by
    ext F
    simp
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Multiset.map_const',
    ← Finset.card_def, Finset.card_univ, hcard]
  have hval := congrArg Finset.val (Finset.attach_map_val (s := faces D))
  rw [Finset.map_val] at hval
  rw [hfaces, ← hval, Multiset.map_map]
  rfl

/-- Each geometric face has at least three darts. -/
theorem three_le_faceDegree (hn : 2 ≤ n) {F : Finset (Dart n)} (hF : F ∈ faces D) :
    3 ≤ faceDegree F := by
  obtain ⟨P, hP⟩ := (spanFaceEquiv hn D).surjective ⟨F,hF⟩
  have he : faceOf D (back P.1) = F := congrArg Subtype.val hP
  rw [← he, faceDegree_back hn D P.1 P.2]
  exact Nat.succ_le_succ (two_le_kids_length P.1 P.2)

/-- The face contribution to the degree multiset has neither zero nor one. -/
theorem count_small_face_outdegrees (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ 1) :
    ((faces D).1.map (fun F => faceDegree F - 1)).count k = 0 := by
  apply Multiset.count_eq_zero_of_notMem
  intro h
  obtain ⟨F, hF, he⟩ := Multiset.mem_map.mp h
  have hdeg := three_le_faceDegree (D := D) hn (Finset.mem_def.mpr hF)
  omega

/-- Subtracting the contribution of the parent edge from each face gives the face defect. -/
theorem sum_face_defect_of_degrees (hn : 2 ≤ n) (t : BGW.PlaneTree)
    (h : (t.degrees : Multiset ℕ) =
      (faces D).1.map (fun F => faceDegree F - 1) + Multiset.replicate n 0) :
    ∑ F ∈ faces D, (faceDegree F - 2) = n - 1 := by
  have hsum := congrArg Multiset.sum h
  have hlen := congrArg Multiset.card h
  have ht := t.sum_degrees_add_one
  simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero,
    ← Finset.sum_eq_multiset_sum] at hsum
  simp only [Multiset.coe_card, Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
    ← Finset.card_def, BGW.PlaneTree.length_degrees] at hlen
  have hsplit : (∑ F ∈ faces D, (faceDegree F - 1)) =
      (∑ F ∈ faces D, (faceDegree F - 2)) + (faces D).card := by
    have hcard : ∑ _F ∈ faces D, (1 : ℕ) = (faces D).card := by simp
    rw [← hcard, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro F hF
    have hdeg := three_le_faceDegree hn hF
    omega
  rw [hsplit] at hsum
  omega

end BGW.Combinatorics.Dissection.Internal
