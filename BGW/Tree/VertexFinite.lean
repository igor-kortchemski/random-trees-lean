/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Geometry
import Mathlib.Data.Fintype.Card

/-!
# Finiteness of the vertex subtype of a plane tree

These finiteness facts for the vertex subtype of a plane tree were moved from
`BGW.ContinuumTrees.FiniteTree` so that discrete geometry can
use them without metric-measure theory; their full names are unchanged.
This module also provides the distinguished root and its nonemptiness instance, re-exported
by `BGW.ContinuumTrees.FiniteTree`. The `dfsEquiv` equivalence makes the root-first
enumeration explicit.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.ContinuumTrees.FiniteTree

/-- The distinguished root address. -/
def root (t : PlaneTree) : Vertex t := ⟨[], isVertex_nil t⟩

instance vertexNonempty (t : PlaneTree) : Nonempty (Vertex t) := ⟨root t⟩

/-- Enumerate the existing vertex subtype using the DFS address list. -/
noncomputable instance vertexFintype (t : PlaneTree) : Fintype (Vertex t) :=
  Fintype.ofFinset t.vertices.toFinset (fun u => by
    change u ∈ t.vertices.toFinset ↔ t.IsVertex u
    simpa only [List.mem_toFinset] using mem_vertices_iff t u)

/-- Cardinality counts all vertex occurrences, including the root. -/
@[simp] theorem card_vertex (t : PlaneTree) : Fintype.card (Vertex t) = t.size := by
  let e : Vertex t ≃ t.vertices.toFinset :=
    { toFun := fun u => ⟨u.val, by
        simpa only [List.mem_toFinset] using (mem_vertices_iff t u.val).mpr u.property⟩
      invFun := fun u => ⟨u.val, (mem_vertices_iff t u.val).mp (by
        simpa only [List.mem_toFinset] using u.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Fintype.card (Vertex t) = Fintype.card t.vertices.toFinset := Fintype.card_congr e
    _ = t.vertices.toFinset.card := Fintype.card_coe _
    _ = t.vertices.length := List.toFinset_card_of_nodup (nodup_vertices t)
    _ = t.size := length_vertices t

end BGW.ContinuumTrees.FiniteTree

namespace BGW.PlaneTree

/-- The depth-first enumeration of the vertices of a plane tree: index `i` goes to
`t.vertices[i]`, so the root has index `0`. -/
noncomputable def dfsEquiv (t : PlaneTree) : Fin t.size ≃ t.Vertex :=
  Equiv.ofBijective
    (fun i => ⟨t.vertices[i.1]'(by simpa only [length_vertices] using i.2),
      (mem_vertices_iff t _).1 (List.getElem_mem _)⟩)
    ⟨fun i j h => Fin.ext ((nodup_vertices t).getElem_inj_iff.1 (congrArg Subtype.val h)),
      fun u => by
        obtain ⟨i, hi, hu⟩ := List.getElem_of_mem ((mem_vertices_iff t u.1).2 u.2)
        exact ⟨⟨i, by simpa only [length_vertices] using hi⟩, Subtype.ext hu⟩⟩

/-- The `i`-th vertex in depth-first order. -/
theorem dfsEquiv_apply_val (t : PlaneTree) (i : Fin t.size) :
    (t.dfsEquiv i).1 = t.vertices[i.1]'(by simpa only [length_vertices] using i.2) :=
  rfl

/-- The enumeration in the lookup form used by `BGW.Tree.Height`. -/
theorem getElem?_vertices_dfsEquiv (t : PlaneTree) (i : Fin t.size) :
    t.vertices[i.1]? = some (t.dfsEquiv i).1 := by
  rw [List.getElem?_eq_getElem, dfsEquiv_apply_val]

/-- The root comes first. -/
theorem dfsEquiv_zero_val (t : PlaneTree) : (t.dfsEquiv ⟨0, t.size_pos⟩).1 = [] := by
  rw [dfsEquiv_apply_val]
  cases t with
  | node ts => simp

end BGW.PlaneTree
