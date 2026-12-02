/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferReducedAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootAux

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Rerooted white residual paths

Bypassing odd-depth vertices preserves the parity-coded grandchild word exactly. Consequently
first-white-corner rerooting identifies the white residual path with the reduced Łukasiewicz path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- DFS addresses of white vertices in a black-rooted plane tree. -/
def oddDepthAddresses (t : BGW.PlaneTree) : List (List ℕ) :=
  t.vertices.filter fun u => u.length % 2 = 1

/-- White-coordinate increments before rerooting a black-rooted tree. -/
def blackRootWhiteResidualIncrements (t : BGW.PlaneTree) : List ℤ :=
  (oddDepthAddresses t).map fun u => (grandchildDegreeAt t u : ℤ) - 1

/-- White-coordinate increments on a white-rooted plane tree, using even-depth addresses and the
same grandchild coding as the black coordinate after colour exchange. -/
def whiteRootResidualIncrements (t : BGW.PlaneTree) : List ℤ :=
  blackIncrements t

/-- The actual white coding path on a white-rooted tree. -/
noncomputable def whiteResidualPath (t : BGW.PlaneTree) (B : ℝ) : BGW.Skorokhod.D 1 ℝ :=
  BGW.Skorokhod.stepPath (whiteRootResidualIncrements t) B

private theorem blackIncrements_even_blocks (ts : List BGW.PlaneTree)
    (G : List ℕ → ℤ) (F : ℕ → List ℕ → ℤ) (r : ℕ) (hr : r < 2) (f : ℕ → ℕ)
    (hGF : ∀ i u, G (f i :: u) = F i u) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).map G =
      (ts.mapIdx fun i s => (s.vertices.filter fun u =>
        u.length % 2 = (r + 1) % 2).map (F i)).flatten := by
  induction ts generalizing r F f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append, List.map_append]
      rw [ih (fun i => F (i + 1)) r hr (fun i => f (i + 1))
        (fun i u => hGF (i + 1) u)]
      congr 1
      have hp : (s.vertices.filter fun u => (f 0 :: u).length % 2 = r) =
          s.vertices.filter fun u => u.length % 2 = (r + 1) % 2 := by
        apply List.filter_congr
        intro u hu
        simp only [List.length_cons, decide_eq_decide]
        omega
      simp only [List.filter_map, Function.comp_def, hp, List.map_map]
      apply List.map_congr_left
      intro u hu
      exact hGF 0 u

private theorem mapIdx_even_blocks_apply (ts : List BGW.PlaneTree) (r : ℕ) :
    (ts.mapIdx fun i s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
      (fun u => (grandchildDegreeAt (ts.getD i .leaf) u : ℤ) - 1)).flatten =
      (ts.map fun s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
        (fun u => (grandchildDegreeAt s u : ℤ) - 1)).flatten := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons]
      congr 1

private theorem blackRootWhiteResidualIncrements_node (ts : List BGW.PlaneTree) :
    blackRootWhiteResidualIncrements (.node ts) = (ts.map blackIncrements).flatten := by
  simp only [blackRootWhiteResidualIncrements, oddDepthAddresses,
    BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil, Nat.zero_mod,
    decide_eq_true_eq]
  rw [ite_eq_right (by decide)]
  have hb := blackIncrements_even_blocks ts
    (fun u => (grandchildDegreeAt (.node ts) u : ℤ) - 1)
    (fun i u => (grandchildDegreeAt (ts.getD i .leaf) u : ℤ) - 1)
    1 (by decide) id (by
      intro i u
      simp only [grandchildDegreeAt, BGW.PlaneTree.fringe?_node_cons,
        List.getD_eq_getElem?_getD]
      cases h : ts[i]? with
      | some s => simp [h]
      | none => cases u <;> simp [BGW.PlaneTree.leaf, h])
  simp only [id_eq] at hb
  rw [mapIdx_even_blocks_apply ts 1] at hb
  rw [hb]
  norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  rfl

private theorem blackIncrements_reduceEvenDepth_aux (t : BGW.PlaneTree) :
    blackIncrements t = (reduceEvenDepth t).increments ∧
      (t.children.map blackIncrements).flatten =
        (t.children.map (fun s => (reduceEvenDepth s).increments)).flatten := by
  induction t with
  | node ts ih =>
      have hc : (ts.map blackIncrements).flatten =
          (ts.map (fun s => (reduceEvenDepth s).increments)).flatten := by
        apply congrArg List.flatten
        apply List.map_congr_left
        intro s hs
        exact (ih s hs).1
      refine ⟨?_, by simpa using hc⟩
      simp only [blackIncrements, evenDepthAddresses, BGW.PlaneTree.vertices_node,
        List.filter_cons, List.length_nil, Nat.zero_mod, decide_true, ite_true,
        List.map_cons]
      have hb := blackIncrements_even_blocks ts
        (fun u => (grandchildDegreeAt (.node ts) u : ℤ) - 1)
        (fun i u => (grandchildDegreeAt (ts.getD i .leaf) u : ℤ) - 1)
        0 (by decide) id (by
          intro i u
          simp only [grandchildDegreeAt, BGW.PlaneTree.fringe?_node_cons,
            List.getD_eq_getElem?_getD]
          cases h : ts[i]? with
          | some s => simp [h]
          | none => cases u <;> simp [BGW.PlaneTree.leaf, h])
      simp only [id_eq, Nat.zero_add, Nat.one_mod] at hb
      rw [mapIdx_even_blocks_apply ts 0] at hb
      rw [hb]
      rw [← BGW.PlaneTree.node_children (reduceEvenDepth (.node ts)),
        BGW.PlaneTree.increments_node, reduceEvenDepth_children]
      simp only [List.length_flatten, List.map_map, Function.comp_def, List.length_map,
        grandchildDegreeAt, BGW.PlaneTree.fringe?_nil, List.map_flatten,
        List.flatten_flatten]
      congr 1
      · simp only [BGW.PlaneTree.children_node]
      · have hw : (ts.map fun s => (s.vertices.filter fun u => u.length % 2 = 1).map
            (fun u => (grandchildDegreeAt s u : ℤ) - 1)) =
            ts.map fun s => (s.children.map blackIncrements).flatten := by
          apply List.map_congr_left
          intro s hs
          change blackRootWhiteResidualIncrements s = (s.children.map blackIncrements).flatten
          have hs' := blackRootWhiteResidualIncrements_node s.children
          rw [BGW.PlaneTree.node_children] at hs'
          exact hs'
        simp only [Nat.zero_add, Nat.one_mod]
        change (ts.map fun s => (s.vertices.filter fun u => u.length % 2 = 1).map
          (fun u => (grandchildDegreeAt s u : ℤ) - 1)).flatten = _
        rw [hw]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro s hs
        exact (ih s hs).2

/-- The parity residual word is exactly the reduced tree's Łukasiewicz word. -/
private theorem blackIncrements_reduceEvenDepth (t : BGW.PlaneTree) :
    blackIncrements t = (reduceEvenDepth t).increments :=
  (blackIncrements_reduceEvenDepth_aux t).1

/-- After rerooting, the white-coordinate coding is precisely the reduced white Łukasiewicz
path. -/
theorem whiteResidualPath_reroot {N A : ℕ} (t : CountCell .even N A) (B : ℝ) :
    whiteResidualPath (rerootFirstWhiteCorner t.1.tree) B =
      BGW.Skorokhod.stepPath (reducedWhiteSubtree t.1.tree).increments B := by
  unfold whiteResidualPath whiteRootResidualIncrements reducedWhiteSubtree
  rw [blackIncrements_reduceEvenDepth]

end BGW.Multitype.TwoType
