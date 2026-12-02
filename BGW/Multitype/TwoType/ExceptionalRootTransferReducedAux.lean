/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux

/-!
# Reduced white subtrees and maximal Łukasiewicz values

Reduction bypasses odd-depth vertices. Its root degree already controls the number of exceptional
root children, and the first Łukasiewicz increment controls the reduced root degree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Largest strict-prefix value of a tree's Łukasiewicz path, as a natural number. The strict
prefixes are nonnegative, so conversion from `ℤ` loses no information. -/
noncomputable def lukasiewiczMaximum (t : BGW.PlaneTree) : ℕ :=
  (((Finset.range t.size).image t.lukasiewicz).max'
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr t.size_pos⟩ t.lukasiewicz)).toNat

private theorem rootDegree_le_lukasiewiczMaximum_add_one (t : BGW.PlaneTree) :
    t.rootDegree ≤ lukasiewiczMaximum t + 1 := by
  cases t with
  | node ts =>
      cases ts with
      | nil => simp [lukasiewiczMaximum]
      | cons s ts =>
          let S := (Finset.range (BGW.PlaneTree.node (s :: ts)).size).image
            (BGW.PlaneTree.node (s :: ts)).lukasiewicz
          have hne : S.Nonempty := Finset.Nonempty.image
            ⟨0, Finset.mem_range.mpr (BGW.PlaneTree.node (s :: ts)).size_pos⟩ _
          have hone : 1 < (BGW.PlaneTree.node (s :: ts)).size := by
            simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons]
            have hs := s.size_pos
            omega
          have hmem : (BGW.PlaneTree.node (s :: ts)).lukasiewicz 1 ∈ S :=
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr hone)
          have hle := S.le_max' _ hmem
          have hval : (BGW.PlaneTree.node (s :: ts)).lukasiewicz 1 =
              ((s :: ts).length : ℤ) - 1 := by
            simp [BGW.PlaneTree.lukasiewicz]
          have hle' : ((s :: ts).length : ℤ) - 1 ≤ S.max' hne := by
            simpa only [hval] using hle
          rw [BGW.PlaneTree.rootDegree_node]
          unfold lukasiewiczMaximum
          change (s :: ts).length ≤ (S.max' hne).toNat + 1
          omega

/-- The reduced white root sees at least the other white children of the original black root.
Consequently the original root degree is bounded by the reduced walk maximum plus two. -/
theorem blackRootDegree_le_reducedMaximum_add_two (t : BGW.PlaneTree) :
    t.rootDegree ≤ lukasiewiczMaximum (reducedWhiteSubtree t) + 2 := by
  cases t with
  | node ts =>
      cases ts with
      | nil => simp [lukasiewiczMaximum, reducedWhiteSubtree, rerootFirstWhiteCorner]
      | cons first rest =>
          have hdegree : (reducedWhiteSubtree (.node (first :: rest))).rootDegree =
              (first.children.map fun s => s.children.length).sum + rest.length := by
            simp only [reducedWhiteSubtree, rerootFirstWhiteCorner, reduceEvenDepth_children,
              BGW.PlaneTree.rootDegree, BGW.PlaneTree.children_node, List.map_append,
              List.flatten_append, List.length_append, List.length_flatten, List.map_map,
              Function.comp_def, List.map_singleton, List.flatten_singleton, List.length_map]
          have hroot : (BGW.PlaneTree.node (first :: rest)).rootDegree ≤
              (reducedWhiteSubtree (.node (first :: rest))).rootDegree + 1 := by
            simp only [BGW.PlaneTree.rootDegree_node, List.length_cons, hdegree]
            omega
          exact hroot.trans (Nat.add_le_add_right
            (rootDegree_le_lukasiewiczMaximum_add_one _) 1)

end BGW.Multitype.TwoType
