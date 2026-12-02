/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.Decoration
public import BGW.ContinuumTrees.FiniteTree
public import BGW.Tree.Height
import BGW.Tree.AttachedForestHeight
import BGW.ContinuumTrees.FiniteTreeGraftDecorationAux

/-!
# Decorations from grafting finite plane trees

Cutting a plane tree at a leaf and grafting another tree there gives an explicit decoration of
the cut tree. Retained vertices keep their addresses, inserted vertices attach to the graft leaf,
and uniform vertex mass transports according to the resulting fibers.
-/

@[expose] public section

open MeasureTheory Metric Set

namespace BGW.PlaneTree

open BGW.MetricMeasure

/-- The graft address, viewed as a vertex of the cut tree. -/
def graftAttachment (t : PlaneTree) {u : List ℕ} (hu : t.IsLeaf u) : Vertex (t.cut u) :=
  ⟨u, ⟨leaf, isLeaf_cut ⟨leaf, hu⟩⟩⟩

/-- Every vertex retained by cutting a leaf remains a vertex after grafting at that leaf.
The leaf hypothesis is carried for uniformity and is not needed. -/
theorem isVertex_graft_of_isVertex_cut {t s : PlaneTree} {u v : List ℕ}
    (_hu : t.IsLeaf u) (hv : (t.cut u).IsVertex v) : (t.graft u s).IsVertex v := by
  exact isVertex_graft_of_isVertex_cut_aux hv

/-- Embed a retained base vertex in the grafted tree by keeping its address unchanged. -/
def graftBase (t s : PlaneTree) {u : List ℕ} (hu : t.IsLeaf u) :
    Vertex (t.cut u) → Vertex (t.graft u s) :=
  fun v => ⟨v.val, isVertex_graft_of_isVertex_cut hu v.property⟩

/-- The foot address is the graft address for every vertex in the inserted subtree, and is the
vertex's own address otherwise. -/
noncomputable def graftFootAddress (u v : List ℕ) : List ℕ :=
  if u <+: v then u else v

/-- The proposed foot address of a grafted vertex is a vertex of the cut tree. -/
theorem isVertex_cut_graftFootAddress {t s : PlaneTree} {u : List ℕ}
    (hu : t.IsLeaf u) {v : List ℕ} (hv : (t.graft u s).IsVertex v) :
    (t.cut u).IsVertex (graftFootAddress u v) := by
  classical
  unfold graftFootAddress
  split_ifs with huv
  · exact (isLeaf_cut hu.isVertex).isVertex
  · exact isVertex_cut_of_isVertex_graft_not_prefix hv huv

/-- Attach every grafted vertex to the cut tree: inserted-subtree vertices map to the graft leaf and
all other vertices retain their addresses. -/
noncomputable def graftFoot (t s : PlaneTree) {u : List ℕ} (hu : t.IsLeaf u) :
    Vertex (t.graft u s) → Vertex (t.cut u) :=
  fun v => ⟨graftFootAddress u v.val, isVertex_cut_graftFootAddress hu v.property⟩

/-- Cutting at a leaf and grafting `s` there yields a decoration of the cut tree by the grafted
carrier. The base map and foot are the explicit address maps above. -/
noncomputable def graftDecoration (t s : PlaneTree) {u : List ℕ}
    (hu : t.IsLeaf u) : BaseDecoration (Vertex (t.cut u)) (Vertex (t.graft u s)) where
  base := graftBase t s hu
  base_isometry := by
    intro x y
    rfl
  foot := graftFoot t s hu
  foot_base := by
    classical
    intro v
    apply Subtype.ext
    by_cases huv : u <+: v.val
    · have hv : v.val = u := eq_of_isLeaf_of_prefix (isLeaf_cut hu.isVertex) v.property huv
      simp [graftFoot, graftBase, graftFootAddress, ← hv]
    · simp [graftFoot, graftBase, graftFootAddress, huv]

/-- The base embedding of a retained vertex has the same address. -/
@[simp] theorem graftDecoration_base_val (t s : PlaneTree) {u : List ℕ}
    (hu : t.IsLeaf u) (v : Vertex (t.cut u)) :
    ((graftDecoration t s hu).base v).val = v.val := by
  rfl

/-- A vertex below the graft address has foot equal to the graft attachment. -/
theorem graftDecoration_foot_of_prefix (t s : PlaneTree) {u : List ℕ}
    (hu : t.IsLeaf u) (v : Vertex (t.graft u s)) (huv : u <+: v.val) :
    (graftDecoration t s hu).foot v = graftAttachment t hu := by
  apply Subtype.ext
  simp [graftDecoration, graftFoot, graftFootAddress, graftAttachment, huv]

/-- A vertex not below the graft address has its own address as foot. -/
theorem graftDecoration_foot_of_not_prefix (t s : PlaneTree) {u : List ℕ}
    (hu : t.IsLeaf u) (v : Vertex (t.graft u s)) (huv : ¬ u <+: v.val) :
    ((graftDecoration t s hu).foot v).val = v.val := by
  simp [graftDecoration, graftFoot, graftFootAddress, huv]

/-- Every inserted vertex is within `s.treeHeight` of its attachment; retained vertices have zero
attachment error. -/
theorem graftDecoration_withinHeight (t s : PlaneTree) {u : List ℕ}
    (hu : t.IsLeaf u) :
    (graftDecoration t s hu).WithinHeight (s.treeHeight : ℝ) := by
  classical
  intro v
  by_cases huv : u <+: v.val
  · obtain ⟨w, hwv⟩ := huv
    have hvval : v.val = u ++ w := hwv.symm
    have hinsert : (t.graft u s).IsVertex (u ++ w) := by
      simpa only [← hvval] using v.property
    have hw : s.IsVertex w := isVertex_of_isVertex_graft_append hu.isVertex hinsert
    rw [graftDecoration_foot_of_prefix t s hu v ⟨w, hwv⟩]
    change (graphDist v.val u : ℝ) ≤ (s.treeHeight : ℝ)
    rw [hvval, graphDist_append_prefix]
    exact_mod_cast vertex_length_le_treeHeight hw
  · have hbase : (graftDecoration t s hu).base ((graftDecoration t s hu).foot v) = v := by
      apply Subtype.ext
      rw [graftDecoration_base_val, graftDecoration_foot_of_not_prefix t s hu v huv]
    rw [hbase, dist_self]
    positivity

/-- The graft attachment foot map is measurable for the existing Borel structures on finite vertex
spaces. -/
theorem measurable_graftDecoration_foot (t s : PlaneTree) {u : List ℕ}
    (hu : t.IsLeaf u) : Measurable (graftDecoration t s hu).foot := by
  exact Measurable.of_discrete

open scoped Classical in
/-- Pushing uniform vertex mass through the graft foot gives `s.size` units at the attachment and
one unit at every other retained vertex, divided by `t.size + s.size - 1`. Writing
`n = ((t.size + s.size - 1 : ℕ) : ℝ)`, the `n = 0` junk value of division is excluded: `t` has a
leaf and both trees have size at least one, so the natural subtraction is not truncated and `n ≠ 0`.
The mass is a probability measure, so its pushforward is finite and `.real` is `toReal` of a finite
value; in particular, the `∞ ↦ 0` junk case of `toReal` cannot occur. Zero-mass decorations are not
excluded by this or any other interface. -/
theorem mass_graft_push_singleton (t s : PlaneTree) {u : List ℕ}
    (hu : t.IsLeaf u) (x : Vertex (t.cut u)) :
    (((BGW.ContinuumTrees.FiniteTree.mass (t.graft u s) : Measure _).map
      (graftDecoration t s hu).foot).real {x}) =
      if x = graftAttachment t hu then
        (s.size : ℝ) / ((t.size + s.size - 1 : ℕ) : ℝ)
      else
        1 / ((t.size + s.size - 1 : ℕ) : ℝ) := by
  classical
  let D := graftDecoration t s hu
  have hfoot_iff (v : Vertex (t.graft u s)) :
      D.foot v = graftAttachment t hu ↔ u <+: v.val := by
    constructor
    · intro hv
      by_cases huv : u <+: v.val
      · exact huv
      · have hval := congrArg Subtype.val hv
        rw [graftDecoration_foot_of_not_prefix t s hu v huv] at hval
        change v.val = u at hval
        apply (huv ?_).elim
        rw [hval]
    · exact graftDecoration_foot_of_prefix t s hu v
  have hcard : (Finset.univ.filter fun v : Vertex (t.graft u s) => D.foot v = x).card =
      if x = graftAttachment t hu then s.size else 1 := by
    rw [← Fintype.card_subtype]
    split_ifs with hx
    · subst x
      let f : Vertex s → {v : Vertex (t.graft u s) // D.foot v = graftAttachment t hu} :=
        fun w => ⟨⟨u ++ w.val, isVertex_graft_append hu.isVertex w.property⟩,
          graftDecoration_foot_of_prefix t s hu _ (List.prefix_append u w.val)⟩
      have hf : Function.Bijective f := by
        constructor
        · intro w w' hww'
          apply Subtype.ext
          have hval := congrArg (fun z => z.val.val) hww'
          exact List.append_cancel_left hval
        · rintro ⟨v, hv⟩
          obtain ⟨w, hwv⟩ := (hfoot_iff v).mp hv
          have hinsert : (t.graft u s).IsVertex (u ++ w) := by
            simpa only [hwv] using v.property
          have hw : s.IsVertex w := isVertex_of_isVertex_graft_append hu.isVertex hinsert
          refine ⟨⟨w, hw⟩, ?_⟩
          apply Subtype.ext
          apply Subtype.ext
          exact hwv
      calc
        Fintype.card {v : Vertex (t.graft u s) // D.foot v = graftAttachment t hu} =
            Fintype.card (Vertex s) := (Fintype.card_congr (Equiv.ofBijective f hf)).symm
        _ = s.size := BGW.ContinuumTrees.FiniteTree.card_vertex s
    · have hfiber (v : Vertex (t.graft u s)) : D.foot v = x ↔ v = D.base x := by
        constructor
        · intro hv
          by_cases huv : u <+: v.val
          · rw [graftDecoration_foot_of_prefix t s hu v huv] at hv
            exact (hx hv.symm).elim
          · apply Subtype.ext
            have hval := congrArg Subtype.val hv
            rw [graftDecoration_foot_of_not_prefix t s hu v huv] at hval
            exact hval
        · rintro rfl
          exact D.foot_base x
      simpa only [hfiber] using Fintype.card_subtype_eq (D.base x)
  rw [MeasureTheory.map_measureReal_apply (measurable_graftDecoration_foot t s hu)
    (measurableSet_singleton x)]
  change ((BGW.ContinuumTrees.FiniteTree.mass (t.graft u s) : Measure _)
    (D.foot ⁻¹' {x})).toReal = _
  rw [BGW.ContinuumTrees.FiniteTree.coe_mass, Measure.uniformOfFinset_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.card_univ,
    BGW.ContinuumTrees.FiniteTree.card_vertex, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hsize : (t.graft u s).size = t.size + s.size - 1 := by
    have h := size_graft_of_isLeaf hu s
    omega
  rw [hcard, hsize]
  split_ifs <;> simp

end BGW.PlaneTree
