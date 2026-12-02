/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.FiniteTreeGraftDecoration

/-!
# Narrow checks for graft decorations

These examples check explicit foot addresses, heights, transported masses, and GH/GHP bounds.
The GH/GHP upper bounds use the generic decorated-base comparison theorems.
-/

@[expose] public section

open MeasureTheory Metric Set

namespace BGWTest.DecorationNarrow

open BGW
open BGW.PlaneTree

open BGW.MetricMeasure

private theorem vertex_leaf_eq (x y : Vertex leaf) : x = y := by
  apply Subtype.ext
  have hx : x.val = [] := by
    have hxprop := x.property
    cases h : x.val with
    | nil => rfl
    | cons i v => simp [IsVertex, h] at hxprop
  have hy : y.val = [] := by
    have hyprop := y.property
    cases h : y.val with
    | nil => rfl
    | cons i v => simp [IsVertex, h] at hyprop
  exact hx.trans hy.symm

private theorem dist_div_two_le_ghDist_leaf (t : PlaneTree) (x y : Vertex t) :
    dist x y / 2 ≤ GromovHausdorff.ghDist (Vertex t) (Vertex leaf) := by
  by_contra! h
  let Φ := GromovHausdorff.optimalGHInjl (Vertex t) (Vertex leaf)
  let Ψ := GromovHausdorff.optimalGHInjr (Vertex t) (Vertex leaf)
  have hfin : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range (GromovHausdorff.isometry_optimalGHInjl
        (X := Vertex t) (Y := Vertex leaf)).continuous).isBounded
      (isCompact_range (GromovHausdorff.isometry_optimalGHInjr
        (X := Vertex t) (Y := Vertex leaf)).continuous).isBounded
  have hopt : hausdorffDist (range Φ) (range Ψ) =
      GromovHausdorff.ghDist (Vertex t) (Vertex leaf) := by
    simpa only [Φ, Ψ] using
      (GromovHausdorff.hausdorffDist_optimal (X := Vertex t) (Y := Vertex leaf))
  have hlt : hausdorffDist (range Φ) (range Ψ) < dist x y / 2 := hopt.trans_lt h
  obtain ⟨z, hz, hxz⟩ := exists_dist_lt_of_hausdorffDist_lt
    (show Φ x ∈ range Φ from mem_range_self x) hlt hfin
  obtain ⟨z', hz', hyz⟩ := exists_dist_lt_of_hausdorffDist_lt
    (show Φ y ∈ range Φ from mem_range_self y) hlt hfin
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hz'
  have hab : a = b := vertex_leaf_eq a b
  subst b
  have htri := dist_triangle (Φ x) (Ψ a) (Φ y)
  have hiso : dist (Φ x) (Φ y) = dist x y :=
    (GromovHausdorff.isometry_optimalGHInjl (X := Vertex t) (Y := Vertex leaf)).dist_eq x y
  rw [hiso, dist_comm (Ψ a) (Φ y)] at htri
  linarith

/-- The two-vertex, one-edge path. -/
private def pathTwo : PlaneTree := node [leaf]

/-- The two-vertex path as a height-one decoration of its original root by one inserted leaf. -/
private noncomputable def pathTwoDecoration : BaseDecoration (Vertex leaf) (Vertex pathTwo) :=
  graftDecoration leaf pathTwo (u := []) (by simp)

/-- The one-edge path decoration grafts at the leaf address `[]` of `leaf` and satisfies
`WithinHeight 1`: every vertex is within distance at most one of its attached base point. This is
an upper bound, not a claim that the height equals one. -/
private theorem pathTwoDecoration_withinHeight : pathTwoDecoration.WithinHeight 1 := by
  change (graftDecoration leaf pathTwo (u := []) (by simp)).WithinHeight 1
  have h := graftDecoration_withinHeight leaf pathTwo (u := []) (by simp)
  have hheight : pathTwo.treeHeight = 1 := by
    dsimp [pathTwo]
    decide
  rw [hheight] at h
  simpa only [Nat.cast_one] using h

/-- Test evaluation of the GH bound for the one-edge path against its singleton base:
`0 + 0 + 1 + 0 = 1`. This upper bound is not sharp: the true GH distance is `1 / 2`. Only the
star example below has a sharp decoration-height GH upper bound. -/
private theorem ghDist_pathTwo_leaf_le_one :
    GromovHausdorff.ghDist (Vertex pathTwo) (Vertex leaf) ≤ 1 := by
  have h := ghDist_le_of_base_approx pathTwoDecoration (BaseDecoration.id (Vertex leaf))
    pathTwoDecoration_withinHeight (BaseDecoration.id_withinHeight_zero _)
    (fun b => b) (δ := 0) (r := 0) (fun _ _ => by simp)
    (fun b' => ⟨b', by simp⟩)
  norm_num at h ⊢
  exact h

/-- The inserted child address of the one-edge path. -/
private def pathTwoInsertedLeaf : Vertex pathTwo := ⟨[0], by simp [pathTwo, IsVertex]⟩

/-- A root Dirac probability gives zero mass to the inserted decoration vertex; it remains in the
carrier and hence still contributes to GH/GHP Hausdorff comparison. -/
private theorem dirac_root_pathTwo_insertedLeaf :
    (Measure.dirac (BGW.ContinuumTrees.FiniteTree.root pathTwo) :
      Measure (Vertex pathTwo)) {pathTwoInsertedLeaf} = 0 := by
  have hne : BGW.ContinuumTrees.FiniteTree.root pathTwo ≠ pathTwoInsertedLeaf := by
    intro h
    have hval := congrArg Subtype.val h
    simp [BGW.ContinuumTrees.FiniteTree.root, pathTwoInsertedLeaf] at hval
  simp [hne]

/-- Test evaluation of the generic GHP bound for the zero-mass one-leaf decoration. With
`δ = r = p = hY = 0` and `hX = 1`, the bound is `2`, even though the inserted leaf has zero mass.
-/
private theorem ghpDistance_pathTwo_dirac_leaf_le_two :
    ghpDistance
      (Measure.dirac (BGW.ContinuumTrees.FiniteTree.root pathTwo) : Measure (Vertex pathTwo))
      (Measure.dirac (BGW.ContinuumTrees.FiniteTree.root leaf) : Measure (Vertex leaf)) ≤ 2 := by
  have hfootX : Measurable pathTwoDecoration.foot :=
    measurable_graftDecoration_foot leaf pathTwo (u := []) (by simp)
  have hfootY : Measurable (BaseDecoration.id (Vertex leaf)).foot := measurable_id
  have hroot : pathTwoDecoration.foot (BGW.ContinuumTrees.FiniteTree.root pathTwo) =
      BGW.ContinuumTrees.FiniteTree.root leaf := by
    apply Subtype.ext
    simp [pathTwoDecoration, BGW.ContinuumTrees.FiniteTree.root, graftDecoration,
      graftFoot, graftFootAddress]
  have hprob : levyProkhorovDist
      (((Measure.dirac (BGW.ContinuumTrees.FiniteTree.root pathTwo) :
        Measure (Vertex pathTwo)).map pathTwoDecoration.foot).map (fun b => b))
      ((Measure.dirac (BGW.ContinuumTrees.FiniteTree.root leaf) :
        Measure (Vertex leaf)).map (BaseDecoration.id (Vertex leaf)).foot) ≤ 0 := by
    simp only [Measure.map_dirac, BaseDecoration.id, id_eq, hroot,
      levyProkhorovDist_self, le_refl]
  have h := ghpDistance_le_of_base_approx (B := Vertex leaf) (B' := Vertex leaf)
    (X := Vertex pathTwo) (Y := Vertex leaf) pathTwoDecoration (BaseDecoration.id (Vertex leaf))
    pathTwoDecoration_withinHeight (BaseDecoration.id_withinHeight_zero _)
    hfootX hfootY _ _ (fun b => b) measurable_id
    (δ := 0) (r := 0) (p := 0) (by norm_num) (fun _ _ => by simp)
    (fun b' => ⟨b', by simp⟩) hprob
  norm_num at h ⊢
  exact h

/-- Zero-mass points cannot be dropped from the carrier: the root-Dirac GHP distance is at least
`1 / 2`, using `ghDist_le_ghpDistance` and the exact GH value `1 / 2` for `pathTwo` and `leaf`.
-/
private theorem one_half_le_ghpDistance_pathTwo_dirac_leaf :
    1 / 2 ≤ ghpDistance
      (Measure.dirac (BGW.ContinuumTrees.FiniteTree.root pathTwo) : Measure (Vertex pathTwo))
      (Measure.dirac (BGW.ContinuumTrees.FiniteTree.root leaf) : Measure (Vertex leaf)) := by
  have h := dist_div_two_le_ghDist_leaf pathTwo
    (BGW.ContinuumTrees.FiniteTree.root pathTwo) pathTwoInsertedLeaf
  have hdist : dist (BGW.ContinuumTrees.FiniteTree.root pathTwo) pathTwoInsertedLeaf = 1 := by
    rw [dist_vertex_eq_graphDist]
    norm_num [BGW.ContinuumTrees.FiniteTree.root, pathTwoInsertedLeaf, graphDist]
  rw [hdist] at h
  exact h.trans (ghDist_le_ghpDistance _ _)

/-- Test evaluation of mass transport on the one-edge path: both vertices attach to the sole
base vertex, so its pushed uniform mass is `2 / (1 + 2 - 1) = 1`. The attachment
`graftAttachment leaf (u := [])` is the root (address `[]`) of the cut tree `leaf.cut []`, the sole
base vertex. The value also uses that the mass of `pathTwo` is a probability measure and `.real` is
`toReal` of a finite value. -/
private theorem mass_pathTwo_push_attachment :
    (((BGW.ContinuumTrees.FiniteTree.mass pathTwo : Measure (Vertex pathTwo)).map
      pathTwoDecoration.foot).real {graftAttachment leaf (u := []) (by simp)}) = 1 := by
  have h := mass_graft_push_singleton leaf pathTwo (u := []) (by simp)
    (graftAttachment leaf (u := []) (by simp))
  norm_num [pathTwo, pathTwoDecoration] at h
  exact h

/-! Two-level graft test, with `t = node [leaf]`, `s = node [leaf]`, `u = [0]`, and
`D = graftDecoration t s hu`. The GH bound uses `δ = r = hY = 0` and `hX = 1`; the root-Dirac GHP
bound uses the same parameters and `p = 0`. Both are proved through the corresponding generic
base-approximation theorem. These examples introduce no public interface. -/

example :
    let t : PlaneTree := node [leaf]
    let s : PlaneTree := node [leaf]
    let hu : t.IsLeaf [0] := by simp [t, IsLeaf, fringe?]
    let D := graftDecoration t s hu
    (D.foot ⟨[], by simp [IsVertex]⟩).val = [] ∧
      (D.foot ⟨[0], by simp [t, s, graft, IsVertex]⟩).val = [0] ∧
        (D.foot ⟨[0, 0], by simp [t, s, graft, IsVertex]⟩).val = [0] := by
  intro t s hu D
  simp [D, graftDecoration, graftFoot, graftFootAddress]

example :
    let t : PlaneTree := node [leaf]
    let s : PlaneTree := node [leaf]
    let hu : t.IsLeaf [0] := by simp [t, IsLeaf, fringe?]
    (graftDecoration t s hu).WithinHeight 1 := by
  intro t s hu
  have h := graftDecoration_withinHeight t s hu
  have hheight : s.treeHeight = 1 := by
    dsimp [s]
    decide
  rw [hheight] at h
  simpa only [Nat.cast_one] using h

example :
    let t : PlaneTree := node [leaf]
    let s : PlaneTree := node [leaf]
    let hu : t.IsLeaf [0] := by simp [t, IsLeaf, fringe?]
    let D := graftDecoration t s hu
    (((BGW.ContinuumTrees.FiniteTree.mass (t.graft [0] s) : Measure _).map D.foot).real
      {⟨[], by simp [IsVertex]⟩}) = 1 / 3 := by
  intro t s hu D
  classical
  dsimp only [D]
  have h := mass_graft_push_singleton t s hu (⟨[], by simp [IsVertex]⟩)
  have hne : (⟨[], by simp [IsVertex]⟩ : Vertex (t.cut [0])) ≠ graftAttachment t hu := by
    intro heq
    have hval := congrArg Subtype.val heq
    simp [graftAttachment] at hval
  have hif : (if (⟨[], by simp [IsVertex]⟩ : Vertex (t.cut [0])) = graftAttachment t hu then
      (s.size : ℝ) / ((t.size + s.size - 1 : ℕ) : ℝ)
    else 1 / ((t.size + s.size - 1 : ℕ) : ℝ)) = 1 / 3 := by
    simp only [hne, ↓reduceIte]
    norm_num [t, s]
  exact h.trans hif

example :
    let t : PlaneTree := node [leaf]
    let s : PlaneTree := node [leaf]
    let hu : t.IsLeaf [0] := by simp [t, IsLeaf, fringe?]
    let D := graftDecoration t s hu
    (((BGW.ContinuumTrees.FiniteTree.mass (t.graft [0] s) : Measure _).map D.foot).real
      {graftAttachment t hu}) = 2 / 3 := by
  intro t s hu D
  dsimp only [D]
  have h := mass_graft_push_singleton t s hu (graftAttachment t hu)
  norm_num [t, s] at h
  simpa only [BGW.ContinuumTrees.FiniteTree.coe_mass] using h

example :
    let t : PlaneTree := node [leaf]
    let s : PlaneTree := node [leaf]
    GromovHausdorff.ghDist (Vertex (t.graft [0] s)) (Vertex (t.cut [0])) ≤ 1 := by
  intro t s
  let hu : t.IsLeaf [0] := by simp [t, IsLeaf, fringe?]
  let D := graftDecoration t s hu
  have hDX : D.WithinHeight 1 := by
    have h := graftDecoration_withinHeight t s hu
    have hheight : s.treeHeight = 1 := by
      dsimp [s]
      decide
    rw [hheight] at h
    simpa only [D, Nat.cast_one] using h
  have h := ghDist_le_of_base_approx D (BaseDecoration.id (Vertex (t.cut [0])))
    hDX (BaseDecoration.id_withinHeight_zero _)
    (fun b => b) (δ := 0) (r := 0) (fun _ _ => by simp)
    (fun b' => ⟨b', by simp⟩)
  norm_num at h ⊢
  exact h

example :
    let t : PlaneTree := node [leaf]
    let s : PlaneTree := node [leaf]
    ghpDistance
      (Measure.dirac (BGW.ContinuumTrees.FiniteTree.root (t.graft [0] s)) :
        Measure (Vertex (t.graft [0] s)))
      (Measure.dirac (BGW.ContinuumTrees.FiniteTree.root (t.cut [0])) :
        Measure (Vertex (t.cut [0]))) ≤ 2 := by
  intro t s
  let hu : t.IsLeaf [0] := by simp [t, IsLeaf, fringe?]
  let D := graftDecoration t s hu
  have hDX : D.WithinHeight 1 := by
    have h := graftDecoration_withinHeight t s hu
    have hheight : s.treeHeight = 1 := by
      dsimp [s]
      decide
    rw [hheight] at h
    simpa only [D, Nat.cast_one] using h
  have hroot : D.foot (BGW.ContinuumTrees.FiniteTree.root (t.graft [0] s)) =
      BGW.ContinuumTrees.FiniteTree.root (t.cut [0]) := by
    apply Subtype.ext
    simp [D, BGW.ContinuumTrees.FiniteTree.root, graftDecoration, graftFoot,
      graftFootAddress]
  have hprob : levyProkhorovDist
      (((Measure.dirac (BGW.ContinuumTrees.FiniteTree.root (t.graft [0] s)) :
        Measure (Vertex (t.graft [0] s))).map D.foot).map (fun b => b))
      ((Measure.dirac (BGW.ContinuumTrees.FiniteTree.root (t.cut [0])) :
        Measure (Vertex (t.cut [0]))).map (BaseDecoration.id _).foot) ≤ 0 := by
    simp only [Measure.map_dirac, BaseDecoration.id, id_eq, hroot,
      levyProkhorovDist_self, le_refl]
  have h := ghpDistance_le_of_base_approx D (BaseDecoration.id (Vertex (t.cut [0])))
    hDX (BaseDecoration.id_withinHeight_zero _)
    (measurable_graftDecoration_foot t s hu) Measurable.of_discrete _ _
    (fun b => b) Measurable.of_discrete
    (δ := 0) (r := 0) (p := 0) (by norm_num) (fun _ _ => by simp)
    (fun b' => ⟨b', by simp⟩) hprob
  norm_num at h ⊢
  exact h

/-- The root-centred tree with two leaf children; its diameter is two. -/
private def twoLeafStar : PlaneTree := node [leaf, leaf]

/-- The explicit height-one decoration of the two-leaf star by its singleton root: every vertex is
attached to the root. -/
private noncomputable def twoLeafStarDecoration :
    BaseDecoration (Vertex leaf) (Vertex twoLeafStar) where
  base := fun _ => BGW.ContinuumTrees.FiniteTree.root twoLeafStar
  base_isometry := by
    intro x y
    rw [vertex_leaf_eq x y]
    simp
  foot := fun _ => BGW.ContinuumTrees.FiniteTree.root leaf
  foot_base := by
    intro x
    exact vertex_leaf_eq _ _

/-- Every point of the two-leaf star is at graph distance at most one from its root attachment. -/
private theorem twoLeafStarDecoration_withinHeight : twoLeafStarDecoration.WithinHeight 1 := by
  intro x
  change (graphDist x.val [] : ℝ) ≤ 1
  rw [graphDist_comm, graphDist_root]
  have hmem : x.val ∈ twoLeafStar.vertices :=
    (mem_vertices_iff twoLeafStar x.val).mpr x.property
  norm_num [twoLeafStar] at hmem
  rcases hmem with h | h | h <;> simp [h]

/-- The GH height bound evaluates to one for the two-leaf star and its singleton base. -/
private theorem ghDist_twoLeafStar_leaf_le_one :
    GromovHausdorff.ghDist (Vertex twoLeafStar) (Vertex leaf) ≤ 1 := by
  have h := ghDist_le_of_base_approx twoLeafStarDecoration (BaseDecoration.id (Vertex leaf))
    twoLeafStarDecoration_withinHeight (BaseDecoration.id_withinHeight_zero _)
    (fun b => b) (δ := 0) (r := 0) (fun _ _ => by simp)
    (fun b' => ⟨b', by simp⟩)
  norm_num at h ⊢
  exact h

/-- Cheap sharpness check: the two-leaf star has diameter two, so its GH distance to a singleton is
exactly one, equal to the decoration-height upper bound. -/
private theorem ghDist_twoLeafStar_leaf :
    GromovHausdorff.ghDist (Vertex twoLeafStar) (Vertex leaf) = 1 := by
  let x : Vertex twoLeafStar := ⟨[0], by simp [twoLeafStar, IsVertex]⟩
  let y : Vertex twoLeafStar := ⟨[1], by simp [twoLeafStar, IsVertex]⟩
  have h := dist_div_two_le_ghDist_leaf twoLeafStar x y
  have hdist : dist x y = 2 := by
    rw [dist_vertex_eq_graphDist]
    norm_num [x, y, graphDist, lca]
  rw [hdist] at h
  norm_num at h
  exact le_antisymm ghDist_twoLeafStar_leaf_le_one h

end BGWTest.DecorationNarrow
