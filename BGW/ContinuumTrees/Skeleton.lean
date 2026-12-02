/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RealTree
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Clopen

/-!
# Deterministic skeletons of real trees

Metric intervals, endpoints and complementary-component degree are developed for metric spaces
satisfying the four-point condition. The skeleton is the complement of the endpoints, and its
one-dimensional Hausdorff measure defines skeletal length.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.ContinuumTrees.RealTree

variable {X : Type*} [MetricSpace X]

/-- The closed metric interval between `x` and `y`, characterized by the distance equality. In a
general metric space this need not be a geodesic segment. This name can collide with Mathlib's
convex `segment`; qualify that version when both namespaces are open. -/
def segment (x y : X) : Set X :=
  {c | dist x c + dist c y = dist x y}

/-- The metric interval with both endpoints removed. In particular, a degenerate interval has
empty open segment. This name can collide with Mathlib's convex `openSegment`; qualify that
version when both namespaces are open. -/
def openSegment (x y : X) : Set X :=
  segment x y \ {x, y}

/-- A point is an endpoint if it is interior to no metric interval. This convention is intended
for real trees, is meaningful on a singleton, and is independent of the degree bridge. -/
def IsLeaf (x : X) : Prop :=
  ∀ a b : X, x ∈ segment a b → x = a ∨ x = b

/-- The skeleton consists of all non-endpoints, hence of points lying strictly inside a segment.
On a subsingleton tree it is empty. -/
def skeleton (X : Type*) [MetricSpace X] : Set X :=
  {x | ¬ IsLeaf x}

/-- The number of connected components left after deleting `x`, as an extended natural number.
Infinite degree is represented by `⊤`; deletion on a singleton gives degree zero. -/
noncomputable def degree (x : X) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥((({x} : Set X)ᶜ)))

/-- One-dimensional Hausdorff measure restricted to the skeleton. -/
noncomputable def lengthMeasure (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : Measure X :=
  (μH[1] : Measure X).restrict (skeleton X)

/-- Membership in a metric interval is its defining distance equality. -/
theorem mem_segment_iff {c x y : X} :
    c ∈ segment x y ↔ dist x c + dist c y = dist x y := by
  rfl

/-- Metric interval membership is vanishing of the Gromov product based at the test point. -/
theorem mem_segment_iff_gromovProduct_eq_zero {c x y : X} :
    c ∈ segment x y ↔ Metric.gromovProduct c x y = 0 := by
  rw [mem_segment_iff, Metric.gromovProduct_eq, dist_comm c x]
  constructor <;> intro h <;> linarith

/-- The left endpoint belongs to its closed metric interval. -/
@[simp] theorem left_mem_segment (x y : X) : x ∈ segment x y := by
  simp [mem_segment_iff]

/-- The right endpoint belongs to its closed metric interval. -/
@[simp] theorem right_mem_segment (x y : X) : y ∈ segment x y := by
  simp [mem_segment_iff]

/-- Metric intervals do not depend on the order of their endpoints. -/
theorem segment_comm (x y : X) : segment x y = segment y x := by
  ext c
  rw [mem_segment_iff, mem_segment_iff, dist_comm x c, dist_comm y c, dist_comm y x]
  constructor <;> intro h <;> linarith

/-- Open metric intervals do not depend on the order of their endpoints. -/
theorem openSegment_symm (x y : X) : openSegment x y = openSegment y x := by
  ext c
  simp only [openSegment, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, segment_comm x y]
  tauto

/-- Membership in an open segment excludes both endpoints. -/
@[simp] theorem mem_openSegment_iff {c x y : X} :
    c ∈ openSegment x y ↔ c ∈ segment x y ∧ c ≠ x ∧ c ≠ y := by
  simp [openSegment]

/-- The distance characterization makes every closed metric interval topologically closed. -/
theorem isClosed_segment (x y : X) : IsClosed (segment x y) := by
  exact isClosed_eq
    ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const))
    continuous_const

/-- In a four-point space, a geodesic parametrization has the closed metric interval as its
image. -/
theorem segment_eq_image {x y : X} (h4 : FourPoint X) {γ : ℝ → X}
    (hγ : IsSegment x y γ) : segment x y = γ '' Icc 0 (dist x y) := by
  ext c
  constructor
  · intro hc
    refine ⟨dist x c, ⟨dist_nonneg, ?_⟩, eq_of_dist_add_dist h4 hγ hc⟩
    have hc' := hc
    rw [mem_segment_iff] at hc'
    linarith [dist_nonneg (x := c) (y := y)]
  · rintro ⟨a, ha, rfl⟩
    rw [mem_segment_iff, hγ.dist_left ha, hγ.dist_right ha]
    ring

/-- A geodesic parametrization is continuous on its closed parameter interval. -/
theorem IsSegment.continuousOn {x y : X} {γ : ℝ → X} (hγ : IsSegment x y γ) :
    ContinuousOn γ (Icc 0 (dist x y)) := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε, hε, fun b hb hba ↦ ?_⟩
  rw [hγ.2.2 b hb a ha]
  simpa [Real.dist_eq] using hba

section Borel

variable [MeasurableSpace X] [BorelSpace X]

/-- Closed metric intervals are Borel measurable. -/
theorem measurableSet_segment (x y : X) : MeasurableSet (segment x y) :=
  (isClosed_segment x y).measurableSet

/-- Open metric intervals are Borel measurable. -/
theorem measurableSet_openSegment (x y : X) : MeasurableSet (openSegment x y) :=
  (measurableSet_segment x y).diff ((measurableSet_singleton y).insert x)

end Borel

/-- Skeleton membership is exactly failure of the endpoint predicate. -/
theorem mem_skeleton_iff {x : X} : x ∈ skeleton X ↔ ¬ IsLeaf x := by
  rfl

/-- In a four-point space, the skeleton is the union of open segments with endpoints in any
fixed dense set. -/
theorem skeleton_eq_iUnion_openSegment (h4 : FourPoint X) {D : Set X} (hD : Dense D) :
    skeleton X = ⋃ a ∈ D, ⋃ b ∈ D, openSegment a b := by
  ext x
  constructor
  · intro hx
    rw [mem_skeleton_iff] at hx
    simp only [IsLeaf, not_forall, not_or] at hx
    obtain ⟨a, b, hxab, hxa, hxb⟩ := hx
    have hab0 : Metric.gromovProduct x a b = 0 :=
      mem_segment_iff_gromovProduct_eq_zero.mp hxab
    let U : Set X := {a' | 0 < Metric.gromovProduct x a a'}
    let V : Set X := {b' | b' ≠ x ∧ Metric.gromovProduct x a b' = 0}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_gromovProduct x a)
    have hV : IsOpen V := isOpen_gromovProduct_eq_zero h4 x a
    have haU : a ∈ U := by
      simp only [U, mem_ofPred_eq, Metric.gromovProduct_self]
      exact dist_pos.mpr hxa
    have hbV : b ∈ V := ⟨Ne.symm hxb, hab0⟩
    obtain ⟨a', ha'D, ha'U⟩ := hD.exists_mem_open hU ⟨a, haU⟩
    obtain ⟨b', hb'D, hb'V⟩ := hD.exists_mem_open hV ⟨b, hbV⟩
    have ha'0 : 0 < Metric.gromovProduct x a a' := ha'U
    have hnew : x ∈ openSegment a' b' := by
      rw [mem_openSegment_iff, mem_segment_iff_gromovProduct_eq_zero]
      refine ⟨?_, fun hxa' ↦ by simp [hxa'] at ha'0, hb'V.1.symm⟩
      apply le_antisymm ?_ (Metric.gromovProduct_nonneg x a' b')
      by_contra hle
      have hpos : 0 < Metric.gromovProduct x a' b' := not_le.mp hle
      have hmin := gromovProduct_ge_min h4 x a b' a'
      rw [hb'V.2] at hmin
      have : 0 < min (Metric.gromovProduct x a a') (Metric.gromovProduct x a' b') :=
        lt_min ha'0 hpos
      linarith
    exact mem_iUnion_of_mem a' (mem_iUnion_of_mem ha'D
      (mem_iUnion_of_mem b' (mem_iUnion_of_mem hb'D hnew)))
  · intro hx
    simp only [mem_iUnion] at hx
    obtain ⟨a, -, b, -, hxab⟩ := hx
    rw [mem_openSegment_iff] at hxab
    rw [mem_skeleton_iff]
    intro hleaf
    rcases hleaf a b hxab.1 with h | h
    · exact hxab.2.1 h
    · exact hxab.2.2 h

/-- Skeleton membership is equivalent to lying in some open metric interval. -/
theorem mem_skeleton_iff_exists_mem_openSegment {x : X} :
    x ∈ skeleton X ↔ ∃ a b : X, x ∈ openSegment a b := by
  constructor
  · intro hx
    rw [mem_skeleton_iff] at hx
    simp only [IsLeaf, not_forall, not_or] at hx
    obtain ⟨a, b, hxab, hxa, hxb⟩ := hx
    exact ⟨a, b, mem_openSegment_iff.mpr ⟨hxab, hxa, hxb⟩⟩
  · rintro ⟨a, b, hx⟩
    rw [mem_openSegment_iff] at hx
    rw [mem_skeleton_iff]
    intro hleaf
    rcases hleaf a b hx.1 with h | h
    · exact hx.2.1 h
    · exact hx.2.2 h

/-- In a separable Borel four-point space, the skeleton is Borel. -/
theorem measurableSet_skeleton [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] (h4 : FourPoint X) :
    MeasurableSet (skeleton X) := by
  obtain ⟨D, hDcount, hD⟩ := TopologicalSpace.exists_countable_dense X
  rw [skeleton_eq_iUnion_openSegment h4 hD]
  exact MeasurableSet.biUnion hDcount fun _ _ ↦
    MeasurableSet.biUnion hDcount fun _ _ ↦ measurableSet_openSegment _ _

private theorem isPreconnected_compl_singleton_of_isLeaf (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ) {x : X} (hx : IsLeaf x) :
    IsPreconnected (({x} : Set X)ᶜ) := by
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  simp only [mem_compl_iff, mem_singleton_iff] at ha hb
  obtain ⟨γ, hγ⟩ := hseg a b
  refine ⟨γ '' Icc 0 (dist a b), ?_, ⟨0, left_mem_Icc.mpr dist_nonneg, hγ.1⟩,
    ⟨dist a b, right_mem_Icc.mpr dist_nonneg, hγ.2.1⟩,
    isPreconnected_Icc.image γ (hγ.continuousOn)⟩
  rw [← segment_eq_image h4 hγ]
  intro c hc
  simp only [mem_compl_iff, mem_singleton_iff]
  rintro rfl
  rcases hx a b hc with h | h
  · exact ha h.symm
  · exact hb h.symm

/-- A non-endpoint of a four-point space has at least two complementary components. -/
theorem two_le_degree_of_mem_skeleton (h4 : FourPoint X) (x : X)
    (hx : x ∈ skeleton X) : 2 ≤ degree x := by
  obtain ⟨a, b, hxab⟩ := mem_skeleton_iff_exists_mem_openSegment.mp hx
  rw [mem_openSegment_iff] at hxab
  have ha : a ∈ (({x} : Set X)ᶜ) := by simpa using hxab.2.1.symm
  have hb : b ∈ (({x} : Set X)ᶜ) := by simpa using hxab.2.2.symm
  let a' : ↥((({x} : Set X)ᶜ)) := ⟨a, ha⟩
  let b' : ↥((({x} : Set X)ᶜ)) := ⟨b, hb⟩
  have hne : ConnectedComponents.mk a' ≠ ConnectedComponents.mk b' := by
    rw [Ne, ConnectedComponents.coe_eq_coe]
    intro heq
    have hbmem : b ∈ connectedComponentIn (({x} : Set X)ᶜ) a := by
      rw [connectedComponentIn_eq_image ha]
      refine ⟨⟨b, hb⟩, ?_, rfl⟩
      change connectedComponent (⟨a, ha⟩ : ↥((({x} : Set X)ᶜ))) =
        connectedComponent ⟨b, hb⟩ at heq
      rw [heq]
      exact mem_connectedComponent
    let U : Set X := {p | 0 < Metric.gromovProduct x a p}
    let V : Set X := {p | p ≠ x ∧ Metric.gromovProduct x a p = 0}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_gromovProduct x a)
    have hV : IsOpen V := isOpen_gromovProduct_eq_zero h4 x a
    have hS : connectedComponentIn (({x} : Set X)ᶜ) a ⊆ U := by
      apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV
      · refine disjoint_left.mpr ?_
        intro p hpU hpV
        have hpU' : 0 < Metric.gromovProduct x a p := hpU
        rw [hpV.2] at hpU'
        exact lt_irrefl _ hpU'
      · intro p hp
        have hpx := connectedComponentIn_subset _ _ hp
        simp only [mem_compl_iff, mem_singleton_iff] at hpx
        rcases eq_or_lt_of_le (Metric.gromovProduct_nonneg x a p) with h | h
        · exact Or.inr ⟨hpx, h.symm⟩
        · exact Or.inl h
      · exact ⟨a, mem_connectedComponentIn ha, by
          simp only [U, mem_ofPred_eq, Metric.gromovProduct_self]
          exact dist_pos.mpr hxab.2.1⟩
    have hbU := hS hbmem
    have hb0 := mem_segment_iff_gromovProduct_eq_zero.mp hxab.1
    simp only [U, mem_ofPred_eq, hb0] at hbU
    exact lt_irrefl 0 hbU
  have _ : Nontrivial (ConnectedComponents ↥((({x} : Set X)ᶜ))) :=
    ⟨⟨ConnectedComponents.mk a', ConnectedComponents.mk b', hne⟩⟩
  have hlt : 1 < degree x := by
    rw [degree]
    exact ENat.one_lt_card
  have htwo := Order.succ_le_of_lt hlt
  norm_num at htwo
  exact htwo

/-- In a nontrivial geodesic four-point space, endpoints are precisely the points whose
complement has one connected component. -/
theorem isLeaf_iff_degree_eq_one [Nontrivial X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ) (x : X) :
    IsLeaf x ↔ degree x = 1 := by
  constructor
  · intro hx
    have hpre := isPreconnected_compl_singleton_of_isLeaf h4 hseg hx
    let _ : PreconnectedSpace ↥((({x} : Set X)ᶜ)) :=
      isPreconnected_iff_preconnectedSpace.mp hpre
    obtain ⟨y, hy⟩ := exists_ne x
    let _ : Nonempty ↥((({x} : Set X)ᶜ)) := ⟨⟨y, by simpa using hy⟩⟩
    rw [degree, ENat.card_eq_one_iff_unique]
    exact nonempty_unique _
  · intro hdegree
    by_contra hxleaf
    have htwo := two_le_degree_of_mem_skeleton h4 x (mem_skeleton_iff.mpr hxleaf)
    rw [hdegree] at htwo
    norm_num at htwo

/-- Deleting the point (if any) of a subsingleton tree leaves no connected components. -/
theorem degree_eq_zero_of_subsingleton [Subsingleton X] (x : X) : degree x = 0 := by
  rw [degree, ENat.card_eq_zero_iff_empty]
  constructor
  intro c
  obtain ⟨p, -⟩ := ConnectedComponents.surjective_coe c
  exact p.property (by simp [Subsingleton.elim (p : X) x])

/-- Every point of a subsingleton tree is an endpoint under the endpoint convention. -/
theorem isLeaf_of_subsingleton [Subsingleton X] (x : X) : IsLeaf x := by
  intro a b _
  exact Or.inl (Subsingleton.elim x a)

/-- A subsingleton tree has empty skeleton. -/
theorem skeleton_eq_empty_of_subsingleton [Subsingleton X] : skeleton X = ∅ := by
  ext x
  simp [mem_skeleton_iff, isLeaf_of_subsingleton x]

section Length

variable [MeasurableSpace X] [BorelSpace X]

/-- Evaluating skeleton length on a measurable set intersects that set with the skeleton. -/
theorem lengthMeasure_apply {s : Set X} (hs : MeasurableSet s) :
    lengthMeasure X s = μH[1] (s ∩ skeleton X) := by
  exact Measure.restrict_apply hs

/-- If the skeleton is the whole space, skeleton length is unrestricted Hausdorff measure. -/
theorem lengthMeasure_of_skeleton_eq_univ (h : skeleton X = univ) :
    lengthMeasure X = μH[1] := by
  rw [lengthMeasure, h, Measure.restrict_univ]

/-- The total length is the one-dimensional Hausdorff measure of the skeleton itself. -/
theorem lengthMeasure_univ : lengthMeasure X univ = μH[1] (skeleton X) := by
  rw [lengthMeasure_apply MeasurableSet.univ, univ_inter]

/-- The skeleton-restricted length of a subsingleton tree is zero. -/
theorem lengthMeasure_eq_zero_of_subsingleton [Subsingleton X] : lengthMeasure X = 0 := by
  rw [lengthMeasure, skeleton_eq_empty_of_subsingleton, Measure.restrict_empty]

end Length
end BGW.ContinuumTrees.RealTree
