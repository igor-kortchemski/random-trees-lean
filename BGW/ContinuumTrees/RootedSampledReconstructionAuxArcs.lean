/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RealTree
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Completion
import BGW.ContinuumTrees.RootedSampledReconstructionAuxGeometry

/-!
# Rooted four-point arrays and their arc completions

The glued-arc metric, its completion, and the real tree criterion.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace BGW.MetricMeasure

/-- The sampled labels, where `none` is the separate cut-tree root ρ. -/
abbrev RootedSampleLabel : Type := Option ℕ

/-- An unbundled distance array; measurable structure is the product structure. -/
abbrev RootedDistanceArray : Type := RootedSampleLabel → RootedSampleLabel → ℝ

/-- A symmetric array with zero diagonal and the four-point inequality. -/
structure IsRootedFourPointArray (D : RootedDistanceArray) : Prop where
  /-- The diagonal vanishes. -/
  dist_self : ∀ i, D i i = 0
  /-- The array is symmetric. -/
  dist_comm : ∀ i j, D i j = D j i
  /-- The four-point bound, including repeated labels. -/
  fourPoint : ∀ i j k l, D i j + D k l ≤ max (D i k + D j l) (D i l + D j k)

/-- Repeating the intermediate label in the four-point law gives the triangle inequality. -/
theorem IsRootedFourPointArray.dist_triangle {D : RootedDistanceArray}
    (hD : IsRootedFourPointArray D) (i j k : RootedSampleLabel) :
    D i k ≤ D i j + D j k := by
  have h := hD.fourPoint i k j j
  rw [hD.dist_self j, hD.dist_comm k j, add_zero] at h
  simpa only [max_eq_left le_rfl] using h

/-- Symmetry and the triangle inequality give nonnegative distances. -/
theorem IsRootedFourPointArray.dist_nonneg {D : RootedDistanceArray}
    (hD : IsRootedFourPointArray D) (i j : RootedSampleLabel) :
    0 ≤ D i j := by
  have h := hD.dist_triangle i j i
  rw [hD.dist_self i, hD.dist_comm j i] at h
  linarith

/-- A bundled rooted four-point pseudometric array. -/
structure RootedFourPointArray where
  /-- The coordinates of the distance array. -/
  distance : RootedDistanceArray
  /-- The pseudometric and four-point laws for the coordinates. -/
  isFourPoint : IsRootedFourPointArray distance

/-- Height of a sampled label above ρ. -/
def RootedFourPointArray.height (A : RootedFourPointArray) (i : RootedSampleLabel) : ℝ :=
  A.distance none i

/-- Height of the branchpoint separating two arcs from ρ. -/
noncomputable def RootedFourPointArray.branchHeight (A : RootedFourPointArray)
    (i j : RootedSampleLabel) : ℝ :=
  (A.height i + A.height j - A.distance i j) / 2

/-- Heights are nonnegative by the root-label triangle inequality. -/
theorem RootedFourPointArray.height_nonneg (A : RootedFourPointArray) (i : RootedSampleLabel) :
    0 ≤ A.height i := by
  exact A.isFourPoint.dist_nonneg none i

/-- The root arc has height zero. -/
@[simp] theorem RootedFourPointArray.height_root (A : RootedFourPointArray) :
    A.height none = 0 := by
  exact A.isFourPoint.dist_self none

/-- The branch height lies on both root arcs. -/
theorem RootedFourPointArray.branchHeight_mem (A : RootedFourPointArray)
    (i j : RootedSampleLabel) :
    A.branchHeight i j ∈ Icc 0 (min (A.height i) (A.height j)) := by
  have h₁ := A.isFourPoint.dist_triangle i none j
  have h₂ := A.isFourPoint.dist_triangle none j i
  have h₃ := A.isFourPoint.dist_triangle none i j
  have hnonneg := A.isFourPoint.dist_nonneg i j
  rw [A.isFourPoint.dist_comm i none] at h₁
  rw [A.isFourPoint.dist_comm j i] at h₂
  unfold RootedFourPointArray.branchHeight
  constructor
  · unfold RootedFourPointArray.height
    linarith
  · rcases le_total (A.height i) (A.height j) with hij | hji
    · rw [min_eq_left hij]
      unfold RootedFourPointArray.height
      linarith
    · rw [min_eq_right hji]
      unfold RootedFourPointArray.height
      linarith

/-- A point on a labelled closed root arc. -/
def RootedArc (A : RootedFourPointArray) : Type :=
  {p : RootedSampleLabel × ℝ // p.2 ∈ Icc 0 (A.height p.1)}

/-- The arc formula `s+t-2 min(s,t,b_ij)`, with ordinary distance on one arc. -/
noncomputable def rootedArcDist {A : RootedFourPointArray} (x y : RootedArc A) : ℝ :=
  x.1.2 + y.1.2 - 2 * min x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1))

/-- Arc distance vanishes on the diagonal ([KortchemskiThevenin2023], §2). -/
private theorem rootedArcDist_self {A : RootedFourPointArray} (x : RootedArc A) :
    rootedArcDist x x = 0 := by
  have hb : A.branchHeight x.1.1 x.1.1 = A.height x.1.1 := by
    unfold RootedFourPointArray.branchHeight
    rw [A.isFourPoint.dist_self]
    ring
  unfold rootedArcDist
  rw [hb, ← min_assoc, min_self, min_eq_left x.2.2]
  ring

/-- Arc distance is symmetric ([KortchemskiThevenin2023], §2). -/
private theorem rootedArcDist_comm {A : RootedFourPointArray} (x y : RootedArc A) :
    rootedArcDist x y = rootedArcDist y x := by
  have hb : A.branchHeight x.1.1 y.1.1 = A.branchHeight y.1.1 x.1.1 := by
    unfold RootedFourPointArray.branchHeight
    rw [A.isFourPoint.dist_comm x.1.1 y.1.1]
    ring
  unfold rootedArcDist
  rw [hb, min_left_comm]
  ring

private theorem branchHeight_min_le (A : RootedFourPointArray)
    (i j k : RootedSampleLabel) :
    min (A.branchHeight i j) (A.branchHeight j k) ≤ A.branchHeight i k := by
  have h := A.isFourPoint.fourPoint i k j none
  unfold RootedFourPointArray.branchHeight RootedFourPointArray.height
  rw [A.isFourPoint.dist_comm j none, A.isFourPoint.dist_comm k none,
    A.isFourPoint.dist_comm i none] at h
  rcases max_cases (A.distance i j + A.distance none k)
    (A.distance none i + A.distance k j) with hmax | hmax
  · rw [hmax.1] at h
    have hb : A.branchHeight i j ≤ A.branchHeight i k := by
      unfold RootedFourPointArray.branchHeight RootedFourPointArray.height
      linarith
    exact (min_le_left _ _).trans hb
  · rw [hmax.1] at h
    have hb : A.branchHeight j k ≤ A.branchHeight i k := by
      unfold RootedFourPointArray.branchHeight RootedFourPointArray.height
      rw [A.isFourPoint.dist_comm j k]
      linarith
    exact (min_le_right _ _).trans hb


/-- Four-point compatibility gives the triangle inequality for glued arcs
([KortchemskiThevenin2023], §2). -/
private theorem rootedArcDist_triangle {A : RootedFourPointArray} (x y z : RootedArc A) :
    rootedArcDist x z ≤ rootedArcDist x y + rootedArcDist y z := by
  have hpt : min x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1)) ≤ y.1.2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hqt := min_le_left y.1.2 (min z.1.2 (A.branchHeight y.1.1 z.1.1))
  have hpx := min_le_left x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1))
  have hqz := (min_le_right y.1.2 (min z.1.2 (A.branchHeight y.1.1 z.1.1))).trans
    (min_le_left z.1.2 (A.branchHeight y.1.1 z.1.1))
  have hpb := (min_le_right x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1))).trans
    (min_le_right y.1.2 (A.branchHeight x.1.1 y.1.1))
  have hqb := (min_le_right y.1.2 (min z.1.2 (A.branchHeight y.1.1 z.1.1))).trans
    (min_le_right z.1.2 (A.branchHeight y.1.1 z.1.1))
  have hb := branchHeight_min_le A x.1.1 y.1.1 z.1.1
  unfold rootedArcDist
  rcases le_total (min x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1)))
    (min y.1.2 (min z.1.2 (A.branchHeight y.1.1 z.1.1))) with hpq | hqp
  · have hpr : min x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1)) ≤
        min x.1.2 (min z.1.2 (A.branchHeight x.1.1 z.1.1)) := by
      apply le_min hpx
      apply le_min (hpq.trans hqz)
      exact (le_min hpb (hpq.trans hqb)).trans hb
    linarith
  · have hqr : min y.1.2 (min z.1.2 (A.branchHeight y.1.1 z.1.1)) ≤
        min x.1.2 (min z.1.2 (A.branchHeight x.1.1 z.1.1)) := by
      apply le_min (hqp.trans hpx)
      apply le_min hqz
      exact (le_min (hqp.trans hpb) hqb).trans hb
    linarith

/-- The glued arcs before identifying points at distance zero. -/
@[no_expose]
noncomputable instance rootedArcPseudoMetric (A : RootedFourPointArray) :
    PseudoMetricSpace (RootedArc A) where
  dist := rootedArcDist
  dist_self := rootedArcDist_self
  dist_comm := rootedArcDist_comm
  dist_triangle := rootedArcDist_triangle

/-- The pseudo-distance on rooted arcs is the explicit glued-arc formula. -/
theorem RootedArc.dist_eq {A : RootedFourPointArray} (x y : RootedArc A) :
    dist x y = rootedArcDist x y := by
  rfl

/-- Metric separation of the glued arcs. -/
abbrev RootedArcQuotient (A : RootedFourPointArray) : Type :=
  SeparationQuotient (RootedArc A)

/-- The completed rooted arc realization. -/
abbrev RootedArcCompletion (A : RootedFourPointArray) : Type :=
  UniformSpace.Completion (RootedArcQuotient A)

/-- Canonical inclusion of an arc point in the completed realization. -/
noncomputable def rootedArcToCompletion {A : RootedFourPointArray} :
    RootedArc A → RootedArcCompletion A :=
  fun x ↦ (↑(SeparationQuotient.mk x) : UniformSpace.Completion (RootedArcQuotient A))

/-- The point at height `s` on arc `i`, for `0≤s≤H_i`. -/
noncomputable def rootedArcPoint (A : RootedFourPointArray)
    (i : RootedSampleLabel) {s : ℝ} (hs : s ∈ Icc 0 (A.height i)) :
    RootedArcCompletion A :=
  rootedArcToCompletion ⟨(i, s), hs⟩

/-- The marked endpoint of arc `i`. -/
noncomputable def rootedLabelPoint (A : RootedFourPointArray)
    (i : RootedSampleLabel) : RootedArcCompletion A :=
  rootedArcPoint A i ⟨A.height_nonneg i, le_rfl⟩

/-- The distinguished reconstruction root, at height zero on arc ρ. -/
noncomputable def rootedArcRoot (A : RootedFourPointArray) : RootedArcCompletion A :=
  rootedLabelPoint A none

namespace RootedArcCompletion

/-- The Borel measurable space on a rooted arc completion. -/
noncomputable scoped instance instMeasurableSpace (A : RootedFourPointArray) :
    MeasurableSpace (RootedArcCompletion A) := borel _

/-- The measurable space on a rooted arc completion is its Borel space. -/
scoped instance instBorelSpace (A : RootedFourPointArray) :
    BorelSpace (RootedArcCompletion A) := ⟨rfl⟩

/-- Every rooted arc completion contains its distinguished root. -/
theorem nonempty_rootedArcCompletion (A : RootedFourPointArray) :
    Nonempty (RootedArcCompletion A) := by
  exact ⟨rootedArcRoot A⟩

end RootedArcCompletion

open scoped RootedArcCompletion

/-- Separation and completion preserve the distance between two valid arc points
([KortchemskiThevenin2023], §2). -/
theorem dist_rootedArcToCompletion {A : RootedFourPointArray} (x y : RootedArc A) :
    dist (rootedArcToCompletion x) (rootedArcToCompletion y) = rootedArcDist x y := by
  change dist ((SeparationQuotient.mk x : RootedArcQuotient A) :
    UniformSpace.Completion (RootedArcQuotient A))
      ((SeparationQuotient.mk y : RootedArcQuotient A) :
    UniformSpace.Completion (RootedArcQuotient A)) = _
  rw [UniformSpace.Completion.dist_eq, SeparationQuotient.dist_mk]
  rfl

/-- The completed arcs are dense in their completion ([KortchemskiThevenin2023], §2). -/
theorem denseRange_rootedArcToCompletion (A : RootedFourPointArray) :
    DenseRange (@rootedArcToCompletion A) := by
  have h₁ : DenseRange ((↑) : RootedArcQuotient A → RootedArcCompletion A) :=
    UniformSpace.Completion.denseRange_coe
  have h₂ : DenseRange (SeparationQuotient.mk : RootedArc A → RootedArcQuotient A) :=
    SeparationQuotient.surjective_mk.denseRange
  exact h₁.comp h₂ (UniformSpace.Completion.continuous_coe (RootedArcQuotient A))

/-- Distances between valid marked endpoints are the input distances
([KortchemskiThevenin2023], §2). -/
theorem dist_rootedLabelPoint (A : RootedFourPointArray) (i j : RootedSampleLabel) :
    dist (rootedLabelPoint A i) (rootedLabelPoint A j) = A.distance i j := by
  let x : RootedArc A := ⟨(i, A.height i), A.height_nonneg i, le_rfl⟩
  let y : RootedArc A := ⟨(j, A.height j), A.height_nonneg j, le_rfl⟩
  change dist (rootedArcToCompletion x) (rootedArcToCompletion y) = A.distance i j
  rw [dist_rootedArcToCompletion]
  have hb := A.branchHeight_mem i j
  change A.height i + A.height j -
    2 * min (A.height i) (min (A.height j) (A.branchHeight i j)) = _
  rw [min_eq_right (hb.2.trans (min_le_right _ _)),
    min_eq_right (hb.2.trans (min_le_left _ _))]
  unfold RootedFourPointArray.branchHeight
  ring

/-- Two arcs share exactly the points at equal heights up to their branch height. -/
theorem rootedArcPoint_eq_iff (A : RootedFourPointArray) (i j : RootedSampleLabel)
    {s t : ℝ} (hs : s ∈ Icc 0 (A.height i)) (ht : t ∈ Icc 0 (A.height j)) :
    rootedArcPoint A i hs = rootedArcPoint A j ht ↔
      s = t ∧ s ≤ A.branchHeight i j := by
  let x : RootedArc A := ⟨(i, s), hs⟩
  let y : RootedArc A := ⟨(j, t), ht⟩
  have hdist : dist (rootedArcToCompletion x) (rootedArcToCompletion y) =
      rootedArcDist x y := dist_rootedArcToCompletion x y
  constructor
  · intro h
    have hd : rootedArcDist x y = 0 := by
      rw [← hdist]
      change dist (rootedArcPoint A i hs) (rootedArcPoint A j ht) = 0
      rw [h, dist_self]
    let m := min s (min t (A.branchHeight i j))
    have hms : m ≤ s := min_le_left _ _
    have hmt : m ≤ t := (min_le_right _ _).trans (min_le_left _ _)
    change s + t - 2 * m = 0 at hd
    have hst : s = t := by dsimp [m] at hms hmt; linarith
    have hsm : s = m := by dsimp [m] at hms hmt; linarith
    have hsb : s ≤ min t (A.branchHeight i j) := by
      calc
        s = m := hsm
        _ ≤ min t (A.branchHeight i j) := min_le_right _ _
    have hsb' : s ≤ min s (A.branchHeight i j) := by simpa only [← hst] using hsb
    exact ⟨hst, (le_min_iff.mp hsb').2⟩
  · rintro ⟨rfl, hb⟩
    apply eq_of_dist_eq_zero
    change dist (rootedArcToCompletion x) (rootedArcToCompletion y) = 0
    rw [hdist]
    change s + s - 2 * min s (min s (A.branchHeight i j)) = 0
    rw [min_eq_left hb, min_self]
    ring

private noncomputable def rootedArcOverlap {A : RootedFourPointArray}
    (x y : RootedArc A) : ℝ :=
  min x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1))

private theorem rootedArcOverlap_comm {A : RootedFourPointArray} (x y : RootedArc A) :
    rootedArcOverlap x y = rootedArcOverlap y x := by
  have hb : A.branchHeight x.1.1 y.1.1 = A.branchHeight y.1.1 x.1.1 := by
    unfold RootedFourPointArray.branchHeight
    rw [A.isFourPoint.dist_comm x.1.1 y.1.1]
    ring
  unfold rootedArcOverlap
  rw [hb, min_left_comm]

private theorem rootedArcOverlap_min_le {A : RootedFourPointArray}
    (x y z : RootedArc A) :
    min (rootedArcOverlap x y) (rootedArcOverlap y z) ≤ rootedArcOverlap x z := by
  have hb := branchHeight_min_le A x.1.1 y.1.1 z.1.1
  apply le_min
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · apply le_min
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_min
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans hb

/-- The completed arc realization still satisfies four-point ([KortchemskiThevenin2023], §2). -/
theorem fourPoint_rootedArcCompletion (A : RootedFourPointArray) :
    BGW.ContinuumTrees.RealTree.FourPoint (RootedArcCompletion A) := by
  let f := @rootedArcToCompletion A
  have hd := denseRange_rootedArcToCompletion A
  intro x y z w
  exact isClosed_property (hd.prodMap (hd.prodMap (hd.prodMap hd)))
    (p := fun p ↦ dist p.1 p.2.1 + dist p.2.2.1 p.2.2.2 ≤
      max (dist p.1 p.2.2.1 + dist p.2.1 p.2.2.2)
        (dist p.1 p.2.2.2 + dist p.2.1 p.2.2.1))
    (isClosed_le (by fun_prop) (by fun_prop)) (fun ⟨a, b, c, d⟩ ↦ by
      change dist (f a) (f b) + dist (f c) (f d) ≤
        max (dist (f a) (f c) + dist (f b) (f d)) (dist (f a) (f d) + dist (f b) (f c))
      simp only [f, dist_rootedArcToCompletion]
      have h := RootedSampledReconstruction.overlap_pair
        (@rootedArcOverlap A) rootedArcOverlap_comm rootedArcOverlap_min_le a b c d
      change min (rootedArcOverlap a c + rootedArcOverlap b d)
        (rootedArcOverlap a d + rootedArcOverlap b c) ≤
          rootedArcOverlap a b + rootedArcOverlap c d at h
      rw [min_le_iff] at h
      rw [le_max_iff]
      change
        (a.1.2 + b.1.2 - 2 * rootedArcOverlap a b +
            (c.1.2 + d.1.2 - 2 * rootedArcOverlap c d) ≤
          a.1.2 + c.1.2 - 2 * rootedArcOverlap a c +
            (b.1.2 + d.1.2 - 2 * rootedArcOverlap b d)) ∨
        (a.1.2 + b.1.2 - 2 * rootedArcOverlap a b +
            (c.1.2 + d.1.2 - 2 * rootedArcOverlap c d) ≤
          a.1.2 + d.1.2 - 2 * rootedArcOverlap a d +
            (b.1.2 + c.1.2 - 2 * rootedArcOverlap b c))
      exact h.imp (fun h₁ ↦ by linarith only [h₁]) (fun h₂ ↦ by linarith only [h₂]))
    (x, y, z, w)

private theorem exists_rootedArc_midpoint_ordered {A : RootedFourPointArray}
    (x y : RootedArc A) (hxy : y.1.2 ≤ x.1.2) :
    ∃ m : RootedArc A, rootedArcDist x m = rootedArcDist x y / 2 ∧
      rootedArcDist m y = rootedArcDist x y / 2 := by
  have hbmem := A.branchHeight_mem x.1.1 y.1.1
  have hxx : A.branchHeight x.1.1 x.1.1 = A.height x.1.1 := by
    unfold RootedFourPointArray.branchHeight
    rw [A.isFourPoint.dist_self]
    ring
  rcases le_total y.1.2 (A.branchHeight x.1.1 y.1.1) with hyb | hby
  · let t := (x.1.2 + y.1.2) / 2
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [x.2.1, y.2.1]
    have htx : t ≤ x.1.2 := by dsimp [t]; linarith
    have hyt : y.1.2 ≤ t := by dsimp [t]; linarith
    let m : RootedArc A := ⟨(x.1.1, t), ht0, htx.trans x.2.2⟩
    refine ⟨m, ?_, ?_⟩
    · change x.1.2 + t - 2 * min x.1.2 (min t (A.branchHeight x.1.1 x.1.1)) =
        (x.1.2 + y.1.2 - 2 * min x.1.2
          (min y.1.2 (A.branchHeight x.1.1 y.1.1))) / 2
      rw [hxx, min_eq_left (htx.trans x.2.2), min_eq_right htx,
        min_eq_left hyb, min_eq_right hxy]
      dsimp [t]
      ring
    · change t + y.1.2 - 2 * min t
        (min y.1.2 (A.branchHeight x.1.1 y.1.1)) =
        (x.1.2 + y.1.2 - 2 * min x.1.2
          (min y.1.2 (A.branchHeight x.1.1 y.1.1))) / 2
      rw [min_eq_left hyb, min_eq_right hyt, min_eq_right hxy]
      dsimp [t]
      ring
  · let t := (x.1.2 - y.1.2) / 2 + A.branchHeight x.1.1 y.1.1
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [hbmem.1]
    have htx : t ≤ x.1.2 := by dsimp [t]; linarith
    have hbt : A.branchHeight x.1.1 y.1.1 ≤ t := by dsimp [t]; linarith
    have hb : min x.1.2 (min y.1.2 (A.branchHeight x.1.1 y.1.1)) =
        A.branchHeight x.1.1 y.1.1 := by
      rw [min_eq_right hby, min_eq_right (hby.trans hxy)]
    let m : RootedArc A := ⟨(x.1.1, t), ht0, htx.trans x.2.2⟩
    refine ⟨m, ?_, ?_⟩
    · change x.1.2 + t - 2 * min x.1.2 (min t (A.branchHeight x.1.1 x.1.1)) =
        (x.1.2 + y.1.2 - 2 * min x.1.2
          (min y.1.2 (A.branchHeight x.1.1 y.1.1))) / 2
      rw [hxx, min_eq_left (htx.trans x.2.2), min_eq_right htx, hb]
      dsimp [t]
      ring
    · change t + y.1.2 - 2 * min t
        (min y.1.2 (A.branchHeight x.1.1 y.1.1)) =
        (x.1.2 + y.1.2 - 2 * min x.1.2
          (min y.1.2 (A.branchHeight x.1.1 y.1.1))) / 2
      rw [hb, min_eq_right hby, min_eq_right hbt]
      dsimp [t]
      ring

private theorem exists_rootedArc_midpoint {A : RootedFourPointArray}
    (x y : RootedArc A) :
    ∃ m : RootedArc A, rootedArcDist x m = rootedArcDist x y / 2 ∧
      rootedArcDist m y = rootedArcDist x y / 2 := by
  rcases le_total y.1.2 x.1.2 with hxy | hyx
  · exact exists_rootedArc_midpoint_ordered x y hxy
  · obtain ⟨m, hm₁, hm₂⟩ := exists_rootedArc_midpoint_ordered y x hyx
    exact ⟨m, by simpa only [rootedArcDist_comm] using hm₂,
      by simpa only [rootedArcDist_comm] using hm₁⟩

private theorem dist_midpoint_le_of_fourPoint {Z : Type*} [MetricSpace Z]
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint Z)
    {x y x' y' m m' : Z}
    (hm₁ : dist x m = dist x y / 2) (hm₂ : dist m y = dist x y / 2)
    (hn₁ : dist x' m' = dist x' y' / 2) (hn₂ : dist m' y' = dist x' y' / 2)
    {ε : ℝ} (hx : dist x x' ≤ ε) (hy : dist y y' ≤ ε) :
    dist m m' ≤ 2 * ε := by
  have hxy : dist x' y' ≤ dist x y + 2 * ε := by
    calc
      dist x' y' ≤ dist x' x + dist x y + dist y y' := dist_triangle4 _ _ _ _
      _ ≤ dist x y + 2 * ε := by rw [dist_comm x' x]; linarith
  have hny : dist m' y ≤ dist x y / 2 + 2 * ε := by
    calc
      dist m' y ≤ dist m' y' + dist y' y := dist_triangle _ _ _
      _ = dist x' y' / 2 + dist y y' := by rw [hn₂, dist_comm y' y]
      _ ≤ dist x y / 2 + 2 * ε := by linarith
  have hnx : dist m' x ≤ dist x y / 2 + 2 * ε := by
    calc
      dist m' x ≤ dist m' x' + dist x' x := dist_triangle _ _ _
      _ = dist x' y' / 2 + dist x x' := by rw [dist_comm m' x', hn₁, dist_comm x' x]
      _ ≤ dist x y / 2 + 2 * ε := by linarith
  have hmx : dist m x = dist x y / 2 := by rwa [dist_comm]
  have h := h4 m m' x y
  rcases max_cases (dist m x + dist m' y) (dist m y + dist m' x) with hmax | hmax
  · rw [hmax.1] at h
    linarith
  · rw [hmax.1] at h
    linarith

/-- Glued arcs supply midpoints, preserved by completion ([KortchemskiThevenin2023], §2). -/
theorem hasMidpoints_rootedArcCompletion (A : RootedFourPointArray) :
    BGW.ContinuumTrees.RealTree.HasMidpoints (RootedArcCompletion A) := by
  intro x y
  have hxmem : x ∈ closure (range (@rootedArcToCompletion A)) := by
    rw [(denseRange_rootedArcToCompletion A).closure_eq]
    exact mem_univ x
  have hymem : y ∈ closure (range (@rootedArcToCompletion A)) := by
    rw [(denseRange_rootedArcToCompletion A).closure_eq]
    exact mem_univ y
  obtain ⟨ux, huxmem, hux⟩ := mem_closure_iff_seq_limit.mp hxmem
  obtain ⟨uy, huymem, huy⟩ := mem_closure_iff_seq_limit.mp hymem
  choose ax hax using huxmem
  choose ay hay using huymem
  have hxa : Tendsto (fun n ↦ rootedArcToCompletion (ax n)) atTop (𝓝 x) := by
    simpa only [hax] using hux
  have hya : Tendsto (fun n ↦ rootedArcToCompletion (ay n)) atTop (𝓝 y) := by
    simpa only [hay] using huy
  choose m hm₁ hm₂ using fun n ↦ exists_rootedArc_midpoint (ax n) (ay n)
  let M : ℕ → RootedArcCompletion A := fun n ↦ rootedArcToCompletion (m n)
  have hm₁' (n : ℕ) : dist (rootedArcToCompletion (ax n)) (M n) =
      dist (rootedArcToCompletion (ax n)) (rootedArcToCompletion (ay n)) / 2 := by
    simpa only [M, dist_rootedArcToCompletion] using hm₁ n
  have hm₂' (n : ℕ) : dist (M n) (rootedArcToCompletion (ay n)) =
      dist (rootedArcToCompletion (ax n)) (rootedArcToCompletion (ay n)) / 2 := by
    simpa only [M, dist_rootedArcToCompletion] using hm₂ n
  have hM : CauchySeq M := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨Nx, hNx⟩ := Metric.cauchySeq_iff.1 hxa.cauchySeq (ε / 8) (by positivity)
    obtain ⟨Ny, hNy⟩ := Metric.cauchySeq_iff.1 hya.cauchySeq (ε / 8) (by positivity)
    refine ⟨max Nx Ny, fun a ha b hb ↦ ?_⟩
    have hx : dist (rootedArcToCompletion (ax a)) (rootedArcToCompletion (ax b)) < ε / 8 :=
      hNx a ((le_max_left _ _).trans ha) b ((le_max_left _ _).trans hb)
    have hy : dist (rootedArcToCompletion (ay a)) (rootedArcToCompletion (ay b)) < ε / 8 :=
      hNy a ((le_max_right _ _).trans ha) b ((le_max_right _ _).trans hb)
    have hle := dist_midpoint_le_of_fourPoint (fourPoint_rootedArcCompletion A)
      (hm₁' a) (hm₂' a) (hm₁' b) (hm₂' b) hx.le hy.le
    exact hle.trans_lt (by linarith)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hM
  refine ⟨z, ?_, ?_⟩
  · apply tendsto_nhds_unique (hxa.dist hz)
    have ht := (hxa.dist hya).div_const 2
    exact ht.congr' (Eventually.of_forall fun n ↦ (hm₁' n).symm)
  · apply tendsto_nhds_unique (hz.dist hya)
    have ht := (hxa.dist hya).div_const 2
    exact ht.congr' (Eventually.of_forall fun n ↦ (hm₂' n).symm)

/-- The completed rooted arc realization is a real tree, via
`RealTree.isRealTree_of_fourPoint` ([KortchemskiThevenin2023], §2). -/
theorem isRealTree_rootedArcCompletion (A : RootedFourPointArray) :
    BGW.ContinuumTrees.RealTree.IsRealTree (RootedArcCompletion A) := by
  exact BGW.ContinuumTrees.RealTree.isRealTree_of_fourPoint
    (fourPoint_rootedArcCompletion A) (hasMidpoints_rootedArcCompletion A)

end BGW.MetricMeasure
