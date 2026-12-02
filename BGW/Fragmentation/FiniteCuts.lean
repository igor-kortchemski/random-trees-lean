/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.ReducedTree
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Connected.PathConnected

import BGW.Fragmentation.FiniteCutsAux
import BGW.Fragmentation.FiniteCutsAux2

/-!
Deterministic finite cuts on finite real-tree spans are represented by strict interior offsets on
successive sticks attached at the nearest point of the preceding span, as in
[CurienDuquesneKortchemskiManolescu2015]. Raw matrix formulas define heights, distances, survival
and segment avoidance. Finite families of offsets have open and measurable validity loci. Realized
cuts belong to the finite span, their formula is the actual metric distance, and deleting them
gives exact path and connected components on surviving samples. One-step restriction preserves
old cuts, connectivity and branch-point projection characterizations.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.Fragmentation.FiniteCuts

open BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure

/-! ## §A. Raw matrix formulas with free offsets -/
/-- The root-based Gromov product of a stick's new sample `i.succ` and a sample `j`. -/
noncomputable def rootGromovProduct {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i : Fin n) (j : Fin (n + 1)) : ℝ :=
  (D 0 i.succ + D 0 j - D i.succ j) / 2
/-- Root-radial height of a point at offset `u` from the new sample `i.succ` toward the root. The
offset is free and not validated. -/
def rawCutHeight {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i : Fin n) (u : ℝ) : ℝ :=
  D 0 i.succ - u
/-- Raw distance from the point at offset `u` on stick `k` to sample `j`. On a realized matrix
and a strict interior offset this is the actual distance; on raw matrices no metric is claimed. -/
noncomputable def rawCutDistanceToSample {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (k : Fin n) (u : ℝ) (j : Fin (n + 1)) : ℝ :=
  rawCutHeight D k u + D 0 j -
    2 * min (rawCutHeight D k u) (rootGromovProduct D k j)
/-- Strict avoidance of the closed segment between samples `i` and `j` by the point at offset
`u` on stick `k`. -/
def RawAvoidsCut {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin n) (u : ℝ)
    (i j : Fin (n + 1)) : Prop :=
  D i j < rawCutDistanceToSample D k u i + rawCutDistanceToSample D k u j

/-! ## §B. Strict interior cuts and cut families -/
/-- A strict interior cut on stick `i`, with its offset measured from the new sample `i.succ`
toward the root. On an arbitrary raw matrix the inequalities are only algebraic validity
conditions; their geometric interpretation requires a realized distance matrix. -/
@[ext]
structure StickCut {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin n) where
  /-- Distance travelled from the new sample toward the root. -/
  offset : ℝ
  /-- The cut is not the new sample endpoint. -/
  offset_pos : 0 < offset
  /-- The cut is not the attachment endpoint. -/
  offset_lt_length : offset < stickLength D i

/-- A stick carries a strict interior cut exactly when its length is positive; the offset
`stickLength D i / 2` witnesses the reverse direction. -/
theorem nonempty_stickCut_iff {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ} {i : Fin n} :
    Nonempty (StickCut D i) ↔ 0 < stickLength D i := by
  constructor
  · intro h; exact h.elim fun c ↦ lt_trans c.offset_pos c.offset_lt_length
  · intro h; exact ⟨⟨stickLength D i / 2, by positivity, by linarith⟩⟩
/-- A stick of nonpositive length, in particular a zero-length stick, carries no strict interior
cut. This is a theorem rather than a global instance, so instance search on dependent cut types is
unchanged. -/
theorem isEmpty_stickCut_of_stickLength_nonpos {n : ℕ}
    {D : Fin (n + 1) → Fin (n + 1) → ℝ} {i : Fin n}
    (hi : stickLength D i ≤ 0) : IsEmpty (StickCut D i) := by
  constructor
  intro c
  linarith [c.offset_pos, c.offset_lt_length]
/-- Finite deterministic cuts, independently indexed by the stick carrying them. -/
def CutFamily {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) :=
  ∀ i : Fin n, Finset (StickCut D i)
/-- The root-radial height of a cut, with the offset oriented from new sample toward root. -/
def cutHeight {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ} {i : Fin n}
    (c : StickCut D i) : ℝ :=
  rawCutHeight D i c.offset
/-- The raw-matrix expression for the distance from a cut to a sample. On realized matrices it is
nonnegative and is the actual distance to `cutPoint`; on raw matrices no metric is claimed. -/
noncomputable def cutDistanceToSample {n : ℕ}
    {D : Fin (n + 1) → Fin (n + 1) → ℝ} {i : Fin n}
    (c : StickCut D i) (j : Fin (n + 1)) : ℝ :=
  rawCutDistanceToSample D i c.offset j
/-- One cut strictly avoids the closed segment between two samples. In a realized matrix this
strict triangle inequality is equivalent to nonmembership in the segment. -/
def AvoidsCut {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ} {k : Fin n}
    (c : StickCut D k) (i j : Fin (n + 1)) : Prop :=
  RawAvoidsCut D k c.offset i j
/-- The free-offset height at a cut's offset is its height (definitional). -/
theorem rawCutHeight_eq_cutHeight {n : ℕ}
    {D : Fin (n + 1) → Fin (n + 1) → ℝ} {i : Fin n} (c : StickCut D i) :
    rawCutHeight D i c.offset = cutHeight c := by rfl
/-- The free-offset distance at a cut's offset is its distance (definitional). -/
theorem rawCutDistanceToSample_eq {n : ℕ}
    {D : Fin (n + 1) → Fin (n + 1) → ℝ} {i : Fin n} (c : StickCut D i)
    (j : Fin (n + 1)) : rawCutDistanceToSample D i c.offset j = cutDistanceToSample c j := by rfl
/-- Free-offset avoidance at a cut's offset is its avoidance (definitional). -/
theorem rawAvoidsCut_iff {n : ℕ}
    {D : Fin (n + 1) → Fin (n + 1) → ℝ} {i : Fin n} (c : StickCut D i)
    (j k : Fin (n + 1)) : RawAvoidsCut D i c.offset j k ↔ AvoidsCut c j k := by rfl
/-- A sample survives exactly when no cut has zero algebraic distance to it. -/
def SampleSurvives {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    (C : CutFamily D) (j : Fin (n + 1)) : Prop :=
  ∀ i (c : StickCut D i), c ∈ C i → cutDistanceToSample c j ≠ 0
/-- Every cut avoids the closed segment between two raw sample indices. This relation is not
claimed to be transitive on arbitrary matrices. -/
def SegmentAvoids {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    (C : CutFamily D) (i j : Fin (n + 1)) : Prop :=
  ∀ k (c : StickCut D k), c ∈ C k → AvoidsCut c i j
/-- The family with no cuts. -/
def emptyCutFamily {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) : CutFamily D :=
  fun _ ↦ ∅
/-- The empty family has no cut on any stick. -/
@[simp] theorem emptyCutFamily_apply {n : ℕ}
    (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin n) :
    emptyCutFamily D i = ∅ := by rfl
/-- With no cuts, every raw sample survives. -/
@[simp] theorem sampleSurvives_empty {n : ℕ}
    (D : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    SampleSurvives (emptyCutFamily D) j := by intro i c hc; simp at hc
/-- With no cuts, every raw index pair avoids all cuts. -/
@[simp] theorem segmentAvoids_empty {n : ℕ}
    (D : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    SegmentAvoids (emptyCutFamily D) i j := by
  intro k c hc
  simp at hc
/-- The cut family whose cuts on stick `k` are the strictly interior offsets in `U k`. Offsets
outside `(0, stickLength D k)` are discarded. -/
noncomputable def cutFamilyOfOffsets {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (U : Fin n → Finset ℝ) : CutFamily D := by
  classical
  exact fun k ↦ ((U k).subtype fun u ↦ 0 < u ∧ u < stickLength D k).map
    ⟨fun u ↦ ⟨u.1, u.2.1, u.2.2⟩,
      fun a b hab ↦ Subtype.ext (congrArg StickCut.offset hab)⟩
/-- A cut belongs to `cutFamilyOfOffsets D U` exactly when its offset belongs to `U`; validity
is automatic for a `StickCut`. -/
@[simp] theorem mem_cutFamilyOfOffsets {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    {U : Fin n → Finset ℝ} {k : Fin n} (c : StickCut D k) :
    c ∈ cutFamilyOfOffsets D U k ↔ c.offset ∈ U k := by
  classical
  simp [cutFamilyOfOffsets, StickCut.ext_iff]
  constructor
  · rintro ⟨a, ha, _, h⟩; exact h ▸ ha
  · intro h; exact ⟨c.offset, h, ⟨c.offset_pos, c.offset_lt_length⟩, rfl⟩

/-! ## §C. Open and measurable raw relations -/
/-- Raw cut height is continuous in the matrix entries. -/
theorem continuous_rawCutHeight {n : ℕ} (i : Fin n) (u : ℝ) :
    Continuous (fun D : Fin (n + 1) → Fin (n + 1) → ℝ ↦ rawCutHeight D i u) := by
  unfold rawCutHeight
  fun_prop
/-- Raw cut-to-sample distance is continuous in the matrix entries. -/
theorem continuous_rawCutDistanceToSample {n : ℕ} (k : Fin n) (u : ℝ)
    (j : Fin (n + 1)) :
    Continuous (fun D : Fin (n + 1) → Fin (n + 1) → ℝ ↦
      rawCutDistanceToSample D k u j) := by
  unfold rawCutDistanceToSample rootGromovProduct rawCutHeight
  fun_prop
/-- Raw cut-to-sample distance is jointly continuous in the matrix and the offset. -/
theorem continuous_rawCutDistanceToSample_prod {n : ℕ} (k : Fin n) (j : Fin (n + 1)) :
    Continuous (fun p : (Fin (n + 1) → Fin (n + 1) → ℝ) × ℝ ↦
      rawCutDistanceToSample p.1 k p.2 j) := by
  unfold rawCutDistanceToSample rootGromovProduct rawCutHeight
  fun_prop
/-- Strict interiority of an offset is a jointly open condition on matrix and offset. -/
theorem isOpen_strictInteriorOffset {n : ℕ} (k : Fin n) :
    IsOpen {p : (Fin (n + 1) → Fin (n + 1) → ℝ) × ℝ |
      0 < p.2 ∧ p.2 < stickLength p.1 k} := by
  exact (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd ((continuous_stickLength k).comp continuous_fst))
/-- Strict segment avoidance is jointly open in the matrix and the offset. -/
theorem isOpen_rawAvoidsCut_prod {n : ℕ} (k : Fin n) (i j : Fin (n + 1)) :
    IsOpen {p : (Fin (n + 1) → Fin (n + 1) → ℝ) × ℝ | RawAvoidsCut p.1 k p.2 i j} := by
  apply isOpen_lt
  · fun_prop
  · exact ((continuous_rawCutDistanceToSample_prod k i).add
      (continuous_rawCutDistanceToSample_prod k j))
/-- Strict segment avoidance is an open raw-matrix relation for fixed stick and offset. -/
theorem isOpen_rawAvoidsCut {n : ℕ} (k : Fin n) (u : ℝ) (i j : Fin (n + 1)) :
    IsOpen {D : Fin (n + 1) → Fin (n + 1) → ℝ | RawAvoidsCut D k u i j} := by
  apply isOpen_lt
  · fun_prop
  · exact (continuous_rawCutDistanceToSample k u i).add
      (continuous_rawCutDistanceToSample k u j)
/-- Strict segment avoidance of one cut with fixed stick and offset is measurable in the raw
matrix. Finite offset families are covered by `measurableSet_rawFamilyAvoids`. -/
theorem measurableSet_rawAvoidsCut {n : ℕ} (k : Fin n) (u : ℝ) (i j : Fin (n + 1)) :
    MeasurableSet {D : Fin (n + 1) → Fin (n + 1) → ℝ | RawAvoidsCut D k u i j} := by
  exact (isOpen_rawAvoidsCut k u i j).measurableSet
/-- Nonzero raw cut-to-sample distance is jointly open in the matrix and the offset. -/
theorem isOpen_rawCutDistanceToSample_ne_zero_prod {n : ℕ} (k : Fin n) (j : Fin (n + 1)) :
    IsOpen {p : (Fin (n + 1) → Fin (n + 1) → ℝ) × ℝ |
      rawCutDistanceToSample p.1 k p.2 j ≠ 0} := by
  exact isOpen_ne_fun (continuous_rawCutDistanceToSample_prod k j) continuous_const
/-- Nonzero raw cut-to-sample distance is open in the matrix entries. -/
theorem isOpen_rawCutDistanceToSample_ne_zero {n : ℕ} (k : Fin n) (u : ℝ)
    (j : Fin (n + 1)) :
    IsOpen {D : Fin (n + 1) → Fin (n + 1) → ℝ | rawCutDistanceToSample D k u j ≠ 0} := by
  exact isOpen_ne_fun (continuous_rawCutDistanceToSample k u j) continuous_const
/-- Nonzero raw cut-to-sample distance is measurable in the matrix entries. -/
theorem measurableSet_rawCutDistanceToSample_ne_zero {n : ℕ} (k : Fin n) (u : ℝ)
    (j : Fin (n + 1)) : MeasurableSet
      {D : Fin (n + 1) → Fin (n + 1) → ℝ | rawCutDistanceToSample D k u j ≠ 0} := by
  exact (isOpen_rawCutDistanceToSample_ne_zero k u j).measurableSet
/-- Valid-and-avoiding locus of a fixed finite offset family: every offset in `U k` is strictly
interior to stick `k` and avoids the segment between samples `i` and `j`. -/
def RawFamilyAvoids {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) (U : Fin n → Finset ℝ)
    (i j : Fin (n + 1)) : Prop :=
  ∀ k, ∀ u ∈ U k, 0 < u ∧ u < stickLength D k ∧ RawAvoidsCut D k u i j
/-- Valid-and-surviving locus of a fixed finite offset family: every offset in `U k` is strictly
interior to stick `k` and has nonzero raw distance to sample `j`. -/
def RawFamilySurvives {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) (U : Fin n → Finset ℝ)
    (j : Fin (n + 1)) : Prop :=
  ∀ k, ∀ u ∈ U k, 0 < u ∧ u < stickLength D k ∧ rawCutDistanceToSample D k u j ≠ 0
/-- The finite-family avoidance locus is open in the raw matrix. -/
theorem isOpen_rawFamilyAvoids {n : ℕ} (U : Fin n → Finset ℝ) (i j : Fin (n + 1)) :
    IsOpen {D : Fin (n + 1) → Fin (n + 1) → ℝ | RawFamilyAvoids D U i j} := by
  simp only [RawFamilyAvoids, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro k
  apply isOpen_biInter_finset
  intro u hu
  exact isOpen_const.and ((isOpen_lt continuous_const
    (continuous_stickLength k)).and (isOpen_rawAvoidsCut k u i j))
/-- The finite-family avoidance locus is measurable in the raw matrix. -/
theorem measurableSet_rawFamilyAvoids {n : ℕ} (U : Fin n → Finset ℝ) (i j : Fin (n + 1)) :
    MeasurableSet {D : Fin (n + 1) → Fin (n + 1) → ℝ | RawFamilyAvoids D U i j} := by
  exact (isOpen_rawFamilyAvoids U i j).measurableSet
/-- The finite-family survival locus is open in the raw matrix. -/
theorem isOpen_rawFamilySurvives {n : ℕ} (U : Fin n → Finset ℝ) (j : Fin (n + 1)) :
    IsOpen {D : Fin (n + 1) → Fin (n + 1) → ℝ | RawFamilySurvives D U j} := by
  simp only [RawFamilySurvives, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro k
  apply isOpen_biInter_finset
  intro u hu
  exact isOpen_const.and ((isOpen_lt continuous_const
    (continuous_stickLength k)).and (isOpen_rawCutDistanceToSample_ne_zero k u j))
/-- The finite-family survival locus is measurable in the raw matrix. -/
theorem measurableSet_rawFamilySurvives {n : ℕ} (U : Fin n → Finset ℝ) (j : Fin (n + 1)) :
    MeasurableSet {D : Fin (n + 1) → Fin (n + 1) → ℝ | RawFamilySurvives D U j} := by
  exact (isOpen_rawFamilySurvives U j).measurableSet
/-- The avoidance locus is validity of all offsets together with `SegmentAvoids` for the family
built from them. -/
theorem rawFamilyAvoids_iff {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (U : Fin n → Finset ℝ) (i j : Fin (n + 1)) :
    RawFamilyAvoids D U i j ↔
      (∀ k, ∀ u ∈ U k, 0 < u ∧ u < stickLength D k) ∧
        SegmentAvoids (cutFamilyOfOffsets D U) i j := by
  constructor
  · intro h
    refine ⟨fun k u hu ↦ ⟨(h k u hu).1, (h k u hu).2.1⟩, ?_⟩
    intro k c hc
    exact (h k c.offset ((mem_cutFamilyOfOffsets c).mp hc)).2.2
  · rintro ⟨hv, h⟩ k u hu
    have hu' := hv k u hu
    let c : StickCut D k := ⟨u, hu'.1, hu'.2⟩
    exact ⟨hu'.1, hu'.2, h k c ((mem_cutFamilyOfOffsets c).mpr hu)⟩
/-- The survival locus is validity of all offsets together with `SampleSurvives` for the family
built from them. -/
theorem rawFamilySurvives_iff {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (U : Fin n → Finset ℝ) (j : Fin (n + 1)) :
    RawFamilySurvives D U j ↔
      (∀ k, ∀ u ∈ U k, 0 < u ∧ u < stickLength D k) ∧
        SampleSurvives (cutFamilyOfOffsets D U) j := by
  constructor
  · intro h
    refine ⟨fun k u hu ↦ ⟨(h k u hu).1, (h k u hu).2.1⟩, ?_⟩
    intro k c hc
    exact (h k c.offset ((mem_cutFamilyOfOffsets c).mp hc)).2.2
  · rintro ⟨hv, h⟩ k u hu
    have hu' := hv k u hu
    let c : StickCut D k := ⟨u, hu'.1, hu'.2⟩
    exact ⟨hu'.1, hu'.2, h k c ((mem_cutFamilyOfOffsets c).mpr hu)⟩

/-! ## §D. One-step raw restriction -/
/-- Entrywise restriction of a raw matrix by dropping its newest row and column. -/
def restrictMatrix {n : ℕ} (D : Fin (n + 2) → Fin (n + 2) → ℝ) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  fun i j ↦ D i.castSucc j.castSucc

@[simp] theorem restrictMatrix_apply {n : ℕ}
    (D : Fin (n + 2) → Fin (n + 2) → ℝ) (i j : Fin (n + 1)) :
    restrictMatrix D i j = D i.castSucc j.castSucc := by rfl
/-- Dropping the newest row and column preserves every old stick length, including zero sticks. -/
theorem stickLength_restrictMatrix {n : ℕ}
    (D : Fin (n + 2) → Fin (n + 2) → ℝ) (i : Fin n) :
    stickLength (restrictMatrix D) i = stickLength D i.castSucc := by rfl
/-- Transport an old-stick cut to the one-step restriction, preserving its exact offset. -/
def restrictStickCut {n : ℕ} {D : Fin (n + 2) → Fin (n + 2) → ℝ} {i : Fin n}
    (c : StickCut D i.castSucc) : StickCut (restrictMatrix D) i where
  offset := c.offset
  offset_pos := c.offset_pos
  offset_lt_length := by
    rw [stickLength_restrictMatrix]
    exact c.offset_lt_length

@[simp] theorem restrictStickCut_offset {n : ℕ}
    {D : Fin (n + 2) → Fin (n + 2) → ℝ} {i : Fin n} (c : StickCut D i.castSucc) :
    (restrictStickCut c).offset = c.offset := by rfl
/-- Transport of old-stick cuts is injective, since a cut is determined by its offset. -/
theorem restrictStickCut_injective {n : ℕ} {D : Fin (n + 2) → Fin (n + 2) → ℝ} (i : Fin n) :
    Function.Injective (restrictStickCut (D := D) (i := i)) := by
  intro a b hab
  ext
  exact congrArg (fun d : StickCut (restrictMatrix D) i ↦ d.offset) hab
/-- Restrict a family by retaining all old-stick cuts and discarding all newest-stick cuts. -/
def restrictCutFamily {n : ℕ} {D : Fin (n + 2) → Fin (n + 2) → ℝ}
    (C : CutFamily D) : CutFamily (restrictMatrix D) :=
  fun i ↦ (C i.castSucc).map ⟨restrictStickCut, restrictStickCut_injective i⟩
/-- Membership after restriction is exactly transport of membership in the corresponding old
stick; there is no contribution from `Fin.last n`. -/
theorem mem_restrictCutFamily {n : ℕ} {D : Fin (n + 2) → Fin (n + 2) → ℝ}
    (C : CutFamily D) {i : Fin n} (c : StickCut (restrictMatrix D) i) :
    c ∈ restrictCutFamily C i ↔
      ∃ d ∈ C i.castSucc, restrictStickCut d = c := by
  classical
  simp [restrictCutFamily, eq_comm]

@[simp] theorem cutHeight_restrictStickCut {n : ℕ}
    {D : Fin (n + 2) → Fin (n + 2) → ℝ} {i : Fin n} (c : StickCut D i.castSucc) :
    cutHeight (restrictStickCut c) = cutHeight c := by rfl

@[simp] theorem cutDistanceToSample_restrictStickCut {n : ℕ}
    {D : Fin (n + 2) → Fin (n + 2) → ℝ} {i : Fin n} (c : StickCut D i.castSucc)
    (j : Fin (n + 1)) :
    cutDistanceToSample (restrictStickCut c) j = cutDistanceToSample c j.castSucc := by rfl
/-- Survival for the restricted family means that every retained old-stick cut has nonzero
distance to the old sample in the original matrix. Newest-stick cuts do not appear; the split
including them is `sampleSurvives_iff_restrict_and_last`. -/
theorem sampleSurvives_restrict_iff {n : ℕ} {D : Fin (n + 2) → Fin (n + 2) → ℝ}
    (C : CutFamily D) (j : Fin (n + 1)) :
    SampleSurvives (restrictCutFamily C) j ↔
      ∀ i : Fin n, ∀ c : StickCut D i.castSucc, c ∈ C i.castSucc →
        cutDistanceToSample c j.castSucc ≠ 0 := by
  constructor
  · intro h i c hc; exact h i (restrictStickCut c) (by simp [restrictCutFamily, hc])
  · intro h i c hc
    obtain ⟨d, hd, rfl⟩ := (mem_restrictCutFamily C c).mp hc
    exact h i d hd
/-- Survival in the extended family is survival of retained and newest cuts separately. -/
theorem sampleSurvives_iff_restrict_and_last {n : ℕ}
    {D : Fin (n + 2) → Fin (n + 2) → ℝ} (C : CutFamily D) (j : Fin (n + 1)) :
    SampleSurvives C j.castSucc ↔
      (∀ i : Fin n, ∀ c : StickCut D i.castSucc, c ∈ C i.castSucc →
        cutDistanceToSample c j.castSucc ≠ 0) ∧
      (∀ c : StickCut D (Fin.last n), c ∈ C (Fin.last n) →
        cutDistanceToSample c j.castSucc ≠ 0) := by
  constructor
  · intro h; exact ⟨fun i c hc ↦ h i.castSucc c hc, fun c hc ↦ h (Fin.last n) c hc⟩
  · rintro ⟨ho, hl⟩ k
    refine Fin.lastCases (fun c hc ↦ hl c hc) (fun i c hc ↦ ho i c hc) k
/-- Avoidance for the restricted family means that every retained old-stick cut avoids the old
pair in the original matrix. Newest-stick cuts do not appear; the split including them is
`segmentAvoids_iff_restrict_and_last`. -/
theorem segmentAvoids_restrict_iff {n : ℕ} {D : Fin (n + 2) → Fin (n + 2) → ℝ}
    (C : CutFamily D) (i j : Fin (n + 1)) :
    SegmentAvoids (restrictCutFamily C) i j ↔
      ∀ k : Fin n, ∀ c : StickCut D k.castSucc, c ∈ C k.castSucc →
        AvoidsCut c i.castSucc j.castSucc := by
  constructor
  · intro h i c hc; exact h i (restrictStickCut c) (by simp [restrictCutFamily, hc])
  · intro h i c hc
    obtain ⟨d, hd, rfl⟩ := (mem_restrictCutFamily C c).mp hc
    exact h i d hd
/-- Extended avoidance is avoidance of retained and newest cuts separately. -/
theorem segmentAvoids_iff_restrict_and_last {n : ℕ}
    {D : Fin (n + 2) → Fin (n + 2) → ℝ} (C : CutFamily D) (i j : Fin (n + 1)) :
    SegmentAvoids C i.castSucc j.castSucc ↔
      (∀ k : Fin n, ∀ c : StickCut D k.castSucc, c ∈ C k.castSucc →
        AvoidsCut c i.castSucc j.castSucc) ∧
      (∀ c : StickCut D (Fin.last n), c ∈ C (Fin.last n) →
        AvoidsCut c i.castSucc j.castSucc) := by
  constructor
  · intro h; exact ⟨fun i c hc ↦ h i.castSucc c hc, fun c hc ↦ h (Fin.last n) c hc⟩
  · rintro ⟨ho, hl⟩ k
    refine Fin.lastCases (fun c hc ↦ hl c hc) (fun i c hc ↦ ho i c hc) k

/-! ## §E. Metric-only facts on realized matrices -/

variable {X : Type*} [MetricSpace X]
/-- On a realized matrix, the raw root Gromov product is Mathlib's Gromov product based at the
root sample. -/
theorem rootGromovProduct_distanceMatrix {n : ℕ} (x : Fin (n + 1) → X) (i : Fin n)
    (j : Fin (n + 1)) :
    rootGromovProduct (distanceMatrix (n + 1) x) i j =
      Metric.gromovProduct (x 0) (x i.succ) (x j) := by
  simp only [rootGromovProduct, distanceMatrix, Metric.gromovProduct_eq]
/-- A realized stick is bounded by its new sample's distance to any prefix sample. -/
theorem stickLength_le_dist_prefix {n : ℕ} (x : Fin (n + 1) → X) (i : Fin n)
    (j : Fin (i.val + 1)) :
    stickLength (distanceMatrix (n + 1) x) i ≤ dist (x i.succ) (prefixSample x i j) := by
  rw [stickLength]
  have h := Finset.inf'_le (s := (Finset.univ : Finset
    (Fin (i.val + 1) × Fin (i.val + 1)))) (f := fun p ↦
    (distanceMatrix (n + 1) x i.succ
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1) +
    distanceMatrix (n + 1) x i.succ
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2) -
    distanceMatrix (n + 1) x
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1)
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2)) / 2)
    (Finset.mem_univ (j, j))
  refine h.trans_eq ?_
  simp only [distanceMatrix, prefixSample, Fin.take_apply, dist_self, sub_zero]
  ring
/-- Cut heights are positive on a realized matrix, because the stick length is at most the
distance from the new sample to the root. -/
theorem cutHeight_pos {n : ℕ} (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) :
    0 < cutHeight c := by
  have hle : stickLength (distanceMatrix (n + 1) x) i ≤ dist (x i.succ) (x 0) := by
    have h0 : prefixSample x i 0 = x 0 := by
      apply congrArg x
      apply Fin.ext
      rfl
    rw [← h0]
    exact stickLength_le_dist_prefix x i 0
  change 0 < dist (x 0) (x i.succ) - c.offset
  have hc := c.offset_lt_length
  rw [dist_comm] at hle
  linarith
/-- Raw cut-to-sample distances are nonnegative on a realized matrix: the root Gromov product is
at most `D 0 j`. -/
theorem cutDistanceToSample_nonneg {n : ℕ} (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) (j : Fin (n + 1)) :
    0 ≤ cutDistanceToSample c j := by
  have hh := (cutHeight_pos x c).le
  have hg := Metric.gromovProduct_le_dist_right (x 0) (x i.succ) (x j)
  rw [← rootGromovProduct_distanceMatrix] at hg
  change cutHeight c + dist (x 0) (x j) -
    2 * min (cutHeight c) (rootGromovProduct (distanceMatrix (n + 1) x) i j) ≥ 0
  have hm₁ := min_le_left (cutHeight c) (rootGromovProduct (distanceMatrix (n + 1) x) i j)
  have hm₂ := min_le_right (cutHeight c) (rootGromovProduct (distanceMatrix (n + 1) x) i j)
  linarith

private theorem cutDistance_eq_zero_iff {n : ℕ} (x : Fin (n + 1) → X) {i : Fin n}
    (c : StickCut (distanceMatrix (n + 1) x) i) (j : Fin (n + 1)) :
    cutDistanceToSample c j = 0 ↔
      cutHeight c = dist (x 0) (x j) ∧ c.offset = dist (x i.succ) (x j) := by
  let a := dist (x 0) (x i.succ)
  let r := dist (x 0) (x j)
  let s := dist (x i.succ) (x j)
  change (a - c.offset) + r - 2 * min (a - c.offset) ((a + r - s) / 2) = 0 ↔
    a - c.offset = r ∧ c.offset = s
  have hg : (a + r - s) / 2 ≤ r := by
    have h := Metric.gromovProduct_le_dist_right (x 0) (x i.succ) (x j)
    simpa only [a, r, s, Metric.gromovProduct_eq] using h
  exact radialDistance_eq_zero_iff hg
/-- On a realized matrix, raw survival is positivity of every cut-to-sample distance. -/
theorem sampleSurvives_iff_forall_pos {n : ℕ} (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (j : Fin (n + 1)) :
    SampleSurvives C j ↔
      ∀ i (c : StickCut (distanceMatrix (n + 1) x) i), c ∈ C i →
        0 < cutDistanceToSample c j := by
  constructor
  · intro h i c hc; exact lt_of_le_of_ne (cutDistanceToSample_nonneg x c j) (Ne.symm (h i c hc))
  · intro h i c hc; exact (h i c hc).ne'
/-- The root survives every strict finite-cut family on a realized matrix. -/
theorem sampleSurvives_root {n : ℕ} (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) : SampleSurvives C 0 := by
  intro i c hc hz
  have h := ((cutDistance_eq_zero_iff x c 0).mp hz).1
  simp only [dist_self] at h
  linarith [cutHeight_pos x c]
/-- Repeated samples have exactly the same survival status. -/
theorem sampleSurvives_congr {n : ℕ} (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) {i j : Fin (n + 1)}
    (hij : x i = x j) : SampleSurvives C i ↔ SampleSurvives C j := by
  simp [SampleSurvives, cutDistanceToSample, rawCutDistanceToSample,
    rootGromovProduct, rawCutHeight, distanceMatrix, hij]

private theorem cutDistance_ne_zero_of_avoidsCut_left {n : ℕ} (x : Fin (n + 1) → X)
    {k : Fin n} (c : StickCut (distanceMatrix (n + 1) x) k) {i j : Fin (n + 1)}
    (hij : AvoidsCut c i j) : cutDistanceToSample c i ≠ 0 := by
  intro hi
  have hz := (cutDistance_eq_zero_iff x c i).mp hi
  change dist (x i) (x j) < cutDistanceToSample c i + cutDistanceToSample c j at hij
  rw [hi, zero_add] at hij
  unfold cutDistanceToSample rawCutDistanceToSample rawCutHeight rootGromovProduct at hij
  simp only [distanceMatrix] at hij
  unfold cutHeight rawCutHeight at hz
  simp only [distanceMatrix] at hz
  exact not_lt_radialDistance_of_eq hz.1 hz.2 hij
/-- If one cut strictly avoids the segment between two samples on a realized matrix, its
distance to each endpoint is nonzero. This concerns a single cut, not survival in a family. -/
theorem cutDistanceToSample_ne_zero_of_avoidsCut {n : ℕ}
    (x : Fin (n + 1) → X) {k : Fin n} (c : StickCut (distanceMatrix (n + 1) x) k)
    {i j : Fin (n + 1)} (hij : AvoidsCut c i j) :
    cutDistanceToSample c i ≠ 0 ∧ cutDistanceToSample c j ≠ 0 := by
  have hsymm : AvoidsCut c j i := by
    simpa [AvoidsCut, RawAvoidsCut, distanceMatrix, dist_comm, add_comm] using hij
  exact ⟨cutDistance_ne_zero_of_avoidsCut_left x c hij,
    cutDistance_ne_zero_of_avoidsCut_left x c hsymm⟩
/-- Matrix restriction is exactly sampled-distance restriction by `Fin.init`; repeated samples
are retained. -/
theorem restrictMatrix_distanceMatrix {n : ℕ} (x : Fin (n + 2) → X) :
    restrictMatrix (distanceMatrix (n + 2) x) = distanceMatrix (n + 1) (Fin.init x) := by rfl
/-- **One-step survival coherence.** Newest-stick cuts never remove old samples, since the
newest stick length is at most the newest sample's distance to each old sample. Old survival is
therefore unchanged by retaining old cuts and discarding the newest stick. -/
theorem sampleSurvives_restrictCutFamily_iff {n : ℕ} (x : Fin (n + 2) → X)
    (C : CutFamily (distanceMatrix (n + 2) x)) (j : Fin (n + 1)) :
    SampleSurvives (restrictCutFamily C) j ↔ SampleSurvives C j.castSucc := by
  rw [sampleSurvives_restrict_iff, sampleSurvives_iff_restrict_and_last]
  symm
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_⟩
    intro c hc hz
    have ho := ((cutDistance_eq_zero_iff x c j.castSucc).mp hz).2
    change c.offset = dist (x (Fin.last (n + 1))) (x j.castSucc) at ho
    have hle := stickLength_le_dist_prefix x (Fin.last n) j
    change stickLength (distanceMatrix (n + 2) x) (Fin.last n) ≤
      dist (x (Fin.last (n + 1))) (x j.castSucc) at hle
    linarith [c.offset_lt_length]

/-! ## §F. Realized cut points and distance interpretation -/

omit [MetricSpace X] in
/-- The prefix ending at the last old index is `Fin.init`. -/
theorem prefixSample_last {n : ℕ} (x : Fin (n + 2) → X) :
    prefixSample x (Fin.last n) = Fin.init x := by funext i; rfl
/-- The span projection of `z` lies between `z` and every point of the span. -/
theorem dist_eq_dist_spanProjection_add_dist {m : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (y : Fin (m + 1) → X) (z : X) {q : X}
    (hq : q ∈ span y) :
    dist z q = dist z (spanProjection h4 hseg y z) + dist (spanProjection h4 hseg y z) q := by
  exact BGW.ContinuumTrees.RealTree.dist_eq_dist_spanProjection_add_dist h4 hseg y z hq
/-- The point at offset `c.offset` from the new sample along its geodesic to the previous-span
projection. The choice of segment is implementation-only under `FourPoint X`. -/
noncomputable def cutPoint {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) : X :=
  Classical.choose (hseg (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ))
    (dist (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ) - c.offset)
/-- A realized cut lies on its stick's attachment-to-sample segment. -/
theorem cutPoint_mem_segment {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) :
    cutPoint h4 hseg x c ∈
      segment (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ) := by
  apply choose_mem_segment h4
  rw [dist_projection_newSample]
  exact sub_offset_mem_Icc c.offset_pos.le c.offset_lt_length.le
/-- Every realized cut belongs to the full finite span. -/
theorem cutPoint_mem_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) :
    cutPoint h4 hseg x c ∈ span x := by
  apply segment_subset_span h4 hseg x
    (span_prefix_subset_span x i (spanProjection_mem h4 hseg (prefixSample x i) (x i.succ)))
    (sample_mem_span x i.succ)
  exact cutPoint_mem_segment h4 hseg x c
/-- The oriented coordinate is recovered as distance from the new sample to the cut. -/
@[simp] theorem dist_newSample_cutPoint {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) :
    dist (x i.succ) (cutPoint h4 hseg x c) = c.offset := by
  apply dist_choose_of_offset
  rw [dist_projection_newSample]
  exact sub_offset_mem_Icc c.offset_pos.le c.offset_lt_length.le
/-- Distance from the attachment to the cut is the remaining stick length. -/
theorem dist_projection_cutPoint {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) :
    dist (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (cutPoint h4 hseg x c) =
      stickLength (distanceMatrix (n + 1) x) i - c.offset := by
  unfold cutPoint
  rw [(Classical.choose_spec (hseg _ _)).dist_left]
  · rw [dist_projection_newSample]
  · rw [dist_projection_newSample]
    exact sub_offset_mem_Icc c.offset_pos.le c.offset_lt_length.le
/-- The raw root-height formula is the actual root-to-cut distance. Its positivity is
`cutHeight_pos`. -/
theorem cutHeight_eq_dist_root {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) :
    cutHeight c = dist (x 0) (cutPoint h4 hseg x c) := by
  let p := spanProjection h4 hseg (prefixSample x i) (x i.succ)
  have hp := dist_eq_dist_spanProjection_add_dist h4 hseg (prefixSample x i) (x i.succ)
    (sample_mem_span (prefixSample x i) 0)
  change dist (x i.succ) (x 0) = dist (x i.succ) p + dist p (x 0) at hp
  rw [dist_comm (x i.succ) (x 0), dist_comm (x i.succ) p, dist_comm p (x 0),
    dist_projection_newSample h4 hseg x i] at hp
  have h₁ := dist_triangle (x 0) p (cutPoint h4 hseg x c)
  have h₂ := dist_triangle (x 0) (cutPoint h4 hseg x c) (x i.succ)
  rw [dist_projection_cutPoint h4 hseg x c] at h₁
  rw [dist_comm (cutPoint h4 hseg x c), dist_newSample_cutPoint h4 hseg x c] at h₂
  change dist (x 0) (x i.succ) - c.offset = dist (x 0) (cutPoint h4 hseg x c)
  linarith
/-- **Root-radial distance interpretation.** The raw formula with `min` is exactly the distance
from the realized cut to an arbitrary sample. -/
theorem cutDistanceToSample_distanceMatrix {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) (j : Fin (n + 1)) :
    cutDistanceToSample c j = dist (cutPoint h4 hseg x c) (x j) := by
  have hm : cutPoint h4 hseg x c ∈ segment (x 0) (x i.succ) := by
    rw [mem_segment_iff, ← cutHeight_eq_dist_root h4 hseg x c,
      dist_comm (cutPoint h4 hseg x c), dist_newSample_cutPoint h4 hseg x c]
    simp [cutHeight, rawCutHeight, distanceMatrix]
  change cutHeight c + dist (x 0) (x j) -
    2 * min (cutHeight c) (rootGromovProduct (distanceMatrix (n + 1) x) i j) = _
  rw [cutHeight_eq_dist_root h4 hseg x c, rootGromovProduct_distanceMatrix]
  exact (dist_of_mem_segment h4 hm).symm
/-- A strict cut on a stick is never that stick's new sample. -/
theorem cutPoint_ne_newSample {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i) :
    cutPoint h4 hseg x c ≠ x i.succ := by
  intro h
  have hd := dist_newSample_cutPoint h4 hseg x c
  rw [← h, dist_self] at hd
  linarith [c.offset_pos]
/-- On the real line, the cut is the convex combination at parameter `(L - c.offset) / L` from
the attachment `p` toward the new sample `z`, where `L = dist p z`. Here `L` equals
`stickLength`, which exceeds `c.offset > 0`, so the division is never by zero. -/
theorem cutPoint_eq_affine {n : ℕ} (h4 : FourPoint ℝ)
    (hseg : ∀ a b : ℝ, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → ℝ) {i : Fin n}
    (c : StickCut (distanceMatrix (n + 1) x) i) :
    cutPoint h4 hseg x c =
      spanProjection h4 hseg (prefixSample x i) (x i.succ) +
        ((dist (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ) - c.offset) /
            dist (spanProjection h4 hseg (prefixSample x i) (x i.succ)) (x i.succ)) *
          (x i.succ - spanProjection h4 hseg (prefixSample x i) (x i.succ)) := by
  let p := spanProjection h4 hseg (prefixSample x i) (x i.succ)
  have hlen := dist_projection_newSample h4 hseg x i
  have hL : 0 < dist p (x i.succ) := by
    linarith [c.offset_pos, c.offset_lt_length]
  apply eq_affine_of_dist_real hL rfl
  · exact (dist_projection_cutPoint h4 hseg x c).trans
      (congrArg (· - c.offset) hlen.symm)
  · exact dist_newSample_cutPoint h4 hseg x c

/-! ## §G. Cut spans and exact connected components -/

/-- The finite set of realized cut points. -/
def cutSet {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) : Set X :=
  {z | ∃ i : Fin n, ∃ c : StickCut (distanceMatrix (n + 1) x) i,
    c ∈ C i ∧ z = cutPoint h4 hseg x c}

/-- The finite sampled span with all cut points deleted. -/
def cutSpan {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) : Set X :=
  span x \ cutSet h4 hseg x C

/-- Only finitely many points are deleted, including on repeated samples and zero sticks. -/
theorem finite_cutSet {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) : (cutSet h4 hseg x C).Finite := by
  exact finite_setOf_exists_mem C (fun _ c ↦ cutPoint h4 hseg x c)

/-- Deleting cuts stays inside the original finite span. -/
theorem cutSpan_subset_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) :
    cutSpan h4 hseg x C ⊆ span x := by exact sdiff_subset

/-- Raw survival is exactly membership of the sample in its cut span. -/
theorem sample_mem_cutSpan_iff {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (j : Fin (n + 1)) :
    x j ∈ cutSpan h4 hseg x C ↔ SampleSurvives C j := by
  constructor
  · rintro ⟨hs, hc⟩ i c hmem hz
    apply hc
    have hd : dist (cutPoint h4 hseg x c) (x j) = 0 := by
      rw [← cutDistanceToSample_distanceMatrix h4 hseg x c]
      exact hz
    exact ⟨i, c, hmem, (dist_eq_zero.mp hd).symm⟩
  · intro h
    refine ⟨sample_mem_span x j, ?_⟩
    rintro ⟨i, c, hc, hz⟩
    apply h i c hc
    rw [cutDistanceToSample_distanceMatrix h4 hseg x c, ← hz, dist_self]

/-- A cut strictly avoids a sampled segment exactly when its realized point is off that segment. -/
theorem avoidsCut_iff_not_mem_segment {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {k : Fin n} (c : StickCut (distanceMatrix (n + 1) x) k) (i j : Fin (n + 1)) :
    AvoidsCut c i j ↔ cutPoint h4 hseg x c ∉ segment (x i) (x j) := by
  change dist (x i) (x j) < cutDistanceToSample c i + cutDistanceToSample c j ↔ _
  rw [cutDistanceToSample_distanceMatrix h4 hseg x c,
    cutDistanceToSample_distanceMatrix h4 hseg x c, mem_segment_iff,
    dist_comm (cutPoint h4 hseg x c) (x i), dist_comm (cutPoint h4 hseg x c) (x j)]
  constructor
  · intro h he
    linarith
  · intro h
    have ht := dist_triangle (x i) (cutPoint h4 hseg x c) (x j)
    rw [dist_comm (cutPoint h4 hseg x c) (x j)] at ht
    exact lt_of_le_of_ne ht (Ne.symm h)

/-- Raw finite-family avoidance unfolds to geometric avoidance for every cut. -/
theorem segmentAvoids_iff_forall_not_mem_segment {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i j : Fin (n + 1)) :
    SegmentAvoids C i j ↔
      ∀ k (c : StickCut (distanceMatrix (n + 1) x) k), c ∈ C k →
        cutPoint h4 hseg x c ∉ segment (x i) (x j) := by
  simp only [SegmentAvoids, avoidsCut_iff_not_mem_segment h4 hseg x]

/-- **Exact component comparison.** Two raw indices avoid every cut iff their sample points are
joined in the cut span. This also handles removed endpoints: neither side holds when a segment
endpoint is a deleted cut. -/
theorem segmentAvoids_iff_joinedIn {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i j : Fin (n + 1)) :
    SegmentAvoids C i j ↔ JoinedIn (cutSpan h4 hseg x C) (x i) (x j) := by
  rw [segmentAvoids_iff_forall_not_mem_segment]
  constructor
  · intro h
    apply joinedIn_of_forall_not_mem_segment h4 hseg
      (segment_subset_span h4 hseg x (sample_mem_span x i) (sample_mem_span x j))
    intro z hz
    obtain ⟨k, c, hc, rfl⟩ := hz
    exact h k c hc
  · intro h k c hc hz; exact not_mem_of_joinedIn_diff h4 hseg h hz ⟨k, c, hc, rfl⟩

/-- **Connected-component formulation.** Avoidance is membership of `x j` in the connected
component of `x i` in the cut span. If `x i` is removed, that component is empty and avoidance
fails, so no equivalence on raw matrices is assumed. -/
theorem segmentAvoids_iff_mem_connectedComponentIn {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i j : Fin (n + 1)) :
    SegmentAvoids C i j ↔ x j ∈ connectedComponentIn (cutSpan h4 hseg x C) (x i) := by
  rw [segmentAvoids_iff_forall_not_mem_segment h4 hseg x C i j]
  constructor
  · intro h
    exact mem_connectedComponentIn_of_joinedIn
      ((segmentAvoids_iff_joinedIn h4 hseg x C i j).mp
        ((segmentAvoids_iff_forall_not_mem_segment h4 hseg x C i j).mpr h))
  · intro h k c hc hz
    exact not_mem_connectedComponentIn_diff h4 hz
      (show cutPoint h4 hseg x c ∈ cutSet h4 hseg x C from ⟨k, c, hc, rfl⟩) h

/-- The indices which survive a finite family on a realized matrix. It is reducible, so
`Finite` and `Fintype`-style instances of subtypes of `Fin` apply. -/
abbrev Survivor {n : ℕ} {x : Fin (n + 1) → X}
    (C : CutFamily (distanceMatrix (n + 1) x)) :=
  {j : Fin (n + 1) // SampleSurvives C j}

/-- **Equivalence obligation for `cutSetoid`.** On surviving indices of a realized real-tree
matrix, segment avoidance is reflexive, symmetric and transitive. -/
theorem segmentAvoids_equivalence {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) :
    Equivalence fun a b : Survivor C ↦ SegmentAvoids C a.1 b.1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (segmentAvoids_iff_joinedIn h4 hseg x C a.1 a.1).mpr
      (JoinedIn.refl ((sample_mem_cutSpan_iff h4 hseg x C a.1).mpr a.2))
  · intro a b h
    exact (segmentAvoids_iff_joinedIn h4 hseg x C b.1 a.1).mpr
      ((segmentAvoids_iff_joinedIn h4 hseg x C a.1 b.1).mp h).symm
  · intro a b d hab hbd
    exact (segmentAvoids_iff_joinedIn h4 hseg x C a.1 d.1).mpr
      (((segmentAvoids_iff_joinedIn h4 hseg x C a.1 b.1).mp hab).trans
        ((segmentAvoids_iff_joinedIn h4 hseg x C b.1 d.1).mp hbd))

/-- The geometric component `Setoid` on surviving indices. Its relation is the measurable raw
segment-avoidance relation; the equivalence is `segmentAvoids_equivalence`. -/
def cutSetoid {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) : Setoid (Survivor C) where
  r a b := SegmentAvoids C a.1 b.1
  iseqv := segmentAvoids_equivalence h4 hseg x C

/-- Two survivors agree in the cut `Setoid` exactly when they are joined in the cut span. -/
theorem cutSetoid_r_iff_joinedIn {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i j : Survivor C) :
    (cutSetoid h4 hseg x C).r i j ↔
      JoinedIn (cutSpan h4 hseg x C) (x i.1) (x j.1) := by
  exact segmentAvoids_iff_joinedIn h4 hseg x C i.1 j.1

/-- Two survivors agree in the cut `Setoid` exactly when they lie
in the same connected component of the cut span. -/
theorem cutSetoid_r_iff_mem_connectedComponentIn {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i j : Survivor C) :
    (cutSetoid h4 hseg x C).r i j ↔
      x j.1 ∈ connectedComponentIn (cutSpan h4 hseg x C) (x i.1) := by
  exact segmentAvoids_iff_mem_connectedComponentIn h4 hseg x C i.1 j.1

/-! ## §H. One-step geometric coherence -/

/-- Restricting an old-stick cut does not move its realized point. -/
theorem cutPoint_restrictStickCut {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 2) x) i.castSucc) :
    cutPoint h4 hseg (Fin.init x) (restrictStickCut c) = cutPoint h4 hseg x c := by
  unfold cutPoint
  have hp : prefixSample (Fin.init x) i = prefixSample x i.castSucc := by
    funext j
    rfl
  have hi : Fin.init x i.succ = x i.castSucc.succ := rfl
  simp only [hp, hi, restrictStickCut_offset]
  rfl

/-- A newest-stick cut lies off the old span: attachment belongs to the old span and the strict
interior cut is on the new stick between that attachment and the new sample. -/
theorem newestCut_not_mem_oldSpan {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    (c : StickCut (distanceMatrix (n + 2) x) (Fin.last n)) :
    cutPoint h4 hseg x c ∉ span (Fin.init x) := by
  intro hq
  have hmin := dist_spanProjection_le h4 hseg (Fin.init x) (x (Fin.last (n + 1))) hq
  have hlen := dist_projection_newSample h4 hseg x (Fin.last n)
  rw [prefixSample_last] at hlen
  change dist (spanProjection h4 hseg (Fin.init x) (x (Fin.last (n + 1))))
    (x (Fin.last (n + 1))) = stickLength (distanceMatrix (n + 2) x) (Fin.last n) at hlen
  have hoff := dist_newSample_cutPoint h4 hseg x c
  change dist (x (Fin.last (n + 1))) (cutPoint h4 hseg x c) = c.offset at hoff
  rw [hoff, dist_comm (x (Fin.last (n + 1)))
    (spanProjection h4 hseg (Fin.init x) (x (Fin.last (n + 1)))), hlen] at hmin
  linarith [c.offset_lt_length]

/-- The old cut set after restriction is the old-span part of the extended cut set. All dropped
newest-stick cuts lie outside that old span. -/
theorem cutSet_restrictCutFamily {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    (C : CutFamily (distanceMatrix (n + 2) x)) :
    cutSet h4 hseg (Fin.init x) (restrictCutFamily C) =
      cutSet h4 hseg x C ∩ span (Fin.init x) := by
  classical
  ext z
  constructor
  · rintro ⟨i, d, hd, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (mem_restrictCutFamily C d).mp hd
    refine ⟨⟨i.castSucc, c, hc, ?_⟩, ?_⟩
    · rw [cutPoint_restrictStickCut]
    · rw [cutPoint_restrictStickCut]
      exact cutPoint_mem_span h4 hseg (Fin.init x) (restrictStickCut c)
  · rintro ⟨⟨k, c, hc, rfl⟩, hz⟩
    by_cases hk : k = Fin.last n
    · subst k
      exact (newestCut_not_mem_oldSpan h4 hseg x c hz).elim
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      refine ⟨i, restrictStickCut c, (mem_restrictCutFamily C _).mpr ⟨c, hc, rfl⟩, ?_⟩
      rw [cutPoint_restrictStickCut]

/-- The restricted cut span is exactly the old-span slice of the extended cut span. -/
theorem cutSpan_restrictCutFamily {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    (C : CutFamily (distanceMatrix (n + 2) x)) :
    cutSpan h4 hseg (Fin.init x) (restrictCutFamily C) =
      cutSpan h4 hseg x C ∩ span (Fin.init x) := by
  ext z
  simp only [cutSpan, Set.mem_sdiff, cutSet_restrictCutFamily, mem_inter_iff]
  have hs : span (Fin.init x) ⊆ span x := by
    rw [← prefixSample_last x]
    exact span_prefix_subset_span x (Fin.last n)
  aesop

/-- **One-step path coherence.** Old points are joined after restriction iff they are joined in
the extended cut span. Restricted-to-extended follows from inclusion of cut spans. For the
converse, any joining path contains the unique segment between the two old points, which lies in
the old span and avoids every cut, hence lies in the restricted cut span. -/
theorem joinedIn_restrictCutFamily_iff {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    (C : CutFamily (distanceMatrix (n + 2) x)) (i j : Fin (n + 1)) :
    JoinedIn (cutSpan h4 hseg (Fin.init x) (restrictCutFamily C))
      (Fin.init x i) (Fin.init x j) ↔
    JoinedIn (cutSpan h4 hseg x C) (x i.castSucc) (x j.castSucc) := by
  constructor
  · intro h; exact h.mono (by rw [cutSpan_restrictCutFamily]; exact inter_subset_left)
  · intro h
    apply (segmentAvoids_iff_joinedIn h4 hseg (Fin.init x) (restrictCutFamily C) i j).mp
    apply (segmentAvoids_restrict_iff C i j).mpr
    exact ((segmentAvoids_iff_restrict_and_last C i j).mp
      ((segmentAvoids_iff_joinedIn h4 hseg x C i.castSucc j.castSucc).mpr h)).1

/-- **One-step component coherence.** Raw avoidance/connectivity of old indices is unchanged by
one-step restriction. In particular, a family with only newest-stick cuts preserves every old
pair's previous connectivity. -/
theorem segmentAvoids_restrictCutFamily_iff {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    (C : CutFamily (distanceMatrix (n + 2) x)) (i j : Fin (n + 1)) :
    SegmentAvoids (restrictCutFamily C) i j ↔ SegmentAvoids C i.castSucc j.castSucc := by
  constructor
  · intro h
    apply (segmentAvoids_iff_joinedIn h4 hseg x C i.castSucc j.castSucc).mpr
    apply (joinedIn_restrictCutFamily_iff h4 hseg x C i j).mp
    exact (segmentAvoids_iff_joinedIn h4 hseg (Fin.init x) (restrictCutFamily C) i j).mp h
  · intro h
    apply (segmentAvoids_iff_joinedIn h4 hseg (Fin.init x) (restrictCutFamily C) i j).mpr
    apply (joinedIn_restrictCutFamily_iff h4 hseg x C i j).mpr
    exact (segmentAvoids_iff_joinedIn h4 hseg x C i.castSucc j.castSucc).mp h

/-- **Branch-point attachment, distance form.** The projection of the newest sample onto the old
span is a given old cut exactly when that cut is at distance equal to the newest stick length
from the newest sample. Old cuts lie in the old span, whose nearest point is unique. -/
theorem spanProjection_eq_cutPoint_iff {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 2) x) i.castSucc) :
    spanProjection h4 hseg (Fin.init x) (x (Fin.last (n + 1))) = cutPoint h4 hseg x c ↔
      cutDistanceToSample c (Fin.last (n + 1)) =
        stickLength (distanceMatrix (n + 2) x) (Fin.last n) := by
  have hq : cutPoint h4 hseg x c ∈ span (Fin.init x) := by
    rw [← cutPoint_restrictStickCut h4 hseg x c]
    exact cutPoint_mem_span h4 hseg (Fin.init x) (restrictStickCut c)
  have hb := dist_eq_dist_spanProjection_add_dist h4 hseg (Fin.init x)
    (x (Fin.last (n + 1))) hq
  have hlen := dist_projection_newSample h4 hseg x (Fin.last n)
  rw [prefixSample_last] at hlen
  change dist (spanProjection h4 hseg (Fin.init x) (x (Fin.last (n + 1))))
    (x (Fin.last (n + 1))) = stickLength (distanceMatrix (n + 2) x) (Fin.last n) at hlen
  rw [dist_comm (x (Fin.last (n + 1))) (spanProjection h4 hseg (Fin.init x)
    (x (Fin.last (n + 1)))), hlen] at hb
  rw [cutDistanceToSample_distanceMatrix h4 hseg x c, dist_comm (cutPoint h4 hseg x c)]
  constructor
  · intro hp
    rw [hp, dist_self, add_zero] at hb
    exact hb
  · intro hd
    have hz : dist (spanProjection h4 hseg (Fin.init x) (x (Fin.last (n + 1))))
        (cutPoint h4 hseg x c) = 0 := by linarith
    exact dist_eq_zero.mp hz

/-- **Branch-point attachment, segment form.** The projection of the newest sample onto the old
span is a given old cut exactly when that cut lies on the root-to-newest segment at root height
`dist (x 0) (x (Fin.last (n + 1)))` minus the newest stick length. -/
theorem spanProjection_eq_cutPoint_iff_mem_segment {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X)
    {i : Fin n} (c : StickCut (distanceMatrix (n + 2) x) i.castSucc) :
    spanProjection h4 hseg (Fin.init x) (x (Fin.last (n + 1))) = cutPoint h4 hseg x c ↔
      cutPoint h4 hseg x c ∈ segment (x 0) (x (Fin.last (n + 1))) ∧
        cutHeight c = dist (x 0) (x (Fin.last (n + 1))) -
          stickLength (distanceMatrix (n + 2) x) (Fin.last n) := by
  have hq : cutPoint h4 hseg x c ∈ span (Fin.init x) := by
    rw [← cutPoint_restrictStickCut h4 hseg x c]
    exact cutPoint_mem_span h4 hseg (Fin.init x) (restrictStickCut c)
  constructor
  · intro hp
    have hd := (spanProjection_eq_cutPoint_iff h4 hseg x c).mp hp
    rw [cutDistanceToSample_distanceMatrix h4 hseg x c] at hd
    have hb := dist_eq_dist_spanProjection_add_dist h4 hseg (Fin.init x)
      (x (Fin.last (n + 1))) (sample_mem_span (Fin.init x) 0)
    change dist (x (Fin.last (n + 1))) (x 0) =
      dist (x (Fin.last (n + 1))) (spanProjection h4 hseg (Fin.init x)
        (x (Fin.last (n + 1)))) + dist (spanProjection h4 hseg (Fin.init x)
          (x (Fin.last (n + 1)))) (x 0) at hb
    rw [hp, dist_comm (x (Fin.last (n + 1))) (cutPoint h4 hseg x c), hd,
      dist_comm (cutPoint h4 hseg x c) (x 0), dist_comm (x (Fin.last (n + 1))) (x 0)] at hb
    refine ⟨?_, ?_⟩
    · rw [mem_segment_iff]
      linarith
    · rw [cutHeight_eq_dist_root h4 hseg x c]
      linarith
  · rintro ⟨hm, hh⟩
    apply (spanProjection_eq_cutPoint_iff h4 hseg x c).mpr
    rw [cutHeight_eq_dist_root h4 hseg x c] at hh
    rw [mem_segment_iff] at hm
    rw [cutDistanceToSample_distanceMatrix h4 hseg x c]
    linarith

end BGW.Fragmentation.FiniteCuts
