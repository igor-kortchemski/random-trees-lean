/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.VertexMarks

/-! Narrow consumer of the independent vertex-mark interface, including depth-one observations. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped BGW.Spine

namespace BGW.Spine

private local instance : MeasurableSpace PlaneTree := ⊤

/-- The uniform probability law on the two Boolean marks. -/
private def uniformBoolLaw : ProbabilityMeasure Bool :=
  ⟨uniformOn Set.univ, inferInstance⟩

/-- A deterministic Boolean mark law. -/
private def diracTrueLaw : ProbabilityMeasure Bool :=
  ⟨Measure.dirac true, inferInstance⟩

/-- The two-vertex test tree. -/
private def testPlaneTree : PlaneTree := PlaneTree.node [PlaneTree.leaf]

/-- The two-vertex test tree in the locally finite representation. -/
private def testTree : Tree := testPlaneTree.toLocallyFinite

/-- The root observation read from both projections of a depth-zero marked truncation. -/
private def rootObservation (T : Tree) (ℓ : VertexMarks Bool) : Bool :=
  let x := markedTruncate 0 (T, ℓ)
  planeVertexMarkVector x.1 x.2 ⟨0, x.1.size_pos⟩

private theorem rootObservation_eq (T : Tree) (ℓ : VertexMarks Bool) :
    rootObservation T ℓ = ℓ [] := by
  change planeVertexMarkVector PlaneTree.leaf (fun u => ℓ (PlaneTree.positiveAddress u))
    ⟨0, PlaneTree.leaf.size_pos⟩ = ℓ []
  simp

example (T : Tree) : (truncate 0 T).size = 1 := size_truncate_zero T

example (ℓ : PlaneVertexMarks Bool) :
    planeVertexMarkVector PlaneTree.leaf ℓ ⟨0, PlaneTree.leaf.size_pos⟩ = ℓ [] :=
  planeVertexMarkVector_leaf ℓ _

example (T : Tree) : ProbabilityMeasure.map (iidVertexMarkLaw uniformBoolLaw)
      (rootObservation T) = uniformBoolLaw := by
  have h : rootObservation T = fun ℓ => ℓ [] := funext (rootObservation_eq T)
  rw [h]
  exact iidVertexMarkLaw_map_root uniformBoolLaw

example (T : Tree) : ProbabilityMeasure.map (iidVertexMarkLaw diracTrueLaw)
      (rootObservation T) = diracTrueLaw := by
  have h : rootObservation T = fun ℓ => ℓ [] := funext (rootObservation_eq T)
  rw [h]
  exact iidVertexMarkLaw_map_root diracTrueLaw

example : truncate 1 testTree = testPlaneTree := by
  rfl

example : (testPlaneTree.dfsEquiv ⟨0, by simp [testPlaneTree]⟩).1 = [] := by
  exact PlaneTree.dfsEquiv_zero_val testPlaneTree

example : (testPlaneTree.dfsEquiv ⟨1, by simp [testPlaneTree]⟩).1 = [0] := by
  rfl

example : PlaneTree.positiveAddress
    ((testPlaneTree.dfsEquiv ⟨0, by simp [testPlaneTree]⟩).1 : Address) = [] := by
  rw [PlaneTree.dfsEquiv_zero_val]
  rfl

example : PlaneTree.positiveAddress
    ((testPlaneTree.dfsEquiv ⟨1, by simp [testPlaneTree]⟩).1 : Address) = [1] := by
  rfl

/-- The depth-one observation at DFS ranks zero and one of the marked truncation. -/
private def pairObservation (ℓ : VertexMarks Bool) : Bool × Bool :=
  let x := markedTruncate 1 (testTree, ℓ)
  let t := testPlaneTree
  (planeVertexMarkVector t x.2 ⟨0, by simp [t, testPlaneTree]⟩,
    planeVertexMarkVector t x.2 ⟨1, by simp [t, testPlaneTree]⟩)

private theorem pairObservation_eq (ℓ : VertexMarks Bool) :
    pairObservation ℓ = (ℓ [], ℓ [1]) := by
  rfl

example : ProbabilityMeasure.map (iidVertexMarkLaw uniformBoolLaw) pairObservation =
    uniformBoolLaw.prod uniformBoolLaw := by
  have h : pairObservation = fun ℓ => (ℓ [], ℓ [1]) := funext pairObservation_eq
  rw [h]
  exact iidVertexMarkLaw_map_pair uniformBoolLaw (by decide)

example : ProbabilityMeasure.map (iidVertexMarkLaw diracTrueLaw) pairObservation =
    diracTrueLaw.prod diracTrueLaw := by
  have h : pairObservation = fun ℓ => (ℓ [], ℓ [1]) := funext pairObservation_eq
  rw [h]
  exact iidVertexMarkLaw_map_pair diracTrueLaw (by decide)

example {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    (P : ProbabilityMeasure Tree) : (iidVertexMarkedLaw ν P).map Prod.fst = P :=
  iidVertexMarkedLaw_map_fst ν P

example {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α) (T : Tree) :
    ((iidVertexMarkKernel ν).map (fun ℓ u => ℓ (PlaneTree.positiveAddress u))) T =
      iidPlaneVertexMarkKernel ν (truncate 0 T) :=
  iidVertexMarkKernel_map_positiveAddress ν 0 T

example {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    (P : ProbabilityMeasure Tree) :
    (iidVertexMarkedLaw ν P).map (markedTruncate 0) =
      iidPlaneVertexMarkedLaw ν (P.map (truncate 0)) :=
  iidVertexMarkedLaw_map_markedTruncate ν P 0

example {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α) :
    IsMarkovKernel (iidVertexMarkKernel ν) := by
  infer_instance

example {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α) :
    IsMarkovKernel (iidPlaneVertexMarkKernel ν) := by
  infer_instance

example {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    (P : ProbabilityMeasure Tree) :
    (iidVertexMarkedLaw ν P).toMeasure = P.toMeasure ⊗ₘ iidVertexMarkKernel ν :=
  iidVertexMarkedLaw_toMeasure ν P

example {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    (Q : ProbabilityMeasure PlaneTree) :
    (iidPlaneVertexMarkedLaw ν Q).toMeasure =
      Q.toMeasure ⊗ₘ iidPlaneVertexMarkKernel ν :=
  iidPlaneVertexMarkedLaw_toMeasure ν Q

end BGW.Spine
