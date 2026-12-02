/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.EdgeMarks
public import BGW.Tree.VertexFinite
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent vertex marks on locally finite and finite plane trees

Raw mark fields are indexed by tree addresses, with the root at `[]`. Finite raw fields use
zero-based addresses and `PlaneTree.positiveAddress` converts them to the locally finite carrier.
Independent decoration is the constant measurable Markov kernel associated with an infinite
product of a fixed mark probability. Forgetting marks is the first product projection. Distinct
addresses have product finite marginals, with no exclusion of the root. The raw field of
`markedTruncate` retains all reindexed coordinates: vertex observations read the root, while
genuine-edge observations omit it. At depth zero, `iidVertexMarginalLaw ν 0` is concentrated
on the unique empty vector. Repeated addresses in `iidVertexMarkVectorLaw` read the same
coordinate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite

namespace BGW.Spine

/-- Alias for raw mark coordinates on locally finite-tree addresses. Vertex observations include
the root `[]`, while values at absent addresses remain unobserved. -/
abbrev VertexMarks (α : Type*) := EdgeMarks α

/-- Alias for a locally finite tree together with raw marks at all addresses, including the root. -/
abbrev VertexMarkedTree (α : Type*) := EdgeMarkedTree α

/-- Alias for raw mark coordinates on zero-based finite plane-tree addresses. Values at absent
addresses remain unobserved, and the root address is `[]`. -/
abbrev PlaneVertexMarks (α : Type*) := PlaneEdgeMarks α

/-- Alias for a finite plane tree together with raw marks at all zero-based addresses, including
the root. Values at absent addresses remain unobserved. -/
abbrev VertexMarkedPlaneTree (α : Type*) := EdgeMarkedPlaneTree α

/-- The vector of marks at all observed vertices, in depth-first order; the root has rank zero. -/
def planeVertexMarkVector {α : Type*} (t : PlaneTree) (ℓ : PlaneVertexMarks α) :
    Fin t.size → α :=
  fun i => ℓ (t.dfsEquiv i).1

/-- The observed finite vector read directly from a positive-address mark field. -/
def vertexMarkVector {α : Type*} (t : PlaneTree) (ℓ : VertexMarks α) : Fin t.size → α :=
  fun i => ℓ (PlaneTree.positiveAddress (t.dfsEquiv i).1)

/-- Marked truncation preserves the observed vertex vector. -/
theorem planeVertexMarkVector_markedTruncate {α : Type*} {k : ℕ}
    (x : VertexMarkedTree α) :
    planeVertexMarkVector (truncate k x.1) (markedTruncate k x).2 =
      vertexMarkVector (truncate k x.1) x.2 := by
  funext i
  rfl

/-- Fixed-shape finite observation is measurable by coordinate evaluation. -/
theorem measurable_planeVertexMarkVector {α : Type*} [MeasurableSpace α] (t : PlaneTree) :
    Measurable (planeVertexMarkVector (α := α) t) := by
  exact measurable_pi_iff.mpr fun i => (measurable_pi_iff.mp measurable_id _)

/-- Fixed-shape positive-address observation is measurable by coordinate evaluation. -/
theorem measurable_vertexMarkVector {α : Type*} [MeasurableSpace α] (t : PlaneTree) :
    Measurable (vertexMarkVector (α := α) t) := by
  exact measurable_pi_iff.mpr fun i =>
    (measurable_pi_iff.mp measurable_id _)

/-- Truncation at depth zero leaves exactly the root-only tree. -/
@[simp] theorem truncate_zero (T : Tree) : truncate 0 T = PlaneTree.leaf := by
  cases T
  rfl

/-- A depth-zero truncation has exactly one observed vertex. -/
theorem size_truncate_zero (T : Tree) : (truncate 0 T).size = 1 := by
  simp

/-- On the root-only tree the only observed vertex coordinate is the root mark. -/
@[simp] theorem planeVertexMarkVector_leaf {α : Type*}
    (ℓ : PlaneVertexMarks α) (i : Fin PlaneTree.leaf.size) :
    planeVertexMarkVector PlaneTree.leaf ℓ i = ℓ [] := by
  have hsize : PlaneTree.leaf.size = 1 := by simp
  have hi : i = ⟨0, PlaneTree.leaf.size_pos⟩ := by
    apply Fin.ext
    omega
  subst i
  exact congrArg ℓ (PlaneTree.dfsEquiv_zero_val PlaneTree.leaf)

/-- The independent address-field law with one fixed mark probability at every address. The same
type `List ℕ → α` is read zero-based on finite trees and positive-based after
`positiveAddress`. -/
def iidVertexMarkLaw {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α) :
    ProbabilityMeasure (VertexMarks α) :=
  ⟨Measure.infinitePi (fun _ : Address => ν.toMeasure), inferInstance⟩

/-- The constant measurable kernel decorating a locally finite tree by an iid address field. -/
def iidVertexMarkKernel {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α) :
    Kernel Tree (VertexMarks α) :=
  Kernel.const Tree (iidVertexMarkLaw ν).toMeasure

/-- The constant measurable kernel decorating a finite tree by an iid address field. -/
def iidPlaneVertexMarkKernel {α : Type*} [MeasurableSpace α] [MeasurableSpace PlaneTree]
    (ν : ProbabilityMeasure α) : Kernel PlaneTree (PlaneVertexMarks α) :=
  Kernel.const PlaneTree (iidVertexMarkLaw ν).toMeasure

/-- The infinite decoration kernel applies the constant field law at every tree. -/
@[simp] theorem iidVertexMarkKernel_apply {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) (T : Tree) :
    iidVertexMarkKernel ν T = (iidVertexMarkLaw ν).toMeasure := by
  rfl

/-- The finite decoration kernel applies the constant field law at every tree. -/
@[simp] theorem iidPlaneVertexMarkKernel_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSpace PlaneTree] (ν : ProbabilityMeasure α) (t : PlaneTree) :
    iidPlaneVertexMarkKernel ν t = (iidVertexMarkLaw ν).toMeasure := by
  rfl

/-- The infinite vertex-mark kernel is Markov. -/
scoped instance instIsMarkovKernelIidVertexMarkKernel {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) : IsMarkovKernel (iidVertexMarkKernel ν) := by
  change IsMarkovKernel (Kernel.const Tree (iidVertexMarkLaw ν).toMeasure)
  infer_instance

/-- The finite vertex-mark kernel is Markov. -/
scoped instance instIsMarkovKernelIidPlaneVertexMarkKernel {α : Type*} [MeasurableSpace α]
    [MeasurableSpace PlaneTree] (ν : ProbabilityMeasure α) :
    IsMarkovKernel (iidPlaneVertexMarkKernel ν) := by
  change IsMarkovKernel (Kernel.const PlaneTree (iidVertexMarkLaw ν).toMeasure)
  infer_instance

/-- Independent decoration of a locally finite-tree law. -/
def iidVertexMarkedLaw {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    (P : ProbabilityMeasure Tree) : ProbabilityMeasure (VertexMarkedTree α) :=
  P.prod (iidVertexMarkLaw ν)

/-- Independent decoration of a finite plane-tree law. -/
def iidPlaneVertexMarkedLaw {α : Type*} [MeasurableSpace α] [MeasurableSpace PlaneTree]
    (ν : ProbabilityMeasure α) (Q : ProbabilityMeasure PlaneTree) :
    ProbabilityMeasure (VertexMarkedPlaneTree α) :=
  Q.prod (iidVertexMarkLaw ν)

/-- The joint decoration law is the composition product of the tree law and mark kernel. -/
theorem iidVertexMarkedLaw_toMeasure {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) (P : ProbabilityMeasure Tree) :
    (iidVertexMarkedLaw ν P).toMeasure = P.toMeasure ⊗ₘ iidVertexMarkKernel ν := by
  rw [iidVertexMarkedLaw, iidVertexMarkKernel]
  exact (Measure.compProd_const).symm

/-- Finite joint decoration is the composition product of the tree law and mark kernel. -/
theorem iidPlaneVertexMarkedLaw_toMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSpace PlaneTree] (ν : ProbabilityMeasure α) (Q : ProbabilityMeasure PlaneTree) :
    (iidPlaneVertexMarkedLaw ν Q).toMeasure = Q.toMeasure ⊗ₘ iidPlaneVertexMarkKernel ν := by
  rw [iidPlaneVertexMarkedLaw, iidPlaneVertexMarkKernel]
  exact (Measure.compProd_const).symm

/-- Forgetting vertex marks recovers the input locally finite-tree law. -/
theorem iidVertexMarkedLaw_map_fst {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) (P : ProbabilityMeasure Tree) :
    (iidVertexMarkedLaw ν P).map Prod.fst = P := by
  exact ProbabilityMeasure.map_fst_prod P (iidVertexMarkLaw ν)

/-- The law of `d` independent marks selected at specified addresses. -/
def iidVertexMarginalLaw {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    (d : ℕ) : ProbabilityMeasure (Fin d → α) :=
  ProbabilityMeasure.pi (fun _ : Fin d => ν)

/-- Select finitely many coordinates of the iid vertex-mark field. -/
def iidVertexMarkVectorLaw {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure α)
    {d : ℕ} (e : Fin d → Address) : ProbabilityMeasure (Fin d → α) :=
  ProbabilityMeasure.map (iidVertexMarkLaw ν) (fun ℓ i => ℓ (e i))

/-- Distinct address coordinates have exactly the finite product law. The existing
`iidEdgeMarkVectorLaw_eq` is the unit-interval case. -/
theorem iidVertexMarkVectorLaw_eq {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) {d : ℕ} {e : Fin d → Address}
    (he : Function.Injective e) : iidVertexMarkVectorLaw ν e = iidVertexMarginalLaw ν d := by
  apply Subtype.ext
  change Measure.map (fun ℓ i => ℓ (e i))
    (Measure.infinitePi (fun _ : Address => ν.toMeasure)) =
      Measure.pi (fun _ : Fin d => ν.toMeasure)
  simpa only [Measure.infinitePi_eq_pi] using
    (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Address => ν.toMeasure) he)

/-- The existing unit-interval iid edge-mark law is the generic vertex-mark law at unit volume. -/
theorem unitIidEdgeMarkLaw_eq :
    unitIidEdgeMarkLaw =
      iidVertexMarkLaw
        (⟨volume, inferInstance⟩ : ProbabilityMeasure unitInterval) := by
  rfl

/-- All observed finite vertex marks have the product law, with no omission of the root. -/
theorem iidVertexMarkLaw_map_planeVertexMarkVector {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) (t : PlaneTree) :
    ProbabilityMeasure.map (iidVertexMarkLaw ν) (planeVertexMarkVector t) =
      iidVertexMarginalLaw ν t.size := by
  apply iidVertexMarkVectorLaw_eq ν
  intro i j hij
  apply (t.dfsEquiv).injective
  exact Subtype.ext hij

/-- All observed positive-address vertex marks have the same finite product law. -/
theorem iidVertexMarkLaw_map_vertexMarkVector {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) (t : PlaneTree) :
    ProbabilityMeasure.map (iidVertexMarkLaw ν) (vertexMarkVector t) =
      iidVertexMarginalLaw ν t.size := by
  apply iidVertexMarkVectorLaw_eq ν
  exact (List.map_injective_iff.mpr Nat.succ_injective).comp
    fun i j hij => (t.dfsEquiv).injective (Subtype.ext hij)

/-- On the root-only tree the unique observed root mark has law `ν`. -/
theorem iidVertexMarkLaw_map_depthZero {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) :
    ProbabilityMeasure.map (iidVertexMarkLaw ν)
      (fun ℓ => planeVertexMarkVector PlaneTree.leaf ℓ
        ⟨0, PlaneTree.leaf.size_pos⟩) = ν := by
  apply Subtype.ext
  change Measure.map (fun ℓ => planeVertexMarkVector PlaneTree.leaf ℓ
    ⟨0, PlaneTree.leaf.size_pos⟩)
    (Measure.infinitePi (fun _ : Address => ν.toMeasure)) = ν.toMeasure
  simpa only [planeVertexMarkVector_leaf, PlaneTree.positiveAddress_nil] using
    (Measure.infinitePi_map_eval
      (fun _ : Address => ν.toMeasure) ([] : Address))

/-- In particular, the root mark is observed and has exactly law `ν`. -/
theorem iidVertexMarkLaw_map_root {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) :
    ProbabilityMeasure.map (iidVertexMarkLaw ν) (fun ℓ => ℓ []) = ν := by
  apply Subtype.ext
  exact Measure.infinitePi_map_eval (fun _ : Address => ν.toMeasure) ([] : Address)

/-- Marks at two distinct addresses, either possibly the root, have the product law. -/
theorem iidVertexMarkLaw_map_pair {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) {u v : Address} (huv : u ≠ v) :
    ProbabilityMeasure.map (iidVertexMarkLaw ν) (fun ℓ => (ℓ u, ℓ v)) = ν.prod ν := by
  apply Subtype.ext
  exact Measure.infinitePi_map_eval_prod
    (P := fun _ : Address => ν.toMeasure) huv

/-- Injective positive-address reindexing preserves the iid address-field law. -/
theorem iidVertexMarkLaw_map_positiveAddress {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) :
    ProbabilityMeasure.map (iidVertexMarkLaw ν)
      (fun ℓ u => ℓ (PlaneTree.positiveAddress u)) = iidVertexMarkLaw ν := by
  apply Subtype.ext
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Address => ν.toMeasure)
    (List.map_injective_iff.mpr Nat.succ_injective)

/-- Reindexing and truncation give the finite decoration kernel at every input tree. -/
theorem iidVertexMarkKernel_map_positiveAddress {α : Type*} [MeasurableSpace α]
    [MeasurableSpace PlaneTree] (ν : ProbabilityMeasure α) (k : ℕ) (T : Tree) :
    ((iidVertexMarkKernel ν).map (fun ℓ u => ℓ (PlaneTree.positiveAddress u))) T =
      iidPlaneVertexMarkKernel ν (truncate k T) := by
  rw [Kernel.map_apply _ (by fun_prop)]
  rw [iidVertexMarkKernel_apply, iidPlaneVertexMarkKernel_apply]
  exact congrArg ProbabilityMeasure.toMeasure
    (iidVertexMarkLaw_map_positiveAddress ν)

/-- Marked truncation transports the joint law to the corresponding finite decoration. -/
theorem iidVertexMarkedLaw_map_markedTruncate {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) (P : ProbabilityMeasure Tree) (k : ℕ) :
    letI : MeasurableSpace PlaneTree := ⊤
    (iidVertexMarkedLaw ν P).map (markedTruncate k) =
      iidPlaneVertexMarkedLaw ν (P.map (truncate k)) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  have htr : Measurable (truncate k : Tree → PlaneTree) := by
    apply measurable_to_countable'
    intro t
    exact LocallyFinite.measurableSet_truncate_eq k t
  have hraw : Measurable (fun (ℓ : VertexMarks α) u =>
      ℓ (PlaneTree.positiveAddress u)) :=
    measurable_pi_iff.mpr fun _ => by fun_prop
  change (P.prod (iidVertexMarkLaw ν)).map (markedTruncate k) =
    (P.map (truncate k)).prod (iidVertexMarkLaw ν)
  have hprod : (P.map (truncate k)).prod
      ((iidVertexMarkLaw ν).map
        (fun ℓ u => ℓ (PlaneTree.positiveAddress u))) =
      (P.prod (iidVertexMarkLaw ν)).map
        (Prod.map (truncate k) (fun ℓ u => ℓ (PlaneTree.positiveAddress u))) :=
    ProbabilityMeasure.map_prod_map (μ := P) (ν := iidVertexMarkLaw ν) htr hraw
  calc
    _ = (P.prod (iidVertexMarkLaw ν)).map
        (Prod.map (truncate k) (fun ℓ u => ℓ (PlaneTree.positiveAddress u))) := by
      rfl
    _ = (P.map (truncate k)).prod
        ((iidVertexMarkLaw ν).map (fun ℓ u => ℓ (PlaneTree.positiveAddress u))) :=
      hprod.symm
    _ = _ := congrArg (P.map (truncate k)).prod
      (iidVertexMarkLaw_map_positiveAddress ν)

end BGW.Spine
